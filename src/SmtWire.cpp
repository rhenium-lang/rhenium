#include "SmtWire.h"

#include <algorithm>
#include <cstring>
#include <limits>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace Rhenium
{
	namespace
	{
		constexpr SmtInt128 kI128Max = static_cast<SmtInt128>((~SmtUInt128{0}) >> 1);
		constexpr SmtInt128 kI128Min = -kI128Max - 1;

		SmtUInt128 BvMask(std::uint32_t width)
		{
			if (width == 0)
				return 0;
			if (width >= 128)
				return ~SmtUInt128{0};
			return (SmtUInt128{1} << width) - 1u;
		}

		SmtInt128 BvSignExtend128(SmtUInt128 v, std::uint32_t width)
		{
			if (width == 0)
				return 0;
			const SmtUInt128 masked = v & BvMask(width);
			if (width >= 128)
				return static_cast<SmtInt128>(masked);
			const SmtUInt128 sign_bit = SmtUInt128{1} << (width - 1u);
			if ((masked & sign_bit) != 0)
				return static_cast<SmtInt128>(masked | (~BvMask(width)));
			return static_cast<SmtInt128>(masked);
		}

		bool CheckedSub128(SmtInt128 a, SmtInt128 b, SmtInt128& out)
		{
			if ((b < 0 && a > kI128Max + b) || (b > 0 && a < kI128Min + b))
				return false;
			out = a - b;
			return true;
		}

		bool CheckedMul128(SmtInt128 a, SmtInt128 b, SmtInt128& out)
		{
			if (a == 0 || b == 0)
			{
				out = 0;
				return true;
			}
			const bool       neg = (a < 0) != (b < 0);
			const SmtUInt128 ua  = a < 0 ? SmtUInt128{0} - static_cast<SmtUInt128>(a)
			                             : static_cast<SmtUInt128>(a);
			const SmtUInt128 ub  = b < 0 ? SmtUInt128{0} - static_cast<SmtUInt128>(b)
			                             : static_cast<SmtUInt128>(b);
			const SmtUInt128 lim =
				neg ? (SmtUInt128{1} << 127) : static_cast<SmtUInt128>(kI128Max);
			if (ua > lim / ub)
				return false;
			const SmtUInt128 prod = ua * ub;
			out                   = neg ? (prod == (SmtUInt128{1} << 127)
			                                   ? kI128Min
			                                   : -static_cast<SmtInt128>(prod))
			                            : static_cast<SmtInt128>(prod);
			return true;
		}

		bool VarHasBoundedMin(const SmtVarDecl& decl)
		{
			if (decl.is_bool)
				return true;
			if (!decl.is_signed)
				return true;
			return decl.bit_width > 0 && decl.bit_width <= 127;
		}

		bool VarHasBoundedMax(const SmtVarDecl& decl)
		{
			if (decl.is_bool)
				return true;
			if (!decl.is_signed)
				return decl.bit_width > 0 && decl.bit_width <= 126;
			return decl.bit_width > 0 && decl.bit_width <= 127;
		}

		SmtInt128 VarMinValue(const SmtVarDecl& decl)
		{
			if (decl.is_bool || !decl.is_signed)
				return 0;
			if (decl.bit_width == 0 || decl.bit_width > 127)
				return kI128Min;
			return -(SmtInt128{1} << (decl.bit_width - 1));
		}

		SmtInt128 VarMaxValue(const SmtVarDecl& decl)
		{
			if (decl.is_bool)
				return 1;
			if (!decl.is_signed)
			{
				if (decl.bit_width == 0 || decl.bit_width >= 127)
					return kI128Max;
				return (SmtInt128{1} << decl.bit_width) - 1;
			}
			if (decl.bit_width == 0 || decl.bit_width > 127)
				return kI128Max;
			return (SmtInt128{1} << (decl.bit_width - 1)) - 1;
		}

		class WireWriter
		{
		public:
			void U8(std::uint8_t v) { m_buf.push_back(v); }
			void U16(std::uint16_t v)
			{
				U8(static_cast<std::uint8_t>(v & 0xffu));
				U8(static_cast<std::uint8_t>((v >> 8u) & 0xffu));
			}
			void U32(std::uint32_t v)
			{
				for (unsigned i = 0; i < 4; ++i)
					U8(static_cast<std::uint8_t>((v >> (i * 8u)) & 0xffu));
			}
			void U64(std::uint64_t v)
			{
				for (unsigned i = 0; i < 8; ++i)
					U8(static_cast<std::uint8_t>((v >> (i * 8u)) & 0xffu));
			}
			void U128(SmtUInt128 v)
			{
				U64(static_cast<std::uint64_t>(v));
				U64(static_cast<std::uint64_t>(v >> 64u));
			}
			void I128(SmtInt128 v) { U128(static_cast<SmtUInt128>(v)); }
			void Bytes(const std::vector<std::uint8_t>& b)
			{
				m_buf.insert(m_buf.end(), b.begin(), b.end());
			}
			void PadTo4()
			{
				while ((m_buf.size() & 3u) != 0u)
					U8(0u);
			}
			void PatchU32(std::size_t offset, std::uint32_t v)
			{
				for (unsigned i = 0; i < 4; ++i)
					m_buf[offset + i] = static_cast<std::uint8_t>((v >> (i * 8u)) & 0xffu);
			}
			std::size_t              Size() const { return m_buf.size(); }
			std::vector<std::uint8_t> Take() { return std::move(m_buf); }

		private:
			std::vector<std::uint8_t> m_buf;
		};

		class WireReader
		{
		public:
			WireReader(const std::uint8_t* data, std::size_t size)
				: m_data(data)
				, m_size(size)
			{}
			bool        Ok() const { return !m_err; }
			std::size_t Pos() const { return m_pos; }
			std::size_t Remaining() const { return m_pos <= m_size ? (m_size - m_pos) : 0u; }
			bool        Seek(std::size_t pos)
			{
				if (pos > m_size)
				{
					m_err = true;
					return false;
				}
				m_pos = pos;
				return true;
			}
			std::uint8_t U8()
			{
				if (m_pos + 1u > m_size)
				{
					m_err = true;
					return 0;
				}
				return m_data[m_pos++];
			}
			std::uint16_t U16()
			{
				const std::uint16_t b0 = U8();
				const std::uint16_t b1 = U8();
				return static_cast<std::uint16_t>(b0 | (b1 << 8u));
			}
			std::uint32_t U32()
			{
				std::uint32_t v = 0;
				for (unsigned i = 0; i < 4; ++i)
					v |= static_cast<std::uint32_t>(U8()) << (i * 8u);
				return v;
			}
			std::uint64_t U64()
			{
				std::uint64_t v = 0;
				for (unsigned i = 0; i < 8; ++i)
					v |= static_cast<std::uint64_t>(U8()) << (i * 8u);
				return v;
			}
			SmtUInt128 U128()
			{
				const std::uint64_t lo = U64();
				const std::uint64_t hi = U64();
				return static_cast<SmtUInt128>(lo) | (static_cast<SmtUInt128>(hi) << 64u);
			}
			SmtInt128 I128() { return static_cast<SmtInt128>(U128()); }

		private:
			const std::uint8_t* m_data = nullptr;
			std::size_t         m_size = 0;
			std::size_t         m_pos  = 0;
			bool                m_err  = false;
		};

		SmtWireSortKind ToWireSortKind(SmtSortKind k)
		{
			switch (k)
			{
				case SmtSortKind::Bool: return SmtWireSortKind::Bool;
				case SmtSortKind::Int: return SmtWireSortKind::Int;
				case SmtSortKind::BitVec: return SmtWireSortKind::BitVec;
				case SmtSortKind::Array: return SmtWireSortKind::Array;
				case SmtSortKind::Uninterpreted: return SmtWireSortKind::Uninterpreted;
			}
			return SmtWireSortKind::Int;
		}

		bool FromWireSortKind(std::uint16_t k, SmtSortKind& out)
		{
			switch (static_cast<SmtWireSortKind>(k))
			{
				case SmtWireSortKind::Bool: out = SmtSortKind::Bool; return true;
				case SmtWireSortKind::Int: out = SmtSortKind::Int; return true;
				case SmtWireSortKind::BitVec: out = SmtSortKind::BitVec; return true;
				case SmtWireSortKind::Array: out = SmtSortKind::Array; return true;
				case SmtWireSortKind::Uninterpreted: out = SmtSortKind::Uninterpreted; return true;
			}
			return false;
		}

		bool FromWireOpcode(std::uint16_t op, SmtExprKind& out)
		{
			switch (static_cast<SmtWireOpcode>(op))
			{
				case SmtWireOpcode::Var: out = SmtExprKind::Var; return true;
				case SmtWireOpcode::BoolConst: out = SmtExprKind::BoolConst; return true;
				case SmtWireOpcode::IntConst: out = SmtExprKind::IntConst; return true;
				case SmtWireOpcode::BvConst: out = SmtExprKind::BvConst; return true;
				case SmtWireOpcode::Not: out = SmtExprKind::Not; return true;
				case SmtWireOpcode::And: out = SmtExprKind::And; return true;
				case SmtWireOpcode::Or: out = SmtExprKind::Or; return true;
				case SmtWireOpcode::Xor: out = SmtExprKind::Xor; return true;
				case SmtWireOpcode::Implies: out = SmtExprKind::Implies; return true;
				case SmtWireOpcode::Ite: out = SmtExprKind::Ite; return true;
				case SmtWireOpcode::Eq: out = SmtExprKind::Eq; return true;
				case SmtWireOpcode::Ne: out = SmtExprKind::Ne; return true;
				case SmtWireOpcode::IntNeg: out = SmtExprKind::Neg; return true;
				case SmtWireOpcode::IntAdd: out = SmtExprKind::Add; return true;
				case SmtWireOpcode::IntSub: out = SmtExprKind::Sub; return true;
				case SmtWireOpcode::IntMul: out = SmtExprKind::Mul; return true;
				case SmtWireOpcode::IntDivTrunc: out = SmtExprKind::Div; return true;
				case SmtWireOpcode::IntModTrunc: out = SmtExprKind::Mod; return true;
				case SmtWireOpcode::IntDivEuclid: out = SmtExprKind::DivEuclid; return true;
				case SmtWireOpcode::IntModEuclid: out = SmtExprKind::ModEuclid; return true;
				case SmtWireOpcode::IntLt: out = SmtExprKind::Lt; return true;
				case SmtWireOpcode::IntLe: out = SmtExprKind::Le; return true;
				case SmtWireOpcode::IntGt: out = SmtExprKind::Gt; return true;
				case SmtWireOpcode::IntGe: out = SmtExprKind::Ge; return true;
				case SmtWireOpcode::IntBitAnd: out = SmtExprKind::BitAnd; return true;
				case SmtWireOpcode::IntBitOr: out = SmtExprKind::BitOr; return true;
				case SmtWireOpcode::IntBitXor: out = SmtExprKind::BitXor; return true;
				case SmtWireOpcode::IntShl: out = SmtExprKind::Shl; return true;
				case SmtWireOpcode::IntShr: out = SmtExprKind::Shr; return true;
				case SmtWireOpcode::BvNeg: out = SmtExprKind::BvNeg; return true;
				case SmtWireOpcode::BvNot: out = SmtExprKind::BvNot; return true;
				case SmtWireOpcode::BvAdd: out = SmtExprKind::BvAdd; return true;
				case SmtWireOpcode::BvSub: out = SmtExprKind::BvSub; return true;
				case SmtWireOpcode::BvMul: out = SmtExprKind::BvMul; return true;
				case SmtWireOpcode::BvUDiv: out = SmtExprKind::BvUDiv; return true;
				case SmtWireOpcode::BvURem: out = SmtExprKind::BvURem; return true;
				case SmtWireOpcode::BvSDiv: out = SmtExprKind::BvSDiv; return true;
				case SmtWireOpcode::BvSRem: out = SmtExprKind::BvSRem; return true;
				case SmtWireOpcode::BvAnd: out = SmtExprKind::BvAnd; return true;
				case SmtWireOpcode::BvOr: out = SmtExprKind::BvOr; return true;
				case SmtWireOpcode::BvXor: out = SmtExprKind::BvXor; return true;
				case SmtWireOpcode::BvShl: out = SmtExprKind::BvShl; return true;
				case SmtWireOpcode::BvLShr: out = SmtExprKind::BvLShr; return true;
				case SmtWireOpcode::BvAShr: out = SmtExprKind::BvAShr; return true;
				case SmtWireOpcode::BvULt: out = SmtExprKind::BvULt; return true;
				case SmtWireOpcode::BvULe: out = SmtExprKind::BvULe; return true;
				case SmtWireOpcode::BvSLt: out = SmtExprKind::BvSLt; return true;
				case SmtWireOpcode::BvSLe: out = SmtExprKind::BvSLe; return true;
				case SmtWireOpcode::BvZExt: out = SmtExprKind::BvZExt; return true;
				case SmtWireOpcode::BvSExt: out = SmtExprKind::BvSExt; return true;
				case SmtWireOpcode::BvTrunc: out = SmtExprKind::BvTrunc; return true;
				case SmtWireOpcode::BvExtract: out = SmtExprKind::BvExtract; return true;
				case SmtWireOpcode::BvConcat: out = SmtExprKind::BvConcat; return true;
				case SmtWireOpcode::BvUAddOvf: out = SmtExprKind::BvUAddOvf; return true;
				case SmtWireOpcode::BvSAddOvf: out = SmtExprKind::BvSAddOvf; return true;
				case SmtWireOpcode::BvUSubOvf: out = SmtExprKind::BvUSubOvf; return true;
				case SmtWireOpcode::BvSSubOvf: out = SmtExprKind::BvSSubOvf; return true;
				case SmtWireOpcode::BvUMulOvf: out = SmtExprKind::BvUMulOvf; return true;
				case SmtWireOpcode::BvSMulOvf: out = SmtExprKind::BvSMulOvf; return true;
				case SmtWireOpcode::BvToUInt: out = SmtExprKind::BvToUInt; return true;
				case SmtWireOpcode::BvToSInt: out = SmtExprKind::BvToSInt; return true;
				case SmtWireOpcode::IntToBv: out = SmtExprKind::IntToBv; return true;
				case SmtWireOpcode::BvPopcount: out = SmtExprKind::BvPopcount; return true;
				case SmtWireOpcode::BvBswap: out = SmtExprKind::BvBswap; return true;
				case SmtWireOpcode::BvCtlz: out = SmtExprKind::BvCtlz; return true;
				case SmtWireOpcode::BvCttz: out = SmtExprKind::BvCttz; return true;
				case SmtWireOpcode::UfApp: out = SmtExprKind::UfApp; return true;
				case SmtWireOpcode::ArraySelect: out = SmtExprKind::ArraySelect; return true;
				case SmtWireOpcode::ArrayStore: out = SmtExprKind::ArrayStore; return true;
				case SmtWireOpcode::ArrayConst: out = SmtExprKind::ArrayConst; return true;
				case SmtWireOpcode::ForallRange: out = SmtExprKind::ForallRange; return true;
				case SmtWireOpcode::Invalid: return false;
			}
			return false;
		}

		SmtWireOpcode ToWireOpcode(SmtExprKind k)
		{
			switch (k)
			{
				case SmtExprKind::Var: return SmtWireOpcode::Var;
				case SmtExprKind::BoolConst: return SmtWireOpcode::BoolConst;
				case SmtExprKind::IntConst: return SmtWireOpcode::IntConst;
				case SmtExprKind::BvConst: return SmtWireOpcode::BvConst;
				case SmtExprKind::Not: return SmtWireOpcode::Not;
				case SmtExprKind::And: return SmtWireOpcode::And;
				case SmtExprKind::Or: return SmtWireOpcode::Or;
				case SmtExprKind::Xor: return SmtWireOpcode::Xor;
				case SmtExprKind::Implies: return SmtWireOpcode::Implies;
				case SmtExprKind::Ite: return SmtWireOpcode::Ite;
				case SmtExprKind::Eq: return SmtWireOpcode::Eq;
				case SmtExprKind::Ne: return SmtWireOpcode::Ne;
				case SmtExprKind::Neg: return SmtWireOpcode::IntNeg;
				case SmtExprKind::Add: return SmtWireOpcode::IntAdd;
				case SmtExprKind::Sub: return SmtWireOpcode::IntSub;
				case SmtExprKind::Mul: return SmtWireOpcode::IntMul;
				case SmtExprKind::Div: return SmtWireOpcode::IntDivTrunc;
				case SmtExprKind::Mod: return SmtWireOpcode::IntModTrunc;
				case SmtExprKind::DivEuclid: return SmtWireOpcode::IntDivEuclid;
				case SmtExprKind::ModEuclid: return SmtWireOpcode::IntModEuclid;
				case SmtExprKind::Lt: return SmtWireOpcode::IntLt;
				case SmtExprKind::Le: return SmtWireOpcode::IntLe;
				case SmtExprKind::Gt: return SmtWireOpcode::IntGt;
				case SmtExprKind::Ge: return SmtWireOpcode::IntGe;
				case SmtExprKind::BitAnd: return SmtWireOpcode::IntBitAnd;
				case SmtExprKind::BitOr: return SmtWireOpcode::IntBitOr;
				case SmtExprKind::BitXor: return SmtWireOpcode::IntBitXor;
				case SmtExprKind::Shl: return SmtWireOpcode::IntShl;
				case SmtExprKind::Shr: return SmtWireOpcode::IntShr;
				case SmtExprKind::BvNeg: return SmtWireOpcode::BvNeg;
				case SmtExprKind::BvNot: return SmtWireOpcode::BvNot;
				case SmtExprKind::BvAdd: return SmtWireOpcode::BvAdd;
				case SmtExprKind::BvSub: return SmtWireOpcode::BvSub;
				case SmtExprKind::BvMul: return SmtWireOpcode::BvMul;
				case SmtExprKind::BvUDiv: return SmtWireOpcode::BvUDiv;
				case SmtExprKind::BvURem: return SmtWireOpcode::BvURem;
				case SmtExprKind::BvSDiv: return SmtWireOpcode::BvSDiv;
				case SmtExprKind::BvSRem: return SmtWireOpcode::BvSRem;
				case SmtExprKind::BvAnd: return SmtWireOpcode::BvAnd;
				case SmtExprKind::BvOr: return SmtWireOpcode::BvOr;
				case SmtExprKind::BvXor: return SmtWireOpcode::BvXor;
				case SmtExprKind::BvShl: return SmtWireOpcode::BvShl;
				case SmtExprKind::BvLShr: return SmtWireOpcode::BvLShr;
				case SmtExprKind::BvAShr: return SmtWireOpcode::BvAShr;
				case SmtExprKind::BvULt: return SmtWireOpcode::BvULt;
				case SmtExprKind::BvULe: return SmtWireOpcode::BvULe;
				case SmtExprKind::BvSLt: return SmtWireOpcode::BvSLt;
				case SmtExprKind::BvSLe: return SmtWireOpcode::BvSLe;
				case SmtExprKind::BvZExt: return SmtWireOpcode::BvZExt;
				case SmtExprKind::BvSExt: return SmtWireOpcode::BvSExt;
				case SmtExprKind::BvTrunc: return SmtWireOpcode::BvTrunc;
				case SmtExprKind::BvExtract: return SmtWireOpcode::BvExtract;
				case SmtExprKind::BvConcat: return SmtWireOpcode::BvConcat;
				case SmtExprKind::BvUAddOvf: return SmtWireOpcode::BvUAddOvf;
				case SmtExprKind::BvSAddOvf: return SmtWireOpcode::BvSAddOvf;
				case SmtExprKind::BvUSubOvf: return SmtWireOpcode::BvUSubOvf;
				case SmtExprKind::BvSSubOvf: return SmtWireOpcode::BvSSubOvf;
				case SmtExprKind::BvUMulOvf: return SmtWireOpcode::BvUMulOvf;
				case SmtExprKind::BvSMulOvf: return SmtWireOpcode::BvSMulOvf;
				case SmtExprKind::BvToUInt: return SmtWireOpcode::BvToUInt;
				case SmtExprKind::BvToSInt: return SmtWireOpcode::BvToSInt;
				case SmtExprKind::IntToBv: return SmtWireOpcode::IntToBv;
				case SmtExprKind::BvPopcount: return SmtWireOpcode::BvPopcount;
				case SmtExprKind::BvBswap: return SmtWireOpcode::BvBswap;
				case SmtExprKind::BvCtlz: return SmtWireOpcode::BvCtlz;
				case SmtExprKind::BvCttz: return SmtWireOpcode::BvCttz;
				case SmtExprKind::UfApp: return SmtWireOpcode::UfApp;
				case SmtExprKind::ArraySelect: return SmtWireOpcode::ArraySelect;
				case SmtExprKind::ArrayStore: return SmtWireOpcode::ArrayStore;
				case SmtExprKind::ArrayConst: return SmtWireOpcode::ArrayConst;
				case SmtExprKind::ForallRange: return SmtWireOpcode::ForallRange;
			}
			return SmtWireOpcode::Invalid;
		}

		bool ReadLinearConstraint(WireReader& r, KernelLinearConstraint& out)
		{
			const std::uint32_t tc = r.U32();
			// Each term is 4 (u32 vid) + 16 (i128 coeff) = 20 bytes, plus 16 bytes for rhs.
			if (!r.Ok() || tc > 65536u || r.Remaining() < 16u
			    || static_cast<std::size_t>(tc) > (r.Remaining() - 16u) / 20u)
				return false;
			out.terms.clear();
			out.terms.reserve(tc);
			for (std::uint32_t i = 0; i < tc; ++i)
			{
				const std::uint32_t vid   = r.U32();
				const KernelInt128  coeff = static_cast<KernelInt128>(r.I128());
				out.terms.emplace_back(vid, coeff);
			}
			out.rhs = static_cast<KernelInt128>(r.I128());
			return r.Ok();
		}

		// =========================================================================
		// Exact Arbitrary-Precision Signed Integer for Model Evaluation (up to 2048 bits)
		// =========================================================================

		struct ModelBigInt
		{
			static constexpr std::size_t kMaxLimbs = 64u;  // 2048 bits
			bool                         neg       = false;
			std::vector<std::uint32_t>   limbs;  // little-endian base 2^32

			void Norm()
			{
				while (!limbs.empty() && limbs.back() == 0u)
					limbs.pop_back();
				if (limbs.empty())
					neg = false;
			}

			bool IsZero() const { return limbs.empty(); }
			bool IsNeg() const { return neg && !limbs.empty(); }

			static ModelBigInt FromU128(SmtUInt128 u)
			{
				ModelBigInt r;
				while (u != 0u)
				{
					r.limbs.push_back(static_cast<std::uint32_t>(u & 0xFFFFFFFFu));
					u >>= 32u;
				}
				return r;
			}

			static ModelBigInt FromI128(SmtInt128 v)
			{
				if (v == 0)
					return ModelBigInt{};
				bool       is_neg = v < 0;
				SmtUInt128 mag    = is_neg ? (SmtUInt128{0} - static_cast<SmtUInt128>(v))
				                           : static_cast<SmtUInt128>(v);
				ModelBigInt r     = FromU128(mag);
				r.neg             = is_neg;
				return r;
			}

			bool ToU128(SmtUInt128& out) const
			{
				if (neg || limbs.size() > 4u)
					return false;
				SmtUInt128 u = 0;
				for (std::size_t i = limbs.size(); i > 0; --i)
					u = (u << 32u) | limbs[i - 1u];
				out = u;
				return true;
			}

			bool ToI128(SmtInt128& out) const
			{
				if (limbs.size() > 4u)
					return false;
				SmtUInt128 mag = 0;
				for (std::size_t i = limbs.size(); i > 0; --i)
					mag = (mag << 32u) | limbs[i - 1u];
				if (!neg)
				{
					if (mag > static_cast<SmtUInt128>(kI128Max))
						return false;
					out = static_cast<SmtInt128>(mag);
					return true;
				}
				const SmtUInt128 min_mag = SmtUInt128{1} << 127u;
				if (mag > min_mag)
					return false;
				if (mag == min_mag)
				{
					out = kI128Min;
					return true;
				}
				out = -static_cast<SmtInt128>(mag);
				return true;
			}

			SmtUInt128 Low128TwosComplement() const
			{
				SmtUInt128 mag = 0;
				const std::size_t n = std::min<std::size_t>(limbs.size(), 4u);
				for (std::size_t i = n; i > 0; --i)
					mag = (mag << 32u) | limbs[i - 1u];
				return neg ? (SmtUInt128{0} - mag) : mag;
			}

			static int CmpAbs(const ModelBigInt& a, const ModelBigInt& b)
			{
				if (a.limbs.size() != b.limbs.size())
					return a.limbs.size() < b.limbs.size() ? -1 : 1;
				for (std::size_t i = a.limbs.size(); i > 0; --i)
				{
					if (a.limbs[i - 1u] != b.limbs[i - 1u])
						return a.limbs[i - 1u] < b.limbs[i - 1u] ? -1 : 1;
				}
				return 0;
			}

			static int Cmp(const ModelBigInt& a, const ModelBigInt& b)
			{
				const bool an = a.IsNeg();
				const bool bn = b.IsNeg();
				if (an != bn)
					return an ? -1 : 1;
				const int c = CmpAbs(a, b);
				return an ? -c : c;
			}

			bool operator==(const ModelBigInt& o) const { return Cmp(*this, o) == 0; }
			bool operator<(const ModelBigInt& o) const { return Cmp(*this, o) < 0; }
			bool operator<=(const ModelBigInt& o) const { return Cmp(*this, o) <= 0; }
			bool operator>(const ModelBigInt& o) const { return Cmp(*this, o) > 0; }
			bool operator>=(const ModelBigInt& o) const { return Cmp(*this, o) >= 0; }

			static bool AddAbs(const ModelBigInt& a, const ModelBigInt& b, ModelBigInt& out)
			{
				const std::size_t n = std::max(a.limbs.size(), b.limbs.size());
				ModelBigInt       res;
				res.limbs.assign(n, 0u);
				std::uint64_t carry = 0;
				for (std::size_t i = 0; i < n; ++i)
				{
					const std::uint64_t av = i < a.limbs.size() ? a.limbs[i] : 0u;
					const std::uint64_t bv = i < b.limbs.size() ? b.limbs[i] : 0u;
					const std::uint64_t s  = av + bv + carry;
					res.limbs[i]           = static_cast<std::uint32_t>(s & 0xFFFFFFFFu);
					carry                  = s >> 32u;
				}
				if (carry != 0u)
					res.limbs.push_back(static_cast<std::uint32_t>(carry));
				res.neg = false;
				res.Norm();
				const bool ok = res.limbs.size() <= kMaxLimbs;
				out           = std::move(res);
				return ok;
			}

			// Assumes |a| >= |b|.
			static void SubAbs(const ModelBigInt& a, const ModelBigInt& b, ModelBigInt& out)
			{
				ModelBigInt res;
				res.limbs.assign(a.limbs.size(), 0u);
				std::int64_t borrow = 0;
				for (std::size_t i = 0; i < a.limbs.size(); ++i)
				{
					const std::int64_t av = a.limbs[i];
					const std::int64_t bv = i < b.limbs.size() ? b.limbs[i] : 0;
					std::int64_t       d  = av - bv - borrow;
					if (d < 0)
					{
						d += (std::int64_t{1} << 32);
						borrow = 1;
					}
					else
						borrow = 0;
					res.limbs[i] = static_cast<std::uint32_t>(d);
				}
				res.neg = false;
				res.Norm();
				out = std::move(res);
			}

			static ModelBigInt Neg(ModelBigInt a)
			{
				if (!a.limbs.empty())
					a.neg = !a.neg;
				return a;
			}

			static bool Add(const ModelBigInt& a, const ModelBigInt& b, ModelBigInt& out)
			{
				const bool a_neg = a.neg;
				const bool b_neg = b.neg;
				if (a_neg == b_neg)
				{
					if (!AddAbs(a, b, out))
						return false;
					out.neg = a_neg && !out.limbs.empty();
					return true;
				}
				const int c = CmpAbs(a, b);
				if (c == 0)
				{
					out = ModelBigInt{};
					return true;
				}
				if (c > 0)
				{
					SubAbs(a, b, out);
					out.neg = a_neg && !out.limbs.empty();
				}
				else
				{
					SubAbs(b, a, out);
					out.neg = b_neg && !out.limbs.empty();
				}
				return true;
			}

			static bool Sub(const ModelBigInt& a, const ModelBigInt& b, ModelBigInt& out)
			{
				return Add(a, Neg(b), out);
			}

			static bool Mul(const ModelBigInt& a, const ModelBigInt& b, ModelBigInt& out)
			{
				if (a.IsZero() || b.IsZero())
				{
					out = ModelBigInt{};
					return true;
				}
				if (a.limbs.size() + b.limbs.size() > kMaxLimbs + 1u)
					return false;
				ModelBigInt res;
				res.limbs.assign(a.limbs.size() + b.limbs.size(), 0u);
				for (std::size_t i = 0; i < a.limbs.size(); ++i)
				{
					std::uint64_t carry = 0;
					for (std::size_t j = 0; j < b.limbs.size(); ++j)
					{
						const std::uint64_t prod =
							static_cast<std::uint64_t>(a.limbs[i]) * b.limbs[j]
							+ res.limbs[i + j] + carry;
						res.limbs[i + j] = static_cast<std::uint32_t>(prod & 0xFFFFFFFFu);
						carry            = prod >> 32u;
					}
					res.limbs[i + b.limbs.size()] += static_cast<std::uint32_t>(carry);
				}
				res.neg = (a.neg != b.neg);
				res.Norm();
				const bool ok = res.limbs.size() <= kMaxLimbs;
				out           = std::move(res);
				return ok;
			}

			static bool DivModAbs(
				const ModelBigInt& a,
				const ModelBigInt& b,
				ModelBigInt&       q_out,
				ModelBigInt&       r_out
			)
			{
				if (b.IsZero())
					return false;
				q_out = ModelBigInt{};
				r_out = a;
				r_out.neg = false;
				if (CmpAbs(r_out, b) < 0)
					return true;
				ModelBigInt b_abs = b;
				b_abs.neg         = false;
				std::size_t bits  = a.limbs.size() * 32u;
				while (bits > 0u)
				{
					const std::size_t bi = bits - 1u;
					if (((a.limbs[bi / 32u] >> (bi % 32u)) & 1u) != 0u)
						break;
					--bits;
				}
				q_out.limbs.assign(a.limbs.size(), 0u);
				r_out = ModelBigInt{};
				for (std::size_t idx = bits; idx > 0u; --idx)
				{
					const std::size_t bit = idx - 1u;
					// r = (r << 1) | bit_i(a)
					std::uint32_t carry = (a.limbs[bit / 32u] >> (bit % 32u)) & 1u;
					for (std::uint32_t& limb: r_out.limbs)
					{
						const std::uint32_t next_c = limb >> 31u;
						limb                       = (limb << 1u) | carry;
						carry                      = next_c;
					}
					if (carry != 0u)
						r_out.limbs.push_back(carry);
					r_out.Norm();
					if (CmpAbs(r_out, b_abs) >= 0)
					{
						ModelBigInt diff;
						SubAbs(r_out, b_abs, diff);
						r_out = std::move(diff);
						q_out.limbs[bit / 32u] |= (std::uint32_t{1} << (bit % 32u));
					}
				}
				q_out.Norm();
				r_out.Norm();
				return true;
			}

			static bool Shl(const ModelBigInt& a, std::uint32_t sh, ModelBigInt& out)
			{
				if (a.IsNeg() || sh >= kMaxLimbs * 32u)
					return false;
				if (a.IsZero() || sh == 0u)
				{
					out = a;
					return true;
				}
				const std::size_t word_sh = sh / 32u;
				const unsigned    bit_sh  = sh % 32u;
				if (a.limbs.size() + word_sh + (bit_sh ? 1u : 0u) > kMaxLimbs)
					return false;
				ModelBigInt res;
				res.limbs.assign(word_sh, 0u);
				std::uint32_t carry = 0;
				for (std::uint32_t limb: a.limbs)
				{
					if (bit_sh == 0u)
						res.limbs.push_back(limb);
					else
					{
						res.limbs.push_back((limb << bit_sh) | carry);
						carry = limb >> (32u - bit_sh);
					}
				}
				if (carry != 0u)
					res.limbs.push_back(carry);
				res.neg = false;
				res.Norm();
				const bool ok = res.limbs.size() <= kMaxLimbs;
				out           = std::move(res);
				return ok;
			}

			static bool Shr(const ModelBigInt& a, std::uint32_t sh, ModelBigInt& out)
			{
				if (a.IsNeg())
					return false;
				const std::size_t word_sh = sh / 32u;
				const unsigned    bit_sh  = sh % 32u;
				if (word_sh >= a.limbs.size())
				{
					out = ModelBigInt{};
					return true;
				}
				ModelBigInt res;
				for (std::size_t i = word_sh; i < a.limbs.size(); ++i)
				{
					std::uint32_t v = a.limbs[i] >> bit_sh;
					if (bit_sh != 0u && i + 1u < a.limbs.size())
						v |= a.limbs[i + 1u] << (32u - bit_sh);
					res.limbs.push_back(v);
				}
				res.neg = false;
				res.Norm();
				out = std::move(res);
				return true;
			}
		};

		// =========================================================================
		// Exact Typed Model Evaluation Helpers
		// =========================================================================

		struct EvalVal
		{
			bool          ok        = false;
			SmtSortKind   kind      = SmtSortKind::Int;
			std::uint32_t bit_width = 0;
			bool          b         = false;
			ModelBigInt   i;
			SmtUInt128    bv        = 0;
			SmtUInt128    arr_def   = 0;
			std::vector<std::pair<SmtUInt128, SmtUInt128>> arr_ov;
		};

		bool EvalValToScalarKey(const EvalVal& v, SmtUInt128& out)
		{
			switch (v.kind)
			{
				case SmtSortKind::Bool: out = v.b ? 1u : 0u; return true;
				case SmtSortKind::Int:
					{
						SmtInt128 i128 = 0;
						if (!v.i.ToI128(i128))
							return false;
						out = static_cast<SmtUInt128>(i128);
						return true;
					}
				case SmtSortKind::BitVec:
					if (v.bit_width == 0 || v.bit_width > 128)
						return false;
					out = v.bv & BvMask(v.bit_width);
					return true;
				case SmtSortKind::Uninterpreted: out = v.bv; return true;
				case SmtSortKind::Array: return false;
			}
			return false;
		}

		SmtUInt128 CanonicalizeSortKey(const SmtQuery& query, SmtSortId sid, SmtUInt128 raw)
		{
			if (sid >= query.Sorts().size())
				return raw;
			const SmtSort& s = query.Sorts()[sid];
			if (s.kind == SmtSortKind::Bool)
				return raw != 0 ? 1u : 0u;
			if (s.kind == SmtSortKind::BitVec && s.param0 >= 1u && s.param0 <= 128u)
				return raw & BvMask(s.param0);
			return raw;
		}

		std::uint32_t Popcount128(SmtUInt128 v, std::uint32_t width)
		{
			if (width == 0 || width > 128)
				return 0;
			v &= BvMask(width);
			std::uint32_t c = 0;
			while (v != 0)
			{
				c += static_cast<std::uint32_t>(v & 1u);
				v >>= 1u;
			}
			return c;
		}

		std::uint32_t Ctlz128(SmtUInt128 v, std::uint32_t width)
		{
			if (width == 0 || width > 128)
				return 0;
			v &= BvMask(width);
			std::uint32_t c = 0;
			for (std::uint32_t b = width; b > 0; --b)
			{
				if (((v >> (b - 1u)) & 1u) != 0)
					break;
				++c;
			}
			return c;
		}

		std::uint32_t Cttz128(SmtUInt128 v, std::uint32_t width)
		{
			if (width == 0 || width > 128)
				return 0;
			v &= BvMask(width);
			std::uint32_t c = 0;
			for (std::uint32_t b = 0; b < width; ++b)
			{
				if (((v >> b) & 1u) != 0)
					break;
				++c;
			}
			return c;
		}

		SmtUInt128 Bswap128(SmtUInt128 v, std::uint32_t width)
		{
			if ((width & 7u) != 0 || width == 0 || width > 128)
				return v & BvMask(width);
			const std::uint32_t nbytes = width / 8u;
			SmtUInt128          out    = 0;
			for (std::uint32_t i = 0; i < nbytes; ++i)
			{
				const SmtUInt128 byte = (v >> (i * 8u)) & 0xffu;
				out |= byte << ((nbytes - 1u - i) * 8u);
			}
			return out;
		}

		bool EvalExprRec(
			const SmtQuery&                                query,
			SmtExprId                                      id,
			const DecodedSmtModel&                         model,
			std::unordered_map<SmtVarId, SmtInt128>&       bound_env,
			std::vector<EvalVal>&                          memo,
			std::vector<std::uint8_t>&                     memo_state,
			bool                                           use_memo,
			unsigned                                       depth,
			std::uint64_t&                                 eval_budget,
			EvalVal&                                       out,
			std::string&                                   err
		)
		{
			if (eval_budget == 0u)
			{
				err = "model evaluator exceeded evaluation budget";
				return false;
			}
			--eval_budget;
			if (depth > 256u)
			{
				err = "model evaluator exceeded expression depth";
				return false;
			}
			if (id >= query.Exprs().size())
			{
				err = "model evaluator encountered out-of-range expression ID";
				return false;
			}
			if (use_memo && memo_state[id] == 1u)
			{
				out = memo[id];
				return out.ok;
			}
			const SmtExpr& e = query.Exprs()[id];
			EvalVal        r;
			auto finish = [&](bool ok) -> bool
			{
				r.ok = ok;
				if (ok && use_memo)
				{
					memo[id]       = r;
					memo_state[id] = 1u;
				}
				out = r;
				return ok;
			};

			auto eval_child = [&](SmtExprId cid, EvalVal& cv) -> bool
			{
				return EvalExprRec(
					query, cid, model, bound_env, memo, memo_state, use_memo, depth + 1u,
					eval_budget, cv, err
				);
			};

			switch (e.kind)
			{
				case SmtExprKind::BoolConst:
					r.kind = SmtSortKind::Bool;
					r.b    = e.bool_val;
					return finish(true);
				case SmtExprKind::IntConst:
					r.kind = SmtSortKind::Int;
					r.i    = ModelBigInt::FromI128(e.int_value);
					return finish(true);
				case SmtExprKind::BvConst:
					r.kind      = SmtSortKind::BitVec;
					r.bit_width = e.bit_width ? e.bit_width : 1u;
					r.bv        = e.bv_value & BvMask(r.bit_width);
					return finish(true);
				case SmtExprKind::Var:
					{
						if (auto bit = bound_env.find(e.var); bit != bound_env.end())
						{
							r.kind = SmtSortKind::Int;
							r.i    = ModelBigInt::FromI128(bit->second);
							return finish(true);
						}
						if (e.var >= query.Vars().size() || e.var >= model.vars.size()
						    || !model.vars[e.var].has_value())
						{
							err = "model missing value for variable " + std::to_string(e.var);
							return false;
						}
						const SmtModelValue& mv = *model.vars[e.var];
						r.kind                  = mv.kind;
						r.bit_width             = mv.bit_width;
						r.b                     = mv.bool_val;
						r.i                     = ModelBigInt::FromI128(mv.int_val);
						r.bv                    = mv.bv_val;
						r.arr_def               = mv.array_default;
						r.arr_ov                = mv.array_overrides;
						return finish(true);
					}
				case SmtExprKind::Not:
					{
						EvalVal a;
						if (!eval_child(e.a, a) || a.kind != SmtSortKind::Bool)
							return false;
						r.kind = SmtSortKind::Bool;
						r.b    = !a.b;
						return finish(true);
					}
				case SmtExprKind::And:
				case SmtExprKind::Or:
				case SmtExprKind::Xor:
				case SmtExprKind::Implies:
					{
						EvalVal a, b;
						if (!eval_child(e.a, a) || !eval_child(e.b, b)
						    || a.kind != SmtSortKind::Bool || b.kind != SmtSortKind::Bool)
							return false;
						r.kind = SmtSortKind::Bool;
						if (e.kind == SmtExprKind::And)
							r.b = a.b && b.b;
						else if (e.kind == SmtExprKind::Or)
							r.b = a.b || b.b;
						else if (e.kind == SmtExprKind::Xor)
							r.b = (a.b != b.b);
						else
							r.b = (!a.b || b.b);
						return finish(true);
					}
				case SmtExprKind::Ite:
					{
						EvalVal c;
						if (!eval_child(e.a, c) || c.kind != SmtSortKind::Bool)
							return false;
						if (!eval_child(c.b ? e.b : e.c, r))
							return false;
						return finish(true);
					}
				case SmtExprKind::Eq:
				case SmtExprKind::Ne:
					{
						EvalVal a, b;
						if (!eval_child(e.a, a) || !eval_child(e.b, b) || a.kind != b.kind)
							return false;
						bool eq = false;
						switch (a.kind)
						{
							case SmtSortKind::Bool: eq = (a.b == b.b); break;
							case SmtSortKind::Int: eq = (a.i == b.i); break;
							case SmtSortKind::BitVec:
								if (a.bit_width != b.bit_width || a.bit_width == 0
								    || a.bit_width > 128)
									return false;
								eq = ((a.bv & BvMask(a.bit_width))
								      == (b.bv & BvMask(b.bit_width)));
								break;
							case SmtSortKind::Uninterpreted: eq = (a.bv == b.bv); break;
							case SmtSortKind::Array:
								{
									const SmtSortId arr_sid = query.ExprSort(e.a);
									if (arr_sid >= query.Sorts().size()
									    || query.Sorts()[arr_sid].kind != SmtSortKind::Array)
										return false;
									const SmtSortId idx_sid  = query.Sorts()[arr_sid].param0;
									const SmtSortId elem_sid = query.Sorts()[arr_sid].param1;
									if (idx_sid >= query.Sorts().size()
									    || elem_sid >= query.Sorts().size())
										return false;
									const SmtSort& is = query.Sorts()[idx_sid];
									const SmtSort& es = query.Sorts()[elem_sid];
									// Reject nested arrays (unmodeled in flat scalar-key array values).
									if (is.kind == SmtSortKind::Array || es.kind == SmtSortKind::Array)
										return false;

									auto lookup_norm = [&](const EvalVal& arr, SmtUInt128 k) -> SmtUInt128
									{
										for (std::size_t oi = arr.arr_ov.size(); oi > 0; --oi)
										{
											if (CanonicalizeSortKey(query, idx_sid, arr.arr_ov[oi - 1].first) == k)
												return CanonicalizeSortKey(query, elem_sid, arr.arr_ov[oi - 1].second);
										}
										return CanonicalizeSortKey(query, elem_sid, arr.arr_def);
									};

									bool          has_finite_dom = false;
									std::uint64_t dom_size       = 0u;
									if (is.kind == SmtSortKind::Bool)
									{
										has_finite_dom = true;
										dom_size       = 2u;
									}
									else if (is.kind == SmtSortKind::BitVec
									         && is.param0 >= 1u && is.param0 <= 62u)
									{
										has_finite_dom = true;
										dom_size       = std::uint64_t{1} << is.param0;
									}

									// Collect exact union of canonical override keys across both arrays.
									std::vector<SmtUInt128> keys;
									keys.reserve(a.arr_ov.size() + b.arr_ov.size());
									for (const auto& [k, _]: a.arr_ov)
										keys.push_back(CanonicalizeSortKey(query, idx_sid, k));
									for (const auto& [k, _]: b.arr_ov)
										keys.push_back(CanonicalizeSortKey(query, idx_sid, k));
									std::sort(keys.begin(), keys.end());
									keys.erase(std::unique(keys.begin(), keys.end()), keys.end());

									eq = true;
									for (SmtUInt128 k: keys)
									{
										if (lookup_norm(a, k) != lookup_norm(b, k))
										{
											eq = false;
											break;
										}
									}
									// Require defaults to match unless overrides cover EVERY key in a finite domain!
									if (eq && (!has_finite_dom || keys.size() < dom_size))
									{
										eq = (CanonicalizeSortKey(query, elem_sid, a.arr_def)
										      == CanonicalizeSortKey(query, elem_sid, b.arr_def));
									}
									break;
								}
						}
						r.kind = SmtSortKind::Bool;
						r.b    = (e.kind == SmtExprKind::Eq) ? eq : !eq;
						return finish(true);
					}
				case SmtExprKind::Neg:
					{
						EvalVal a;
						if (!eval_child(e.a, a) || a.kind != SmtSortKind::Int)
							return false;
						r.kind = SmtSortKind::Int;
						r.i    = ModelBigInt::Neg(a.i);
						return finish(true);
					}
				case SmtExprKind::Add:
				case SmtExprKind::Sub:
				case SmtExprKind::Mul:
				case SmtExprKind::Div:
				case SmtExprKind::Mod:
				case SmtExprKind::DivEuclid:
				case SmtExprKind::ModEuclid:
				case SmtExprKind::BitAnd:
				case SmtExprKind::BitOr:
				case SmtExprKind::BitXor:
				case SmtExprKind::Shl:
				case SmtExprKind::Shr:
					{
						EvalVal a, b;
						if (!eval_child(e.a, a) || !eval_child(e.b, b)
						    || a.kind != SmtSortKind::Int || b.kind != SmtSortKind::Int)
							return false;
						r.kind = SmtSortKind::Int;
						if (e.kind == SmtExprKind::Add)
						{
							if (!ModelBigInt::Add(a.i, b.i, r.i))
								return false;
						}
						else if (e.kind == SmtExprKind::Sub)
						{
							if (!ModelBigInt::Sub(a.i, b.i, r.i))
								return false;
						}
						else if (e.kind == SmtExprKind::Mul)
						{
							if (!ModelBigInt::Mul(a.i, b.i, r.i))
								return false;
						}
						else if (e.kind == SmtExprKind::Div || e.kind == SmtExprKind::Mod
						         || e.kind == SmtExprKind::DivEuclid
						         || e.kind == SmtExprKind::ModEuclid)
						{
							if (b.i.IsZero())
								return false;
							ModelBigInt q, m;
							if (!ModelBigInt::DivModAbs(a.i, b.i, q, m))
								return false;
							if (!q.IsZero() && a.i.IsNeg() != b.i.IsNeg())
								q.neg = true;
							if (!m.IsZero() && a.i.IsNeg())
								m.neg = true;
							if (e.kind == SmtExprKind::DivEuclid || e.kind == SmtExprKind::ModEuclid)
							{
								if (m.IsNeg())
								{
									const ModelBigInt one = ModelBigInt::FromI128(1);
									if (!b.i.IsNeg())
									{
										if (!ModelBigInt::Sub(q, one, q)
										    || !ModelBigInt::Add(m, b.i, m))
											return false;
									}
									else
									{
										if (!ModelBigInt::Add(q, one, q)
										    || !ModelBigInt::Sub(m, b.i, m))
											return false;
									}
								}
							}
							r.i = (e.kind == SmtExprKind::Div || e.kind == SmtExprKind::DivEuclid)
							        ? std::move(q)
							        : std::move(m);
						}
						else if (e.kind == SmtExprKind::BitAnd || e.kind == SmtExprKind::BitOr
						         || e.kind == SmtExprKind::BitXor)
						{
							SmtInt128 ai = 0, bi = 0;
							if (!a.i.ToI128(ai) || !b.i.ToI128(bi))
								return false;
							const SmtUInt128 ua = static_cast<SmtUInt128>(ai);
							const SmtUInt128 ub = static_cast<SmtUInt128>(bi);
							const SmtUInt128 uv = e.kind == SmtExprKind::BitAnd
							                        ? (ua & ub)
							                        : (e.kind == SmtExprKind::BitOr ? (ua | ub)
							                                                        : (ua ^ ub));
							r.i = ModelBigInt::FromI128(static_cast<SmtInt128>(uv));
						}
						else if (e.kind == SmtExprKind::Shl)
						{
							SmtInt128 bi = 0;
							if (!b.i.ToI128(bi) || bi < 0 || bi >= 1024 || a.i.IsNeg())
								return false;
							if (!ModelBigInt::Shl(a.i, static_cast<std::uint32_t>(bi), r.i))
								return false;
						}
						else if (e.kind == SmtExprKind::Shr)
						{
							SmtInt128 bi = 0;
							if (!b.i.ToI128(bi) || bi < 0 || bi >= 1024 || a.i.IsNeg())
								return false;
							if (!ModelBigInt::Shr(a.i, static_cast<std::uint32_t>(bi), r.i))
								return false;
						}
						return finish(true);
					}
				case SmtExprKind::Lt:
				case SmtExprKind::Le:
				case SmtExprKind::Gt:
				case SmtExprKind::Ge:
					{
						EvalVal a, b;
						if (!eval_child(e.a, a) || !eval_child(e.b, b)
						    || a.kind != SmtSortKind::Int || b.kind != SmtSortKind::Int)
							return false;
						r.kind = SmtSortKind::Bool;
						if (e.kind == SmtExprKind::Lt)
							r.b = a.i < b.i;
						else if (e.kind == SmtExprKind::Le)
							r.b = a.i <= b.i;
						else if (e.kind == SmtExprKind::Gt)
							r.b = a.i > b.i;
						else
							r.b = a.i >= b.i;
						return finish(true);
					}
				case SmtExprKind::BvNeg:
				case SmtExprKind::BvNot:
				case SmtExprKind::BvPopcount:
				case SmtExprKind::BvBswap:
				case SmtExprKind::BvCtlz:
				case SmtExprKind::BvCttz:
					{
						EvalVal a;
						if (!eval_child(e.a, a) || a.kind != SmtSortKind::BitVec)
							return false;
						const std::uint32_t w    = a.bit_width ? a.bit_width : 1u;
						const SmtUInt128    mask = BvMask(w);
						const SmtUInt128    av   = a.bv & mask;
						r.kind                   = SmtSortKind::BitVec;
						r.bit_width              = w;
						if (e.kind == SmtExprKind::BvNeg)
							r.bv = (SmtUInt128{0} - av) & mask;
						else if (e.kind == SmtExprKind::BvNot)
							r.bv = (~av) & mask;
						else if (e.kind == SmtExprKind::BvPopcount)
							r.bv = Popcount128(av, w) & mask;
						else if (e.kind == SmtExprKind::BvBswap)
							r.bv = Bswap128(av, w) & mask;
						else if (e.kind == SmtExprKind::BvCtlz)
							r.bv = Ctlz128(av, w) & mask;
						else
							r.bv = Cttz128(av, w) & mask;
						return finish(true);
					}
				case SmtExprKind::BvAdd:
				case SmtExprKind::BvSub:
				case SmtExprKind::BvMul:
				case SmtExprKind::BvUDiv:
				case SmtExprKind::BvURem:
				case SmtExprKind::BvSDiv:
				case SmtExprKind::BvSRem:
				case SmtExprKind::BvAnd:
				case SmtExprKind::BvOr:
				case SmtExprKind::BvXor:
				case SmtExprKind::BvShl:
				case SmtExprKind::BvLShr:
				case SmtExprKind::BvAShr:
					{
						EvalVal a, b;
						if (!eval_child(e.a, a) || !eval_child(e.b, b)
						    || a.kind != SmtSortKind::BitVec || b.kind != SmtSortKind::BitVec
						    || a.bit_width != b.bit_width)
							return false;
						const std::uint32_t w    = a.bit_width ? a.bit_width : 1u;
						const SmtUInt128    mask = BvMask(w);
						const SmtUInt128    av   = a.bv & mask;
						const SmtUInt128    bv   = b.bv & mask;
						r.kind                   = SmtSortKind::BitVec;
						r.bit_width              = w;
						switch (e.kind)
						{
							case SmtExprKind::BvAdd: r.bv = (av + bv) & mask; break;
							case SmtExprKind::BvSub: r.bv = (av - bv) & mask; break;
							case SmtExprKind::BvMul: r.bv = (av * bv) & mask; break;
							case SmtExprKind::BvAnd: r.bv = (av & bv) & mask; break;
							case SmtExprKind::BvOr: r.bv = (av | bv) & mask; break;
							case SmtExprKind::BvXor: r.bv = (av ^ bv) & mask; break;
							case SmtExprKind::BvUDiv:
								r.bv = (bv == 0) ? mask : ((av / bv) & mask);
								break;
							case SmtExprKind::BvURem:
								r.bv = (bv == 0) ? av : ((av % bv) & mask);
								break;
							case SmtExprKind::BvSDiv:
								{
									const SmtInt128 sa = BvSignExtend128(av, w);
									const SmtInt128 sb = BvSignExtend128(bv, w);
									if (sb == 0)
										r.bv = (sa < 0) ? SmtUInt128{1} : mask;
									else if (sa == kI128Min && sb == -1)
										r.bv = static_cast<SmtUInt128>(kI128Min) & mask;
									else
										r.bv = static_cast<SmtUInt128>(sa / sb) & mask;
									break;
								}
							case SmtExprKind::BvSRem:
								{
									const SmtInt128 sa = BvSignExtend128(av, w);
									const SmtInt128 sb = BvSignExtend128(bv, w);
									if (sb == 0)
										r.bv = av;
									else if (sa == kI128Min && sb == -1)
										r.bv = 0;
									else
										r.bv = static_cast<SmtUInt128>(sa % sb) & mask;
									break;
								}
							case SmtExprKind::BvShl:
								r.bv = (bv >= w) ? 0u
								                 : ((av << static_cast<unsigned>(bv)) & mask);
								break;
							case SmtExprKind::BvLShr:
								r.bv = (bv >= w) ? 0u
								                 : ((av >> static_cast<unsigned>(bv)) & mask);
								break;
							case SmtExprKind::BvAShr:
								{
									const SmtInt128 sa = BvSignExtend128(av, w);
									if (bv >= w)
										r.bv = (sa < 0) ? mask : 0u;
									else if (sa < 0)
									{
										const unsigned sh = static_cast<unsigned>(bv);
										const SmtUInt128 hi_fill =
											sh == 0 ? 0u : (mask << (w - sh));
										r.bv = ((av >> sh) | hi_fill) & mask;
									}
									else
										r.bv = (av >> static_cast<unsigned>(bv)) & mask;
									break;
								}
							default: return false;
						}
						return finish(true);
					}
				case SmtExprKind::BvULt:
				case SmtExprKind::BvULe:
				case SmtExprKind::BvSLt:
				case SmtExprKind::BvSLe:
				case SmtExprKind::BvUAddOvf:
				case SmtExprKind::BvSAddOvf:
				case SmtExprKind::BvUSubOvf:
				case SmtExprKind::BvSSubOvf:
				case SmtExprKind::BvUMulOvf:
				case SmtExprKind::BvSMulOvf:
					{
						EvalVal a, b;
						if (!eval_child(e.a, a) || !eval_child(e.b, b)
						    || a.kind != SmtSortKind::BitVec || b.kind != SmtSortKind::BitVec
						    || a.bit_width != b.bit_width)
							return false;
						const std::uint32_t w    = a.bit_width ? a.bit_width : 1u;
						const SmtUInt128    mask = BvMask(w);
						const SmtUInt128    av   = a.bv & mask;
						const SmtUInt128    bv   = b.bv & mask;
						const SmtInt128     sa   = BvSignExtend128(av, w);
						const SmtInt128     sb   = BvSignExtend128(bv, w);
						r.kind                   = SmtSortKind::Bool;
						switch (e.kind)
						{
							case SmtExprKind::BvULt: r.b = av < bv; break;
							case SmtExprKind::BvULe: r.b = av <= bv; break;
							case SmtExprKind::BvSLt: r.b = sa < sb; break;
							case SmtExprKind::BvSLe: r.b = sa <= sb; break;
							case SmtExprKind::BvUAddOvf: r.b = ((av + bv) & mask) < av; break;
							case SmtExprKind::BvUSubOvf: r.b = av < bv; break;
							case SmtExprKind::BvSAddOvf:
								{
									const SmtUInt128 sum = (av + bv) & mask;
									const SmtInt128  ss  = BvSignExtend128(sum, w);
									r.b = ((sa >= 0 && sb >= 0 && ss < 0)
									       || (sa < 0 && sb < 0 && ss >= 0));
									break;
								}
							case SmtExprKind::BvSSubOvf:
								{
									const SmtUInt128 diff = (av - bv) & mask;
									const SmtInt128  sd   = BvSignExtend128(diff, w);
									r.b = ((sa >= 0 && sb < 0 && sd < 0)
									       || (sa < 0 && sb >= 0 && sd >= 0));
									break;
								}
							case SmtExprKind::BvUMulOvf:
								r.b = (av != 0 && bv > (mask / av));
								break;
							case SmtExprKind::BvSMulOvf:
								{
									if (w == 128)
									{
										SmtInt128 tmp = 0;
										r.b           = !CheckedMul128(sa, sb, tmp);
									}
									else
									{
										SmtInt128 prod = 0;
										if (!CheckedMul128(sa, sb, prod))
											r.b = true;
										else
										{
											const SmtInt128 smin =
												-(SmtInt128{1} << (w - 1u));
											const SmtInt128 smax =
												(SmtInt128{1} << (w - 1u)) - 1;
											r.b = (prod < smin || prod > smax);
										}
									}
									break;
								}
							default: return false;
						}
						return finish(true);
					}
				case SmtExprKind::BvZExt:
				case SmtExprKind::BvSExt:
				case SmtExprKind::BvTrunc:
					{
						EvalVal a;
						if (!eval_child(e.a, a) || a.kind != SmtSortKind::BitVec)
							return false;
						const std::uint32_t dst_w = e.bit_width ? e.bit_width : 1u;
						r.kind                    = SmtSortKind::BitVec;
						r.bit_width               = dst_w;
						if (e.kind == SmtExprKind::BvSExt)
							r.bv = static_cast<SmtUInt128>(BvSignExtend128(a.bv, a.bit_width))
							     & BvMask(dst_w);
						else
							r.bv = (a.bv & BvMask(a.bit_width)) & BvMask(dst_w);
						return finish(true);
					}
				case SmtExprKind::BvExtract:
					{
						EvalVal a;
						if (!eval_child(e.a, a) || a.kind != SmtSortKind::BitVec || e.hi < e.lo
						    || e.hi >= a.bit_width)
							return false;
						const std::uint32_t w = e.hi - e.lo + 1u;
						r.kind                = SmtSortKind::BitVec;
						r.bit_width           = w;
						r.bv                  = ((a.bv & BvMask(a.bit_width)) >> e.lo) & BvMask(w);
						return finish(true);
					}
				case SmtExprKind::BvConcat:
					{
						EvalVal a, b;
						if (!eval_child(e.a, a) || !eval_child(e.b, b)
						    || a.kind != SmtSortKind::BitVec || b.kind != SmtSortKind::BitVec
						    || a.bit_width == 0u || a.bit_width > 128u
						    || b.bit_width == 0u || b.bit_width > 128u
						    || a.bit_width > 128u - b.bit_width)
							return false;
						r.kind      = SmtSortKind::BitVec;
						r.bit_width = a.bit_width + b.bit_width;
						r.bv        = (((a.bv & BvMask(a.bit_width)) << b.bit_width)
                                | (b.bv & BvMask(b.bit_width)))
						     & BvMask(r.bit_width);
						return finish(true);
					}
				case SmtExprKind::BvToUInt:
					{
						EvalVal a;
						if (!eval_child(e.a, a) || a.kind != SmtSortKind::BitVec
						    || a.bit_width == 0u || a.bit_width > 128u)
							return false;
						const SmtUInt128 u = a.bv & BvMask(a.bit_width);
						r.kind             = SmtSortKind::Int;
						r.i                = ModelBigInt::FromU128(u);
						return finish(true);
					}
				case SmtExprKind::BvToSInt:
					{
						EvalVal a;
						if (!eval_child(e.a, a) || a.kind != SmtSortKind::BitVec
						    || a.bit_width == 0u || a.bit_width > 128u)
							return false;
						r.kind = SmtSortKind::Int;
						r.i    = ModelBigInt::FromI128(BvSignExtend128(a.bv, a.bit_width));
						return finish(true);
					}
				case SmtExprKind::IntToBv:
					{
						EvalVal a;
						if (!eval_child(e.a, a) || a.kind != SmtSortKind::Int
						    || e.bit_width == 0u || e.bit_width > 128u)
							return false;
						const std::uint32_t w = e.bit_width;
						r.kind                = SmtSortKind::BitVec;
						r.bit_width           = w;
						r.bv                  = a.i.Low128TwosComplement() & BvMask(w);
						return finish(true);
					}
				case SmtExprKind::ArrayConst:
					{
						EvalVal defv;
						if (!eval_child(e.a, defv))
							return false;
						SmtUInt128 dkey = 0;
						if (!EvalValToScalarKey(defv, dkey))
							return false;
						r.kind    = SmtSortKind::Array;
						r.arr_def = dkey;
						return finish(true);
					}
				case SmtExprKind::ArraySelect:
					{
						EvalVal arr, idx;
						if (!eval_child(e.a, arr) || !eval_child(e.b, idx)
						    || arr.kind != SmtSortKind::Array)
							return false;
						SmtUInt128 ikey = 0;
						if (!EvalValToScalarKey(idx, ikey))
							return false;
						const SmtSortId arr_sid = query.ExprSort(e.a);
						SmtSortId       idx_sid = kInvalidSmtSort;
						if (arr_sid < query.Sorts().size()
						    && query.Sorts()[arr_sid].kind == SmtSortKind::Array)
						{
							idx_sid = query.Sorts()[arr_sid].param0;
							ikey    = CanonicalizeSortKey(query, idx_sid, ikey);
						}
						SmtUInt128 val = arr.arr_def;
						for (std::size_t oi = arr.arr_ov.size(); oi > 0; --oi)
						{
							const SmtUInt128 ek =
								idx_sid != kInvalidSmtSort
									? CanonicalizeSortKey(query, idx_sid, arr.arr_ov[oi - 1].first)
									: arr.arr_ov[oi - 1].first;
							if (ek == ikey)
							{
								val = arr.arr_ov[oi - 1].second;
								break;
							}
						}
						const SmtSortId rs = query.ExprSort(id);
						if (rs < query.Sorts().size())
						{
							const SmtSort& s = query.Sorts()[rs];
							if (s.kind == SmtSortKind::Array)
								return false;
							r.kind = s.kind;
							if (s.kind == SmtSortKind::Bool)
								r.b = (val != 0);
							else if (s.kind == SmtSortKind::BitVec)
							{
								if (s.param0 == 0u || s.param0 > 128u)
									return false;
								r.bit_width = s.param0;
								r.bv        = val & BvMask(r.bit_width);
							}
							else if (s.kind == SmtSortKind::Uninterpreted)
							{
								r.bv = val;
							}
							else
								r.i = ModelBigInt::FromI128(static_cast<SmtInt128>(val));
						}
						else
						{
							r.kind = SmtSortKind::Int;
							r.i    = ModelBigInt::FromI128(static_cast<SmtInt128>(val));
						}
						return finish(true);
					}
				case SmtExprKind::ArrayStore:
					{
						EvalVal arr, idx, val;
						if (!eval_child(e.a, arr) || !eval_child(e.b, idx) || !eval_child(e.c, val)
						    || arr.kind != SmtSortKind::Array)
							return false;
						SmtUInt128 ikey = 0;
						SmtUInt128 vkey = 0;
						if (!EvalValToScalarKey(idx, ikey) || !EvalValToScalarKey(val, vkey))
							return false;
						r = arr;
						r.arr_ov.emplace_back(ikey, vkey);
						return finish(true);
					}
				case SmtExprKind::UfApp:
					{
						const auto uit = model.ufs.find(e.uf_decl);
						if (uit == model.ufs.end())
						{
							err = "model missing UF interpretation for uf"
							    + std::to_string(e.uf_decl);
							return false;
						}
						std::vector<SmtUInt128> arg_keys;
						arg_keys.reserve(e.args.size());
						for (SmtExprId aid: e.args)
						{
							EvalVal av;
							if (!eval_child(aid, av))
								return false;
							SmtUInt128 ak = 0;
							if (!EvalValToScalarKey(av, ak))
								return false;
							arg_keys.push_back(ak);
						}
						const SmtModelValue* chosen = &uit->second.default_val;
						for (const auto& [k, v]: uit->second.entries)
							if (k == arg_keys)
							{
								chosen = &v;
								break;
							}
						r.kind      = chosen->kind;
						r.bit_width = chosen->bit_width;
						r.b         = chosen->bool_val;
						r.i         = ModelBigInt::FromI128(chosen->int_val);
						r.bv        = chosen->bv_val;
						return finish(true);
					}
				case SmtExprKind::ForallRange:
					{
						EvalVal lo_v, hi_v;
						if (!eval_child(e.a, lo_v) || !eval_child(e.b, hi_v)
						    || lo_v.kind != SmtSortKind::Int || hi_v.kind != SmtSortKind::Int)
							return false;
						r.kind = SmtSortKind::Bool;
						if (lo_v.i >= hi_v.i)
						{
							r.b = true;
							return finish(true);
						}
						SmtInt128 lo128 = 0, hi128 = 0, span = 0;
						if (!lo_v.i.ToI128(lo128) || !hi_v.i.ToI128(hi128)
						    || !CheckedSub128(hi128, lo128, span) || span > 1024)
						{
							err = "bounded forall range too large for exact model check";
							return false;
						}
						// Save & restore outer binding so nested shadowed quantifiers do not erase it!
						const auto prev_it = bound_env.find(e.var);
						const bool had_prev = (prev_it != bound_env.end());
						const SmtInt128 prev_val = had_prev ? prev_it->second : 0;
						auto restore_binding = [&]()
						{
							if (had_prev)
								bound_env[e.var] = prev_val;
							else
								bound_env.erase(e.var);
						};
						bool all_true = true;
						for (SmtInt128 k = lo128; k < hi128; ++k)
						{
							bound_env[e.var] = k;
							EvalVal bv;
							if (!EvalExprRec(
									query, e.c, model, bound_env, memo, memo_state, false,
									depth + 1u, eval_budget, bv, err
								)
							    || bv.kind != SmtSortKind::Bool)
							{
								restore_binding();
								return false;
							}
							if (!bv.b)
							{
								all_true = false;
								break;
							}
						}
						restore_binding();
						r.b = all_true;
						return finish(true);
					}
			}
			err = "unsupported expression kind in model evaluator";
			return false;
		}
	}  // namespace

	bool EncodeSmtQueryWire(
		const SmtQuery&            query,
		std::uint64_t              vc_hash,
		std::vector<std::uint8_t>& out_bytes,
		std::vector<SmtVarId>&     canonical_vars,
		std::string&               error_out
	)
	{
		if (query.Goal() == kInvalidSmtExpr || query.Goal() >= query.Exprs().size())
		{
			error_out = "SMT query has invalid goal expression";
			return false;
		}

		canonical_vars = CanonicalSmtVarOrder(query);
		const std::size_t          n_vars = query.Vars().size();
		std::vector<std::uint32_t> var_to_wire(n_vars, kInvalidSmtVar);
		for (std::size_t wi = 0; wi < canonical_vars.size(); ++wi)
			var_to_wire[canonical_vars[wi]] = static_cast<std::uint32_t>(wi);

		// Build reachable topological DAG node order iteratively (only emitting nodes reachable from
		// premises and goal, strictly topological so every child_id < parent_id, stack-safe on
		// 65,536-node chains!).
		const std::size_t          n_exprs = query.Exprs().size();
		std::vector<std::uint8_t>  visit_state(n_exprs, 0u);  // 0=unvisited, 1=visiting, 2=done
		std::vector<std::uint32_t> expr_to_wire(n_exprs, kInvalidSmtExpr);
		std::vector<SmtExprId>     topo_exprs;
		topo_exprs.reserve(n_exprs);

		struct TopoFrame
		{
			SmtExprId id;
			bool      post;
		};
		std::vector<TopoFrame> stk;
		auto topo_visit = [&](SmtExprId root) -> bool
		{
			if (root >= n_exprs)
			{
				error_out = "SMT query references out-of-range expression";
				return false;
			}
			if (visit_state[root] == 2u)
				return true;
			stk.push_back({root, false});
			while (!stk.empty())
			{
				const TopoFrame fr = stk.back();
				stk.pop_back();
				if (fr.post)
				{
					visit_state[fr.id]  = 2u;
					expr_to_wire[fr.id] = static_cast<std::uint32_t>(topo_exprs.size());
					topo_exprs.push_back(fr.id);
					continue;
				}
				if (fr.id >= n_exprs)
				{
					error_out = "SMT query references out-of-range expression";
					return false;
				}
				if (visit_state[fr.id] == 2u)
					continue;
				if (visit_state[fr.id] == 1u)
				{
					error_out = "SMT query expression DAG contains a cycle";
					return false;
				}
				visit_state[fr.id] = 1u;
				stk.push_back({fr.id, true});
				const SmtExpr& e = query.Exprs()[fr.id];
				// Push in reverse order so children are visited in a, b, c, args[0..k-1] order.
				for (std::size_t i = e.args.size(); i > 0u; --i)
				{
					const SmtExprId arg = e.args[i - 1u];
					if (arg >= n_exprs)
					{
						error_out = "SMT query references out-of-range expression";
						return false;
					}
					if (visit_state[arg] == 1u)
					{
						error_out = "SMT query expression DAG contains a cycle";
						return false;
					}
					if (visit_state[arg] == 0u)
						stk.push_back({arg, false});
				}
				auto push_child = [&](SmtExprId cid) -> bool
				{
					if (cid == kInvalidSmtExpr)
						return true;
					if (cid >= n_exprs)
					{
						error_out = "SMT query references out-of-range expression";
						return false;
					}
					if (visit_state[cid] == 1u)
					{
						error_out = "SMT query expression DAG contains a cycle";
						return false;
					}
					if (visit_state[cid] == 0u)
						stk.push_back({cid, false});
					return true;
				};
				if (!push_child(e.c) || !push_child(e.b) || !push_child(e.a))
					return false;
			}
			return true;
		};

		for (SmtExprId p: query.Premises())
			if (!topo_visit(p))
				return false;
		if (!topo_visit(query.Goal()))
			return false;

		// Mark bound variables ONLY from reachable ForallRange expressions.
		std::vector<bool> is_bound_var(n_vars, false);
		for (SmtExprId orig_id: topo_exprs)
		{
			const SmtExpr& e = query.Exprs()[orig_id];
			if (e.kind == SmtExprKind::ForallRange && e.var < n_vars)
				is_bound_var[e.var] = true;
		}

		// Validate every declared sort, variable sort, and UF sort before encoding (never silently
		// rewrite an invalid sort ID into Int/Bool!).
		const std::size_t orig_sort_cnt = query.Sorts().size();
		for (const SmtSort& s: query.Sorts())
		{
			if (s.kind == SmtSortKind::Array
			    && (s.param0 >= orig_sort_cnt || s.param1 >= orig_sort_cnt))
			{
				error_out = "SMT query contains Array sort with invalid element/index sort ID";
				return false;
			}
			if (s.kind == SmtSortKind::BitVec && (s.param0 == 0u || s.param0 > 128u))
			{
				error_out = "SMT query contains BitVec sort with invalid width";
				return false;
			}
		}
		for (SmtVarId orig_v: canonical_vars)
		{
			const SmtVarDecl& vd = query.Vars()[orig_v];
			if (vd.sort >= orig_sort_cnt)
			{
				error_out = "SMT query variable has invalid sort ID";
				return false;
			}
			if (query.Sorts()[vd.sort].kind == SmtSortKind::Int && vd.bit_width == 0u && !vd.is_signed)
			{
				error_out = "SMT Int variable has invalid unsigned width-0 metadata";
				return false;
			}
		}
		for (const SmtUfDecl& ufd: query.UfDecls())
		{
			if (ufd.result_sort >= orig_sort_cnt)
			{
				error_out = "SMT UF declaration has invalid result sort ID";
				return false;
			}
			for (SmtSortId ps: ufd.param_sorts)
				if (ps >= orig_sort_cnt)
				{
					error_out = "SMT UF declaration has invalid parameter sort ID";
					return false;
				}
		}

		// Ensure sorts list has at least Bool and Int if query used legacy AddVar.
		std::vector<SmtSort> sorts = query.Sorts();
		auto intern_sort = [&](SmtSort s) -> std::uint32_t
		{
			for (std::size_t i = 0; i < sorts.size(); ++i)
				if (sorts[i] == s)
					return static_cast<std::uint32_t>(i);
			sorts.push_back(s);
			return static_cast<std::uint32_t>(sorts.size() - 1u);
		};
		const std::uint32_t default_bool_sort = intern_sort(SmtSort{SmtSortKind::Bool, 0, 0});
		const std::uint32_t default_int_sort  = intern_sort(SmtSort{SmtSortKind::Int, 0, 0});

		// Build arg_pool and lit_pool.
		std::vector<std::uint32_t> arg_pool;
		std::vector<std::uint8_t>  lit_pool;

		struct WireUfRec
		{
			std::uint32_t result_sort;
			std::uint32_t param_begin;
			std::uint32_t param_count;
		};
		std::vector<WireUfRec> wire_ufs;
		wire_ufs.reserve(query.UfDecls().size());
		for (const SmtUfDecl& ufd: query.UfDecls())
		{
			const std::uint32_t pbegin = static_cast<std::uint32_t>(arg_pool.size());
			for (SmtSortId ps: ufd.param_sorts)
				arg_pool.push_back(ps);
			wire_ufs.push_back(
				WireUfRec{
					ufd.result_sort,
					pbegin,
					static_cast<std::uint32_t>(ufd.param_sorts.size()),
				}
			);
		}

		struct WireNodeRec
		{
			std::uint16_t opcode;
			std::uint16_t flags;
			std::uint32_t sort_id;
			std::uint32_t arg_begin;
			std::uint32_t arg_count;
			std::uint32_t payload0;
			std::uint32_t payload1;
		};
		std::vector<WireNodeRec> wire_nodes;
		wire_nodes.reserve(topo_exprs.size());

		auto push_u128_lit = [&](SmtUInt128 v) -> std::uint32_t
		{
			const std::uint32_t off = static_cast<std::uint32_t>(lit_pool.size());
			for (unsigned i = 0; i < 16u; ++i)
				lit_pool.push_back(static_cast<std::uint8_t>((v >> (i * 8u)) & 0xffu));
			return off;
		};

		for (SmtExprId orig_id: topo_exprs)
		{
			const SmtExpr&      e  = query.Exprs()[orig_id];
			const SmtWireOpcode op = ToWireOpcode(e.kind);
			if (op == SmtWireOpcode::Invalid)
			{
				error_out = "unknown SMT expression opcode during wire encoding";
				return false;
			}
			std::uint32_t sort_id = 0u;
			if (e.kind == SmtExprKind::BoolConst)
				sort_id = default_bool_sort;
			else if (e.kind == SmtExprKind::IntConst)
				sort_id = default_int_sort;
			else if (e.kind == SmtExprKind::BvConst)
				sort_id = intern_sort(
					SmtSort{SmtSortKind::BitVec, e.bit_width ? e.bit_width : 1u, 0}
				);
			else
			{
				if (e.sort >= orig_sort_cnt)
				{
					error_out = "SMT expression node has invalid sort ID";
					return false;
				}
				sort_id = e.sort;
			}

			WireNodeRec rec{};
			rec.opcode    = static_cast<std::uint16_t>(op);
			rec.flags     = 0u;
			rec.sort_id   = sort_id;
			rec.arg_begin = static_cast<std::uint32_t>(arg_pool.size());
			rec.arg_count = 0u;
			rec.payload0  = 0u;
			rec.payload1  = 0u;

			switch (e.kind)
			{
				case SmtExprKind::Var:
					if (e.var >= n_vars)
					{
						error_out = "SMT Var references invalid variable ID";
						return false;
					}
					rec.payload0 = var_to_wire[e.var];
					break;
				case SmtExprKind::BoolConst:
					rec.payload0 = e.bool_val ? 1u : 0u;
					break;
				case SmtExprKind::IntConst:
					rec.payload0 = push_u128_lit(static_cast<SmtUInt128>(e.int_value));
					rec.payload1 = 16u;
					break;
				case SmtExprKind::BvConst:
					if (e.bit_width == 0u || e.bit_width > 128u)
					{
						error_out = "BvConst bit_width out of range [1, 128]";
						return false;
					}
					rec.payload0 = push_u128_lit(e.bv_value & BvMask(e.bit_width));
					rec.payload1 = 16u;
					break;
				case SmtExprKind::BvExtract:
					if (e.a >= n_exprs || expr_to_wire[e.a] == kInvalidSmtExpr
					    || e.b != kInvalidSmtExpr || e.c != kInvalidSmtExpr)
					{
						error_out = "BvExtract references invalid child expression";
						return false;
					}
					arg_pool.push_back(expr_to_wire[e.a]);
					rec.arg_count = 1u;
					rec.payload0  = e.hi;
					rec.payload1  = e.lo;
					break;
				case SmtExprKind::BvZExt:
				case SmtExprKind::BvSExt:
				case SmtExprKind::BvTrunc:
				case SmtExprKind::IntToBv:
					if (e.a >= n_exprs || expr_to_wire[e.a] == kInvalidSmtExpr
					    || e.b != kInvalidSmtExpr || e.c != kInvalidSmtExpr
					    || e.bit_width == 0u || e.bit_width > 128u)
					{
						error_out = "BV resize/conversion has invalid child or bit_width";
						return false;
					}
					arg_pool.push_back(expr_to_wire[e.a]);
					rec.arg_count = 1u;
					rec.payload0  = e.bit_width;
					break;
				case SmtExprKind::UfApp:
					rec.payload0 = e.uf_decl;
					for (SmtExprId aid: e.args)
					{
						if (aid >= n_exprs || expr_to_wire[aid] == kInvalidSmtExpr)
						{
							error_out = "UfApp references invalid child expression";
							return false;
						}
						arg_pool.push_back(expr_to_wire[aid]);
					}
					rec.arg_count = static_cast<std::uint32_t>(e.args.size());
					break;
				case SmtExprKind::ForallRange:
					if (e.var >= n_vars || e.a >= n_exprs || e.b >= n_exprs || e.c >= n_exprs
					    || expr_to_wire[e.a] == kInvalidSmtExpr
					    || expr_to_wire[e.b] == kInvalidSmtExpr
					    || expr_to_wire[e.c] == kInvalidSmtExpr)
					{
						error_out = "ForallRange references invalid bound variable or child";
						return false;
					}
					rec.payload0 = var_to_wire[e.var];
					arg_pool.push_back(expr_to_wire[e.a]);
					arg_pool.push_back(expr_to_wire[e.b]);
					arg_pool.push_back(expr_to_wire[e.c]);
					rec.arg_count = 3u;
					break;
				default:
					if (e.a != kInvalidSmtExpr)
					{
						arg_pool.push_back(expr_to_wire[e.a]);
						++rec.arg_count;
					}
					if (e.b != kInvalidSmtExpr)
					{
						arg_pool.push_back(expr_to_wire[e.b]);
						++rec.arg_count;
					}
					if (e.c != kInvalidSmtExpr)
					{
						arg_pool.push_back(expr_to_wire[e.c]);
						++rec.arg_count;
					}
					break;
			}
			wire_nodes.push_back(rec);
		}

		if (sorts.size() > 4096u || arg_pool.size() > 262144u || lit_pool.size() > 1048576u)
		{
			error_out = "RSMT encoded query section counts exceed wire limits";
			return false;
		}

		// Serialize RSMT v1 packet.
		WireWriter w;
		w.U32(kWireQueryMagic);
		w.U16(kWireVersion);
		w.U16(kWireHeaderBytes);
		w.U32(0u);  // [8..12) total_bytes patched at end
		w.U32(0u);  // [12..16) flags
		w.U32(static_cast<std::uint32_t>(sorts.size()));
		w.U32(static_cast<std::uint32_t>(canonical_vars.size()));
		w.U32(static_cast<std::uint32_t>(wire_ufs.size()));
		w.U32(static_cast<std::uint32_t>(wire_nodes.size()));
		w.U32(static_cast<std::uint32_t>(arg_pool.size()));
		w.U32(static_cast<std::uint32_t>(lit_pool.size()));
		w.U32(static_cast<std::uint32_t>(query.Premises().size()));
		w.U32(expr_to_wire[query.Goal()]);
		w.U64(vc_hash);
		w.U64(0u);  // [56..64) reserved

		// Section 1: Sorts (12 bytes each)
		for (const SmtSort& s: sorts)
		{
			w.U16(static_cast<std::uint16_t>(ToWireSortKind(s.kind)));
			w.U16(0u);
			w.U32(s.param0);
			w.U32(s.param1);
		}

		// Section 2: Vars (16 bytes each, in canonical wire order)
		for (SmtVarId orig_v: canonical_vars)
		{
			const SmtVarDecl& decl = query.Vars()[orig_v];
			const std::uint32_t sid =
				decl.sort < sorts.size()
					? decl.sort
					: (decl.is_bool ? default_bool_sort : default_int_sort);
			std::uint32_t vflags = 0u;
			if (decl.is_signed)
				vflags |= 1u;
			if (decl.is_bool)
				vflags |= 2u;
			if (sorts[sid].kind == SmtSortKind::Int && VarHasBoundedMin(decl))
				vflags |= 4u;
			if (sorts[sid].kind == SmtSortKind::Int && VarHasBoundedMax(decl))
				vflags |= 8u;
			if (is_bound_var[orig_v])
				vflags |= 16u;
			w.U32(sid);
			w.U32(decl.bit_width);
			w.U32(vflags);
			w.U32(0u);
		}

		// Section 3: UF Decls (12 bytes each)
		for (const WireUfRec& uf: wire_ufs)
		{
			w.U32(uf.result_sort);
			w.U32(uf.param_begin);
			w.U32(uf.param_count);
		}

		// Section 4: DAG Nodes (24 bytes each)
		for (const WireNodeRec& n: wire_nodes)
		{
			w.U16(n.opcode);
			w.U16(n.flags);
			w.U32(n.sort_id);
			w.U32(n.arg_begin);
			w.U32(n.arg_count);
			w.U32(n.payload0);
			w.U32(n.payload1);
		}

		// Section 5: Arg Pool
		for (std::uint32_t a: arg_pool)
			w.U32(a);

		// Section 6: Lit Pool (+ pad to 4)
		w.Bytes(lit_pool);
		w.PadTo4();

		// Section 7: Premises
		for (SmtExprId p: query.Premises())
			w.U32(expr_to_wire[p]);

		w.PatchU32(8u, static_cast<std::uint32_t>(w.Size()));
		out_bytes = w.Take();
		return true;
	}

	bool DecodeSmtQueryWire(
		const std::uint8_t*    data,
		std::size_t            size,
		SmtQuery&              out_query,
		std::vector<SmtVarId>& out_canonical_vars,
		std::uint64_t&         out_vc_hash,
		std::string&           error_out,
		std::size_t*           out_consumed
	)
	{
		out_query          = SmtQuery{};
		out_canonical_vars.clear();
		out_vc_hash = 0;
		if (out_consumed != nullptr)
			*out_consumed = 0u;
		if (!data || size < kWireHeaderBytes)
		{
			error_out = "RSMT query packet shorter than 64-byte header";
			return false;
		}
		WireReader          r(data, size);
		const std::uint32_t magic      = r.U32();
		const std::uint16_t version    = r.U16();
		const std::uint16_t hdr_bytes  = r.U16();
		const std::uint32_t total      = r.U32();
		const std::uint32_t flags      = r.U32();
		const std::uint32_t sort_cnt   = r.U32();
		const std::uint32_t var_cnt    = r.U32();
		const std::uint32_t uf_cnt     = r.U32();
		const std::uint32_t node_cnt   = r.U32();
		const std::uint32_t arg_cnt    = r.U32();
		const std::uint32_t lit_bytes  = r.U32();
		const std::uint32_t prem_cnt   = r.U32();
		const std::uint32_t goal_node  = r.U32();
		const std::uint64_t vc_hash    = r.U64();
		(void)r.U64();
		(void)flags;

		if (!r.Ok() || magic != kWireQueryMagic || version != kWireVersion
		    || hdr_bytes != kWireHeaderBytes || total < kWireHeaderBytes || total > size)
		{
			error_out = "invalid RSMT v1 query header";
			return false;
		}
		if (sort_cnt > 4096u || var_cnt > 16384u || uf_cnt > 2048u || node_cnt == 0u
		    || node_cnt > 65536u || arg_cnt > 262144u || lit_bytes > 1048576u
		    || prem_cnt > 16384u || goal_node >= node_cnt)
		{
			error_out = "RSMT query section counts out of bounds";
			return false;
		}
		// Validate total section byte budget BEFORE allocating decoded vectors.
		const std::uint64_t lit_padded =
			(static_cast<std::uint64_t>(lit_bytes) + 3u) & ~std::uint64_t{3u};
		const std::uint64_t expected_total =
			static_cast<std::uint64_t>(kWireHeaderBytes)
			+ static_cast<std::uint64_t>(sort_cnt) * 12u
			+ static_cast<std::uint64_t>(var_cnt) * 16u
			+ static_cast<std::uint64_t>(uf_cnt) * 12u
			+ static_cast<std::uint64_t>(node_cnt) * 24u
			+ static_cast<std::uint64_t>(arg_cnt) * 4u
			+ lit_padded
			+ static_cast<std::uint64_t>(prem_cnt) * 4u;
		if (expected_total != total)
		{
			error_out = "RSMT query section sizes do not match total packet length";
			return false;
		}
		out_vc_hash = vc_hash;

		struct RawSort
		{
			SmtSortKind   kind   = SmtSortKind::Int;
			std::uint32_t param0 = 0;
			std::uint32_t param1 = 0;
		};
		std::vector<RawSort> raw_sorts(sort_cnt);
		for (std::uint32_t i = 0; i < sort_cnt; ++i)
		{
			const std::uint16_t sk = r.U16();
			(void)r.U16();
			raw_sorts[i].param0 = r.U32();
			raw_sorts[i].param1 = r.U32();
			if (!r.Ok() || !FromWireSortKind(sk, raw_sorts[i].kind))
			{
				error_out = "invalid sort record in RSMT query";
				return false;
			}
		}

		struct RawVar
		{
			std::uint32_t sort_id   = 0;
			std::uint32_t bit_width = 0;
			std::uint32_t flags     = 0;
		};
		std::vector<RawVar> raw_vars(var_cnt);
		for (std::uint32_t i = 0; i < var_cnt; ++i)
		{
			raw_vars[i].sort_id   = r.U32();
			raw_vars[i].bit_width = r.U32();
			raw_vars[i].flags     = r.U32();
			(void)r.U32();
			if (!r.Ok() || raw_vars[i].sort_id >= sort_cnt)
			{
				error_out = "invalid var record in RSMT query";
				return false;
			}
		}

		struct RawUf
		{
			std::uint32_t result_sort = 0;
			std::uint32_t param_begin = 0;
			std::uint32_t param_count = 0;
		};
		std::vector<RawUf> raw_ufs(uf_cnt);
		for (std::uint32_t i = 0; i < uf_cnt; ++i)
		{
			raw_ufs[i].result_sort = r.U32();
			raw_ufs[i].param_begin = r.U32();
			raw_ufs[i].param_count = r.U32();
			if (!r.Ok() || raw_ufs[i].result_sort >= sort_cnt || raw_ufs[i].param_count > 32u
			    || raw_ufs[i].param_begin > arg_cnt
			    || raw_ufs[i].param_count > arg_cnt - raw_ufs[i].param_begin)
			{
				error_out = "invalid UF record in RSMT query";
				return false;
			}
		}

		struct RawNode
		{
			SmtExprKind   kind      = SmtExprKind::BoolConst;
			std::uint32_t sort_id   = 0;
			std::uint32_t arg_begin = 0;
			std::uint32_t arg_count = 0;
			std::uint32_t payload0  = 0;
			std::uint32_t payload1  = 0;
		};
		std::vector<RawNode> raw_nodes(node_cnt);
		for (std::uint32_t i = 0; i < node_cnt; ++i)
		{
			const std::uint16_t op = r.U16();
			(void)r.U16();
			raw_nodes[i].sort_id   = r.U32();
			raw_nodes[i].arg_begin = r.U32();
			raw_nodes[i].arg_count = r.U32();
			raw_nodes[i].payload0  = r.U32();
			raw_nodes[i].payload1  = r.U32();
			if (!r.Ok() || !FromWireOpcode(op, raw_nodes[i].kind)
			    || raw_nodes[i].sort_id >= sort_cnt || raw_nodes[i].arg_count > 32u
			    || raw_nodes[i].arg_begin > arg_cnt
			    || raw_nodes[i].arg_count > arg_cnt - raw_nodes[i].arg_begin)
			{
				error_out = "invalid node record in RSMT query";
				return false;
			}
		}

		std::vector<std::uint32_t> arg_pool(arg_cnt);
		for (std::uint32_t i = 0; i < arg_cnt; ++i)
			arg_pool[i] = r.U32();
		if (!r.Ok())
		{
			error_out = "truncated RSMT arg pool";
			return false;
		}

		const std::size_t lit_off = r.Pos();
		if (lit_off + lit_bytes > total)
		{
			error_out = "truncated RSMT lit pool";
			return false;
		}
		const std::uint8_t* lit_ptr = data + lit_off;
		std::size_t         after_lit = lit_off + lit_bytes;
		after_lit                     = (after_lit + 3u) & ~std::size_t{3u};
		if (!r.Seek(after_lit))
		{
			error_out = "truncated RSMT lit pool padding";
			return false;
		}

		std::vector<std::uint32_t> raw_prems(prem_cnt);
		for (std::uint32_t i = 0; i < prem_cnt; ++i)
		{
			raw_prems[i] = r.U32();
			if (!r.Ok() || raw_prems[i] >= node_cnt)
			{
				error_out = "invalid premise node ID in RSMT query";
				return false;
			}
		}
		if (!r.Ok() || r.Pos() != total)
		{
			error_out = "RSMT query length mismatch";
			return false;
		}

		// Reconstruct sorts (resolving non-array sorts first, then array sorts).
		std::vector<SmtSortId> sort_map(sort_cnt, kInvalidSmtSort);
		for (std::uint32_t i = 0; i < sort_cnt; ++i)
		{
			const RawSort& rs = raw_sorts[i];
			if (rs.kind == SmtSortKind::Bool)
				sort_map[i] = out_query.BoolSort();
			else if (rs.kind == SmtSortKind::Int)
				sort_map[i] = out_query.IntSort();
			else if (rs.kind == SmtSortKind::BitVec)
			{
				if (rs.param0 == 0u || rs.param0 > 128u)
				{
					error_out = "RSMT BitVec sort width out of range [1, 128]";
					return false;
				}
				sort_map[i] = out_query.BitVecSort(rs.param0);
			}
			else if (rs.kind == SmtSortKind::Uninterpreted)
				sort_map[i] = out_query.UninterpretedSort(rs.param0);
		}
		for (std::uint32_t i = 0; i < sort_cnt; ++i)
		{
			if (raw_sorts[i].kind != SmtSortKind::Array)
				continue;
			const std::uint32_t isid = raw_sorts[i].param0;
			const std::uint32_t esid = raw_sorts[i].param1;
			if (isid >= sort_cnt || esid >= sort_cnt || sort_map[isid] == kInvalidSmtSort
			    || sort_map[esid] == kInvalidSmtSort)
			{
				error_out = "RSMT Array sort references invalid or nested sort";
				return false;
			}
			sort_map[i] = out_query.ArraySort(sort_map[isid], sort_map[esid]);
		}

		// Reconstruct variables in exact wire var order `0 .. var_cnt - 1`.
		out_canonical_vars.reserve(var_cnt);
		for (std::uint32_t i = 0; i < var_cnt; ++i)
		{
			const RawVar&  rv = raw_vars[i];
			const RawSort& rs = raw_sorts[rv.sort_id];
			const std::string vname = "w" + std::to_string(i);
			SmtVarId          vid   = kInvalidSmtVar;
			if (rs.kind == SmtSortKind::Bool)
				vid = out_query.AddVar(vname, 1u, false, true);
			else if (rs.kind == SmtSortKind::Int)
			{
				const bool is_signed = (rv.flags & 1u) != 0u;
				vid                  = out_query.AddVar(vname, rv.bit_width, is_signed, false);
				const SmtVarDecl& decl = out_query.Vars()[vid];
				if (VarHasBoundedMin(decl) != ((rv.flags & 4u) != 0u)
				    || VarHasBoundedMax(decl) != ((rv.flags & 8u) != 0u))
				{
					error_out = "RSMT Int var flags inconsistent with bit_width/signedness";
					return false;
				}
			}
			else if (rs.kind == SmtSortKind::BitVec)
			{
				if (rv.bit_width != rs.param0)
				{
					error_out = "RSMT BitVec var bit_width disagrees with sort width";
					return false;
				}
				vid = out_query.AddBvVar(vname, rs.param0);
			}
			else if (rs.kind == SmtSortKind::Array)
				vid = out_query.AddArrayVar(
					vname, sort_map[rs.param0], sort_map[rs.param1]
				);
			else
				vid = out_query.AddSortedVar(vname, sort_map[rv.sort_id]);
			out_canonical_vars.push_back(vid);
		}

		// Reconstruct UF declarations.
		for (std::uint32_t i = 0; i < uf_cnt; ++i)
		{
			std::vector<SmtSortId> ps;
			ps.reserve(raw_ufs[i].param_count);
			for (std::uint32_t p = 0; p < raw_ufs[i].param_count; ++p)
			{
				const std::uint32_t raw_psid = arg_pool[raw_ufs[i].param_begin + p];
				if (raw_psid >= sort_cnt || sort_map[raw_psid] == kInvalidSmtSort)
				{
					error_out = "RSMT UF parameter sort out of range";
					return false;
				}
				ps.push_back(sort_map[raw_psid]);
			}
			out_query.AddUfDecl("uf" + std::to_string(i), std::move(ps), sort_map[raw_ufs[i].result_sort]);
		}

		auto read_lit_u128 = [&](std::uint32_t off, std::uint32_t len, SmtUInt128& out) -> bool
		{
			if (len != 16u || off > lit_bytes || 16u > lit_bytes - off)
				return false;
			WireReader lr(lit_ptr + off, 16u);
			out = lr.U128();
			return lr.Ok();
		};

		// Reconstruct DAG nodes in strict topological order (1-to-1 with wire node IDs!).
		std::vector<SmtExprId> node_map(node_cnt, kInvalidSmtExpr);
		for (std::uint32_t i = 0; i < node_cnt; ++i)
		{
			const RawNode& rn = raw_nodes[i];
			for (std::uint32_t a = 0; a < rn.arg_count; ++a)
			{
				if (arg_pool[rn.arg_begin + a] >= i)
				{
					error_out = "RSMT query node DAG is not strictly topological";
					return false;
				}
			}
			auto arg_e = [&](std::uint32_t k) -> SmtExprId
			{
				return node_map[arg_pool[rn.arg_begin + k]];
			};
			auto arg_sort = [&](std::uint32_t k) -> SmtSortId
			{
				return out_query.ExprSort(arg_e(k));
			};
			auto sort_kind_of = [&](SmtSortId sid) -> SmtSortKind
			{
				return out_query.Sorts()[sid].kind;
			};
			auto bv_w_of = [&](SmtSortId sid) -> std::uint32_t
			{
				return out_query.Sorts()[sid].kind == SmtSortKind::BitVec
				         ? out_query.Sorts()[sid].param0
				         : 0u;
			};
			const SmtSortId expected_sort = sort_map[rn.sort_id];
			SmtExprId       eid           = kInvalidSmtExpr;
			switch (rn.kind)
			{
				case SmtExprKind::Var:
					if (rn.arg_count != 0u || rn.payload0 >= var_cnt)
					{
						error_out = "RSMT Var node references invalid variable ID";
						return false;
					}
					eid = out_query.Var(rn.payload0);
					break;
				case SmtExprKind::BoolConst:
					if (rn.arg_count != 0u)
						return false;
					eid = out_query.BoolConst(rn.payload0 != 0u);
					break;
				case SmtExprKind::IntConst:
					{
						SmtUInt128 raw = 0;
						if (rn.arg_count != 0u || !read_lit_u128(rn.payload0, rn.payload1, raw))
						{
							error_out = "RSMT IntConst literal out of bounds";
							return false;
						}
						eid = out_query.IntConst(static_cast<SmtInt128>(raw));
						break;
					}
				case SmtExprKind::BvConst:
					{
						SmtUInt128 raw = 0;
						if (rn.arg_count != 0u || raw_sorts[rn.sort_id].kind != SmtSortKind::BitVec
						    || !read_lit_u128(rn.payload0, rn.payload1, raw))
						{
							error_out = "RSMT BvConst literal or sort invalid";
							return false;
						}
						const std::uint32_t w = raw_sorts[rn.sort_id].param0;
						eid                   = out_query.BvConst(w, raw & BvMask(w));
						break;
					}
				case SmtExprKind::Not:
					if (rn.arg_count != 1u || sort_kind_of(arg_sort(0)) != SmtSortKind::Bool)
						return false;
					eid = out_query.Unary(rn.kind, arg_e(0));
					break;
				case SmtExprKind::Neg:
					if (rn.arg_count != 1u || sort_kind_of(arg_sort(0)) != SmtSortKind::Int)
						return false;
					eid = out_query.Unary(rn.kind, arg_e(0));
					break;
				case SmtExprKind::BvNeg:
				case SmtExprKind::BvNot:
				case SmtExprKind::BvToUInt:
				case SmtExprKind::BvToSInt:
				case SmtExprKind::BvPopcount:
				case SmtExprKind::BvBswap:
				case SmtExprKind::BvCtlz:
				case SmtExprKind::BvCttz:
					if (rn.arg_count != 1u || sort_kind_of(arg_sort(0)) != SmtSortKind::BitVec)
						return false;
					if (rn.kind == SmtExprKind::BvBswap && (bv_w_of(arg_sort(0)) % 8u) != 0u)
						return false;
					eid = out_query.Unary(rn.kind, arg_e(0));
					break;
				case SmtExprKind::BvZExt:
				case SmtExprKind::BvSExt:
				case SmtExprKind::BvTrunc:
					{
						if (rn.arg_count != 1u || rn.payload0 == 0u || rn.payload0 > 128u
						    || sort_kind_of(arg_sort(0)) != SmtSortKind::BitVec)
							return false;
						const std::uint32_t sw = bv_w_of(arg_sort(0));
						if ((rn.kind == SmtExprKind::BvZExt || rn.kind == SmtExprKind::BvSExt)
						    && rn.payload0 < sw)
							return false;
						if (rn.kind == SmtExprKind::BvTrunc && rn.payload0 > sw)
							return false;
						eid = out_query.BvResize(rn.kind, arg_e(0), rn.payload0);
						break;
					}
				case SmtExprKind::IntToBv:
					if (rn.arg_count != 1u || rn.payload0 == 0u || rn.payload0 > 128u
					    || sort_kind_of(arg_sort(0)) != SmtSortKind::Int)
						return false;
					eid = out_query.IntToBv(arg_e(0), rn.payload0);
					break;
				case SmtExprKind::BvExtract:
					{
						if (rn.arg_count != 1u
						    || sort_kind_of(arg_sort(0)) != SmtSortKind::BitVec)
							return false;
						const std::uint32_t sw = bv_w_of(arg_sort(0));
						if (rn.payload1 > rn.payload0 || rn.payload0 >= sw)
							return false;
						eid = out_query.BvExtract(arg_e(0), rn.payload0, rn.payload1);
						break;
					}
				case SmtExprKind::Ite:
					if (rn.arg_count != 3u || sort_kind_of(arg_sort(0)) != SmtSortKind::Bool
					    || arg_sort(1) != arg_sort(2))
						return false;
					eid = out_query.Ite(arg_e(0), arg_e(1), arg_e(2));
					break;
				case SmtExprKind::ArraySelect:
					{
						if (rn.arg_count != 2u || sort_kind_of(arg_sort(0)) != SmtSortKind::Array)
							return false;
						const SmtSort& as = out_query.Sorts()[arg_sort(0)];
						if (arg_sort(1) != as.param0)
							return false;
						eid = out_query.ArraySelect(arg_e(0), arg_e(1));
						break;
					}
				case SmtExprKind::ArrayStore:
					{
						if (rn.arg_count != 3u || sort_kind_of(arg_sort(0)) != SmtSortKind::Array)
							return false;
						const SmtSort& as = out_query.Sorts()[arg_sort(0)];
						if (arg_sort(1) != as.param0 || arg_sort(2) != as.param1)
							return false;
						eid = out_query.ArrayStore(arg_e(0), arg_e(1), arg_e(2));
						break;
					}
				case SmtExprKind::ArrayConst:
					if (rn.arg_count != 1u || raw_sorts[rn.sort_id].kind != SmtSortKind::Array
					    || arg_sort(0) != sort_map[raw_sorts[rn.sort_id].param1])
						return false;
					eid = out_query.ArrayConst(
						sort_map[raw_sorts[rn.sort_id].param0],
						sort_map[raw_sorts[rn.sort_id].param1],
						arg_e(0)
					);
					break;
				case SmtExprKind::UfApp:
					{
						if (rn.payload0 >= uf_cnt)
							return false;
						const SmtUfDecl& ud = out_query.UfDecls()[rn.payload0];
						if (rn.arg_count != ud.param_sorts.size())
							return false;
						std::vector<SmtExprId> uargs;
						uargs.reserve(rn.arg_count);
						for (std::uint32_t k = 0; k < rn.arg_count; ++k)
						{
							if (arg_sort(k) != ud.param_sorts[k])
								return false;
							uargs.push_back(arg_e(k));
						}
						eid = out_query.UfApp(rn.payload0, std::move(uargs));
						break;
					}
				case SmtExprKind::ForallRange:
					if (rn.arg_count != 3u || rn.payload0 >= var_cnt
					    || sort_kind_of(out_query.Vars()[rn.payload0].sort) != SmtSortKind::Int
					    || sort_kind_of(arg_sort(0)) != SmtSortKind::Int
					    || sort_kind_of(arg_sort(1)) != SmtSortKind::Int
					    || sort_kind_of(arg_sort(2)) != SmtSortKind::Bool)
						return false;
					eid = out_query.ForallRange(rn.payload0, arg_e(0), arg_e(1), arg_e(2));
					break;
				case SmtExprKind::And:
				case SmtExprKind::Or:
				case SmtExprKind::Xor:
				case SmtExprKind::Implies:
					if (rn.arg_count != 2u || sort_kind_of(arg_sort(0)) != SmtSortKind::Bool
					    || sort_kind_of(arg_sort(1)) != SmtSortKind::Bool)
						return false;
					eid = out_query.Binary(rn.kind, arg_e(0), arg_e(1));
					break;
				case SmtExprKind::Eq:
				case SmtExprKind::Ne:
					if (rn.arg_count != 2u || arg_sort(0) != arg_sort(1))
						return false;
					eid = out_query.Binary(rn.kind, arg_e(0), arg_e(1));
					break;
				case SmtExprKind::Add:
				case SmtExprKind::Sub:
				case SmtExprKind::Mul:
				case SmtExprKind::Div:
				case SmtExprKind::Mod:
				case SmtExprKind::DivEuclid:
				case SmtExprKind::ModEuclid:
				case SmtExprKind::BitAnd:
				case SmtExprKind::BitOr:
				case SmtExprKind::BitXor:
				case SmtExprKind::Shl:
				case SmtExprKind::Shr:
				case SmtExprKind::Lt:
				case SmtExprKind::Le:
				case SmtExprKind::Gt:
				case SmtExprKind::Ge:
					if (rn.arg_count != 2u || sort_kind_of(arg_sort(0)) != SmtSortKind::Int
					    || sort_kind_of(arg_sort(1)) != SmtSortKind::Int)
						return false;
					eid = out_query.Binary(rn.kind, arg_e(0), arg_e(1));
					break;
				case SmtExprKind::BvConcat:
					if (rn.arg_count != 2u || sort_kind_of(arg_sort(0)) != SmtSortKind::BitVec
					    || sort_kind_of(arg_sort(1)) != SmtSortKind::BitVec
					    || bv_w_of(arg_sort(0)) + bv_w_of(arg_sort(1)) > 128u)
						return false;
					eid = out_query.Binary(rn.kind, arg_e(0), arg_e(1));
					break;
				case SmtExprKind::BvAdd:
				case SmtExprKind::BvSub:
				case SmtExprKind::BvMul:
				case SmtExprKind::BvUDiv:
				case SmtExprKind::BvURem:
				case SmtExprKind::BvSDiv:
				case SmtExprKind::BvSRem:
				case SmtExprKind::BvAnd:
				case SmtExprKind::BvOr:
				case SmtExprKind::BvXor:
				case SmtExprKind::BvShl:
				case SmtExprKind::BvLShr:
				case SmtExprKind::BvAShr:
				case SmtExprKind::BvULt:
				case SmtExprKind::BvULe:
				case SmtExprKind::BvSLt:
				case SmtExprKind::BvSLe:
				case SmtExprKind::BvUAddOvf:
				case SmtExprKind::BvSAddOvf:
				case SmtExprKind::BvUSubOvf:
				case SmtExprKind::BvSSubOvf:
				case SmtExprKind::BvUMulOvf:
				case SmtExprKind::BvSMulOvf:
					if (rn.arg_count != 2u || sort_kind_of(arg_sort(0)) != SmtSortKind::BitVec
					    || arg_sort(0) != arg_sort(1))
						return false;
					eid = out_query.Binary(rn.kind, arg_e(0), arg_e(1));
					break;
				default:
					return false;
			}
			if (eid != i)
			{
				error_out = "RSMT decoded node ID deviated from topological wire index";
				return false;
			}
			if (out_query.ExprSort(eid) != expected_sort)
			{
				error_out = "RSMT node sort disagrees with opcode-inferred sort";
				return false;
			}
			node_map[i] = eid;
		}

		for (std::uint32_t p: raw_prems)
		{
			if (out_query.Sorts()[out_query.ExprSort(node_map[p])].kind != SmtSortKind::Bool)
			{
				error_out = "RSMT premise does not have Bool sort";
				return false;
			}
			out_query.AddPremise(node_map[p]);
		}
		if (out_query.Sorts()[out_query.ExprSort(node_map[goal_node])].kind != SmtSortKind::Bool)
		{
			error_out = "RSMT goal does not have Bool sort";
			return false;
		}
		out_query.SetGoal(node_map[goal_node]);
		if (out_consumed != nullptr)
			*out_consumed = static_cast<std::size_t>(total);
		return true;
	}

	bool DecodeSmtReplyWire(
		const std::uint8_t*          data,
		std::size_t                  size,
		const SmtQuery&              query,
		const std::vector<SmtVarId>& canonical_vars,
		std::uint64_t                expected_vc_hash,
		DecodedSmtReply&             out_reply,
		std::string&                 error_out
	)
	{
		out_reply = DecodedSmtReply{};
		if (!data || size < kWireHeaderBytes)
		{
			error_out = "SMT reply shorter than 64-byte header";
			return false;
		}
		WireReader          r(data, size);
		const std::uint32_t magic      = r.U32();
		const std::uint16_t version    = r.U16();
		const std::uint16_t hdr_size   = r.U16();
		const std::uint32_t total      = r.U32();
		const std::uint32_t verdict_u  = r.U32();
		const std::uint32_t reason_u   = r.U32();
		const std::uint32_t flags      = r.U32();
		const std::uint64_t rlimit_use = r.U64();
		const std::uint32_t model_off  = r.U32();
		const std::uint32_t model_len  = r.U32();
		const std::uint32_t proof_off  = r.U32();
		const std::uint32_t proof_len  = r.U32();
		const std::uint32_t work_hwm   = r.U32();
		const std::uint32_t req_reply  = r.U32();
		const std::uint32_t solver_ver = r.U32();
		(void)r.U32();
		(void)flags;

		if (!r.Ok() || magic != kWireReplyMagic || version != kWireVersion
		    || hdr_size != kWireHeaderBytes)
		{
			error_out = "invalid RSMR v1 reply header";
			return false;
		}
		if (total < kWireHeaderBytes || total > size)
		{
			error_out = "RSMR total_bytes out of bounds";
			return false;
		}
		if (verdict_u > 2u)
		{
			error_out = "RSMR verdict code out of range";
			return false;
		}
		out_reply.verdict               = static_cast<SmtWireVerdict>(verdict_u);
		out_reply.reason                = static_cast<SmtWireReason>(reason_u);
		out_reply.rlimit_used           = rlimit_use;
		out_reply.work_high_water_words = work_hwm;
		out_reply.required_reply_bytes  = req_reply;
		out_reply.solver_version        = solver_ver;

		// Reject overlapping model & proof sections.
		if (model_len > 0u && proof_len > 0u)
		{
			const std::uint64_t m_end = static_cast<std::uint64_t>(model_off) + model_len;
			const std::uint64_t p_end = static_cast<std::uint64_t>(proof_off) + proof_len;
			if (!(m_end <= proof_off || p_end <= model_off))
			{
				error_out = "RSMR model and proof sections overlap";
				return false;
			}
		}

		// Decode model section if present.
		if (model_len > 0u)
		{
			if (model_off < kWireHeaderBytes || model_off > total
			    || model_len > total - model_off)
			{
				error_out = "RSMR model section out of bounds";
				return false;
			}
			WireReader mr(data + model_off, model_len);
			const std::uint32_t count = mr.U32();
			if (!mr.Ok() || count > canonical_vars.size())
			{
				error_out = "RSMR model entry count out of range";
				return false;
			}
			out_reply.model.vars.assign(query.Vars().size(), std::nullopt);
			std::vector<bool> seen_wire_var(canonical_vars.size(), false);
			for (std::uint32_t i = 0; i < count; ++i)
			{
				const std::uint32_t wire_vid  = mr.U32();
				const std::uint32_t skind     = mr.U32();
				const std::uint32_t bw        = mr.U32();
				const std::uint32_t extra_cnt = mr.U32();
				if (!mr.Ok() || wire_vid >= canonical_vars.size() || seen_wire_var[wire_vid])
				{
					error_out = "RSMR model entry references invalid or duplicate wire_var_id";
					return false;
				}
				seen_wire_var[wire_vid] = true;
				const SmtVarId orig_v   = canonical_vars[wire_vid];
				SmtModelValue  mv;
				mv.bit_width = bw;
				if (skind == static_cast<std::uint32_t>(SmtWireSortKind::Bool))
				{
					mv.kind     = SmtSortKind::Bool;
					mv.bool_val = (mr.U32() != 0u);
				}
				else if (skind == static_cast<std::uint32_t>(SmtWireSortKind::Int))
				{
					mv.kind    = SmtSortKind::Int;
					mv.int_val = mr.I128();
				}
				else if (skind == static_cast<std::uint32_t>(SmtWireSortKind::BitVec))
				{
					if (bw == 0u || bw > 128u)
					{
						error_out = "RSMR model BitVec width out of range [1, 128]";
						return false;
					}
					mv.kind               = SmtSortKind::BitVec;
					mv.bit_width          = bw;
					const SmtUInt128 rawv = mr.U128();
					if ((rawv & ~BvMask(bw)) != 0u)
					{
						error_out = "RSMR model BitVec value exceeds declared bit width";
						return false;
					}
					mv.bv_val = rawv;
				}
				else if (skind == static_cast<std::uint32_t>(SmtWireSortKind::Array))
				{
					mv.kind          = SmtSortKind::Array;
					mv.array_default = mr.U128();
					if (extra_cnt > 4096u || static_cast<std::size_t>(extra_cnt) > mr.Remaining() / 32u)
					{
						error_out = "RSMR array model override count too large";
						return false;
					}
					mv.array_overrides.reserve(extra_cnt);
					for (std::uint32_t k = 0; k < extra_cnt; ++k)
					{
						const SmtUInt128 idx = mr.U128();
						const SmtUInt128 val = mr.U128();
						mv.array_overrides.emplace_back(idx, val);
					}
				}
				else if (skind == static_cast<std::uint32_t>(SmtWireSortKind::Uninterpreted))
				{
					mv.kind   = SmtSortKind::Uninterpreted;
					mv.bv_val = mr.U64();
				}
				else
				{
					error_out = "RSMR unknown sort kind in model";
					return false;
				}
				if (!mr.Ok())
				{
					error_out = "truncated RSMR model section";
					return false;
				}
				if (orig_v < out_reply.model.vars.size())
					out_reply.model.vars[orig_v] = std::move(mv);
			}
			// Optional trailing UF interpretation tables (backward-compatible extension).
			if (mr.Remaining() > 0u)
			{
				const std::uint32_t uf_tbl_cnt = mr.U32();
				if (!mr.Ok() || uf_tbl_cnt > 2048u)
				{
					error_out = "RSMR UF model table count out of range";
					return false;
				}
				auto decode_uf_val = [&](std::uint32_t sk, std::uint32_t bw, SmtUInt128 raw,
				                         SmtModelValue& mv) -> bool
				{
					mv.bit_width = bw;
					if (sk == static_cast<std::uint32_t>(SmtWireSortKind::Bool))
					{
						mv.kind     = SmtSortKind::Bool;
						mv.bool_val = (raw != 0u);
						return true;
					}
					if (sk == static_cast<std::uint32_t>(SmtWireSortKind::BitVec))
					{
						if (bw == 0u || bw > 128u || (raw & ~BvMask(bw)) != 0u)
							return false;
						mv.kind      = SmtSortKind::BitVec;
						mv.bit_width = bw;
						mv.bv_val    = raw;
						return true;
					}
					if (sk == static_cast<std::uint32_t>(SmtWireSortKind::Uninterpreted))
					{
						mv.kind   = SmtSortKind::Uninterpreted;
						mv.bv_val = raw;
						return true;
					}
					if (sk == static_cast<std::uint32_t>(SmtWireSortKind::Int))
					{
						mv.kind    = SmtSortKind::Int;
						mv.int_val = static_cast<SmtInt128>(raw);
						return true;
					}
					return false;
				};
				for (std::uint32_t t = 0; t < uf_tbl_cnt; ++t)
				{
					const std::uint32_t uf_id    = mr.U32();
					const std::uint32_t ret_sk   = mr.U32();
					const std::uint32_t ret_bw   = mr.U32();
					const std::uint32_t ent_cnt  = mr.U32();
					const SmtUInt128    def_raw  = mr.U128();
					if (!mr.Ok() || ent_cnt > 4096u || out_reply.model.ufs.count(uf_id) != 0
					    || static_cast<std::size_t>(ent_cnt) > mr.Remaining() / 20u)
					{
						error_out = "RSMR UF model table header invalid or duplicate";
						return false;
					}
					DecodedSmtModel::UfTable tbl;
					if (!decode_uf_val(ret_sk, ret_bw, def_raw, tbl.default_val))
					{
						error_out = "RSMR UF model default value has invalid sort/width";
						return false;
					}
					tbl.entries.reserve(ent_cnt);
					for (std::uint32_t e = 0; e < ent_cnt; ++e)
					{
						const std::uint32_t arity = mr.U32();
						if (!mr.Ok() || arity > 32u
						    || mr.Remaining() < static_cast<std::size_t>(arity + 1u) * 16u)
						{
							error_out = "RSMR UF entry arity invalid";
							return false;
						}
						std::vector<SmtUInt128> args(arity);
						for (std::uint32_t a = 0; a < arity; ++a)
							args[a] = mr.U128();
						const SmtUInt128 res_raw = mr.U128();
						if (!mr.Ok())
						{
							error_out = "truncated RSMR UF model table entry";
							return false;
						}
						SmtModelValue rv;
						if (!decode_uf_val(ret_sk, ret_bw, res_raw, rv))
						{
							error_out = "RSMR UF model entry value has invalid sort/width";
							return false;
						}
						tbl.entries.emplace_back(std::move(args), std::move(rv));
					}
					out_reply.model.ufs[uf_id] = std::move(tbl);
				}
			}
			if (mr.Remaining() != 0u)
			{
				error_out = "RSMR model section contains trailing unconsumed bytes";
				return false;
			}
			out_reply.has_model = true;
		}

		// Decode proof section (RSPF v1) if present.
		if (proof_len > 0u)
		{
			if (proof_off < kWireHeaderBytes || proof_off > total
			    || proof_len > total - proof_off)
			{
				error_out = "RSMR proof section out of bounds";
				return false;
			}
			WireReader          pr(data + proof_off, proof_len);
			const std::uint32_t pmagic   = pr.U32();
			const std::uint16_t pver     = pr.U16();
			const std::uint16_t pflags   = pr.U16();
			const std::uint32_t pkind    = pr.U32();
			(void)pr.U32();
			const std::uint64_t pvc_hash = pr.U64();
			if (!pr.Ok() || pmagic != kWireProofMagic || pver != kWireVersion)
			{
				error_out = "invalid RSPF v1 proof header";
				return false;
			}
			if (expected_vc_hash != 0u && pvc_hash != expected_vc_hash)
			{
				error_out = "RSPF proof vc_hash does not match query";
				return false;
			}
			if (pkind == static_cast<std::uint32_t>(SmtWireProofKind::Rup))
			{
				KernelRupCertificate rc;
				rc.vc_hash                 = pvc_hash;
				rc.num_vars                = pr.U32();
				const std::uint32_t ic_cnt = pr.U32();
				const std::uint32_t st_cnt = pr.U32();
				if (!pr.Ok() || rc.num_vars > (1u << 22) || ic_cnt > (1u << 20)
				    || st_cnt > (1u << 20)
				    || static_cast<std::size_t>(ic_cnt) * 8u
				           + static_cast<std::size_t>(st_cnt) * 16u
				           > pr.Remaining())
				{
					error_out = "RSPF RUP variable/clause/step count out of range";
					return false;
				}
				rc.initial_clauses.reserve(ic_cnt);
				for (std::uint32_t i = 0; i < ic_cnt; ++i)
				{
					KernelRupClause c;
					c.id                   = pr.U32();
					const std::uint32_t ln = pr.U32();
					if (!pr.Ok() || ln > 65536u
					    || static_cast<std::size_t>(ln) > pr.Remaining() / 4u)
					{
						error_out = "RSPF RUP initial clause literal count invalid";
						return false;
					}
					c.lits.reserve(ln);
					for (std::uint32_t j = 0; j < ln; ++j)
						c.lits.push_back(pr.U32());
					rc.initial_clauses.push_back(std::move(c));
				}
				rc.steps.reserve(st_cnt);
				for (std::uint32_t i = 0; i < st_cnt; ++i)
				{
					KernelRupStep s;
					const std::uint32_t kf = pr.U32();
					if ((kf & ~1u) != 0u)
					{
						error_out = "RSPF RUP step has reserved flag bits set";
						return false;
					}
					s.is_delete            = (kf & 1u) != 0u;
					s.clause_id            = pr.U32();
					const std::uint32_t ln = pr.U32();
					const std::uint32_t hn = pr.U32();
					if (!pr.Ok() || ln > 65536u || hn > 65536u
					    || (static_cast<std::size_t>(ln) + hn) > pr.Remaining() / 4u)
					{
						error_out = "RSPF RUP step counts invalid";
						return false;
					}
					s.lits.reserve(ln);
					for (std::uint32_t j = 0; j < ln; ++j)
						s.lits.push_back(pr.U32());
					s.hints.reserve(hn);
					for (std::uint32_t j = 0; j < hn; ++j)
						s.hints.push_back(pr.U32());
					rc.steps.push_back(std::move(s));
				}
				if (!pr.Ok())
				{
					error_out = "truncated RSPF RUP proof payload";
					return false;
				}
				out_reply.rup_proof = std::move(rc);
			}
			else if (pkind == static_cast<std::uint32_t>(SmtWireProofKind::Farkas))
			{
				KernelFarkasCertificate fc;
				fc.vc_hash                  = pvc_hash;
				fc.root                     = pr.U32();
				const std::uint32_t base_n  = pr.U32();
				const std::uint32_t disj_n  = pr.U32();
				const std::uint32_t node_n  = pr.U32();
				if (!pr.Ok() || base_n > 65536u || disj_n > 4096u || node_n > 65536u
				    || static_cast<std::size_t>(base_n) * 20u
				           + static_cast<std::size_t>(disj_n) * 8u
				           + static_cast<std::size_t>(node_n) * 8u
				           > pr.Remaining())
				{
					error_out = "RSPF Farkas header counts out of range";
					return false;
				}
				fc.base_constraints.reserve(base_n);
				for (std::uint32_t i = 0; i < base_n; ++i)
				{
					KernelLinearConstraint c;
					if (!ReadLinearConstraint(pr, c))
					{
						error_out = "truncated RSPF Farkas base constraint";
						return false;
					}
					fc.base_constraints.push_back(std::move(c));
				}
				fc.disjunctions.reserve(disj_n);
				for (std::uint32_t i = 0; i < disj_n; ++i)
				{
					const std::uint32_t ln = pr.U32();
					if (!pr.Ok() || ln > 4096u
					    || static_cast<std::size_t>(ln) > pr.Remaining() / 20u)
						return false;
					std::vector<KernelLinearConstraint> lhs(ln);
					for (std::uint32_t j = 0; j < ln; ++j)
						if (!ReadLinearConstraint(pr, lhs[j]))
							return false;
					const std::uint32_t rn = pr.U32();
					if (!pr.Ok() || rn > 4096u
					    || static_cast<std::size_t>(rn) > pr.Remaining() / 20u)
						return false;
					std::vector<KernelLinearConstraint> rhs(rn);
					for (std::uint32_t j = 0; j < rn; ++j)
						if (!ReadLinearConstraint(pr, rhs[j]))
							return false;
					fc.disjunctions.emplace_back(std::move(lhs), std::move(rhs));
				}
				fc.nodes.reserve(node_n);
				for (std::uint32_t i = 0; i < node_n; ++i)
				{
					KernelProofNode     n;
					const std::uint32_t nk = pr.U32();
					if (nk == 0u)
					{
						n.kind                 = KernelProofNode::Kind::FarkasLeaf;
						const std::uint32_t mn = pr.U32();
						if (!pr.Ok() || mn > 65536u
						    || static_cast<std::size_t>(mn) > pr.Remaining() / 20u)
							return false;
						n.farkas.multipliers.reserve(mn);
						for (std::uint32_t j = 0; j < mn; ++j)
						{
							const std::uint32_t cid = pr.U32();
							const KernelInt128  lam = static_cast<KernelInt128>(pr.I128());
							n.farkas.multipliers.emplace_back(cid, lam);
						}
					}
					else if (nk == 1u)
					{
						n.kind        = KernelProofNode::Kind::IntBoundSplit;
						n.split_var   = pr.U32();
						n.split_floor = static_cast<KernelInt128>(pr.I128());
						n.left_child  = pr.U32();
						n.right_child = pr.U32();
					}
					else if (nk == 2u)
					{
						n.kind              = KernelProofNode::Kind::DisjunctionSplit;
						n.disjunction_index = pr.U32();
						n.left_child        = pr.U32();
						n.right_child       = pr.U32();
					}
					else if (nk == 3u)
					{
						n.kind                 = KernelProofNode::Kind::SmallDomainCheck;
						const std::uint32_t bn = pr.U32();
						if (!pr.Ok() || bn > 16u
						    || static_cast<std::size_t>(bn) > pr.Remaining() / 36u)
							return false;
						n.small_domain_boxes.reserve(bn);
						for (std::uint32_t j = 0; j < bn; ++j)
						{
							const std::uint32_t vid = pr.U32();
							const KernelInt128  lo  = static_cast<KernelInt128>(pr.I128());
							const KernelInt128  hi  = static_cast<KernelInt128>(pr.I128());
							n.small_domain_boxes.emplace_back(vid, KernelInterval{lo, hi});
						}
					}
					else
					{
						error_out = "unknown RSPF Farkas proof node kind";
						return false;
					}
					if (!pr.Ok())
					{
						error_out = "truncated RSPF Farkas proof node";
						return false;
					}
					fc.nodes.push_back(std::move(n));
				}
				out_reply.farkas_proof = std::move(fc);
			}
			else if (pkind != static_cast<std::uint32_t>(SmtWireProofKind::None))
			{
				error_out = "unknown RSPF proof kind";
				return false;
			}

			// Decode optional query-binding trailer (`PROOF_FLAG_HAS_BINDING = 1`).
			if ((pflags & 1u) != 0u)
			{
				const std::uint32_t bkind = pr.U32();
				if (!pr.Ok())
				{
					error_out = "truncated RSPF proof binding header";
					return false;
				}
				if (bkind == static_cast<std::uint32_t>(SmtProofBindingKind::BoolTseitin))
				{
					out_reply.proof_binding.kind = SmtProofBindingKind::BoolTseitin;
				}
				else if (bkind == static_cast<std::uint32_t>(SmtProofBindingKind::TrivialConst))
				{
					out_reply.proof_binding.kind = SmtProofBindingKind::TrivialConst;
				}
				else if (bkind == static_cast<std::uint32_t>(SmtProofBindingKind::BvAig)
				         || bkind == static_cast<std::uint32_t>(SmtProofBindingKind::IntViaBv))
				{
					const bool is_ivb =
						(bkind == static_cast<std::uint32_t>(SmtProofBindingKind::IntViaBv));
					out_reply.proof_binding.kind =
						is_ivb ? SmtProofBindingKind::IntViaBv : SmtProofBindingKind::BvAig;
					if (is_ivb)
					{
						out_reply.proof_binding.int_bv_width  = pr.U32();
						out_reply.proof_binding.int_bv_signed = (pr.U32() != 0u);
					}
					const std::uint32_t vcnt     = pr.U32();
					const std::size_t   min_vrec = is_ivb ? 36u : 4u;
					if (!pr.Ok() || vcnt > 16384u
					    || static_cast<std::size_t>(vcnt) > pr.Remaining() / min_vrec)
					{
						error_out = "RSPF BV binding variable count out of range";
						return false;
					}
					out_reply.proof_binding.var_sat_vars.resize(vcnt);
					if (is_ivb)
						out_reply.proof_binding.int_bv_bounds.resize(vcnt);
					for (std::uint32_t vi = 0; vi < vcnt; ++vi)
					{
						const std::uint32_t vw = pr.U32();
						if (!pr.Ok() || vw > 128u
						    || static_cast<std::size_t>(vw) * 4u + (is_ivb ? 32u : 0u)
						           > pr.Remaining())
						{
							error_out = "RSPF BV binding variable width out of range";
							return false;
						}
						out_reply.proof_binding.var_sat_vars[vi].resize(vw);
						for (std::uint32_t b = 0; b < vw; ++b)
							out_reply.proof_binding.var_sat_vars[vi][b] = pr.U32();
						if (is_ivb)
						{
							const SmtUInt128 blo = pr.U128();
							const SmtUInt128 bhi = pr.U128();
							out_reply.proof_binding.int_bv_bounds[vi] = {blo, bhi};
						}
					}
					const std::uint32_t dcnt = pr.U32();
					if (!pr.Ok() || dcnt > 256u
					    || static_cast<std::size_t>(dcnt) > pr.Remaining() / 20u)
					{
						error_out = "RSPF BV binding div aux count out of range";
						return false;
					}
					out_reply.proof_binding.div_aux.reserve(dcnt);
					for (std::uint32_t di = 0; di < dcnt; ++di)
					{
						SmtBvDivAuxBinding db;
						db.node_id          = pr.U32();
						db.is_signed        = (pr.U32() != 0u);
						db.width            = pr.U32();
						if (!pr.Ok() || db.width == 0u || db.width > 128u
						    || static_cast<std::size_t>(db.width) * 8u > pr.Remaining())
						{
							error_out = "RSPF BV binding div aux width invalid";
							return false;
						}
						db.uq_sat_vars.resize(db.width);
						db.ur_sat_vars.resize(db.width);
						for (std::uint32_t b = 0; b < db.width; ++b)
							db.uq_sat_vars[b] = pr.U32();
						for (std::uint32_t b = 0; b < db.width; ++b)
							db.ur_sat_vars[b] = pr.U32();
						out_reply.proof_binding.div_aux.push_back(std::move(db));
					}
				}
				else if (bkind == static_cast<std::uint32_t>(SmtProofBindingKind::LiaFarkas))
				{
					out_reply.proof_binding.kind = SmtProofBindingKind::LiaFarkas;
					const std::uint32_t acnt     = pr.U32();
					if (!pr.Ok() || acnt > 1024u
					    || static_cast<std::size_t>(acnt) > pr.Remaining() / 24u)
					{
						error_out = "RSPF LIA binding aux count out of range";
						return false;
					}
					out_reply.proof_binding.lia_aux.reserve(acnt);
					for (std::uint32_t ai = 0; ai < acnt; ++ai)
					{
						SmtLiaAuxBinding ab;
						ab.kind    = pr.U32();
						ab.v0      = pr.U32();
						ab.v1      = pr.U32();
						ab.v2      = pr.U32();
						ab.node_id = pr.U32();
						ab.flag    = pr.U32();
						out_reply.proof_binding.lia_aux.push_back(ab);
					}
					const std::uint32_t docnt = pr.U32();
					if (!pr.Ok() || docnt > 4096u
					    || static_cast<std::size_t>(docnt) > pr.Remaining() / 12u)
					{
						error_out = "RSPF LIA binding disjunction origin count out of range";
						return false;
					}
					out_reply.proof_binding.lia_disj_origins.reserve(docnt);
					for (std::uint32_t di = 0; di < docnt; ++di)
					{
						SmtLiaDisjOrigin dorg;
						dorg.kind = pr.U32();
						dorg.a    = pr.U32();
						dorg.b    = pr.U32();
						out_reply.proof_binding.lia_disj_origins.push_back(dorg);
					}
				}
				else
				{
					error_out = "unknown RSPF proof binding kind";
					return false;
				}
				if (!pr.Ok())
				{
					error_out = "truncated RSPF proof binding payload";
					return false;
				}
			}

			// Decode optional UF/Array/ForallRange lowering wrapper (`PROOF_FLAG_HAS_UF_WRAPPER = 2`).
			if ((pflags & 2u) != 0u)
			{
				SmtUfLoweringWrapper uw;
				const std::uint32_t  sub_qlen = pr.U32();
				if (!pr.Ok() || sub_qlen < kWireHeaderBytes || sub_qlen > 4u * 1024u * 1024u
				    || pr.Remaining() < sub_qlen)
				{
					error_out = "RSPF UF wrapper sub_query length out of bounds";
					return false;
				}
				uw.sub_query_bytes.resize(sub_qlen);
				for (std::uint32_t i = 0; i < sub_qlen; ++i)
					uw.sub_query_bytes[i] = pr.U8();

				const std::uint32_t lv_cnt = pr.U32();
				if (!pr.Ok() || lv_cnt > 16384u
				    || static_cast<std::size_t>(lv_cnt) > pr.Remaining() / 12u)
				{
					error_out = "RSPF UF wrapper lvar count out of range";
					return false;
				}
				uw.lvar_origins.reserve(lv_cnt);
				for (std::uint32_t i = 0; i < lv_cnt; ++i)
				{
					SmtUfOriginRec o;
					o.kind = pr.U32();
					o.a    = pr.U32();
					o.b    = pr.U32();
					uw.lvar_origins.push_back(o);
				}

				const std::uint32_t br_cnt = pr.U32();
				if (!pr.Ok() || br_cnt > 4096u
				    || static_cast<std::size_t>(br_cnt) > pr.Remaining() / 16u)
				{
					error_out = "RSPF UF wrapper base_read count out of range";
					return false;
				}
				uw.base_reads.reserve(br_cnt);
				for (std::uint32_t i = 0; i < br_cnt; ++i)
				{
					SmtUfBaseReadRec br;
					br.arr_var   = pr.U32();
					br.idx_lnode = pr.U32();
					br.idx_lvar  = pr.U32();
					br.val_lvar  = pr.U32();
					uw.base_reads.push_back(br);
				}

				const std::uint32_t ua_cnt = pr.U32();
				if (!pr.Ok() || ua_cnt > 4096u
				    || static_cast<std::size_t>(ua_cnt) > pr.Remaining() / 12u)
				{
					error_out = "RSPF UF wrapper uf_app count out of range";
					return false;
				}
				uw.uf_apps.reserve(ua_cnt);
				for (std::uint32_t i = 0; i < ua_cnt; ++i)
				{
					SmtUfAppRec         ua;
					ua.uf_id              = pr.U32();
					const std::uint32_t ar = pr.U32();
					ua.res_lvar           = pr.U32();
					if (!pr.Ok() || ar > 32u
					    || static_cast<std::size_t>(ar) > pr.Remaining() / 4u)
					{
						error_out = "RSPF UF wrapper uf_app arity invalid";
						return false;
					}
					ua.arg_lvars.resize(ar);
					for (std::uint32_t k = 0; k < ar; ++k)
						ua.arg_lvars[k] = pr.U32();
					uw.uf_apps.push_back(std::move(ua));
				}

				const std::uint32_t ep_cnt = pr.U32();
				if (!pr.Ok() || ep_cnt > 1024u
				    || static_cast<std::size_t>(ep_cnt) > pr.Remaining() / 12u)
				{
					error_out = "RSPF UF wrapper ext_pair count out of range";
					return false;
				}
				uw.ext_pairs.reserve(ep_cnt);
				for (std::uint32_t i = 0; i < ep_cnt; ++i)
				{
					SmtUfExtPairRec ep;
					ep.lhs_orig = pr.U32();
					ep.rhs_orig = pr.U32();
					ep.w_lvar   = pr.U32();
					uw.ext_pairs.push_back(ep);
				}
				if (!pr.Ok())
				{
					error_out = "truncated RSPF UF wrapper payload";
					return false;
				}
				out_reply.uf_wrapper = std::move(uw);
			}

			if (!pr.Ok() || pr.Remaining() != 0u)
			{
				error_out = "RSPF proof section contains unconsumed trailing bytes";
				return false;
			}
		}

		return true;
	}

	bool EvaluateSmtQueryModel(
		const SmtQuery&        query,
		const DecodedSmtModel& model,
		std::string&           error_out
	)
	{
		if (query.Goal() == kInvalidSmtExpr || query.Goal() >= query.Exprs().size())
		{
			error_out = "invalid query goal";
			return false;
		}
		// Validate EVERY supplied model variable against its declared sort, bit width, and bounds!
		for (std::size_t v = 0; v < query.Vars().size(); ++v)
		{
			const SmtVarDecl& decl = query.Vars()[v];
			if (v >= model.vars.size() || !model.vars[v].has_value())
				continue;
			const SmtModelValue& mv = *model.vars[v];
			const SmtSortKind    expected_kind =
				decl.sort < query.Sorts().size()
					? query.Sorts()[decl.sort].kind
					: (decl.is_bool ? SmtSortKind::Bool : SmtSortKind::Int);
			if (mv.kind != expected_kind)
			{
				error_out = "model sort mismatch for variable `" + decl.name + "`";
				return false;
			}
			if (expected_kind == SmtSortKind::BitVec)
			{
				const std::uint32_t expected_w =
					decl.sort < query.Sorts().size() ? query.Sorts()[decl.sort].param0
					                                 : decl.bit_width;
				if (expected_w == 0u || expected_w > 128u || mv.bit_width != expected_w
				    || (mv.bv_val & ~BvMask(expected_w)) != 0u)
				{
					error_out = "model BitVec width/value out of declared sort for `" + decl.name + "`";
					return false;
				}
			}
			else if (expected_kind == SmtSortKind::Int)
			{
				if (VarHasBoundedMin(decl) && mv.int_val < VarMinValue(decl))
				{
					error_out = "model value for `" + decl.name + "` below variable lower bound";
					return false;
				}
				if (VarHasBoundedMax(decl) && mv.int_val > VarMaxValue(decl))
				{
					error_out = "model value for `" + decl.name + "` above variable upper bound";
					return false;
				}
			}
		}

		// Validate EVERY supplied UF model table against its declared arity and result sort/width!
		for (const auto& [uf_id, tbl]: model.ufs)
		{
			if (uf_id >= query.UfDecls().size())
			{
				error_out = "model contains unknown UF declaration id";
				return false;
			}
			const SmtUfDecl& ufd = query.UfDecls()[uf_id];
			if (ufd.result_sort >= query.Sorts().size())
			{
				error_out = "UF declaration has invalid result sort";
				return false;
			}
			const SmtSort& rs = query.Sorts()[ufd.result_sort];
			auto check_uf_res = [&](const SmtModelValue& mv) -> bool
			{
				if (mv.kind != rs.kind)
					return false;
				if (rs.kind == SmtSortKind::BitVec)
				{
					if (rs.param0 == 0u || rs.param0 > 128u || mv.bit_width != rs.param0
					    || (mv.bv_val & ~BvMask(rs.param0)) != 0u)
						return false;
				}
				return true;
			};
			if (!check_uf_res(tbl.default_val))
			{
				error_out = "UF model default value violates declared result sort";
				return false;
			}
			for (const auto& [args, rv]: tbl.entries)
			{
				if (args.size() != ufd.param_sorts.size() || !check_uf_res(rv))
				{
					error_out = "UF model entry violates declared arity or result sort";
					return false;
				}
				for (std::size_t pi = 0; pi < args.size(); ++pi)
				{
					const SmtSortId psid = ufd.param_sorts[pi];
					if (psid < query.Sorts().size()
					    && query.Sorts()[psid].kind == SmtSortKind::BitVec)
					{
						const std::uint32_t pw = query.Sorts()[psid].param0;
						if (pw == 0u || pw > 128u || (args[pi] & ~BvMask(pw)) != 0u)
						{
							error_out = "UF model entry argument exceeds declared BitVec width";
							return false;
						}
					}
				}
			}
		}

		std::vector<EvalVal>                    memo(query.Exprs().size());
		std::vector<std::uint8_t>               memo_state(query.Exprs().size(), 0u);
		std::unordered_map<SmtVarId, SmtInt128> bound_env;
		std::uint64_t                           eval_budget = 65536u;

		for (SmtExprId p: query.Premises())
		{
			EvalVal pv;
			if (!EvalExprRec(
					query, p, model, bound_env, memo, memo_state, true, 0u, eval_budget, pv,
					error_out
				))
				return false;
			if (pv.kind != SmtSortKind::Bool || !pv.b)
			{
				error_out = "model violates a query premise";
				return false;
			}
		}

		EvalVal gv;
		if (!EvalExprRec(
				query, query.Goal(), model, bound_env, memo, memo_state, true, 0u, eval_budget, gv,
				error_out
			))
			return false;
		if (gv.kind != SmtSortKind::Bool || gv.b)
		{
			error_out = "model satisfies goal (not a counterexample)";
			return false;
		}
		return true;
	}

	std::vector<SmtCounterexampleEntry> FormatDecodedSmtModel(
		const SmtQuery&        query,
		const DecodedSmtModel& model
	)
	{
		std::vector<SmtCounterexampleEntry> out;
		out.reserve(query.Vars().size());
		for (std::size_t v = 0; v < query.Vars().size(); ++v)
		{
			if (v >= model.vars.size() || !model.vars[v].has_value())
				continue;
			const SmtVarDecl&    decl = query.Vars()[v];
			const SmtModelValue& mv   = *model.vars[v];
			std::string          val_str;
			switch (mv.kind)
			{
				case SmtSortKind::Bool: val_str = mv.bool_val ? "true" : "false"; break;
				case SmtSortKind::Int: val_str = FormatSmtInt128(mv.int_val); break;
				case SmtSortKind::BitVec: val_str = FormatSmtUInt128(mv.bv_val); break;
				case SmtSortKind::Uninterpreted:
					val_str = "u#" + FormatSmtUInt128(mv.bv_val);
					break;
				case SmtSortKind::Array:
					val_str = "{default=" + FormatSmtUInt128(mv.array_default) + "}";
					break;
			}
			out.push_back(SmtCounterexampleEntry{decl.name, std::move(val_str)});
		}
		return out;
	}

	void RemapFarkasCertificateVarsToQuery(
		KernelFarkasCertificate&     cert,
		std::uint32_t                query_var_count,
		const std::vector<SmtVarId>& canonical_vars,
		const SmtUfLoweringWrapper*  uf_wrapper
	)
	{
		const std::uint32_t canon_n = static_cast<std::uint32_t>(canonical_vars.size());
		std::unordered_map<std::uint32_t, std::uint32_t> aux_remap;
		std::uint32_t                                    next_aux = query_var_count;
		auto map_var = [&](std::uint32_t v) -> std::uint32_t
		{
			if (uf_wrapper)
			{
				if (v < uf_wrapper->lvar_origins.size())
				{
					const SmtUfOriginRec& orig = uf_wrapper->lvar_origins[v];
					if (orig.kind == 1u && orig.a < canon_n)
						return canonical_vars[orig.a];
				}
				auto [it, inserted] = aux_remap.emplace(v, next_aux);
				if (inserted)
					++next_aux;
				return it->second;
			}
			if (v < canon_n)
				return canonical_vars[v];
			return query_var_count + (v - canon_n);
		};
		auto remap_con = [&](KernelLinearConstraint& c)
		{
			for (auto& [vid, coeff]: c.terms)
				vid = map_var(vid);
		};
		for (auto& c: cert.base_constraints)
			remap_con(c);
		for (auto& [lhs, rhs]: cert.disjunctions)
		{
			for (auto& c: lhs)
				remap_con(c);
			for (auto& c: rhs)
				remap_con(c);
		}
		for (auto& n: cert.nodes)
		{
			if (n.kind == KernelProofNode::Kind::IntBoundSplit)
				n.split_var = map_var(n.split_var);
			else if (n.kind == KernelProofNode::Kind::SmallDomainCheck)
				for (auto& [vid, box]: n.small_domain_boxes)
					vid = map_var(vid);
		}
	}
}  // namespace Rhenium
