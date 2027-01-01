#include "TranslationValidator.h"

#if defined(_WIN32)
#ifndef _WIN32_WINNT
#define _WIN32_WINNT 0x0601
#endif
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#ifndef NOGDI
#define NOGDI
#endif
#include <windows.h>
#include <chrono>
#include <random>
#include <thread>
#else
#include <spawn.h>
#include <sys/wait.h>
#include <unistd.h>
#endif

#include <algorithm>
#include <cctype>
#include <cerrno>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <limits>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <sstream>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#if !defined(_WIN32)
extern char** environ;
#endif

namespace Rhenium
{
	namespace
	{
		__extension__ using Int128  = __int128;
		__extension__ using UInt128 = unsigned __int128;

		// =====================================================================
		// Exact 1..128-bit integer helpers
		// =====================================================================

		UInt128 BitMask(std::uint32_t width)
		{
			if (width == 0)
				return 0;
			if (width >= 128)
				return ~UInt128{0};
			return (UInt128{1} << width) - 1;
		}

		UInt128 TruncBits(UInt128 v, std::uint32_t width) { return v & BitMask(width); }

		Int128 SignExtend(UInt128 v, std::uint32_t width)
		{
			v = TruncBits(v, width);
			if (width == 0)
				return 0;
			if (width >= 128)
				return static_cast<Int128>(v);
			const UInt128 sign_bit = UInt128{1} << (width - 1);
			if ((v & sign_bit) == 0)
				return static_cast<Int128>(v);
			return static_cast<Int128>(v | (~BitMask(width)));
		}

		Int128 SignedMin(std::uint32_t width)
		{
			if (width == 0)
				return 0;
			if (width >= 128)
				return static_cast<Int128>(UInt128{1} << 127);
			return -static_cast<Int128>(UInt128{1} << (width - 1));
		}

		Int128 SignedMax(std::uint32_t width)
		{
			if (width == 0)
				return 0;
			if (width >= 128)
				return static_cast<Int128>((UInt128{1} << 127) - 1);
			return static_cast<Int128>((UInt128{1} << (width - 1)) - 1);
		}

		UInt128 UnsignedMax(std::uint32_t width) { return BitMask(width); }

		std::string FormatUInt128(UInt128 v)
		{
			if (v == 0)
				return "0";
			std::string s;
			while (v > 0)
			{
				s.push_back(static_cast<char>('0' + static_cast<unsigned>(v % 10)));
				v /= 10;
			}
			std::reverse(s.begin(), s.end());
			return s;
		}

		std::string FormatInt128(Int128 v)
		{
			if (v < 0)
			{
				const UInt128 mag = ~static_cast<UInt128>(v) + 1;
				return "-" + FormatUInt128(mag);
			}
			return FormatUInt128(static_cast<UInt128>(v));
		}

		bool ParseDecimalUInt128(std::string_view text, UInt128& out)
		{
			if (text.empty())
				return false;
			std::size_t i = 0;
			if (text[0] == '+')
				i = 1;
			if (i == text.size())
				return false;
			UInt128 acc = 0;
			for (; i < text.size(); ++i)
			{
				if (text[i] < '0' || text[i] > '9')
					return false;
				const unsigned d = static_cast<unsigned>(text[i] - '0');
				if (acc > ((~UInt128{0}) - d) / 10)
					return false;
				acc = acc * 10 + d;
			}
			out = acc;
			return true;
		}

		bool ParseDecimalInt128(std::string_view text, Int128& out)
		{
			if (text.empty())
				return false;
			bool        neg = false;
			std::size_t i   = 0;
			if (text[0] == '-')
			{
				neg = true;
				i   = 1;
			}
			else if (text[0] == '+')
				i = 1;
			if (i == text.size())
				return false;
			UInt128 acc = 0;
			for (; i < text.size(); ++i)
			{
				if (text[i] < '0' || text[i] > '9')
					return false;
				const unsigned d = static_cast<unsigned>(text[i] - '0');
				if (acc > ((~UInt128{0}) - d) / 10)
					return false;
				acc = acc * 10 + d;
			}
			out = neg ? static_cast<Int128>(~acc + 1) : static_cast<Int128>(acc);
			return true;
		}

		// =====================================================================
		// Lightweight textual LLVM IR representation & parser
		// =====================================================================

		struct IRType
		{
			enum class Kind : std::uint8_t
			{
				Void,
				Int,
				Ptr,
				Float,
				Other,
			};

			Kind          kind      = Kind::Other;
			std::uint32_t bit_width = 0;
			std::string   raw;

			bool IsInt() const { return kind == Kind::Int && bit_width >= 1 && bit_width <= 128; }
			bool IsBool() const { return kind == Kind::Int && bit_width == 1; }
			bool operator==(const IRType& o) const
			{
				if (kind != o.kind)
					return false;
				if (kind == Kind::Int)
					return bit_width == o.bit_width;
				if (kind == Kind::Void || kind == Kind::Ptr)
					return true;
				return raw == o.raw;
			}
			bool operator!=(const IRType& o) const { return !(*this == o); }
		};

		struct IROperand
		{
			enum class Kind : std::uint8_t
			{
				None,
				Reg,
				IntConst,
				BoolConst,
				Poison,
				Undef,
				Null,
				Label,
				Global,
			};

			Kind        kind      = Kind::None;
			std::string name;
			Int128      int_val   = 0;
			bool        bool_val  = false;
			IRType      type;
		};

		enum class IRInstKind : std::uint8_t
		{
			Alloca,
			GetElementPtr,
			Load,
			Store,
			Add,
			Sub,
			Mul,
			UDiv,
			SDiv,
			URem,
			SRem,
			Shl,
			LShr,
			AShr,
			And,
			Or,
			Xor,
			ICmp,
			Select,
			ZExt,
			SExt,
			Trunc,
			BitCast,
			Freeze,
			Phi,
			BrUncond,
			BrCond,
			Switch,
			Ret,
			Unreachable,
			Call,
			InlineAsmBarrier,
			Other,
		};

		enum class ICmpPred : std::uint8_t
		{
			Eq,
			Ne,
			UGt,
			UGe,
			ULt,
			ULe,
			SGt,
			SGe,
			SLt,
			SLe,
		};

		struct PhiIncoming
		{
			IROperand   value;
			std::string block;
		};

		struct SwitchCase
		{
			Int128      value = 0;
			std::string target;
		};

		struct IRInst
		{
			IRInstKind               kind = IRInstKind::Other;
			std::string              result;  // e.g. "%binary" or "%0"
			IRType                   type;    // result / primary operand type
			IRType                   src_type;
			bool                     nsw                = false;
			bool                     nuw                = false;
			bool                     exact              = false;
			bool                     disjoint           = false;
			bool                     nneg               = false;
			bool                     inbounds           = false;
			bool                     nusw               = false;
			bool                     is_volatile        = false;
			bool                     is_atomic          = false;
			bool                     has_dynamic_alloca = false;
			bool                     switch_parse_failed = false;
			std::uint64_t            align              = 1;
			ICmpPred                 pred               = ICmpPred::Eq;
			std::vector<IROperand>   operands;
			std::vector<PhiIncoming> phi_incomings;
			std::vector<SwitchCase>  switch_cases;
			std::string              target_true;
			std::string              target_false;
			std::string              callee;
			std::string              call_ret_ext_attr;
			std::vector<std::string> call_arg_ext_attrs;
			bool                     has_nobuiltin = false;
			bool                     has_range_md  = false;
			bool                     has_unknown_range_md = false;
			std::string              range_md_id;
			std::vector<std::pair<UInt128, UInt128>> load_ranges;
			std::string              raw_line;
		};

		struct IRBlock
		{
			std::string         name;
			std::vector<IRInst> insts;
		};

		struct IRParam
		{
			IRType      type;
			std::string name;
			std::string ext_attr;  // "", "zeroext", or "signext"
			bool        is_noundef           = false;
			bool        is_nonnull           = false;
			bool        is_inreg             = false;
			bool        is_sret_or_byval     = false;
			bool        has_deref_or_range   = false;
			std::string abi_extra_attrs;
		};

		struct IRFunction
		{
			std::string          name;
			bool                 is_internal        = false;
			bool                 is_variadic        = false;
			std::string          calling_conv;
			IRType               ret_type;
			std::string          ret_ext_attr;  // "", "zeroext", or "signext"
			bool                 ret_noundef        = false;
			bool                 ret_nonnull        = false;
			bool                 ret_has_range      = false;
			Int128               ret_range_lo       = 0;
			Int128               ret_range_hi       = 0;
			std::vector<IRParam> params;
			std::vector<IRBlock> blocks;
			bool                 calls_abort            = false;
			bool                 calls_calloc           = false;
			bool                 calls_nobuiltin_calloc = false;
			bool                 calls_builtin_calloc   = false;
			bool                 has_literal_ret_poison = false;
			bool                 has_unreachable        = false;
			bool                 has_load_range_md      = false;
			std::size_t          ct_barrier_count       = 0;
		};

		struct IRDecl
		{
			std::string              name;
			bool                     has_nobuiltin = false;
			bool                     has_allockind = false;
			std::string              ret_ext_attr;
			std::vector<std::string> param_ext_attrs;
			std::string              raw_line;
		};

		struct IRGlobal
		{
			std::string name;
			bool        is_internal      = false;
			bool        is_external_decl = false;
			std::string raw_line;
		};

		struct RangeMetadataDef
		{
			std::uint32_t                            bit_width = 0;
			std::vector<std::pair<UInt128, UInt128>> pairs;
			bool                                     valid = false;
		};

		struct IRModule
		{
			std::unordered_map<std::string, std::string>      attr_groups;
			std::unordered_map<std::string, IRDecl>           decls;
			std::unordered_map<std::string, IRGlobal>         globals;
			std::unordered_map<std::string, RangeMetadataDef> range_metadata;
			std::vector<IRFunction>                      functions;
			std::unordered_map<std::string, std::size_t> func_index;
			std::size_t                                  unparsed_defines = 0;
		};

		std::string_view Trim(std::string_view s)
		{
			while (!s.empty() && std::isspace(static_cast<unsigned char>(s.front())))
				s.remove_prefix(1);
			while (!s.empty() && std::isspace(static_cast<unsigned char>(s.back())))
				s.remove_suffix(1);
			return s;
		}

		std::string StripComment(std::string_view line)
		{
			bool in_str = false;
			for (std::size_t i = 0; i < line.size(); ++i)
			{
				const char c = line[i];
				if (c == '"' && (i == 0 || line[i - 1] != '\\'))
					in_str = !in_str;
				else if (!in_str && c == ';')
					return std::string(Trim(line.substr(0, i)));
			}
			return std::string(Trim(line));
		}

		// Skip a balanced parenthesized/bracketed/braced group starting at `pos`.
		std::size_t SkipBalanced(std::string_view s, std::size_t pos)
		{
			if (pos >= s.size())
				return pos;
			const char open  = s[pos];
			const char close = open == '(' ? ')' : (open == '[' ? ']' : (open == '{' ? '}' : '\0'));
			if (close == '\0')
				return pos;
			int  depth  = 0;
			bool in_str = false;
			for (std::size_t i = pos; i < s.size(); ++i)
			{
				const char c = s[i];
				if (c == '"' && (i == 0 || s[i - 1] != '\\'))
					in_str = !in_str;
				else if (!in_str)
				{
					if (c == open)
						++depth;
					else if (c == close)
					{
						--depth;
						if (depth == 0)
							return i + 1;
					}
				}
			}
			return s.size();
		}

		// Tokenize a line/fragment while keeping balanced `(...)`, `[...]`, `{...}`, `"..."` intact.
		std::vector<std::string> SplitTopLevel(std::string_view s, char delim)
		{
			std::vector<std::string> out;
			std::size_t              start  = 0;
			int                      parens = 0;
			int                      bracks = 0;
			int                      braces = 0;
			bool                     in_str = false;
			for (std::size_t i = 0; i < s.size(); ++i)
			{
				const char c = s[i];
				if (c == '"' && (i == 0 || s[i - 1] != '\\'))
					in_str = !in_str;
				else if (!in_str)
				{
					if (c == '(')
						++parens;
					else if (c == ')')
						--parens;
					else if (c == '[')
						++bracks;
					else if (c == ']')
						--bracks;
					else if (c == '{')
						++braces;
					else if (c == '}')
						--braces;
					else if (c == delim && parens == 0 && bracks == 0 && braces == 0)
					{
						std::string_view piece = Trim(s.substr(start, i - start));
						if (!piece.empty())
							out.emplace_back(piece);
						start = i + 1;
					}
				}
			}
			std::string_view tail = Trim(s.substr(start));
			if (!tail.empty())
				out.emplace_back(tail);
			return out;
		}

		// Read one whitespace-delimited token (keeping balanced parens/brackets/braces attached
		// when e.g. `range(i32 -500, 501)` or `{ i64, ptr }` or `[4 x i8]` appears).
		std::string ReadToken(std::string_view s, std::size_t& pos)
		{
			while (pos < s.size() && std::isspace(static_cast<unsigned char>(s[pos])))
				++pos;
			if (pos >= s.size())
				return {};
			const std::size_t start = pos;
			if (s[pos] == '{' || s[pos] == '[' || s[pos] == '(')
			{
				pos = SkipBalanced(s, pos);
				return std::string(s.substr(start, pos - start));
			}
			bool in_str = false;
			while (pos < s.size())
			{
				const char c = s[pos];
				if (c == '"' && (pos == start || s[pos - 1] != '\\'))
				{
					in_str = !in_str;
					++pos;
					continue;
				}
				if (!in_str)
				{
					if (std::isspace(static_cast<unsigned char>(c)) || c == ',')
						break;
					if (c == '(' || c == '[' || c == '{')
					{
						pos = SkipBalanced(s, pos);
						continue;
					}
				}
				++pos;
			}
			return std::string(s.substr(start, pos - start));
		}

		IRType ParseType(std::string_view tok)
		{
			tok = Trim(tok);
			IRType t;
			t.raw = std::string(tok);
			if (tok == "void")
			{
				t.kind = IRType::Kind::Void;
				return t;
			}
			if (tok == "ptr" || (!tok.empty() && tok.back() == '*'))
			{
				t.kind = IRType::Kind::Ptr;
				return t;
			}
			if (tok == "half" || tok == "bfloat" || tok == "float" || tok == "double"
			    || tok == "fp128")
			{
				t.kind = IRType::Kind::Float;
				return t;
			}
			if (tok.size() >= 2 && tok[0] == 'i')
			{
				bool          ok = true;
				std::uint32_t w  = 0;
				for (std::size_t i = 1; i < tok.size(); ++i)
				{
					if (tok[i] < '0' || tok[i] > '9')
					{
						ok = false;
						break;
					}
					w = w * 10 + static_cast<std::uint32_t>(tok[i] - '0');
					if (w > 1024)
					{
						ok = false;
						break;
					}
				}
				if (ok && w >= 1 && w <= 128)
				{
					t.kind      = IRType::Kind::Int;
					t.bit_width = w;
					return t;
				}
			}
			t.kind = IRType::Kind::Other;
			return t;
		}

		bool IsReturnOrParamAttr(std::string_view tok)
		{
			if (tok.empty())
				return false;
			if (tok == "noundef" || tok == "signext" || tok == "zeroext" || tok == "inreg"
			    || tok == "noalias" || tok == "nocapture" || tok == "nofree" || tok == "nonnull"
			    || tok == "returned" || tok == "readonly" || tok == "writeonly" || tok == "readnone"
			    || tok == "immarg" || tok == "dead_on_unwind" || tok == "writable"
			    || tok == "swiftself" || tok == "swifterror" || tok == "sret" || tok == "byval"
			    || tok == "dso_local" || tok == "dso_preemptable" || tok == "internal"
			    || tok == "private" || tok == "external" || tok == "weak" || tok == "weak_odr"
			    || tok == "linkonce" || tok == "linkonce_odr" || tok == "available_externally"
			    || tok == "hidden" || tok == "protected" || tok == "default" || tok == "fastcc"
			    || tok == "ccc" || tok == "coldcc" || tok == "local_unnamed_addr"
			    || tok == "unnamed_addr" || tok == "align")
				return true;
			if (tok.rfind("range(", 0) == 0 || tok.rfind("dereferenceable(", 0) == 0
			    || tok.rfind("dereferenceable_or_null(", 0) == 0 || tok.rfind("align(", 0) == 0
			    || tok.rfind("alignstack(", 0) == 0 || tok.rfind("sret(", 0) == 0
			    || tok.rfind("byval(", 0) == 0 || tok.rfind("byref(", 0) == 0
			    || tok.rfind("captures(", 0) == 0 || tok.rfind("nofpclass(", 0) == 0
			    || tok.rfind("memory(", 0) == 0 || tok.rfind("dead_on_return", 0) == 0
			    || tok.rfind("allocsize(", 0) == 0)
				return true;
			return false;
		}

		std::string StripPrefixPercent(std::string_view s)
		{
			if (!s.empty() && s.front() == '%')
				s.remove_prefix(1);
			return std::string(s);
		}

		IROperand ParseOperand(std::string_view tok, const IRType& ty = {})
		{
			tok = Trim(tok);
			while (!tok.empty() && tok.back() == ',')
				tok.remove_suffix(1);
			tok = Trim(tok);
			IROperand op;
			op.type = ty;
			if (tok.empty())
				return op;
			if (tok[0] == '%')
			{
				op.kind = IROperand::Kind::Reg;
				op.name = std::string(tok);
				return op;
			}
			if (tok[0] == '@')
			{
				op.kind = IROperand::Kind::Global;
				op.name = std::string(tok);
				return op;
			}
			if (tok == "true")
			{
				op.kind     = IROperand::Kind::BoolConst;
				op.bool_val = true;
				op.int_val  = 1;
				return op;
			}
			if (tok == "false")
			{
				op.kind     = IROperand::Kind::BoolConst;
				op.bool_val = false;
				op.int_val  = 0;
				return op;
			}
			if (tok == "poison")
			{
				op.kind = IROperand::Kind::Poison;
				return op;
			}
			if (tok == "undef")
			{
				op.kind = IROperand::Kind::Undef;
				return op;
			}
			if (tok == "null" || tok == "zeroinitializer")
			{
				op.kind    = IROperand::Kind::Null;
				op.int_val = 0;
				return op;
			}
			Int128 iv = 0;
			if (ParseDecimalInt128(tok, iv))
			{
				op.kind     = IROperand::Kind::IntConst;
				op.int_val  = iv;
				op.bool_val = (iv != 0);
				return op;
			}
			return op;
		}

		bool LineHasAttrToken(
			std::string_view                                     line,
			std::string_view                                     needle,
			const std::unordered_map<std::string, std::string>& attr_groups
		)
		{
			auto contains_word = [](std::string_view hay, std::string_view word) -> bool
			{
				std::size_t pos = 0;
				while ((pos = hay.find(word, pos)) != std::string_view::npos)
				{
					const bool left_ok =
						pos == 0
						|| (!std::isalnum(static_cast<unsigned char>(hay[pos - 1]))
						    && hay[pos - 1] != '_');
					const std::size_t end = pos + word.size();
					const bool        right_ok =
						end == hay.size()
						|| (!std::isalnum(static_cast<unsigned char>(hay[end])) && hay[end] != '_');
					if (left_ok && right_ok)
						return true;
					pos = end;
				}
				return false;
			};
			if (contains_word(line, needle))
				return true;
			// Also inspect any `#N` attribute group references on the line.
			for (std::size_t i = 0; i < line.size(); ++i)
			{
				if (line[i] == '#' && i + 1 < line.size()
				    && std::isdigit(static_cast<unsigned char>(line[i + 1])))
				{
					std::size_t j = i + 1;
					while (j < line.size() && std::isdigit(static_cast<unsigned char>(line[j])))
						++j;
					const std::string key(line.substr(i, j - i));
					if (const auto it = attr_groups.find(key); it != attr_groups.end())
						if (contains_word(it->second, needle))
							return true;
					i = j;
				}
			}
			return false;
		}

		bool ParseDefineHeader(
			std::string_view line,
			IRFunction&      fn,
			std::uint32_t&   next_anon_reg_out
		)
		{
			const std::size_t at_pos = line.find('@');
			if (at_pos == std::string_view::npos)
				return false;
			const std::size_t lparen = line.find('(', at_pos);
			if (lparen == std::string_view::npos)
				return false;
			const std::size_t rparen = SkipBalanced(line, lparen);
			if (rparen <= lparen + 1)
				return false;

			fn.name = std::string(Trim(line.substr(at_pos, lparen - at_pos)));

			// Prefix before `@name`: linkage + return attributes + return type.
			const std::string_view prefix = Trim(line.substr(0, at_pos));
			std::size_t            pos    = 0;
			std::vector<std::string> toks;
			while (pos < prefix.size())
			{
				std::string tok = ReadToken(prefix, pos);
				if (!tok.empty())
					toks.push_back(std::move(tok));
			}
			// Walk tokens after `define`, preserving linkage, calling conv, and return attributes.
			std::string ret_tok;
			for (std::size_t i = 0; i < toks.size(); ++i)
			{
				const std::string& t = toks[i];
				if (i == 0 && t == "define")
					continue;
				if (t == "internal" || t == "private")
				{
					fn.is_internal = true;
					continue;
				}
				if (t == "fastcc" || t == "coldcc" || t == "ccc" || t == "tailcc"
				    || t == "preserve_mostcc" || t == "preserve_allcc" || t == "swiftcc"
				    || t == "ghccc" || t == "webkit_jscc" || t == "anyregcc")
				{
					fn.calling_conv = t;
					continue;
				}
				if (t == "cc" && i + 1 < toks.size())
				{
					fn.calling_conv = "cc " + toks[++i];
					continue;
				}
				if (t == "align" && i + 1 < toks.size())
				{
					++i;
					continue;
				}
				if (t == "zeroext" || t == "signext")
				{
					fn.ret_ext_attr = t;
					continue;
				}
				if (t == "noundef")
				{
					fn.ret_noundef = true;
					continue;
				}
				if (t == "nonnull")
				{
					fn.ret_nonnull = true;
					continue;
				}
				if (t.rfind("range(", 0) == 0 && t.back() == ')')
				{
					const std::string_view inner =
						Trim(std::string_view(t).substr(6, t.size() - 7));
					const auto parts = SplitTopLevel(inner, ',');
					if (parts.size() == 2)
					{
						std::size_t p0 = 0;
						(void)ReadToken(parts[0], p0);  // iN type
						const std::string lo_s = ReadToken(parts[0], p0);
						const std::string hi_s = std::string(Trim(parts[1]));
						Int128            lo   = 0;
						Int128            hi   = 0;
						if (ParseDecimalInt128(lo_s, lo) && ParseDecimalInt128(hi_s, hi))
						{
							fn.ret_has_range = true;
							fn.ret_range_lo  = lo;
							fn.ret_range_hi  = hi;
						}
					}
					continue;
				}
				if (IsReturnOrParamAttr(t))
					continue;
				if (t == "ptr" && i + 1 < toks.size()
				    && toks[i + 1].rfind("addrspace(", 0) == 0)
				{
					ret_tok = t + " " + toks[++i];
					continue;
				}
				ret_tok = t;
			}
			fn.ret_type = ParseType(ret_tok);

			// Parameters inside `(...)`.
			const std::string_view params_sv =
				Trim(line.substr(lparen + 1, rparen - lparen - 2));
			std::uint32_t anon_idx = 0;
			if (!params_sv.empty())
			{
				for (const std::string& p_str: SplitTopLevel(params_sv, ','))
				{
					if (p_str == "...")
					{
						fn.is_variadic = true;
						continue;
					}
					std::size_t ppos   = 0;
					std::string ty_tok = ReadToken(p_str, ppos);
					if (ty_tok == "ptr")
					{
						const std::size_t saved = ppos;
						std::string       nxt   = ReadToken(p_str, ppos);
						if (nxt.rfind("addrspace(", 0) == 0)
							ty_tok += " " + nxt;
						else
							ppos = saved;
					}
					IRParam param;
					param.type = ParseType(ty_tok);
					while (ppos < p_str.size())
					{
						std::string tok = ReadToken(p_str, ppos);
						if (tok == "zeroext" || tok == "signext")
							param.ext_attr = std::move(tok);
						else if (tok == "noundef")
							param.is_noundef = true;
						else if (tok == "nonnull")
							param.is_nonnull = true;
						else if (tok == "inreg")
							param.is_inreg = true;
						else if (tok == "sret" || tok.rfind("sret(", 0) == 0 || tok == "byval"
						         || tok.rfind("byval(", 0) == 0 || tok.rfind("byref(", 0) == 0)
						{
							param.is_sret_or_byval = true;
							param.abi_extra_attrs += tok + ";";
						}
						else if (tok.rfind("dereferenceable(", 0) == 0
						         || tok.rfind("dereferenceable_or_null(", 0) == 0
						         || tok.rfind("range(", 0) == 0)
							param.has_deref_or_range = true;
						else if (!tok.empty() && tok[0] == '%')
							param.name = std::move(tok);
					}
					if (param.name.empty())
					{
						param.name = "%" + std::to_string(anon_idx);
						if (anon_idx < std::numeric_limits<std::uint32_t>::max())
							++anon_idx;
					}
					else if (param.name.size() > 1
					         && std::isdigit(static_cast<unsigned char>(param.name[1])))
					{
						bool all_digits = true;
						for (std::size_t ci = 1; ci < param.name.size(); ++ci)
							if (!std::isdigit(static_cast<unsigned char>(param.name[ci])))
							{
								all_digits = false;
								break;
							}
						if (all_digits)
						{
							errno = 0;
							char*               endp = nullptr;
							const unsigned long ul =
								std::strtoul(param.name.c_str() + 1, &endp, 10);
							if (errno == 0 && endp && *endp == '\0'
							    && ul < static_cast<unsigned long>(
									   std::numeric_limits<std::uint32_t>::max()))
							{
								const std::uint32_t n = static_cast<std::uint32_t>(ul);
								if (n >= anon_idx)
									anon_idx = n + 1u;
							}
						}
					}
					fn.params.push_back(std::move(param));
				}
			}
			next_anon_reg_out = anon_idx;
			return !fn.name.empty();
		}

		IRInst ParseInstruction(
			std::string_view                                     line,
			const std::unordered_map<std::string, std::string>& attr_groups,
			std::uint32_t&                                       next_anon_reg
		)
		{
			IRInst inst;
			inst.raw_line = std::string(line);

			std::string_view rhs = line;
			// Check for `%res = ...`.
			if (!rhs.empty() && rhs[0] == '%')
			{
				const std::size_t eq = rhs.find('=');
				if (eq != std::string_view::npos)
				{
					inst.result = std::string(Trim(rhs.substr(0, eq)));
					rhs         = Trim(rhs.substr(eq + 1));
					// Sync anonymous register counter if numeric `%N` (checked against wrap).
					if (inst.result.size() >= 2 && std::isdigit(static_cast<unsigned char>(inst.result[1])))
					{
						bool all_digits = true;
						for (std::size_t ci = 1; ci < inst.result.size(); ++ci)
							if (!std::isdigit(static_cast<unsigned char>(inst.result[ci])))
							{
								all_digits = false;
								break;
							}
						if (all_digits)
						{
							errno      = 0;
							char* endp = nullptr;
							const unsigned long ul =
								std::strtoul(inst.result.c_str() + 1, &endp, 10);
							if (errno == 0 && endp && *endp == '\0'
							    && ul < static_cast<unsigned long>(
									   std::numeric_limits<std::uint32_t>::max()))
							{
								const std::uint32_t n = static_cast<std::uint32_t>(ul);
								if (n >= next_anon_reg)
									next_anon_reg = n + 1u;
							}
						}
					}
				}
			}

			std::size_t pos = 0;
			std::string op  = ReadToken(rhs, pos);

			// Handle tail/musttail/notail call.
			if (op == "tail" || op == "musttail" || op == "notail")
				op = ReadToken(rhs, pos);

			auto parse_align_from_parts = [](const std::vector<std::string>& parts,
			                                 std::size_t                     start_idx) -> std::uint64_t
			{
				for (std::size_t i = start_idx; i < parts.size(); ++i)
				{
					std::size_t p = 0;
					while (p < parts[i].size())
					{
						const std::string tok = ReadToken(parts[i], p);
						if (tok == "align")
						{
							const std::string ntok = ReadToken(parts[i], p);
							UInt128           av   = 0;
							if (ParseDecimalUInt128(ntok, av) && av >= 1u && av <= 4096u
							    && (av & (av - 1u)) == 0u)
								return static_cast<std::uint64_t>(av);
						}
					}
				}
				return 1u;
			};

			if (op == "alloca")
			{
				inst.kind = IRInstKind::Alloca;
				inst.type = ParseType(ReadToken(rhs, pos));
				const auto parts = SplitTopLevel(rhs, ',');
				// Detect dynamic / multi-element alloca (`alloca T, iN count`) vs `align N`.
				if (parts.size() >= 2)
				{
					std::size_t       p1  = 0;
					const std::string tok = ReadToken(parts[1], p1);
					if (tok != "align" && tok != "addrspace" && tok.rfind("addrspace(", 0) != 0
					    && !tok.empty() && tok[0] != '!')
					{
						const IRType      cty  = ParseType(tok);
						const std::string cval = ReadToken(parts[1], p1);
						const IROperand   cop  = ParseOperand(cval, cty);
						if (!(cop.kind == IROperand::Kind::IntConst && cop.int_val == 1))
							inst.has_dynamic_alloca = true;
					}
				}
				inst.align = parse_align_from_parts(parts, 1);
				return inst;
			}
			if (op == "getelementptr")
			{
				inst.kind = IRInstKind::GetElementPtr;
				std::string tok = ReadToken(rhs, pos);
				while (tok == "inbounds" || tok == "nuw" || tok == "nusw")
				{
					if (tok == "inbounds")
						inst.inbounds = true;
					else if (tok == "nuw")
						inst.nuw = true;
					else if (tok == "nusw")
						inst.nusw = true;
					tok = ReadToken(rhs, pos);
				}
				inst.src_type = ParseType(tok);
				inst.type     = ParseType("ptr");
				const std::size_t comma = rhs.find(',', pos);
				if (comma != std::string_view::npos)
				{
					const auto parts = SplitTopLevel(Trim(rhs.substr(comma + 1)), ',');
					for (const std::string& p: parts)
					{
						std::size_t pp = 0;
						std::string ty_tok = ReadToken(p, pp);
						while (ty_tok == "inrange")
							ty_tok = ReadToken(p, pp);
						if (ty_tok.empty() || ty_tok[0] == '!')
							break;
						const IRType      pt      = ParseType(ty_tok);
						const std::string val_tok = ReadToken(p, pp);
						inst.operands.push_back(ParseOperand(val_tok, pt));
					}
				}
				return inst;
			}
			if (op == "load")
			{
				inst.kind = IRInstKind::Load;
				std::string t = ReadToken(rhs, pos);
				while (t == "atomic" || t == "volatile")
				{
					if (t == "atomic")
						inst.is_atomic = true;
					if (t == "volatile")
						inst.is_volatile = true;
					t = ReadToken(rhs, pos);
				}
				inst.type = ParseType(t);
				const auto parts = SplitTopLevel(rhs, ',');
				if (parts.size() >= 2)
				{
					std::size_t       p2   = 0;
					const std::string pty  = ReadToken(parts[1], p2);
					const std::string ptok = ReadToken(parts[1], p2);
					inst.operands.push_back(ParseOperand(ptok, ParseType(pty)));
				}
				inst.align = parse_align_from_parts(parts, 2);
				for (std::size_t i = 2; i < parts.size(); ++i)
				{
					std::size_t       mp = 0;
					const std::string t1 = ReadToken(parts[i], mp);
					if (t1 == "!range")
					{
						inst.has_range_md = true;
						const std::string t2 = ReadToken(parts[i], mp);
						if (!t2.empty() && t2[0] == '!')
							inst.range_md_id = t2;
						else
							inst.has_unknown_range_md = true;
					}
				}
				return inst;
			}
			if (op == "store")
			{
				inst.kind = IRInstKind::Store;
				const auto parts = SplitTopLevel(rhs.substr(pos), ',');
				if (parts.size() >= 2)
				{
					std::size_t p0 = 0;
					std::string t0 = ReadToken(parts[0], p0);
					while (t0 == "volatile" || t0 == "atomic")
					{
						if (t0 == "volatile")
							inst.is_volatile = true;
						if (t0 == "atomic")
							inst.is_atomic = true;
						t0 = ReadToken(parts[0], p0);
					}
					inst.type = ParseType(t0);
					const std::string val_tok = ReadToken(parts[0], p0);
					inst.operands.push_back(ParseOperand(val_tok, inst.type));

					std::size_t       p1      = 0;
					const std::string pty     = ReadToken(parts[1], p1);
					const std::string ptr_tok = ReadToken(parts[1], p1);
					inst.operands.push_back(ParseOperand(ptr_tok, ParseType(pty)));
				}
				inst.align = parse_align_from_parts(parts, 2);
				for (std::size_t i = 2; i < parts.size(); ++i)
				{
					std::size_t       mp = 0;
					const std::string t1 = ReadToken(parts[i], mp);
					if (t1 == "!range")
					{
						inst.has_range_md = true;
						const std::string t2 = ReadToken(parts[i], mp);
						if (!t2.empty() && t2[0] == '!')
							inst.range_md_id = t2;
						else
							inst.has_unknown_range_md = true;
					}
				}
				return inst;
			}

			auto parse_binop = [&](IRInstKind k) -> IRInst
			{
				inst.kind = k;
				std::string tok = ReadToken(rhs, pos);
				while (tok == "nsw" || tok == "nuw" || tok == "exact" || tok == "disjoint")
				{
					if (tok == "nsw")
						inst.nsw = true;
					else if (tok == "nuw")
						inst.nuw = true;
					else if (tok == "exact")
						inst.exact = true;
					else if (tok == "disjoint")
						inst.disjoint = true;
					tok = ReadToken(rhs, pos);
				}
				inst.type = ParseType(tok);
				const std::string_view rest = Trim(rhs.substr(pos));
				const auto             args = SplitTopLevel(rest, ',');
				if (args.size() >= 2)
				{
					inst.operands.push_back(ParseOperand(args[0], inst.type));
					// Strip any trailing metadata `!dbg ...` from second operand.
					std::size_t p2 = 0;
					inst.operands.push_back(ParseOperand(ReadToken(args[1], p2), inst.type));
				}
				return inst;
			};

			if (op == "add") return parse_binop(IRInstKind::Add);
			if (op == "sub") return parse_binop(IRInstKind::Sub);
			if (op == "mul") return parse_binop(IRInstKind::Mul);
			if (op == "udiv") return parse_binop(IRInstKind::UDiv);
			if (op == "sdiv") return parse_binop(IRInstKind::SDiv);
			if (op == "urem") return parse_binop(IRInstKind::URem);
			if (op == "srem") return parse_binop(IRInstKind::SRem);
			if (op == "shl") return parse_binop(IRInstKind::Shl);
			if (op == "lshr") return parse_binop(IRInstKind::LShr);
			if (op == "ashr") return parse_binop(IRInstKind::AShr);
			if (op == "and") return parse_binop(IRInstKind::And);
			if (op == "or") return parse_binop(IRInstKind::Or);
			if (op == "xor") return parse_binop(IRInstKind::Xor);

			if (op == "icmp")
			{
				inst.kind = IRInstKind::ICmp;
				const std::string pred = ReadToken(rhs, pos);
				if (pred == "eq") inst.pred = ICmpPred::Eq;
				else if (pred == "ne") inst.pred = ICmpPred::Ne;
				else if (pred == "ugt") inst.pred = ICmpPred::UGt;
				else if (pred == "uge") inst.pred = ICmpPred::UGe;
				else if (pred == "ult") inst.pred = ICmpPred::ULt;
				else if (pred == "ule") inst.pred = ICmpPred::ULe;
				else if (pred == "sgt") inst.pred = ICmpPred::SGt;
				else if (pred == "sge") inst.pred = ICmpPred::SGe;
				else if (pred == "slt") inst.pred = ICmpPred::SLt;
				else if (pred == "sle") inst.pred = ICmpPred::SLe;
				inst.src_type = ParseType(ReadToken(rhs, pos));
				inst.type     = ParseType("i1");
				const auto args = SplitTopLevel(Trim(rhs.substr(pos)), ',');
				if (args.size() >= 2)
				{
					inst.operands.push_back(ParseOperand(args[0], inst.src_type));
					std::size_t p2 = 0;
					inst.operands.push_back(ParseOperand(ReadToken(args[1], p2), inst.src_type));
				}
				return inst;
			}
			if (op == "select")
			{
				inst.kind = IRInstKind::Select;
				const auto parts = SplitTopLevel(Trim(rhs.substr(pos)), ',');
				if (parts.size() >= 3)
				{
					std::size_t p0 = 0;
					const IRType cty = ParseType(ReadToken(parts[0], p0));
					inst.operands.push_back(ParseOperand(ReadToken(parts[0], p0), cty));
					std::size_t p1 = 0;
					inst.type = ParseType(ReadToken(parts[1], p1));
					inst.operands.push_back(ParseOperand(ReadToken(parts[1], p1), inst.type));
					std::size_t p2 = 0;
					const IRType fty = ParseType(ReadToken(parts[2], p2));
					inst.operands.push_back(ParseOperand(ReadToken(parts[2], p2), fty));
				}
				return inst;
			}
			if (op == "zext" || op == "sext" || op == "trunc" || op == "bitcast")
			{
				inst.kind = op == "zext"  ? IRInstKind::ZExt
				          : op == "sext"  ? IRInstKind::SExt
				          : op == "trunc" ? IRInstKind::Trunc
				                          : IRInstKind::BitCast;
				std::string tok = ReadToken(rhs, pos);
				while (tok == "nneg" || tok == "nuw" || tok == "nsw")
				{
					if (tok == "nneg")
						inst.nneg = true;
					else if (tok == "nuw")
						inst.nuw = true;
					else if (tok == "nsw")
						inst.nsw = true;
					tok = ReadToken(rhs, pos);
				}
				inst.src_type = ParseType(tok);
				const std::string val_tok = ReadToken(rhs, pos);
				inst.operands.push_back(ParseOperand(val_tok, inst.src_type));
				const std::string to_kw = ReadToken(rhs, pos);
				if (to_kw == "to")
					inst.type = ParseType(ReadToken(rhs, pos));
				return inst;
			}
			if (op == "freeze")
			{
				inst.kind = IRInstKind::Freeze;
				inst.type = ParseType(ReadToken(rhs, pos));
				inst.operands.push_back(ParseOperand(ReadToken(rhs, pos), inst.type));
				return inst;
			}
			if (op == "phi")
			{
				inst.kind = IRInstKind::Phi;
				inst.type = ParseType(ReadToken(rhs, pos));
				const std::string_view rest = Trim(rhs.substr(pos));
				for (const std::string& item: SplitTopLevel(rest, ','))
				{
					if (item.size() < 2 || item.front() != '[' || item.back() != ']')
						continue;
					const auto pair = SplitTopLevel(Trim(std::string_view(item).substr(1, item.size() - 2)), ',');
					if (pair.size() == 2)
					{
						PhiIncoming inc;
						inc.value = ParseOperand(pair[0], inst.type);
						inc.block = StripPrefixPercent(Trim(pair[1]));
						inst.phi_incomings.push_back(std::move(inc));
					}
				}
				return inst;
			}
			if (op == "br")
			{
				const std::string first = ReadToken(rhs, pos);
				if (first == "label")
				{
					inst.kind        = IRInstKind::BrUncond;
					inst.target_true = StripPrefixPercent(ReadToken(rhs, pos));
					return inst;
				}
				inst.kind = IRInstKind::BrCond;
				const auto parts = SplitTopLevel(Trim(rhs.substr(pos)), ',');
				if (parts.size() >= 3)
				{
					inst.operands.push_back(ParseOperand(parts[0], ParseType(first)));
					std::size_t p1 = 0;
					(void)ReadToken(parts[1], p1);  // "label"
					inst.target_true = StripPrefixPercent(ReadToken(parts[1], p1));
					std::size_t p2 = 0;
					(void)ReadToken(parts[2], p2);  // "label"
					inst.target_false = StripPrefixPercent(ReadToken(parts[2], p2));
				}
				return inst;
			}
			if (op == "switch")
			{
				inst.kind = IRInstKind::Switch;
				const std::size_t lbrack = rhs.find('[');
				const std::size_t rbrack =
					lbrack != std::string_view::npos ? SkipBalanced(rhs, lbrack) : rhs.size();
				const std::string_view head =
					lbrack != std::string_view::npos ? rhs.substr(pos, lbrack - pos) : rhs.substr(pos);
				const auto hparts = SplitTopLevel(head, ',');
				if (hparts.size() >= 2)
				{
					std::size_t p0 = 0;
					inst.type = ParseType(ReadToken(hparts[0], p0));
					inst.operands.push_back(ParseOperand(ReadToken(hparts[0], p0), inst.type));
					std::size_t p1 = 0;
					(void)ReadToken(hparts[1], p1);  // label
					inst.target_false = StripPrefixPercent(ReadToken(hparts[1], p1));
				}
				if (lbrack != std::string_view::npos && rbrack > lbrack + 1)
				{
					const std::string_view body =
						Trim(rhs.substr(lbrack + 1, rbrack - lbrack - 2));
					std::size_t bp = 0;
					while (bp < body.size())
					{
						const std::string cty = ReadToken(body, bp);
						if (cty.empty())
							break;
						std::string cval = ReadToken(body, bp);
						if (!cval.empty() && cval.back() == ',')
							cval.pop_back();
						while (bp < body.size()
						       && (body[bp] == ',' || std::isspace(static_cast<unsigned char>(body[bp]))))
							++bp;
						const std::string lbl_kw = ReadToken(body, bp);
						if (lbl_kw != "label")
						{
							inst.switch_parse_failed = true;
							break;
						}
						const std::string dst = StripPrefixPercent(ReadToken(body, bp));
						const IROperand   cop = ParseOperand(cval, ParseType(cty));
						if (cop.kind == IROperand::Kind::IntConst)
							inst.switch_cases.push_back(SwitchCase{cop.int_val, dst});
						else if (cop.kind == IROperand::Kind::BoolConst)
							inst.switch_cases.push_back(SwitchCase{cop.bool_val ? 1 : 0, dst});
						else
							inst.switch_parse_failed = true;
					}
				}
				return inst;
			}
			if (op == "ret")
			{
				inst.kind = IRInstKind::Ret;
				const std::string t = ReadToken(rhs, pos);
				inst.type           = ParseType(t);
				if (inst.type.kind != IRType::Kind::Void)
				{
					const std::string v = ReadToken(rhs, pos);
					inst.operands.push_back(ParseOperand(v, inst.type));
				}
				return inst;
			}
			if (op == "unreachable")
			{
				inst.kind = IRInstKind::Unreachable;
				return inst;
			}
			if (op == "call")
			{
				inst.kind          = IRInstKind::Call;
				inst.has_nobuiltin = LineHasAttrToken(rhs, "nobuiltin", attr_groups);
				const std::size_t asm_pos = rhs.find("asm sideeffect", pos);
				if (asm_pos != std::string_view::npos)
				{
					// Recognize ONLY Rhenium's exact identity constant-time optimization barrier:
					//   `call iN asm sideeffect "", "=r,0"(iN %x)`
					// Reject any other inline assembly constraint/template!
					const std::size_t lparen = rhs.find('(', asm_pos);
					const std::string_view asm_spec =
						lparen != std::string_view::npos
							? Trim(rhs.substr(asm_pos + 14, lparen - (asm_pos + 14)))
							: std::string_view{};
					if (lparen != std::string_view::npos
					    && (asm_spec == "\"\", \"=r,0\"" || asm_spec == "\"\",\"=r,0\""))
					{
						const std::string_view pre = Trim(rhs.substr(pos, asm_pos - pos));
						std::size_t            pp  = 0;
						std::string            rty;
						while (pp < pre.size())
						{
							std::string t = ReadToken(pre, pp);
							if (t == "zeroext" || t == "signext")
							{
								inst.call_ret_ext_attr = t;
								continue;
							}
							if (t.empty() || IsReturnOrParamAttr(t))
								continue;
							rty = std::move(t);
						}
						inst.type = ParseType(rty);
						const std::size_t rparen = SkipBalanced(rhs, lparen);
						if (rparen > lparen + 1)
						{
							const std::string_view args_sv =
								Trim(rhs.substr(lparen + 1, rparen - lparen - 2));
							for (const std::string& arg_str: SplitTopLevel(args_sv, ','))
							{
								std::size_t  ap  = 0;
								const IRType aty = ParseType(ReadToken(arg_str, ap));
								std::string  val;
								while (ap < arg_str.size())
								{
									std::string t = ReadToken(arg_str, ap);
									if (!t.empty() && !IsReturnOrParamAttr(t))
										val = std::move(t);
								}
								inst.operands.push_back(ParseOperand(val, aty));
							}
						}
						if (inst.type.IsInt() && inst.operands.size() == 1)
						{
							inst.kind = IRInstKind::InlineAsmBarrier;
							return inst;
						}
					}
					inst.kind = IRInstKind::Other;
					return inst;
				}
				const std::size_t at_pos = rhs.find('@', pos);
				if (at_pos != std::string_view::npos)
				{
					const std::size_t lparen = rhs.find('(', at_pos);
					if (lparen != std::string_view::npos)
					{
						inst.callee = std::string(Trim(rhs.substr(at_pos, lparen - at_pos)));
						// Return type is the last non-attr token before `@callee`.
						const std::string_view pre = Trim(rhs.substr(pos, at_pos - pos));
						std::size_t            pp  = 0;
						std::string            rty;
						while (pp < pre.size())
						{
							std::string t = ReadToken(pre, pp);
							if (t == "zeroext" || t == "signext")
							{
								inst.call_ret_ext_attr = t;
								continue;
							}
							if (t.empty() || IsReturnOrParamAttr(t) || t == "fast" || t == "nnan"
							    || t == "ninf" || t == "nsz" || t == "arcp" || t == "contract"
							    || t == "afn" || t == "reassoc")
								continue;
							rty = std::move(t);
						}
						inst.type = ParseType(rty);

						const std::size_t rparen = SkipBalanced(rhs, lparen);
						if (rparen > lparen + 1)
						{
							const std::string_view args_sv =
								Trim(rhs.substr(lparen + 1, rparen - lparen - 2));
							for (const std::string& arg_str: SplitTopLevel(args_sv, ','))
							{
								std::size_t  ap  = 0;
								const IRType aty = ParseType(ReadToken(arg_str, ap));
								std::string  val;
								std::string  aext;
								while (ap < arg_str.size())
								{
									std::string t = ReadToken(arg_str, ap);
									if (t == "zeroext" || t == "signext")
										aext = t;
									else if (!t.empty() && !IsReturnOrParamAttr(t))
										val = std::move(t);
								}
								inst.operands.push_back(ParseOperand(val, aty));
								inst.call_arg_ext_attrs.push_back(std::move(aext));
							}
						}
					}
				}
				return inst;
			}

			inst.kind = IRInstKind::Other;
			return inst;
		}

		IRModule ParseLLVMModule(const std::string& text)
		{
			IRModule            mod;
			std::vector<std::string> lines;
			{
				std::istringstream iss(text);
				std::string        raw;
				while (std::getline(iss, raw))
					lines.push_back(StripComment(raw));
			}

			// Pass 1: collect `attributes #N = { ... }` and `declare ...`.
			for (const std::string& line: lines)
			{
				if (line.rfind("attributes #", 0) == 0)
				{
					const std::size_t eq = line.find('=');
					if (eq != std::string::npos)
					{
						const std::string key(Trim(std::string_view(line).substr(11, eq - 11)));
						mod.attr_groups[key] = std::string(Trim(std::string_view(line).substr(eq + 1)));
					}
				}
			}
			for (const std::string& line: lines)
			{
				if (line.rfind("declare ", 0) == 0)
				{
					const std::size_t at_pos = line.find('@');
					const std::size_t lparen =
						at_pos != std::string::npos ? line.find('(', at_pos) : std::string::npos;
					if (at_pos != std::string::npos && lparen != std::string::npos)
					{
						IRDecl decl;
						decl.name          = std::string(Trim(std::string_view(line).substr(at_pos, lparen - at_pos)));
						decl.raw_line      = line;
						decl.has_nobuiltin = LineHasAttrToken(line, "nobuiltin", mod.attr_groups);
						decl.has_allockind = LineHasAttrToken(line, "allockind", mod.attr_groups);
						{
							const std::string_view pre =
								Trim(std::string_view(line).substr(0, at_pos));
							std::size_t pp = 0;
							while (pp < pre.size())
							{
								std::string tok = ReadToken(pre, pp);
								if (tok == "zeroext" || tok == "signext")
									decl.ret_ext_attr = std::move(tok);
							}
							const std::size_t rparen = SkipBalanced(line, lparen);
							if (rparen > lparen + 1)
							{
								const std::string_view psv =
									Trim(std::string_view(line).substr(lparen + 1, rparen - lparen - 2));
								for (const std::string& ps: SplitTopLevel(psv, ','))
								{
									if (ps == "...")
										continue;
									std::size_t ppos = 0;
									std::string ext;
									while (ppos < ps.size())
									{
										std::string tok = ReadToken(ps, ppos);
										if (tok == "zeroext" || tok == "signext")
											ext = std::move(tok);
									}
									decl.param_ext_attrs.push_back(std::move(ext));
								}
							}
						}
						mod.decls[decl.name] = std::move(decl);
					}
				}
			}

			// Pass 1b: collect module-level global definitions `@name = ...` so exported
			// global initializer / linkage changes cannot evade validation.
			for (const std::string& line: lines)
			{
				if (!line.empty() && line[0] == '@')
				{
					const std::size_t eq = line.find('=');
					if (eq != std::string::npos)
					{
						IRGlobal g;
						g.name     = std::string(Trim(std::string_view(line).substr(0, eq)));
						g.raw_line = line;
						const std::string_view rhs_g = Trim(std::string_view(line).substr(eq + 1));
						g.is_internal = (rhs_g.rfind("internal", 0) == 0
						                 || rhs_g.rfind("private", 0) == 0);
						g.is_external_decl =
							((rhs_g.size() > 8 && rhs_g.rfind("external", 0) == 0
							  && std::isspace(static_cast<unsigned char>(rhs_g[8])))
							 || (rhs_g.size() > 11 && rhs_g.rfind("extern_weak", 0) == 0
							     && std::isspace(static_cast<unsigned char>(rhs_g[11]))));
						if (!g.name.empty())
							mod.globals[g.name] = std::move(g);
					}
				}
			}

			// Pass 1c: collect module-level `!N = !{iW lo, iW hi, ...}` metadata nodes
			// for exact `!range` load validation.
			for (const std::string& line: lines)
			{
				if (line.size() < 6 || line[0] != '!')
					continue;
				const std::size_t eq = line.find('=');
				if (eq == std::string::npos)
					continue;
				const std::string key(Trim(std::string_view(line).substr(0, eq)));
				if (key.size() < 2 || !std::isdigit(static_cast<unsigned char>(key[1])))
					continue;
				const std::string_view rhs_m = Trim(std::string_view(line).substr(eq + 1));
				if (rhs_m.size() < 3 || rhs_m.rfind("!{", 0) != 0 || rhs_m.back() != '}')
					continue;
				const std::string_view inner = Trim(rhs_m.substr(2, rhs_m.size() - 3));
				const auto             elems = SplitTopLevel(inner, ',');
				if (elems.empty() || (elems.size() % 2u) != 0)
					continue;
				RangeMetadataDef def;
				bool             ok = true;
				for (std::size_t i = 0; i < elems.size(); i += 2)
				{
					std::size_t       p0  = 0;
					const IRType      ty0 = ParseType(ReadToken(elems[i], p0));
					const std::string v0s = ReadToken(elems[i], p0);
					std::size_t       p1  = 0;
					const IRType      ty1 = ParseType(ReadToken(elems[i + 1], p1));
					const std::string v1s = ReadToken(elems[i + 1], p1);
					Int128            v0  = 0;
					Int128            v1  = 0;
					if (!ty0.IsInt() || !ty1.IsInt() || ty0.bit_width != ty1.bit_width
					    || ty0.bit_width == 0 || ty0.bit_width > 128
					    || !ParseDecimalInt128(v0s, v0) || !ParseDecimalInt128(v1s, v1))
					{
						ok = false;
						break;
					}
					if (def.bit_width == 0)
						def.bit_width = ty0.bit_width;
					else if (def.bit_width != ty0.bit_width)
					{
						ok = false;
						break;
					}
					const UInt128 lo = TruncBits(static_cast<UInt128>(v0), def.bit_width);
					const UInt128 hi = TruncBits(static_cast<UInt128>(v1), def.bit_width);
					if (lo == hi)
					{
						ok = false;
						break;
					}
					def.pairs.emplace_back(lo, hi);
				}
				if (ok && !def.pairs.empty())
				{
					def.valid                = true;
					mod.range_metadata[key] = std::move(def);
				}
			}

			// Pass 2: parse `define<ws>... { ... }` bodies (supporting tabs as well as spaces!).
			for (std::size_t li = 0; li < lines.size(); ++li)
			{
				const std::string& line = lines[li];
				if (line.size() < 7 || line.rfind("define", 0) != 0
				    || !std::isspace(static_cast<unsigned char>(line[6])))
					continue;
				IRFunction    fn;
				std::uint32_t next_anon_reg = 0;
				if (!ParseDefineHeader(line, fn, next_anon_reg))
				{
					++mod.unparsed_defines;
					continue;
				}
				// Advance until `{` if it wasn't on the header line.
				if (line.find('{') == std::string::npos)
				{
					while (li + 1 < lines.size() && lines[li].find('{') == std::string::npos)
						++li;
				}
				++li;
				for (; li < lines.size(); ++li)
				{
					std::string cur = lines[li];
					if (cur.empty())
						continue;
					if (cur == "}")
						break;
					// Ignore LLVM non-semantic debug records (`#dbg_value`, `#dbg_declare`, ...).
					if (cur.rfind("#dbg_", 0) == 0)
						continue;
					// Basic block label (`entry:` or `4:` or `"foo":`).
					if (cur.back() == ':' && cur.find('=') == std::string::npos
					    && cur.find(' ') == std::string::npos)
					{
						IRBlock blk;
						blk.name = cur.substr(0, cur.size() - 1);
						if (!blk.name.empty() && std::isdigit(static_cast<unsigned char>(blk.name[0])))
						{
							bool all_digits = true;
							for (char c: blk.name)
								if (!std::isdigit(static_cast<unsigned char>(c)))
								{
									all_digits = false;
									break;
								}
							if (all_digits)
							{
								errno      = 0;
								char* endp = nullptr;
								const unsigned long ul =
									std::strtoul(blk.name.c_str(), &endp, 10);
								if (errno == 0 && endp && *endp == '\0'
								    && ul < static_cast<unsigned long>(
										   std::numeric_limits<std::uint32_t>::max()))
								{
									const std::uint32_t n = static_cast<std::uint32_t>(ul);
									if (n >= next_anon_reg)
										next_anon_reg = n + 1u;
								}
							}
						}
						fn.blocks.push_back(std::move(blk));
						continue;
					}
					// Join multi-line `switch ... [ ... ]` into one line.
					if (cur.rfind("switch ", 0) == 0 && cur.find('[') != std::string::npos
					    && cur.find(']') == std::string::npos)
					{
						while (li + 1 < lines.size())
						{
							++li;
							cur += " ";
							cur += lines[li];
							if (lines[li].find(']') != std::string::npos)
								break;
						}
					}
					if (fn.blocks.empty())
					{
						fn.blocks.push_back(IRBlock{std::to_string(next_anon_reg), {}});
						if (next_anon_reg < std::numeric_limits<std::uint32_t>::max())
							++next_anon_reg;
					}
					IRInst inst = ParseInstruction(cur, mod.attr_groups, next_anon_reg);
					if (inst.kind == IRInstKind::Load && inst.has_range_md)
					{
						fn.has_load_range_md = true;
						if (!inst.has_unknown_range_md)
						{
							const auto mit = mod.range_metadata.find(inst.range_md_id);
							if (mit != mod.range_metadata.end() && mit->second.valid
							    && inst.type.IsInt()
							    && mit->second.bit_width == inst.type.bit_width)
								inst.load_ranges = mit->second.pairs;
							else
								inst.has_unknown_range_md = true;
						}
					}
					if (inst.kind == IRInstKind::Call
					    && inst.callee.rfind("@llvm.dbg.", 0) == 0)
						continue;
					if (inst.kind == IRInstKind::Call)
					{
						if (inst.callee == "@abort")
							fn.calls_abort = true;
						if (inst.callee == "@calloc")
						{
							fn.calls_calloc = true;
							const bool decl_nobuiltin =
								mod.decls.count("@calloc") != 0
								&& mod.decls["@calloc"].has_nobuiltin;
							if (inst.has_nobuiltin || decl_nobuiltin)
								fn.calls_nobuiltin_calloc = true;
							else
								fn.calls_builtin_calloc = true;
						}
					}
					if (inst.kind == IRInstKind::Ret && !inst.operands.empty()
					    && (inst.operands[0].kind == IROperand::Kind::Poison
					        || inst.operands[0].kind == IROperand::Kind::Undef))
						fn.has_literal_ret_poison = true;
					if (inst.kind == IRInstKind::Unreachable)
						fn.has_unreachable = true;
					if (inst.kind == IRInstKind::InlineAsmBarrier)
						++fn.ct_barrier_count;
					fn.blocks.back().insts.push_back(std::move(inst));
				}
				const std::size_t idx = mod.functions.size();
				mod.func_index[fn.name] = idx;
				mod.functions.push_back(std::move(fn));
			}
			return mod;
		}

		// =====================================================================
		// Layer 1: Module-wide structural safety-invariant audit
		// =====================================================================

		void AddCodegenError(
			TranslationValidationResult& res,
			std::string                  message,
			std::string                  detail = {}
		)
		{
			res.ok = false;
			res.diagnostics.push_back(
				Diagnostic{
					DiagnosticSeverity::Error,
					DiagnosticPhase::CodeGenerator,
					SourceSpan{},
					std::move(message),
					std::move(detail),
				}
			);
		}

		bool AuditFunctionStructure(
			const IRFunction&            src,
			const IRFunction&            tgt,
			bool                         src_can_have_range_md,
			TranslationValidationResult& res,
			std::string&                 failure_detail,
			bool&                        signature_compatible
		)
		{
			signature_compatible =
				(src.ret_type == tgt.ret_type && src.ret_ext_attr == tgt.ret_ext_attr
				 && src.calling_conv == tgt.calling_conv && src.is_variadic == tgt.is_variadic
				 && src.params.size() == tgt.params.size());
			if (signature_compatible)
			{
				for (std::size_t i = 0; i < src.params.size(); ++i)
				{
					const IRParam& sp = src.params[i];
					const IRParam& tp = tgt.params[i];
					if (sp.type != tp.type || sp.ext_attr != tp.ext_attr
					    || sp.is_inreg != tp.is_inreg
					    || sp.is_sret_or_byval != tp.is_sret_or_byval
					    || sp.abi_extra_attrs != tp.abi_extra_attrs)
					{
						signature_compatible = false;
						break;
					}
					// Reject target strengthening parameter preconditions (introduces new UB!).
					if ((!sp.is_noundef && tp.is_noundef) || (!sp.is_nonnull && tp.is_nonnull)
					    || (!sp.has_deref_or_range && tp.has_deref_or_range))
					{
						failure_detail =
							"optimizer strengthened parameter attribute precondition on `"
							+ src.name + "` parameter `" + sp.name + "`";
						AddCodegenError(
							res,
							"LLVM translation validation failed for `" + src.name + "`",
							failure_detail
						);
						return false;
					}
				}
			}
			if (!src.is_internal && tgt.is_internal)
			{
				failure_detail = "exported function `" + src.name
				               + "` was demoted to internal linkage by optimization";
				AddCodegenError(
					res,
					"LLVM translation validation failed for `" + src.name + "`",
					failure_detail
				);
				return false;
			}
			if (!src.is_internal && !signature_compatible)
			{
				failure_detail = "exported signature mismatch between pre-opt and post-opt IR for `"
				               + src.name + "`";
				AddCodegenError(
					res,
					"LLVM translation validation failed for `" + src.name + "`",
					failure_detail
				);
				return false;
			}
			if (!src.calls_abort && tgt.calls_abort)
			{
				failure_detail = "optimizer introduced a call to `@abort` not present in source IR";
				AddCodegenError(
					res,
					"LLVM translation validation failed for `" + src.name + "`",
					failure_detail
				);
				return false;
			}
			if (src.calls_nobuiltin_calloc && tgt.calls_builtin_calloc)
			{
				failure_detail =
					"optimizer stripped `nobuiltin` from fallible `@calloc` allocation";
				AddCodegenError(
					res,
					"LLVM translation validation failed for `" + src.name + "`",
					failure_detail
				);
				return false;
			}
			if (!src.has_literal_ret_poison && tgt.has_literal_ret_poison)
			{
				failure_detail =
					"optimizer introduced a literal `ret poison`/`ret undef` not present in source IR";
				AddCodegenError(
					res,
					"LLVM translation validation failed for `" + src.name + "`",
					failure_detail
				);
				return false;
			}
			if (!src.has_unreachable && !src.calls_abort && !tgt.blocks.empty()
			    && tgt.blocks[0].insts.size() == 1
			    && tgt.blocks[0].insts[0].kind == IRInstKind::Unreachable)
			{
				failure_detail =
					"optimizer collapsed non-aborting function entry directly to `unreachable`";
				AddCodegenError(
					res,
					"LLVM translation validation failed for `" + src.name + "`",
					failure_detail
				);
				return false;
			}
			if (src.ct_barrier_count > 0 && tgt.ct_barrier_count < src.ct_barrier_count)
			{
				failure_detail =
					"optimizer stripped constant-time `ct_select` inline-asm barrier ("
					+ std::to_string(src.ct_barrier_count) + " -> "
					+ std::to_string(tgt.ct_barrier_count) + ")";
				AddCodegenError(
					res,
					"LLVM translation validation failed for `" + src.name + "`",
					failure_detail
				);
				return false;
			}
			if (!src_can_have_range_md && tgt.has_load_range_md)
			{
				failure_detail =
					"optimizer introduced `!range` metadata on load not reachable from source IR";
				AddCodegenError(
					res,
					"LLVM translation validation failed for `" + src.name + "`",
					failure_detail
				);
				return false;
			}
			return true;
		}

		// =====================================================================
		// Layer 3 (also counterexample cross-checker): Exact bit-width LLVM IR interpreter
		// =====================================================================

		struct ConcreteVal
		{
			UInt128       bits      = 0;
			std::uint32_t width     = 0;
			bool          is_poison = false;
			bool          valid     = false;
		};

		struct ExecOutcome
		{
			enum class Status : std::uint8_t
			{
				Returned,
				ImmediateUB,
				Unsupported,
				StepLimit,
			};

			Status      status = Status::Unsupported;
			ConcreteVal value;
		};

		bool IsSupportedIntrinsic(std::string_view callee)
		{
			return callee.rfind("@llvm.smin.i", 0) == 0 || callee.rfind("@llvm.smax.i", 0) == 0
			    || callee.rfind("@llvm.umin.i", 0) == 0 || callee.rfind("@llvm.umax.i", 0) == 0
			    || callee.rfind("@llvm.abs.i", 0) == 0 || callee.rfind("@llvm.sadd.sat.i", 0) == 0
			    || callee.rfind("@llvm.uadd.sat.i", 0) == 0
			    || callee.rfind("@llvm.ssub.sat.i", 0) == 0
			    || callee.rfind("@llvm.usub.sat.i", 0) == 0 || callee.rfind("@llvm.bswap.i", 0) == 0
			    || callee.rfind("@llvm.ctlz.i", 0) == 0 || callee.rfind("@llvm.cttz.i", 0) == 0
			    || callee.rfind("@llvm.ctpop.i", 0) == 0 || callee.rfind("@llvm.fshl.i", 0) == 0
			    || callee.rfind("@llvm.fshr.i", 0) == 0
			    || callee.rfind("@llvm.bitreverse.i", 0) == 0;
		}

		bool FunctionSupportsInterpreter(const IRFunction& fn)
		{
			if (!fn.ret_type.IsInt() || fn.blocks.empty())
				return false;
			for (const IRParam& p: fn.params)
				if (!p.type.IsInt())
					return false;
			for (const IRBlock& b: fn.blocks)
			{
				for (const IRInst& inst: b.insts)
				{
					switch (inst.kind)
					{
						case IRInstKind::Alloca:
						case IRInstKind::Load:
						case IRInstKind::Store:
							if (!inst.type.IsInt())
								return false;
							break;
						case IRInstKind::Add:
						case IRInstKind::Sub:
						case IRInstKind::Mul:
						case IRInstKind::UDiv:
						case IRInstKind::SDiv:
						case IRInstKind::URem:
						case IRInstKind::SRem:
						case IRInstKind::Shl:
						case IRInstKind::LShr:
						case IRInstKind::AShr:
						case IRInstKind::And:
						case IRInstKind::Or:
						case IRInstKind::Xor:
						case IRInstKind::Select:
						case IRInstKind::Freeze:
						case IRInstKind::Phi:
						case IRInstKind::Switch:
						case IRInstKind::Ret:
							if (!inst.type.IsInt())
								return false;
							break;
						case IRInstKind::ICmp:
						case IRInstKind::ZExt:
						case IRInstKind::SExt:
						case IRInstKind::Trunc:
						case IRInstKind::BitCast:
							if (!inst.type.IsInt() || !inst.src_type.IsInt())
								return false;
							break;
						case IRInstKind::BrUncond:
						case IRInstKind::BrCond:
						case IRInstKind::Unreachable: break;
						case IRInstKind::Call:
							if (!inst.type.IsInt() || !IsSupportedIntrinsic(inst.callee))
								return false;
							break;
						default: return false;
					}
				}
			}
			return true;
		}

		ConcreteVal EvalIntrinsicConcrete(
			std::string_view                callee,
			std::uint32_t                   w,
			const std::vector<ConcreteVal>& args
		)
		{
			ConcreteVal out;
			out.width = w;
			out.valid = true;
			if (callee.rfind("@llvm.smin.i", 0) == 0 && args.size() == 2)
			{
				if (args[0].is_poison || args[1].is_poison)
				{
					out.is_poison = true;
					return out;
				}
				const Int128 a = SignExtend(args[0].bits, w);
				const Int128 b = SignExtend(args[1].bits, w);
				out.bits       = TruncBits(static_cast<UInt128>(a <= b ? a : b), w);
				return out;
			}
			if (callee.rfind("@llvm.smax.i", 0) == 0 && args.size() == 2)
			{
				if (args[0].is_poison || args[1].is_poison)
				{
					out.is_poison = true;
					return out;
				}
				const Int128 a = SignExtend(args[0].bits, w);
				const Int128 b = SignExtend(args[1].bits, w);
				out.bits       = TruncBits(static_cast<UInt128>(a >= b ? a : b), w);
				return out;
			}
			if (callee.rfind("@llvm.umin.i", 0) == 0 && args.size() == 2)
			{
				if (args[0].is_poison || args[1].is_poison)
				{
					out.is_poison = true;
					return out;
				}
				const UInt128 a = TruncBits(args[0].bits, w);
				const UInt128 b = TruncBits(args[1].bits, w);
				out.bits        = a <= b ? a : b;
				return out;
			}
			if (callee.rfind("@llvm.umax.i", 0) == 0 && args.size() == 2)
			{
				if (args[0].is_poison || args[1].is_poison)
				{
					out.is_poison = true;
					return out;
				}
				const UInt128 a = TruncBits(args[0].bits, w);
				const UInt128 b = TruncBits(args[1].bits, w);
				out.bits        = a >= b ? a : b;
				return out;
			}
			if (callee.rfind("@llvm.abs.i", 0) == 0 && args.size() == 2)
			{
				if (args[0].is_poison || args[1].is_poison)
				{
					out.is_poison = true;
					return out;
				}
				const Int128 a = SignExtend(args[0].bits, w);
				if (a == SignedMin(w))
				{
					if ((args[1].bits & 1u) != 0)
						out.is_poison = true;
					else
						out.bits = TruncBits(args[0].bits, w);
					return out;
				}
				out.bits = TruncBits(static_cast<UInt128>(a < 0 ? -a : a), w);
				return out;
			}
			if (callee.rfind("@llvm.uadd.sat.i", 0) == 0 && args.size() == 2)
			{
				if (args[0].is_poison || args[1].is_poison)
				{
					out.is_poison = true;
					return out;
				}
				const UInt128 a = TruncBits(args[0].bits, w);
				const UInt128 b = TruncBits(args[1].bits, w);
				const UInt128 m = UnsignedMax(w);
				out.bits        = (a > m - b) ? m : (a + b);
				return out;
			}
			if (callee.rfind("@llvm.usub.sat.i", 0) == 0 && args.size() == 2)
			{
				if (args[0].is_poison || args[1].is_poison)
				{
					out.is_poison = true;
					return out;
				}
				const UInt128 a = TruncBits(args[0].bits, w);
				const UInt128 b = TruncBits(args[1].bits, w);
				out.bits        = a > b ? (a - b) : 0;
				return out;
			}
			if (callee.rfind("@llvm.sadd.sat.i", 0) == 0 && args.size() == 2)
			{
				if (args[0].is_poison || args[1].is_poison)
				{
					out.is_poison = true;
					return out;
				}
				const Int128 a  = SignExtend(args[0].bits, w);
				const Int128 b  = SignExtend(args[1].bits, w);
				const Int128 lo = SignedMin(w);
				const Int128 hi = SignedMax(w);
				if (b > 0 && a > hi - b)
					out.bits = TruncBits(static_cast<UInt128>(hi), w);
				else if (b < 0 && a < lo - b)
					out.bits = TruncBits(static_cast<UInt128>(lo), w);
				else
					out.bits = TruncBits(static_cast<UInt128>(a + b), w);
				return out;
			}
			if (callee.rfind("@llvm.ssub.sat.i", 0) == 0 && args.size() == 2)
			{
				if (args[0].is_poison || args[1].is_poison)
				{
					out.is_poison = true;
					return out;
				}
				const Int128 a  = SignExtend(args[0].bits, w);
				const Int128 b  = SignExtend(args[1].bits, w);
				const Int128 lo = SignedMin(w);
				const Int128 hi = SignedMax(w);
				if (b < 0 && a > hi + b)
					out.bits = TruncBits(static_cast<UInt128>(hi), w);
				else if (b > 0 && a < lo + b)
					out.bits = TruncBits(static_cast<UInt128>(lo), w);
				else
					out.bits = TruncBits(static_cast<UInt128>(a - b), w);
				return out;
			}
			if (callee.rfind("@llvm.ctpop.i", 0) == 0 && args.size() == 1)
			{
				if (args[0].is_poison)
				{
					out.is_poison = true;
					return out;
				}
				UInt128       v = TruncBits(args[0].bits, w);
				std::uint32_t c = 0;
				while (v != 0)
				{
					c += static_cast<std::uint32_t>(v & 1u);
					v >>= 1;
				}
				out.bits = c;
				return out;
			}
			if (callee.rfind("@llvm.ctlz.i", 0) == 0 && args.size() == 2)
			{
				if (args[0].is_poison || args[1].is_poison)
				{
					out.is_poison = true;
					return out;
				}
				const UInt128 v = TruncBits(args[0].bits, w);
				if (v == 0)
				{
					if ((args[1].bits & 1u) != 0)
						out.is_poison = true;
					else
						out.bits = w;
					return out;
				}
				std::uint32_t lz = 0;
				for (std::uint32_t b = w; b > 0; --b)
				{
					if (((v >> (b - 1)) & 1u) != 0)
						break;
					++lz;
				}
				out.bits = lz;
				return out;
			}
			if (callee.rfind("@llvm.cttz.i", 0) == 0 && args.size() == 2)
			{
				if (args[0].is_poison || args[1].is_poison)
				{
					out.is_poison = true;
					return out;
				}
				const UInt128 v = TruncBits(args[0].bits, w);
				if (v == 0)
				{
					if ((args[1].bits & 1u) != 0)
						out.is_poison = true;
					else
						out.bits = w;
					return out;
				}
				std::uint32_t tz = 0;
				for (std::uint32_t b = 0; b < w; ++b)
				{
					if (((v >> b) & 1u) != 0)
						break;
					++tz;
				}
				out.bits = tz;
				return out;
			}
			if (callee.rfind("@llvm.bswap.i", 0) == 0 && args.size() == 1 && (w % 16 == 0))
			{
				if (args[0].is_poison)
				{
					out.is_poison = true;
					return out;
				}
				const std::uint32_t bytes = w / 8;
				const UInt128       v     = TruncBits(args[0].bits, w);
				UInt128             r     = 0;
				for (std::uint32_t i = 0; i < bytes; ++i)
				{
					const UInt128 byte = (v >> (i * 8)) & 0xffu;
					r |= byte << ((bytes - 1 - i) * 8);
				}
				out.bits = r;
				return out;
			}
			if (callee.rfind("@llvm.bitreverse.i", 0) == 0 && args.size() == 1)
			{
				if (args[0].is_poison)
				{
					out.is_poison = true;
					return out;
				}
				const UInt128 v = TruncBits(args[0].bits, w);
				UInt128       r = 0;
				for (std::uint32_t i = 0; i < w; ++i)
					if (((v >> i) & 1u) != 0)
						r |= UInt128{1} << (w - 1 - i);
				out.bits = r;
				return out;
			}
			if ((callee.rfind("@llvm.fshl.i", 0) == 0 || callee.rfind("@llvm.fshr.i", 0) == 0)
			    && args.size() == 3)
			{
				if (args[0].is_poison || args[1].is_poison || args[2].is_poison)
				{
					out.is_poison = true;
					return out;
				}
				const UInt128       hi = TruncBits(args[0].bits, w);
				const UInt128       lo = TruncBits(args[1].bits, w);
				const std::uint32_t s  = static_cast<std::uint32_t>(TruncBits(args[2].bits, w) % w);
				if (s == 0)
					out.bits = callee.rfind("@llvm.fshl.i", 0) == 0 ? hi : lo;
				else if (callee.rfind("@llvm.fshl.i", 0) == 0)
					out.bits = TruncBits((hi << s) | (lo >> (w - s)), w);
				else
					out.bits = TruncBits((hi << (w - s)) | (lo >> s), w);
				return out;
			}
			out.valid = false;
			return out;
		}

		ExecOutcome ExecuteFunctionConcrete(
			const IRFunction&           fn,
			const std::vector<UInt128>& arg_bits,
			std::size_t                 max_steps
		)
		{
			if (arg_bits.size() != fn.params.size() || fn.blocks.empty())
				return ExecOutcome{ExecOutcome::Status::Unsupported, {}};

			std::unordered_map<std::string, std::size_t> block_map;
			for (std::size_t i = 0; i < fn.blocks.size(); ++i)
				block_map[fn.blocks[i].name] = i;

			std::unordered_map<std::string, ConcreteVal> regs;
			std::unordered_map<std::string, ConcreteVal> slots;
			for (std::size_t i = 0; i < fn.params.size(); ++i)
			{
				const std::uint32_t w = fn.params[i].type.bit_width;
				regs[fn.params[i].name] = ConcreteVal{TruncBits(arg_bits[i], w), w, false, true};
			}

			auto eval_op = [&](const IROperand& op, std::uint32_t fallback_w) -> ConcreteVal
			{
				const std::uint32_t w = op.type.IsInt() ? op.type.bit_width : fallback_w;
				switch (op.kind)
				{
					case IROperand::Kind::Reg:
						if (const auto it = regs.find(op.name); it != regs.end())
							return it->second;
						return ConcreteVal{0, w, false, false};
					case IROperand::Kind::IntConst:
						return ConcreteVal{TruncBits(static_cast<UInt128>(op.int_val), w), w, false, true};
					case IROperand::Kind::BoolConst:
						return ConcreteVal{op.bool_val ? 1u : 0u, 1, false, true};
					case IROperand::Kind::Poison:
						return ConcreteVal{0, w, true, true};
					case IROperand::Kind::Undef:
						// `undef` is nondeterministic, not poison; decline concrete execution
						// rather than falsely treating a defined `select undef, 1, 1` as poison.
						return ConcreteVal{0, w, false, false};
					case IROperand::Kind::Null:
						return ConcreteVal{0, w, false, true};
					default: return ConcreteVal{0, w, false, false};
				}
			};

			std::size_t cur_block  = 0;
			std::string prev_block;
			std::size_t steps      = 0;

			while (true)
			{
				const IRBlock& blk = fn.blocks[cur_block];
				// Evaluate all PHIs simultaneously using values from `prev_block`.
				std::size_t idx = 0;
				std::vector<std::pair<std::string, ConcreteVal>> phi_updates;
				while (idx < blk.insts.size() && blk.insts[idx].kind == IRInstKind::Phi)
				{
					const IRInst& phi = blk.insts[idx];
					bool          found = false;
					for (const PhiIncoming& inc: phi.phi_incomings)
					{
						if (inc.block == prev_block)
						{
							ConcreteVal v = eval_op(inc.value, phi.type.bit_width);
							if (!v.valid)
								return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
							phi_updates.emplace_back(phi.result, v);
							found = true;
							break;
						}
					}
					if (!found)
						return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
					++idx;
				}
				for (auto& [name, val]: phi_updates)
					regs[name] = val;

				bool transitioned = false;
				for (; idx < blk.insts.size(); ++idx)
				{
					if (++steps > max_steps)
						return ExecOutcome{ExecOutcome::Status::StepLimit, {}};
					const IRInst& inst = blk.insts[idx];
					const std::uint32_t w = inst.type.bit_width;

					switch (inst.kind)
					{
						case IRInstKind::Alloca:
							slots[inst.result] = ConcreteVal{0, w, true, true};
							break;
						case IRInstKind::Load:
							{
								if (inst.operands.empty())
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								const auto it = slots.find(inst.operands[0].name);
								if (it == slots.end())
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								ConcreteVal loaded = it->second;
								if (inst.has_range_md)
								{
									if (inst.has_unknown_range_md || inst.load_ranges.empty())
										return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
									if (!loaded.is_poison)
									{
										const UInt128 x = TruncBits(loaded.bits, w);
										bool          in_any = false;
										for (const auto& [lo, hi]: inst.load_ranges)
										{
											if (lo < hi)
												in_any = in_any || (x >= lo && x < hi);
											else
												in_any = in_any || (x >= lo || x < hi);
										}
										if (!in_any)
											loaded.is_poison = true;
									}
								}
								regs[inst.result] = loaded;
								break;
							}
						case IRInstKind::Store:
							{
								if (inst.operands.size() < 2)
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								ConcreteVal v = eval_op(inst.operands[0], w);
								if (!v.valid)
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								if (slots.find(inst.operands[1].name) == slots.end())
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								slots[inst.operands[1].name] = v;
								break;
							}
						case IRInstKind::Add:
						case IRInstKind::Sub:
						case IRInstKind::Mul:
							{
								if (inst.operands.size() < 2)
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								const ConcreteVal a = eval_op(inst.operands[0], w);
								const ConcreteVal b = eval_op(inst.operands[1], w);
								if (!a.valid || !b.valid)
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								ConcreteVal out{0, w, a.is_poison || b.is_poison, true};
								if (!out.is_poison)
								{
									const UInt128 au = TruncBits(a.bits, w);
									const UInt128 bu = TruncBits(b.bits, w);
									const Int128  as = SignExtend(au, w);
									const Int128  bs = SignExtend(bu, w);
									const Int128  lo = SignedMin(w);
									const Int128  hi = SignedMax(w);
									if (inst.kind == IRInstKind::Add)
									{
										out.bits = TruncBits(au + bu, w);
										if (inst.nuw && au > UnsignedMax(w) - bu)
											out.is_poison = true;
										if (inst.nsw
										    && ((bs > 0 && as > hi - bs)
										        || (bs < 0 && as < lo - bs)))
											out.is_poison = true;
									}
									else if (inst.kind == IRInstKind::Sub)
									{
										out.bits = TruncBits(au - bu, w);
										if (inst.nuw && au < bu)
											out.is_poison = true;
										if (inst.nsw
										    && ((bs < 0 && as > hi + bs)
										        || (bs > 0 && as < lo + bs)))
											out.is_poison = true;
									}
									else
									{
										out.bits = TruncBits(au * bu, w);
										if (inst.nuw && bu != 0 && au > UnsignedMax(w) / bu)
											out.is_poison = true;
										if (inst.nsw)
										{
											bool ov = false;
											if (as != 0 && bs != 0)
											{
												if (as == lo && bs == -1)
													ov = true;
												else if (bs == lo && as == -1)
													ov = true;
												else
												{
													const Int128 prod = static_cast<Int128>(
														static_cast<UInt128>(as)
														* static_cast<UInt128>(bs)
													);
													// Check exact 128-bit overflow + width bounds.
													if (prod / bs != as || prod < lo || prod > hi)
														ov = true;
												}
											}
											if (ov)
												out.is_poison = true;
										}
									}
								}
								regs[inst.result] = out;
								break;
							}
						case IRInstKind::UDiv:
						case IRInstKind::URem:
							{
								if (inst.operands.size() < 2)
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								const ConcreteVal a = eval_op(inst.operands[0], w);
								const ConcreteVal b = eval_op(inst.operands[1], w);
								if (!a.valid || !b.valid)
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								if (b.is_poison || TruncBits(b.bits, w) == 0)
									return ExecOutcome{ExecOutcome::Status::ImmediateUB, {}};
								ConcreteVal out{0, w, a.is_poison, true};
								if (!out.is_poison)
								{
									const UInt128 au = TruncBits(a.bits, w);
									const UInt128 bu = TruncBits(b.bits, w);
									if (inst.kind == IRInstKind::UDiv)
									{
										out.bits = au / bu;
										if (inst.exact && (au % bu) != 0)
											out.is_poison = true;
									}
									else
										out.bits = au % bu;
								}
								regs[inst.result] = out;
								break;
							}
						case IRInstKind::SDiv:
						case IRInstKind::SRem:
							{
								if (inst.operands.size() < 2)
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								const ConcreteVal a = eval_op(inst.operands[0], w);
								const ConcreteVal b = eval_op(inst.operands[1], w);
								if (!a.valid || !b.valid)
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								if (b.is_poison)
									return ExecOutcome{ExecOutcome::Status::ImmediateUB, {}};
								const Int128 bs = SignExtend(b.bits, w);
								if (bs == 0)
									return ExecOutcome{ExecOutcome::Status::ImmediateUB, {}};
								if (a.is_poison && bs == -1)
									return ExecOutcome{ExecOutcome::Status::ImmediateUB, {}};
								const Int128 as = SignExtend(a.bits, w);
								if (!a.is_poison && as == SignedMin(w) && bs == -1)
									return ExecOutcome{ExecOutcome::Status::ImmediateUB, {}};
								ConcreteVal out{0, w, a.is_poison, true};
								if (!out.is_poison)
								{
									if (inst.kind == IRInstKind::SDiv)
									{
										out.bits = TruncBits(static_cast<UInt128>(as / bs), w);
										if (inst.exact && (as % bs) != 0)
											out.is_poison = true;
									}
									else
										out.bits = TruncBits(static_cast<UInt128>(as % bs), w);
								}
								regs[inst.result] = out;
								break;
							}
						case IRInstKind::Shl:
						case IRInstKind::LShr:
						case IRInstKind::AShr:
							{
								if (inst.operands.size() < 2)
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								const ConcreteVal a = eval_op(inst.operands[0], w);
								const ConcreteVal b = eval_op(inst.operands[1], w);
								if (!a.valid || !b.valid)
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								ConcreteVal out{0, w, a.is_poison || b.is_poison, true};
								if (!out.is_poison)
								{
									const UInt128 au = TruncBits(a.bits, w);
									const UInt128 bu = TruncBits(b.bits, w);
									if (bu >= w)
									{
										out.is_poison = true;
									}
									else
									{
										const unsigned sh = static_cast<unsigned>(bu);
										if (inst.kind == IRInstKind::Shl)
										{
											out.bits = TruncBits(au << sh, w);
											if (inst.nuw && (out.bits >> sh) != au)
												out.is_poison = true;
											if (inst.nsw
											    && (SignExtend(out.bits, w) >> sh)
											           != SignExtend(au, w))
												out.is_poison = true;
										}
										else if (inst.kind == IRInstKind::LShr)
										{
											out.bits = au >> sh;
											if (inst.exact && TruncBits(out.bits << sh, w) != au)
												out.is_poison = true;
										}
										else
										{
											const Int128 as = SignExtend(au, w);
											// Arithmetic right shift in C++20 is well-defined;
											// compute portable two's-complement floor shift.
											UInt128 shifted = au >> sh;
											if (as < 0 && sh > 0)
												shifted |= BitMask(w) ^ BitMask(w - sh);
											out.bits = TruncBits(shifted, w);
											if (inst.exact && TruncBits(out.bits << sh, w) != au)
												out.is_poison = true;
										}
									}
								}
								regs[inst.result] = out;
								break;
							}
						case IRInstKind::And:
						case IRInstKind::Or:
						case IRInstKind::Xor:
							{
								if (inst.operands.size() < 2)
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								const ConcreteVal a = eval_op(inst.operands[0], w);
								const ConcreteVal b = eval_op(inst.operands[1], w);
								if (!a.valid || !b.valid)
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								ConcreteVal out{0, w, a.is_poison || b.is_poison, true};
								if (!out.is_poison)
								{
									const UInt128 au = TruncBits(a.bits, w);
									const UInt128 bu = TruncBits(b.bits, w);
									if (inst.kind == IRInstKind::And)
										out.bits = au & bu;
									else if (inst.kind == IRInstKind::Or)
									{
										if (inst.disjoint && (au & bu) != 0)
											out.is_poison = true;
										out.bits = au | bu;
									}
									else
										out.bits = au ^ bu;
								}
								regs[inst.result] = out;
								break;
							}
						case IRInstKind::ICmp:
							{
								if (inst.operands.size() < 2)
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								const std::uint32_t sw = inst.src_type.bit_width;
								const ConcreteVal   a  = eval_op(inst.operands[0], sw);
								const ConcreteVal   b  = eval_op(inst.operands[1], sw);
								if (!a.valid || !b.valid)
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								ConcreteVal out{0, 1, a.is_poison || b.is_poison, true};
								if (!out.is_poison)
								{
									const UInt128 au = TruncBits(a.bits, sw);
									const UInt128 bu = TruncBits(b.bits, sw);
									const Int128  as = SignExtend(au, sw);
									const Int128  bs = SignExtend(bu, sw);
									bool          r  = false;
									switch (inst.pred)
									{
										case ICmpPred::Eq: r = (au == bu); break;
										case ICmpPred::Ne: r = (au != bu); break;
										case ICmpPred::UGt: r = (au > bu); break;
										case ICmpPred::UGe: r = (au >= bu); break;
										case ICmpPred::ULt: r = (au < bu); break;
										case ICmpPred::ULe: r = (au <= bu); break;
										case ICmpPred::SGt: r = (as > bs); break;
										case ICmpPred::SGe: r = (as >= bs); break;
										case ICmpPred::SLt: r = (as < bs); break;
										case ICmpPred::SLe: r = (as <= bs); break;
									}
									out.bits = r ? 1u : 0u;
								}
								regs[inst.result] = out;
								break;
							}
						case IRInstKind::Select:
							{
								if (inst.operands.size() < 3)
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								const ConcreteVal c = eval_op(inst.operands[0], 1);
								const ConcreteVal t = eval_op(inst.operands[1], w);
								const ConcreteVal f = eval_op(inst.operands[2], w);
								if (!c.valid || !t.valid || !f.valid)
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								if (c.is_poison)
									regs[inst.result] = ConcreteVal{0, w, true, true};
								else
									regs[inst.result] = (c.bits & 1u) != 0 ? t : f;
								break;
							}
						case IRInstKind::ZExt:
						case IRInstKind::SExt:
						case IRInstKind::Trunc:
						case IRInstKind::BitCast:
							{
								if (inst.operands.empty())
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								const std::uint32_t sw = inst.src_type.bit_width;
								const ConcreteVal   a  = eval_op(inst.operands[0], sw);
								if (!a.valid)
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								ConcreteVal out{0, w, a.is_poison, true};
								if (!out.is_poison)
								{
									const UInt128 au = TruncBits(a.bits, sw);
									if (inst.kind == IRInstKind::ZExt)
									{
										if (inst.nneg && SignExtend(au, sw) < 0)
											out.is_poison = true;
										out.bits = TruncBits(au, w);
									}
									else if (inst.kind == IRInstKind::SExt)
										out.bits = TruncBits(static_cast<UInt128>(SignExtend(au, sw)), w);
									else if (inst.kind == IRInstKind::Trunc)
									{
										out.bits = TruncBits(au, w);
										if (inst.nuw && out.bits != au)
											out.is_poison = true;
										if (inst.nsw && SignExtend(out.bits, w) != SignExtend(au, sw))
											out.is_poison = true;
									}
									else
										out.bits = TruncBits(au, w);
								}
								regs[inst.result] = out;
								break;
							}
						case IRInstKind::Freeze:
							{
								if (inst.operands.empty())
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								ConcreteVal a = eval_op(inst.operands[0], w);
								if (!a.valid)
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								if (a.is_poison)
									a = ConcreteVal{0, w, false, true};
								regs[inst.result] = a;
								break;
							}
						case IRInstKind::Call:
							{
								std::vector<ConcreteVal> cargs;
								cargs.reserve(inst.operands.size());
								for (const IROperand& op: inst.operands)
								{
									ConcreteVal v = eval_op(op, op.type.bit_width);
									if (!v.valid)
										return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
									cargs.push_back(v);
								}
								ConcreteVal rv = EvalIntrinsicConcrete(inst.callee, w, cargs);
								if (!rv.valid)
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								regs[inst.result] = rv;
								break;
							}
						case IRInstKind::BrUncond:
							{
								const auto it = block_map.find(inst.target_true);
								if (it == block_map.end())
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								prev_block   = blk.name;
								cur_block    = it->second;
								transitioned = true;
								break;
							}
						case IRInstKind::BrCond:
							{
								if (inst.operands.empty())
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								const ConcreteVal c = eval_op(inst.operands[0], 1);
								if (!c.valid)
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								if (c.is_poison)
									return ExecOutcome{ExecOutcome::Status::ImmediateUB, {}};
								const std::string& dst =
									(c.bits & 1u) != 0 ? inst.target_true : inst.target_false;
								const auto it = block_map.find(dst);
								if (it == block_map.end())
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								prev_block   = blk.name;
								cur_block    = it->second;
								transitioned = true;
								break;
							}
						case IRInstKind::Switch:
							{
								if (inst.operands.empty())
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								const ConcreteVal v = eval_op(inst.operands[0], w);
								if (!v.valid)
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								if (v.is_poison)
									return ExecOutcome{ExecOutcome::Status::ImmediateUB, {}};
								const UInt128 vu  = TruncBits(v.bits, w);
								std::string   dst = inst.target_false;
								for (const SwitchCase& sc: inst.switch_cases)
								{
									if (TruncBits(static_cast<UInt128>(sc.value), w) == vu)
									{
										dst = sc.target;
										break;
									}
								}
								const auto it = block_map.find(dst);
								if (it == block_map.end())
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								prev_block   = blk.name;
								cur_block    = it->second;
								transitioned = true;
								break;
							}
						case IRInstKind::Ret:
							{
								if (inst.operands.empty())
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								ConcreteVal rv = eval_op(inst.operands[0], w);
								if (!rv.valid)
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								return ExecOutcome{ExecOutcome::Status::Returned, rv};
							}
						case IRInstKind::Unreachable:
							return ExecOutcome{ExecOutcome::Status::ImmediateUB, {}};
						default: return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
					}
					if (transitioned)
						break;
				}
				if (!transitioned)
					return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
			}
		}

		// =====================================================================
		// Layer 2: Formal Alive2 Poison, BitVector & Byte-Memory Refinement
		// Verification via Self-Hosted QF_BV + QF_AUFBV SmtBackend
		// =====================================================================

		struct SymVal
		{
			SmtExprId     val      = kInvalidSmtExpr;  // BV(width), or BV(64) for pointers
			SmtExprId     def      = kInvalidSmtExpr;  // Bool: true iff NOT poison
			std::uint32_t width    = 0;
			bool          is_ptr   = false;
			bool          is_const = false;
			UInt128       const_u  = 0;
		};

		bool ParseArrayIRType(
			std::string_view raw,
			std::uint64_t&   count_out,
			IRType&          elem_out
		)
		{
			raw = Trim(raw);
			if (raw.size() < 5 || raw.front() != '[' || raw.back() != ']')
				return false;
			const std::string_view inner = Trim(raw.substr(1, raw.size() - 2));
			const std::size_t      xpos  = inner.find('x');
			if (xpos == std::string_view::npos)
				return false;
			const std::string_view cnt_sv  = Trim(inner.substr(0, xpos));
			const std::string_view elem_sv = Trim(inner.substr(xpos + 1));
			UInt128                cnt     = 0;
			if (!ParseDecimalUInt128(cnt_sv, cnt) || cnt > 1'000'000)
				return false;
			count_out = static_cast<std::uint64_t>(cnt);
			elem_out  = ParseType(elem_sv);
			return true;
		}

		std::optional<std::uint64_t> ByteSizeOfIRType(const IRType& ty, unsigned depth = 0)
		{
			if (depth > 8)
				return std::nullopt;
			if (ty.kind == IRType::Kind::Int)
			{
				// Only power-of-two byte integer widths have target-independent DataLayout
				// allocation stride (`i24`, `i1`, `i33`, etc. are target-dependent and rejected!).
				if (ty.bit_width == 8 || ty.bit_width == 16 || ty.bit_width == 32
				    || ty.bit_width == 64 || ty.bit_width == 128)
					return static_cast<std::uint64_t>(ty.bit_width) / 8u;
				return std::nullopt;
			}
			if (ty.kind == IRType::Kind::Ptr)
				return 8u;
			if (ty.kind == IRType::Kind::Float)
			{
				if (ty.raw == "half" || ty.raw == "bfloat")
					return 2u;
				if (ty.raw == "float")
					return 4u;
				if (ty.raw == "double")
					return 8u;
				if (ty.raw == "fp128")
					return 16u;
				return std::nullopt;
			}
			std::uint64_t count = 0;
			IRType        elem;
			if (ParseArrayIRType(ty.raw, count, elem))
			{
				const auto esz = ByteSizeOfIRType(elem, depth + 1);
				if (!esz || (*esz > 0 && count > (1ULL << 30) / *esz))
					return std::nullopt;
				return count * *esz;
			}
			return std::nullopt;
		}

		bool ComputeTopologicalOrder(const IRFunction& fn, std::vector<std::size_t>& order)
		{
			const std::size_t n = fn.blocks.size();
			if (n == 0 || n > 64)
				return false;
			std::unordered_map<std::string, std::size_t> bmap;
			for (std::size_t i = 0; i < n; ++i)
				bmap[fn.blocks[i].name] = i;

			std::vector<std::vector<std::size_t>> succs(n);
			for (std::size_t i = 0; i < n; ++i)
			{
				if (fn.blocks[i].insts.empty())
					continue;
				const IRInst& term = fn.blocks[i].insts.back();
				auto          add  = [&](const std::string& name)
				{
					if (const auto it = bmap.find(name); it != bmap.end())
						succs[i].push_back(it->second);
				};
				if (term.kind == IRInstKind::BrUncond)
					add(term.target_true);
				else if (term.kind == IRInstKind::BrCond)
				{
					add(term.target_true);
					add(term.target_false);
				}
				else if (term.kind == IRInstKind::Switch)
				{
					add(term.target_false);
					for (const SwitchCase& sc: term.switch_cases)
						add(sc.target);
				}
			}

			// DFS cycle check + reverse postorder from entry block 0.
			std::vector<std::uint8_t> color(n, 0);
			bool                      has_cycle = false;
			auto                      dfs       = [&](const auto& self, std::size_t u) -> void
			{
				color[u] = 1;
				for (std::size_t v: succs[u])
				{
					if (color[v] == 1)
					{
						has_cycle = true;
						return;
					}
					if (color[v] == 0)
						self(self, v);
				}
				color[u] = 2;
				order.push_back(u);
			};
			dfs(dfs, 0);
			if (has_cycle)
				return false;
			std::reverse(order.begin(), order.end());
			return true;
		}

		struct SymEncodeResult
		{
			bool      ok           = false;
			bool      is_void      = false;
			bool      wrote_mem    = false;
			SmtExprId val          = kInvalidSmtExpr;
			SmtExprId ub_free      = kInvalidSmtExpr;
			SmtExprId ret_def      = kInvalidSmtExpr;
			SmtExprId out_mem      = kInvalidSmtExpr;
			SmtExprId out_def_mem  = kInvalidSmtExpr;
		};

		struct SymBuilder
		{
			SmtQuery&     q;
			std::uint32_t aux_counter         = 0;
			bool          used_uninterp_approx = false;

			SmtExprId And(SmtExprId a, SmtExprId b)
			{
				if (a == b)
					return a;
				const SmtExpr& ea = q.Exprs()[a];
				const SmtExpr& eb = q.Exprs()[b];
				if (ea.kind == SmtExprKind::BoolConst)
					return ea.bool_val ? b : a;
				if (eb.kind == SmtExprKind::BoolConst)
					return eb.bool_val ? a : b;
				return q.Binary(SmtExprKind::And, a, b);
			}

			SmtExprId Or(SmtExprId a, SmtExprId b)
			{
				if (a == b)
					return a;
				const SmtExpr& ea = q.Exprs()[a];
				const SmtExpr& eb = q.Exprs()[b];
				if (ea.kind == SmtExprKind::BoolConst)
					return ea.bool_val ? a : b;
				if (eb.kind == SmtExprKind::BoolConst)
					return eb.bool_val ? b : a;
				return q.Binary(SmtExprKind::Or, a, b);
			}

			SmtExprId Not(SmtExprId a)
			{
				const SmtExpr& ea = q.Exprs()[a];
				if (ea.kind == SmtExprKind::BoolConst)
					return q.BoolConst(!ea.bool_val);
				return q.Unary(SmtExprKind::Not, a);
			}

			SmtExprId BoolIte(SmtExprId cond, SmtExprId tv, SmtExprId fv)
			{
				if (tv == fv)
					return tv;
				const SmtExpr& ec = q.Exprs()[cond];
				if (ec.kind == SmtExprKind::BoolConst)
					return ec.bool_val ? tv : fv;
				return q.Ite(cond, tv, fv);
			}

			SmtExprId ValIte(SmtExprId cond, SmtExprId tv, SmtExprId fv)
			{
				if (tv == fv)
					return tv;
				const SmtExpr& ec = q.Exprs()[cond];
				if (ec.kind == SmtExprKind::BoolConst)
					return ec.bool_val ? tv : fv;
				return q.Ite(cond, tv, fv);
			}

			SmtExprId AsBool(const SymVal& sv)
			{
				if (sv.is_const)
					return q.BoolConst((sv.const_u & 1u) != 0u);
				return q.Binary(SmtExprKind::Eq, sv.val, q.BvConst(1, 1));
			}

			SmtExprId FromBool(SmtExprId b)
			{
				const SmtExpr& eb = q.Exprs()[b];
				if (eb.kind == SmtExprKind::BoolConst)
					return q.BvConst(1, eb.bool_val ? 1u : 0u);
				return q.Ite(b, q.BvConst(1, 1), q.BvConst(1, 0));
			}

			SmtExprId ResizeTo64Signed(const SymVal& sv)
			{
				if (sv.width == 64)
					return sv.val;
				if (sv.width < 64)
					return q.BvResize(SmtExprKind::BvSExt, sv.val, 64);
				return q.BvResize(SmtExprKind::BvTrunc, sv.val, 64);
			}

			SmtExprId ReadBytesLE(
				SmtExprId     mem,
				SmtExprId     addr,
				std::uint32_t bit_width
			)
			{
				if (bit_width == 1)
				{
					const SmtExprId b0 = q.ArraySelect(mem, addr);
					return q.BvResize(SmtExprKind::BvTrunc, b0, 1);
				}
				const std::uint32_t nb = bit_width / 8u;
				SmtExprId           acc = q.ArraySelect(mem, addr);
				for (std::uint32_t b = 1; b < nb; ++b)
				{
					const SmtExprId off = q.Binary(SmtExprKind::BvAdd, addr, q.BvConst(64, b));
					const SmtExprId by  = q.ArraySelect(mem, off);
					acc                 = q.Binary(SmtExprKind::BvConcat, by, acc);
				}
				return acc;
			}

			SmtExprId ReadBytesDef(
				SmtExprId     def_mem,
				SmtExprId     addr,
				std::uint32_t bit_width
			)
			{
				const std::uint32_t nb  = bit_width <= 8 ? 1u : (bit_width / 8u);
				SmtExprId           acc = q.ArraySelect(def_mem, addr);
				for (std::uint32_t b = 1; b < nb; ++b)
				{
					const SmtExprId off = q.Binary(SmtExprKind::BvAdd, addr, q.BvConst(64, b));
					acc                 = And(acc, q.ArraySelect(def_mem, off));
				}
				return acc;
			}

			void WriteBytesLE(
				SmtExprId&    mem,
				SmtExprId&    def_mem,
				SmtExprId     addr,
				const SymVal& val
			)
			{
				if (val.width == 1)
				{
					const SmtExprId b0 = q.BvResize(SmtExprKind::BvZExt, val.val, 8);
					mem                = q.ArrayStore(mem, addr, b0);
					def_mem            = q.ArrayStore(def_mem, addr, val.def);
				}
				else
				{
					const std::uint32_t nb = val.width / 8u;
					for (std::uint32_t b = 0; b < nb; ++b)
					{
						const SmtExprId off =
							b == 0 ? addr : q.Binary(SmtExprKind::BvAdd, addr, q.BvConst(64, b));
						const SmtExprId byte_val =
							nb == 1 ? val.val : q.BvExtract(val.val, b * 8u + 7u, b * 8u);
						mem     = q.ArrayStore(mem, off, byte_val);
						def_mem = q.ArrayStore(def_mem, off, val.def);
					}
				}
			}
		};

		bool FunctionNeedsByteMemory(const IRFunction& fn)
		{
			for (const IRParam& p: fn.params)
				if (p.type.kind == IRType::Kind::Ptr)
					return true;
			std::unordered_set<std::string> scalar_allocas;
			for (const IRBlock& blk: fn.blocks)
				for (const IRInst& inst: blk.insts)
				{
					if (inst.kind == IRInstKind::GetElementPtr)
						return true;
					if (inst.kind == IRInstKind::Alloca)
					{
						if (inst.type.IsInt() && inst.type.bit_width <= 128)
							scalar_allocas.insert(inst.result);
						else
							return true;
					}
					if (inst.kind == IRInstKind::Call
					    && (inst.callee.rfind("@llvm.memset.", 0) == 0
					        || inst.callee.rfind("@llvm.memcpy.", 0) == 0))
						return true;
				}
			// Check whether any scalar alloca escapes or is accessed with a mismatched type.
			for (const IRBlock& blk: fn.blocks)
				for (const IRInst& inst: blk.insts)
				{
					if (inst.kind == IRInstKind::Load && !inst.operands.empty()
					    && scalar_allocas.count(inst.operands[0].name) == 0)
						return true;
					if (inst.kind == IRInstKind::Store && inst.operands.size() >= 2
					    && scalar_allocas.count(inst.operands[1].name) == 0)
						return true;
				}
			return false;
		}

		SymEncodeResult EncodeFunctionSymbolic(
			const IRFunction&          fn,
			const std::vector<SymVal>& param_vals,
			bool                       is_source,
			bool                       use_byte_mem,
			SmtExprId                  init_mem,
			SmtExprId                  init_def_mem,
			SmtExprId                  init_valid_mem,
			SymBuilder&                sb
		)
		{
			const bool is_void = (fn.ret_type.kind == IRType::Kind::Void);
			if (!is_void && (!fn.ret_type.IsInt() || fn.ret_type.bit_width > 128))
				return {};
			if (fn.is_variadic)
				return {};
			for (const IRParam& p: fn.params)
			{
				if (p.is_sret_or_byval)
					return {};
				if (p.type.kind == IRType::Kind::Ptr)
				{
					if (!use_byte_mem)
						return {};
				}
				else if (!p.type.IsInt() || p.type.bit_width > 128)
					return {};
			}

			std::vector<std::size_t> order;
			if (!ComputeTopologicalOrder(fn, order))
				return {};

			const std::size_t                            n_blocks    = fn.blocks.size();
			std::size_t                                  total_insts = 0;
			for (std::size_t bi: order)
				total_insts += fn.blocks[bi].insts.size();
			if (total_insts > 256u)
				return {};
			std::unordered_map<std::string, std::size_t> bmap;
			for (std::size_t i = 0; i < n_blocks; ++i)
				bmap[fn.blocks[i].name] = i;

			// Partition allocas into fast promoted SSA scalar/ptr slots vs byte-addressable stack slots.
			struct PromotedSlotInfo
			{
				std::uint32_t width  = 0;
				bool          is_ptr = false;
			};
			std::unordered_map<std::string, PromotedSlotInfo> alloca_scalar_info;
			std::unordered_map<std::string, std::uint64_t>    alloca_byte_size;
			for (std::size_t bi: order)
				for (const IRInst& inst: fn.blocks[bi].insts)
					if (inst.kind == IRInstKind::Alloca)
					{
						if (inst.has_dynamic_alloca)
							return {};
						if (inst.type.IsInt() && inst.type.bit_width <= 128)
							alloca_scalar_info[inst.result] =
								PromotedSlotInfo{inst.type.bit_width, false};
						else if (inst.type.kind == IRType::Kind::Ptr)
							alloca_scalar_info[inst.result] = PromotedSlotInfo{64u, true};
						if (auto bsz = ByteSizeOfIRType(inst.type); bsz && *bsz <= 4096u)
							alloca_byte_size[inst.result] = *bsz;
						else if (inst.type.IsInt() && inst.type.bit_width <= 128)
							alloca_byte_size[inst.result] = 0u;  // promoted-only scalar
						else
							return {};
					}

			auto type_matches_slot = [](const IRType& ty, const PromotedSlotInfo& slot) -> bool
			{
				if (slot.is_ptr)
					return ty.kind == IRType::Kind::Ptr;
				return ty.IsInt() && ty.bit_width == slot.width;
			};

			// Any alloca whose address is used by GEP, Call, Select, Phi, ICmp, Store-value,
			// or Load/Store of a different type/width must live in byte_mem instead of promoted SSA.
			std::unordered_set<std::string> address_taken;
			for (std::size_t bi: order)
				for (const IRInst& inst: fn.blocks[bi].insts)
				{
					if (inst.kind == IRInstKind::Load && !inst.operands.empty())
					{
						const auto it = alloca_scalar_info.find(inst.operands[0].name);
						if (it != alloca_scalar_info.end()
						    && !type_matches_slot(inst.type, it->second))
							address_taken.insert(inst.operands[0].name);
						continue;
					}
					if (inst.kind == IRInstKind::Store && inst.operands.size() >= 2)
					{
						if (alloca_scalar_info.count(inst.operands[0].name))
							address_taken.insert(inst.operands[0].name);
						const auto it = alloca_scalar_info.find(inst.operands[1].name);
						if (it != alloca_scalar_info.end()
						    && !type_matches_slot(inst.type, it->second))
							address_taken.insert(inst.operands[1].name);
						continue;
					}
					for (const IROperand& op: inst.operands)
						if (op.kind == IROperand::Kind::Reg && alloca_scalar_info.count(op.name))
							address_taken.insert(op.name);
					for (const PhiIncoming& pi: inst.phi_incomings)
						if (pi.value.kind == IROperand::Kind::Reg
						    && alloca_scalar_info.count(pi.value.name))
							address_taken.insert(pi.value.name);
				}

			struct StackSlotSpec
			{
				SmtExprId     base_expr = kInvalidSmtExpr;
				std::uint64_t size      = 0;
			};
			std::vector<std::pair<std::string, PromotedSlotInfo>> promoted_allocas;
			std::unordered_map<std::string, StackSlotSpec>        stack_allocas;
			std::vector<StackSlotSpec>                            stack_list;
			for (std::size_t bi: order)
				for (const IRInst& inst: fn.blocks[bi].insts)
					if (inst.kind == IRInstKind::Alloca)
					{
						const auto sit = alloca_scalar_info.find(inst.result);
						if (sit != alloca_scalar_info.end()
						    && address_taken.count(inst.result) == 0)
							promoted_allocas.emplace_back(inst.result, sit->second);
						else
						{
							const auto    bsz_it = alloca_byte_size.find(inst.result);
							const std::uint64_t sz =
								bsz_it != alloca_byte_size.end() ? bsz_it->second : 0u;
							if (!use_byte_mem || sz == 0u || sz > 16u || stack_list.size() >= 4u)
								return {};
							// Symbolic stack base address: non-null, non-wrapping, aligned,
							// disjoint from every other stack slot and from caller's `init_valid_mem`!
							const SmtVarId  sv   = sb.q.AddBvVar(
								"tv_stk_" + std::to_string(sb.aux_counter++),
								64
							);
							const SmtExprId base = sb.q.Var(sv);
							sb.q.AddPremise(
								sb.q.Binary(SmtExprKind::Ne, base, sb.q.BvConst(64, 0))
							);
							sb.q.AddPremise(sb.q.Binary(
								SmtExprKind::BvULe,
								base,
								sb.q.BvConst(64, ~std::uint64_t{0} - sz)
							));
							if (inst.align > 1u)
								sb.q.AddPremise(sb.q.Binary(
									SmtExprKind::Eq,
									sb.q.Binary(
										SmtExprKind::BvAnd,
										base,
										sb.q.BvConst(64, inst.align - 1u)
									),
									sb.q.BvConst(64, 0)
								));
							for (std::uint64_t b = 0; b < sz; ++b)
							{
								const SmtExprId addr_b =
									b == 0 ? base
									       : sb.q.Binary(
												 SmtExprKind::BvAdd,
												 base,
												 sb.q.BvConst(64, b)
											 );
								sb.q.AddPremise(
									sb.Not(sb.q.ArraySelect(init_valid_mem, addr_b))
								);
							}
							for (const StackSlotSpec& prev: stack_list)
							{
								const SmtExprId end_this = sb.q.Binary(
									SmtExprKind::BvAdd,
									base,
									sb.q.BvConst(64, sz)
								);
								const SmtExprId end_prev = sb.q.Binary(
									SmtExprKind::BvAdd,
									prev.base_expr,
									sb.q.BvConst(64, prev.size)
								);
								sb.q.AddPremise(sb.Or(
									sb.q.Binary(SmtExprKind::BvULe, end_this, prev.base_expr),
									sb.q.Binary(SmtExprKind::BvULe, end_prev, base)
								));
							}
							StackSlotSpec spec{base, sz};
							stack_allocas[inst.result] = spec;
							stack_list.push_back(spec);
						}
					}

			struct IncomingEdge
			{
				std::size_t                             pred = 0;
				SmtExprId                               cond = kInvalidSmtExpr;
				std::unordered_map<std::string, SymVal> local_mem;
				SmtExprId                               byte_mem       = kInvalidSmtExpr;
				SmtExprId                               byte_def_mem   = kInvalidSmtExpr;
				SmtExprId                               byte_valid_mem = kInvalidSmtExpr;
			};
			std::vector<std::vector<IncomingEdge>> incoming(n_blocks);

			std::unordered_map<std::string, SymVal> regs;
			for (std::size_t i = 0; i < fn.params.size(); ++i)
				regs[fn.params[i].name] = param_vals[i];

			const SmtExprId b_true  = sb.q.BoolConst(true);
			const SmtExprId b_false = sb.q.BoolConst(false);

			auto eval_op = [&](const IROperand& op, const IRType& fallback_ty)
				-> std::optional<SymVal>
			{
				const bool is_ptr =
					op.type.kind == IRType::Kind::Ptr
					|| (op.type.kind == IRType::Kind::Other && fallback_ty.kind == IRType::Kind::Ptr);
				const std::uint32_t w =
					is_ptr ? 64u : (op.type.IsInt() ? op.type.bit_width : fallback_ty.bit_width);
				if (w == 0 || w > 128)
					return std::nullopt;
				switch (op.kind)
				{
					case IROperand::Kind::Reg:
						if (const auto it = regs.find(op.name); it != regs.end())
							return it->second;
						return std::nullopt;
					case IROperand::Kind::IntConst:
						{
							const UInt128 u = TruncBits(static_cast<UInt128>(op.int_val), w);
							return SymVal{sb.q.BvConst(w, u), b_true, w, false, true, u};
						}
					case IROperand::Kind::BoolConst:
						{
							const UInt128 u = op.bool_val ? 1u : 0u;
							return SymVal{sb.q.BvConst(1, u), b_true, 1, false, true, u};
						}
					case IROperand::Kind::Poison:
						return SymVal{sb.q.BvConst(w, 0), b_false, w, is_ptr, false, 0};
					case IROperand::Kind::Undef:
						return std::nullopt;
					case IROperand::Kind::Null:
						return SymVal{sb.q.BvConst(w, 0), b_true, w, true, true, 0};
					default: return std::nullopt;
				}
			};

			auto eval_int_op = [&](const IROperand& op, std::uint32_t fallback_w)
				-> std::optional<SymVal>
			{
				IRType ft;
				ft.kind      = IRType::Kind::Int;
				ft.bit_width = fallback_w;
				return eval_op(op, ft);
			};

			auto check_range_valid_and_aligned = [&](SmtExprId& alive_io,
			                                         SmtExprId  valid_mem,
			                                         SmtExprId  addr,
			                                         std::uint64_t nbytes,
			                                         std::uint64_t align)
			{
				if (nbytes == 0u)
					return;
				alive_io = sb.And(
					alive_io,
					sb.q.Binary(SmtExprKind::Ne, addr, sb.q.BvConst(64, 0))
				);
				if (nbytes > 1u)
					alive_io = sb.And(
						alive_io,
						sb.q.Binary(
							SmtExprKind::BvULe,
							addr,
							sb.q.BvConst(64, ~std::uint64_t{0} - (nbytes - 1u))
						)
					);
				if (align > 1u)
					alive_io = sb.And(
						alive_io,
						sb.q.Binary(
							SmtExprKind::Eq,
							sb.q.Binary(SmtExprKind::BvAnd, addr, sb.q.BvConst(64, align - 1u)),
							sb.q.BvConst(64, 0)
						)
					);
				for (std::uint64_t b = 0; b < nbytes; ++b)
				{
					const SmtExprId off =
						b == 0 ? addr
						       : sb.q.Binary(SmtExprKind::BvAdd, addr, sb.q.BvConst(64, b));
					alive_io = sb.And(alive_io, sb.q.ArraySelect(valid_mem, off));
				}
			};

			struct RetSite
			{
				SmtExprId reach        = kInvalidSmtExpr;
				SymVal    ret;
				SmtExprId byte_mem     = kInvalidSmtExpr;
				SmtExprId byte_def_mem = kInvalidSmtExpr;
			};
			std::vector<RetSite> rets;
			bool                 wrote_mem   = false;
			std::uint32_t        byte_writes = 0;

			for (std::size_t bi: order)
			{
				const IRBlock&                          blk   = fn.blocks[bi];
				SmtExprId                               reach = b_false;
				std::unordered_map<std::string, SymVal> local_mem;
				SmtExprId                               byte_mem       = init_mem;
				SmtExprId                               byte_def_mem   = init_def_mem;
				SmtExprId                               byte_valid_mem = init_valid_mem;

				if (bi == 0)
				{
					reach = b_true;
					for (const auto& [aname, ainfo]: promoted_allocas)
						local_mem[aname] = SymVal{
							sb.q.BvConst(ainfo.width, 0),
							b_false,
							ainfo.width,
							ainfo.is_ptr,
							false,
							0,
						};
				}
				else
				{
					const auto& edges = incoming[bi];
					if (edges.empty())
						continue;
					for (const IncomingEdge& e: edges)
						reach = sb.Or(reach, e.cond);
					for (const auto& [aname, ainfo]: promoted_allocas)
					{
						(void)ainfo;
						SymVal merged = edges[0].local_mem.at(aname);
						for (std::size_t ei = 1; ei < edges.size(); ++ei)
						{
							const SymVal& ev = edges[ei].local_mem.at(aname);
							merged.val       = sb.ValIte(edges[ei].cond, ev.val, merged.val);
							merged.def       = sb.BoolIte(edges[ei].cond, ev.def, merged.def);
							merged.is_const  = false;
						}
						local_mem[aname] = merged;
					}
					if (use_byte_mem)
					{
						byte_mem       = edges[0].byte_mem;
						byte_def_mem   = edges[0].byte_def_mem;
						byte_valid_mem = edges[0].byte_valid_mem;
						for (std::size_t ei = 1; ei < edges.size(); ++ei)
						{
							byte_mem     = sb.ValIte(edges[ei].cond, edges[ei].byte_mem, byte_mem);
							byte_def_mem = sb.ValIte(
								edges[ei].cond,
								edges[ei].byte_def_mem,
								byte_def_mem
							);
							byte_valid_mem = sb.ValIte(
								edges[ei].cond,
								edges[ei].byte_valid_mem,
								byte_valid_mem
							);
						}
					}
				}

				SmtExprId alive = reach;

				// Process PHI nodes first.
				std::size_t idx = 0;
				while (idx < blk.insts.size() && blk.insts[idx].kind == IRInstKind::Phi)
				{
					const IRInst& phi = blk.insts[idx++];
					const bool    p_ptr = (phi.type.kind == IRType::Kind::Ptr);
					if (!p_ptr && (!phi.type.IsInt() || phi.type.bit_width > 128))
						return {};
					SymVal merged;
					bool   first = true;
					for (const IncomingEdge& e: incoming[bi])
					{
						const std::string&    pname = fn.blocks[e.pred].name;
						std::optional<SymVal> inc_val;
						for (const PhiIncoming& inc: phi.phi_incomings)
							if (inc.block == pname)
							{
								inc_val = eval_op(inc.value, phi.type);
								break;
							}
						if (!inc_val)
							return {};
						if (first)
						{
							merged = *inc_val;
							first  = false;
						}
						else
						{
							merged.val      = sb.ValIte(e.cond, inc_val->val, merged.val);
							merged.def      = sb.BoolIte(e.cond, inc_val->def, merged.def);
							merged.is_const = false;
						}
					}
					if (first)
						return {};
					regs[phi.result] = merged;
				}

				for (; idx < blk.insts.size(); ++idx)
				{
					const IRInst&       inst = blk.insts[idx];
					const std::uint32_t w    = inst.type.bit_width;
					switch (inst.kind)
					{
						case IRInstKind::Alloca:
							if (auto sit = stack_allocas.find(inst.result);
							    sit != stack_allocas.end())
							{
								const SmtExprId base = sit->second.base_expr;
								const std::uint64_t sz = sit->second.size;
								// Mark newly allocated stack bytes valid AND uninitialized (`def = false`)!
								for (std::uint64_t b = 0; b < sz; ++b)
								{
									const SmtExprId off =
										b == 0 ? base
										       : sb.q.Binary(
													 SmtExprKind::BvAdd,
													 base,
													 sb.q.BvConst(64, b)
												 );
									byte_valid_mem = sb.q.ArrayStore(byte_valid_mem, off, b_true);
									byte_def_mem   = sb.q.ArrayStore(byte_def_mem, off, b_false);
								}
								regs[inst.result] = SymVal{
									base,
									b_true,
									64,
									true,
									false,
									0,
								};
							}
							else
							{
								const bool          is_p = (inst.type.kind == IRType::Kind::Ptr);
								const std::uint32_t aw   = is_p ? 64u : w;
								local_mem[inst.result] =
									SymVal{sb.q.BvConst(aw, 0), b_false, aw, is_p, false, 0};
							}
							break;

						case IRInstKind::GetElementPtr:
							{
								if (!use_byte_mem || inst.operands.size() < 2)
									return {};
								auto base = eval_op(inst.operands[0], ParseType("ptr"));
								if (!base || !base->is_ptr)
									return {};
								SmtExprId addr       = base->val;
								SmtExprId def        = base->def;
								bool      any_nz_off = false;
								SmtExprId total_off  = sb.q.BvConst(64, 0);
								IRType    cur_ty     = inst.src_type;
								for (std::size_t oi = 1; oi < inst.operands.size(); ++oi)
								{
									const auto elem_sz = ByteSizeOfIRType(cur_ty);
									if (!elem_sz)
										return {};
									const std::uint32_t iw =
										inst.operands[oi].type.IsInt()
											? inst.operands[oi].type.bit_width
											: 64u;
									auto idx_v = eval_int_op(inst.operands[oi], iw);
									if (!idx_v)
										return {};
									def = sb.And(def, idx_v->def);
									if (!idx_v->is_const || idx_v->const_u != 0u)
									{
										any_nz_off = true;
										const SmtExprId idx64 = sb.ResizeTo64Signed(*idx_v);
										if (inst.nuw)
										{
											// Index cannot be negative under `nuw`, and mul/add cannot unsigned-wrap.
											if (idx_v->width > 64u)
												def = sb.And(
													def,
													sb.q.Binary(
														SmtExprKind::Eq,
														sb.q.BvResize(
															SmtExprKind::BvZExt,
															idx64,
															idx_v->width
														),
														idx_v->val
													)
												);
											if (*elem_sz > 1u)
												def = sb.And(
													def,
													sb.Not(sb.q.Binary(
														SmtExprKind::BvUMulOvf,
														idx64,
														sb.q.BvConst(64, *elem_sz)
													))
												);
										}
										else if (inst.nusw || inst.inbounds)
										{
											if (idx_v->width > 64u)
												def = sb.And(
													def,
													sb.q.Binary(
														SmtExprKind::Eq,
														sb.q.BvResize(
															SmtExprKind::BvSExt,
															idx64,
															idx_v->width
														),
														idx_v->val
													)
												);
											if (*elem_sz > 1u)
												def = sb.And(
													def,
													sb.Not(sb.q.Binary(
														SmtExprKind::BvSMulOvf,
														idx64,
														sb.q.BvConst(64, *elem_sz)
													))
												);
										}
										const SmtExprId off =
											(*elem_sz == 1u)
												? idx64
												: sb.q.Binary(
													  SmtExprKind::BvMul,
													  idx64,
													  sb.q.BvConst(64, *elem_sz)
												  );
										if (inst.nuw)
											def = sb.And(
												def,
												sb.Not(sb.q.Binary(
													SmtExprKind::BvUAddOvf,
													addr,
													off
												))
											);
										else if (inst.nusw || inst.inbounds)
										{
											// Unsigned base + signed offset must not wrap 64-bit address space.
											const SmtExprId off_neg = sb.q.Binary(
												SmtExprKind::BvSLt,
												off,
												sb.q.BvConst(64, 0)
											);
											const SmtExprId next_a =
												sb.q.Binary(SmtExprKind::BvAdd, addr, off);
											const SmtExprId no_wrap = sb.BoolIte(
												off_neg,
												sb.q.Binary(SmtExprKind::BvULe, next_a, addr),
												sb.q.Binary(SmtExprKind::BvULe, addr, next_a)
											);
											def = sb.And(def, no_wrap);
										}
										total_off = sb.q.Binary(SmtExprKind::BvAdd, total_off, off);
										addr      = sb.q.Binary(SmtExprKind::BvAdd, addr, off);
									}
									if (oi + 1 < inst.operands.size())
									{
										std::uint64_t acnt = 0;
										IRType        inner_ty;
										if (!ParseArrayIRType(cur_ty.raw, acnt, inner_ty))
											return {};
										cur_ty = inner_ty;
									}
								}
								if (inst.inbounds && any_nz_off)
								{
									// `gep inbounds null, nonzero` is poison in LLVM!
									const SmtExprId not_null_off = sb.Or(
										sb.q.Binary(
											SmtExprKind::Ne,
											base->val,
											sb.q.BvConst(64, 0)
										),
										sb.q.Binary(
											SmtExprKind::Eq,
											total_off,
											sb.q.BvConst(64, 0)
										)
									);
									def = sb.And(def, not_null_off);
								}
								regs[inst.result] = SymVal{addr, def, 64, true, false, 0};
								break;
							}

						case IRInstKind::Load:
							{
								if (inst.is_volatile || inst.is_atomic)
									return {};
								const bool load_ptr = (inst.type.kind == IRType::Kind::Ptr);
								if ((!load_ptr && (!inst.type.IsInt() || w > 128))
								    || inst.operands.empty())
									return {};
								auto apply_load_range_smt = [&](SmtExprId val_expr,
								                                SmtExprId def_expr,
								                                std::uint32_t bitw) -> std::optional<SmtExprId>
								{
									if (!inst.has_range_md)
										return def_expr;
									if (inst.has_unknown_range_md || inst.load_ranges.empty()
									    || load_ptr)
										return std::nullopt;
									SmtExprId in_any = sb.q.BoolConst(false);
									for (const auto& [lo, hi]: inst.load_ranges)
									{
										const SmtExprId c_lo = sb.q.BvConst(bitw, lo);
										const SmtExprId c_hi = sb.q.BvConst(bitw, hi);
										const SmtExprId ge =
											sb.Not(sb.q.Binary(SmtExprKind::BvULt, val_expr, c_lo));
										const SmtExprId lt =
											sb.q.Binary(SmtExprKind::BvULt, val_expr, c_hi);
										const SmtExprId pair_ok =
											(lo < hi) ? sb.And(ge, lt) : sb.Or(ge, lt);
										in_any = sb.Or(in_any, pair_ok);
									}
									return sb.And(def_expr, in_any);
								};
								if (const auto it = local_mem.find(inst.operands[0].name);
								    it != local_mem.end())
								{
									SymVal lv = it->second;
									auto   nd = apply_load_range_smt(lv.val, lv.def, lv.width);
									if (!nd)
										return {};
									lv.def            = *nd;
									regs[inst.result] = lv;
									break;
								}
								const std::uint32_t lw = load_ptr ? 64u : w;
								// Reject cross-width / non-byte-sized `i1` memory loads!
								if (!use_byte_mem
								    || !(lw == 8 || lw == 16 || lw == 32 || lw == 64))
									return {};
								auto ptr = eval_op(inst.operands[0], ParseType("ptr"));
								if (!ptr || !ptr->is_ptr)
									return {};
								alive = sb.And(alive, ptr->def);
								check_range_valid_and_aligned(
									alive,
									byte_valid_mem,
									ptr->val,
									lw / 8u,
									inst.align
								);
								const SmtExprId v  = sb.ReadBytesLE(byte_mem, ptr->val, lw);
								const SmtExprId d0 = sb.ReadBytesDef(byte_def_mem, ptr->val, lw);
								auto            d  = apply_load_range_smt(v, d0, lw);
								if (!d)
									return {};
								regs[inst.result] = SymVal{v, *d, lw, load_ptr, false, 0};
								break;
							}

						case IRInstKind::Store:
							{
								if (inst.is_volatile || inst.is_atomic)
									return {};
								const bool store_ptr = (inst.type.kind == IRType::Kind::Ptr);
								if ((!store_ptr && (!inst.type.IsInt() || w > 128))
								    || inst.operands.size() < 2)
									return {};
								auto v = eval_op(inst.operands[0], inst.type);
								if (!v)
									return {};
								if (local_mem.find(inst.operands[1].name) != local_mem.end())
								{
									local_mem[inst.operands[1].name] = *v;
									break;
								}
								const std::uint32_t sw = store_ptr ? 64u : w;
								// Reject non-byte-sized `i1` byte-memory stores!
								if (!use_byte_mem
								    || !(sw == 8 || sw == 16 || sw == 32 || sw == 64))
									return {};
								const std::uint32_t nbytes = sw / 8u;
								byte_writes += nbytes;
								if (byte_writes > 48u)
									return {};
								auto ptr = eval_op(inst.operands[1], ParseType("ptr"));
								if (!ptr || !ptr->is_ptr)
									return {};
								alive = sb.And(alive, ptr->def);
								check_range_valid_and_aligned(
									alive,
									byte_valid_mem,
									ptr->val,
									nbytes,
									inst.align
								);
								sb.WriteBytesLE(byte_mem, byte_def_mem, ptr->val, *v);
								if (stack_allocas.count(inst.operands[1].name) == 0)
									wrote_mem = true;
								break;
							}

						case IRInstKind::Add:
						case IRInstKind::Sub:
						case IRInstKind::Mul:
							{
								if (!inst.type.IsInt() || w > 128 || inst.operands.size() < 2)
									return {};
								auto a = eval_int_op(inst.operands[0], w);
								auto b = eval_int_op(inst.operands[1], w);
								if (!a || !b)
									return {};
								SmtExprId def = sb.And(a->def, b->def);
								SmtExprId val = kInvalidSmtExpr;
								if (inst.kind == IRInstKind::Add)
								{
									val = sb.q.Binary(SmtExprKind::BvAdd, a->val, b->val);
									if (inst.nsw)
										def = sb.And(
											def,
											sb.Not(sb.q.Binary(SmtExprKind::BvSAddOvf, a->val, b->val))
										);
									if (inst.nuw)
										def = sb.And(
											def,
											sb.Not(sb.q.Binary(SmtExprKind::BvUAddOvf, a->val, b->val))
										);
								}
								else if (inst.kind == IRInstKind::Sub)
								{
									val = sb.q.Binary(SmtExprKind::BvSub, a->val, b->val);
									if (inst.nsw)
										def = sb.And(
											def,
											sb.Not(sb.q.Binary(SmtExprKind::BvSSubOvf, a->val, b->val))
										);
									if (inst.nuw)
										def = sb.And(
											def,
											sb.Not(sb.q.Binary(SmtExprKind::BvUSubOvf, a->val, b->val))
										);
								}
								else
								{
									val = sb.q.Binary(SmtExprKind::BvMul, a->val, b->val);
									if (inst.nsw)
										def = sb.And(
											def,
											sb.Not(sb.q.Binary(SmtExprKind::BvSMulOvf, a->val, b->val))
										);
									if (inst.nuw)
										def = sb.And(
											def,
											sb.Not(sb.q.Binary(SmtExprKind::BvUMulOvf, a->val, b->val))
										);
								}
								bool    is_c = false;
								UInt128 cu   = 0;
								if (a->is_const && b->is_const)
								{
									cu = inst.kind == IRInstKind::Add
									       ? TruncBits(a->const_u + b->const_u, w)
									       : (inst.kind == IRInstKind::Sub
									              ? TruncBits(a->const_u - b->const_u, w)
									              : TruncBits(a->const_u * b->const_u, w));
									is_c = true;
									val  = sb.q.BvConst(w, cu);
								}
								regs[inst.result] = SymVal{val, def, w, false, is_c, cu};
								break;
							}

						case IRInstKind::And:
						case IRInstKind::Or:
						case IRInstKind::Xor:
							{
								if (!inst.type.IsInt() || w > 128 || inst.operands.size() < 2)
									return {};
								auto a = eval_int_op(inst.operands[0], w);
								auto b = eval_int_op(inst.operands[1], w);
								if (!a || !b)
									return {};
								SmtExprId def = sb.And(a->def, b->def);
								if (inst.kind == IRInstKind::Or && inst.disjoint)
								{
									const SmtExprId ov =
										sb.q.Binary(SmtExprKind::BvAnd, a->val, b->val);
									def = sb.And(
										def,
										sb.q.Binary(SmtExprKind::Eq, ov, sb.q.BvConst(w, 0))
									);
								}
								const SmtExprKind k =
									inst.kind == IRInstKind::And ? SmtExprKind::BvAnd
									: inst.kind == IRInstKind::Or ? SmtExprKind::BvOr
									                              : SmtExprKind::BvXor;
								SmtExprId val  = sb.q.Binary(k, a->val, b->val);
								bool      is_c = false;
								UInt128   cu   = 0;
								if (a->is_const && b->is_const)
								{
									cu = inst.kind == IRInstKind::And ? (a->const_u & b->const_u)
									   : inst.kind == IRInstKind::Or  ? (a->const_u | b->const_u)
									                                  : (a->const_u ^ b->const_u);
									cu   = TruncBits(cu, w);
									is_c = true;
									val  = sb.q.BvConst(w, cu);
								}
								regs[inst.result] = SymVal{val, def, w, false, is_c, cu};
								break;
							}

						case IRInstKind::Shl:
						case IRInstKind::LShr:
						case IRInstKind::AShr:
							{
								if (!inst.type.IsInt() || w > 128 || inst.operands.size() < 2)
									return {};
								auto a = eval_int_op(inst.operands[0], w);
								auto b = eval_int_op(inst.operands[1], w);
								if (!a || !b)
									return {};
								const SmtExprId in_rng =
									sb.q.Binary(SmtExprKind::BvULt, b->val, sb.q.BvConst(w, w));
								SmtExprId def = sb.And(sb.And(a->def, b->def), in_rng);
								const SmtExprKind k =
									inst.kind == IRInstKind::Shl  ? SmtExprKind::BvShl
									: inst.kind == IRInstKind::LShr ? SmtExprKind::BvLShr
									                                : SmtExprKind::BvAShr;
								const SmtExprId val = sb.q.Binary(k, a->val, b->val);
								if (inst.kind == IRInstKind::Shl)
								{
									if (inst.nsw)
										def = sb.And(
											def,
											sb.q.Binary(
												SmtExprKind::Eq,
												sb.q.Binary(SmtExprKind::BvAShr, val, b->val),
												a->val
											)
										);
									if (inst.nuw)
										def = sb.And(
											def,
											sb.q.Binary(
												SmtExprKind::Eq,
												sb.q.Binary(SmtExprKind::BvLShr, val, b->val),
												a->val
											)
										);
								}
								else if (inst.exact)
								{
									def = sb.And(
										def,
										sb.q.Binary(
											SmtExprKind::Eq,
											sb.q.Binary(SmtExprKind::BvShl, val, b->val),
											a->val
										)
									);
								}
								regs[inst.result] = SymVal{val, def, w, false, false, 0};
								break;
							}

						case IRInstKind::UDiv:
						case IRInstKind::URem:
							{
								if (!inst.type.IsInt() || w > 128 || inst.operands.size() < 2)
									return {};
								auto a = eval_int_op(inst.operands[0], w);
								auto b = eval_int_op(inst.operands[1], w);
								if (!a || !b)
									return {};
								const SmtExprId b_nz =
									sb.q.Binary(SmtExprKind::Ne, b->val, sb.q.BvConst(w, 0));
								alive         = sb.And(alive, sb.And(b->def, b_nz));
								SmtExprId def = a->def;
								if (inst.kind == IRInstKind::UDiv && inst.exact)
								{
									const SmtExprId rem =
										sb.q.Binary(SmtExprKind::BvURem, a->val, b->val);
									def = sb.And(
										def,
										sb.q.Binary(SmtExprKind::Eq, rem, sb.q.BvConst(w, 0))
									);
								}
								const SmtExprId val = sb.q.Binary(
									inst.kind == IRInstKind::UDiv ? SmtExprKind::BvUDiv
									                              : SmtExprKind::BvURem,
									a->val,
									b->val
								);
								regs[inst.result] = SymVal{val, def, w, false, false, 0};
								break;
							}

						case IRInstKind::SDiv:
						case IRInstKind::SRem:
							{
								if (!inst.type.IsInt() || w > 128 || inst.operands.size() < 2)
									return {};
								auto a = eval_int_op(inst.operands[0], w);
								auto b = eval_int_op(inst.operands[1], w);
								if (!a || !b)
									return {};
								const UInt128   smin_u = UInt128{1} << (w - 1u);
								const UInt128   neg1_u = BitMask(w);
								const SmtExprId b_nz =
									sb.q.Binary(SmtExprKind::Ne, b->val, sb.q.BvConst(w, 0));
								const SmtExprId not_min_neg1 = sb.Or(
									sb.q.Binary(SmtExprKind::Ne, a->val, sb.q.BvConst(w, smin_u)),
									sb.q.Binary(SmtExprKind::Ne, b->val, sb.q.BvConst(w, neg1_u))
								);
								const SmtExprId not_poison_neg1 = sb.Or(
									a->def,
									sb.q.Binary(SmtExprKind::Ne, b->val, sb.q.BvConst(w, neg1_u))
								);
								alive = sb.And(
									alive,
									sb.And(
										b->def,
										sb.And(b_nz, sb.And(not_min_neg1, not_poison_neg1))
									)
								);
								SmtExprId def = a->def;
								if (inst.kind == IRInstKind::SDiv && inst.exact)
								{
									const SmtExprId rem =
										sb.q.Binary(SmtExprKind::BvSRem, a->val, b->val);
									def = sb.And(
										def,
										sb.q.Binary(SmtExprKind::Eq, rem, sb.q.BvConst(w, 0))
									);
								}
								const SmtExprId val = sb.q.Binary(
									inst.kind == IRInstKind::SDiv ? SmtExprKind::BvSDiv
									                              : SmtExprKind::BvSRem,
									a->val,
									b->val
								);
								regs[inst.result] = SymVal{val, def, w, false, false, 0};
								break;
							}

						case IRInstKind::ICmp:
							{
								const bool cmp_ptr = (inst.src_type.kind == IRType::Kind::Ptr);
								if (!cmp_ptr
								    && (!inst.src_type.IsInt() || inst.src_type.bit_width > 128))
									return {};
								if (inst.operands.size() < 2)
									return {};
								auto a = eval_op(inst.operands[0], inst.src_type);
								auto b = eval_op(inst.operands[1], inst.src_type);
								if (!a || !b)
									return {};
								const SmtExprId def = sb.And(a->def, b->def);
								SmtExprId       cmp = b_false;
								switch (inst.pred)
								{
									case ICmpPred::Eq:
										cmp = sb.q.Binary(SmtExprKind::Eq, a->val, b->val);
										break;
									case ICmpPred::Ne:
										cmp = sb.q.Binary(SmtExprKind::Ne, a->val, b->val);
										break;
									case ICmpPred::ULt:
										cmp = sb.q.Binary(SmtExprKind::BvULt, a->val, b->val);
										break;
									case ICmpPred::ULe:
										cmp = sb.q.Binary(SmtExprKind::BvULe, a->val, b->val);
										break;
									case ICmpPred::UGt:
										cmp = sb.q.Binary(SmtExprKind::BvULt, b->val, a->val);
										break;
									case ICmpPred::UGe:
										cmp = sb.q.Binary(SmtExprKind::BvULe, b->val, a->val);
										break;
									case ICmpPred::SLt:
										cmp = sb.q.Binary(SmtExprKind::BvSLt, a->val, b->val);
										break;
									case ICmpPred::SLe:
										cmp = sb.q.Binary(SmtExprKind::BvSLe, a->val, b->val);
										break;
									case ICmpPred::SGt:
										cmp = sb.q.Binary(SmtExprKind::BvSLt, b->val, a->val);
										break;
									case ICmpPred::SGe:
										cmp = sb.q.Binary(SmtExprKind::BvSLe, b->val, a->val);
										break;
								}
								regs[inst.result] =
									SymVal{sb.FromBool(cmp), def, 1, false, false, 0};
								break;
							}

						case IRInstKind::Select:
							{
								const bool sel_ptr = (inst.type.kind == IRType::Kind::Ptr);
								if (!sel_ptr && (!inst.type.IsInt() || w > 128))
									return {};
								if (inst.operands.size() < 3)
									return {};
								auto c = eval_int_op(inst.operands[0], 1);
								auto t = eval_op(inst.operands[1], inst.type);
								auto f = eval_op(inst.operands[2], inst.type);
								if (!c || !t || !f)
									return {};
								const SmtExprId cb  = sb.AsBool(*c);
								const SmtExprId def = sb.And(c->def, sb.BoolIte(cb, t->def, f->def));
								const SmtExprId val = sb.ValIte(cb, t->val, f->val);
								regs[inst.result] =
									SymVal{val, def, sel_ptr ? 64u : w, sel_ptr, false, 0};
								break;
							}

						case IRInstKind::SExt:
						case IRInstKind::ZExt:
						case IRInstKind::Trunc:
						case IRInstKind::BitCast:
							{
								if (!inst.type.IsInt() || w > 128 || !inst.src_type.IsInt()
								    || inst.src_type.bit_width > 128 || inst.operands.empty())
									return {};
								const std::uint32_t sw = inst.src_type.bit_width;
								auto                a  = eval_int_op(inst.operands[0], sw);
								if (!a)
									return {};
								SmtExprId def = a->def;
								SmtExprId val = a->val;
								if (inst.kind == IRInstKind::BitCast)
								{
									if (sw != w)
										return {};
								}
								else if (inst.kind == IRInstKind::SExt)
								{
									if (w <= sw)
										return {};
									val = sb.q.BvResize(SmtExprKind::BvSExt, a->val, w);
								}
								else if (inst.kind == IRInstKind::ZExt)
								{
									if (w <= sw)
										return {};
									if (inst.nneg)
										def = sb.And(
											def,
											sb.Not(sb.q.Binary(
												SmtExprKind::BvSLt,
												a->val,
												sb.q.BvConst(sw, 0)
											))
										);
									val = sb.q.BvResize(SmtExprKind::BvZExt, a->val, w);
								}
								else
								{
									if (w >= sw)
										return {};
									val = sb.q.BvResize(SmtExprKind::BvTrunc, a->val, w);
									if (inst.nuw)
										def = sb.And(
											def,
											sb.q.Binary(
												SmtExprKind::Eq,
												sb.q.BvResize(SmtExprKind::BvZExt, val, sw),
												a->val
											)
										);
									if (inst.nsw)
										def = sb.And(
											def,
											sb.q.Binary(
												SmtExprKind::Eq,
												sb.q.BvResize(SmtExprKind::BvSExt, val, sw),
												a->val
											)
										);
								}
								regs[inst.result] = SymVal{val, def, w, false, false, 0};
								break;
							}

						case IRInstKind::Freeze:
							{
								if (!inst.type.IsInt() || w > 128 || inst.operands.empty())
									return {};
								auto a = eval_int_op(inst.operands[0], w);
								if (!a)
									return {};
								// Source `freeze` on potentially-poison input is existentially quantified
								// under Alive2 refinement; fail closed instead of falsely rejecting valid
								// target refinements (while target `freeze` stays universally quantified!).
								if (is_source)
								{
									const SmtExpr& de = sb.q.Exprs()[a->def];
									if (!(de.kind == SmtExprKind::BoolConst && de.bool_val))
										return {};
									regs[inst.result] = *a;
									break;
								}
								const SmtVarId fv = sb.q.AddBvVar(
									"tv_freeze_" + std::to_string(sb.aux_counter++),
									w
								);
								const SmtExprId val = sb.ValIte(a->def, a->val, sb.q.Var(fv));
								regs[inst.result]   = SymVal{val, b_true, w, false, false, 0};
								break;
							}

						case IRInstKind::InlineAsmBarrier:
							{
								if (!inst.type.IsInt() || w > 128 || inst.operands.size() != 1)
									return {};
								auto a = eval_int_op(inst.operands[0], w);
								if (!a)
									return {};
								regs[inst.result] = *a;
								break;
							}

						case IRInstKind::Call:
							{
								if (inst.callee.rfind("@llvm.lifetime.", 0) == 0)
								{
									if (!stack_allocas.empty())
										return {};
									break;
								}
								if (use_byte_mem && inst.callee.rfind("@llvm.memset.", 0) == 0
								    && inst.operands.size() >= 4)
								{
									auto dst = eval_op(inst.operands[0], ParseType("ptr"));
									auto val = eval_int_op(inst.operands[1], 8);
									auto len = eval_int_op(
										inst.operands[2],
										inst.operands[2].type.IsInt()
											? inst.operands[2].type.bit_width
											: 64u
									);
									auto isv = eval_int_op(inst.operands[3], 1);
									if (!dst || !dst->is_ptr || !val || !len || !len->is_const
									    || len->const_u > 32u || !isv || !isv->is_const
									    || isv->const_u != 0u)
										return {};
									const std::uint64_t n = static_cast<std::uint64_t>(len->const_u);
									byte_writes += static_cast<std::uint32_t>(n);
									if (byte_writes > 48u)
										return {};
									alive = sb.And(alive, dst->def);
									check_range_valid_and_aligned(alive, byte_valid_mem, dst->val, n, 1u);
									for (std::uint64_t b = 0; b < n; ++b)
									{
										const SmtExprId off =
											b == 0 ? dst->val
											       : sb.q.Binary(
														 SmtExprKind::BvAdd,
														 dst->val,
														 sb.q.BvConst(64, b)
													 );
										sb.WriteBytesLE(byte_mem, byte_def_mem, off, *val);
									}
									if (n > 0 && stack_allocas.count(inst.operands[0].name) == 0)
										wrote_mem = true;
									break;
								}
								if (use_byte_mem && inst.callee.rfind("@llvm.memcpy.", 0) == 0
								    && inst.operands.size() >= 4)
								{
									auto dst = eval_op(inst.operands[0], ParseType("ptr"));
									auto src_p = eval_op(inst.operands[1], ParseType("ptr"));
									auto len = eval_int_op(
										inst.operands[2],
										inst.operands[2].type.IsInt()
											? inst.operands[2].type.bit_width
											: 64u
									);
									auto isv = eval_int_op(inst.operands[3], 1);
									if (!dst || !dst->is_ptr || !src_p || !src_p->is_ptr || !len
									    || !len->is_const || len->const_u > 32u || !isv
									    || !isv->is_const || isv->const_u != 0u)
										return {};
									const std::uint64_t n = static_cast<std::uint64_t>(len->const_u);
									byte_writes += static_cast<std::uint32_t>(n);
									if (byte_writes > 48u)
										return {};
									alive = sb.And(alive, sb.And(dst->def, src_p->def));
									check_range_valid_and_aligned(alive, byte_valid_mem, dst->val, n, 1u);
									check_range_valid_and_aligned(alive, byte_valid_mem, src_p->val, n, 1u);
									// LLVM 22 `memcpy` requires equal addresses OR disjoint ranges!
									if (n > 1u)
									{
										const SmtExprId dst_end = sb.q.Binary(
											SmtExprKind::BvAdd,
											dst->val,
											sb.q.BvConst(64, n)
										);
										const SmtExprId src_end = sb.q.Binary(
											SmtExprKind::BvAdd,
											src_p->val,
											sb.q.BvConst(64, n)
										);
										const SmtExprId non_overlap = sb.Or(
											sb.q.Binary(SmtExprKind::Eq, dst->val, src_p->val),
											sb.Or(
												sb.q.Binary(SmtExprKind::BvULe, dst_end, src_p->val),
												sb.q.Binary(SmtExprKind::BvULe, src_end, dst->val)
											)
										);
										alive = sb.And(alive, non_overlap);
									}
									std::vector<SymVal> tmp;
									tmp.reserve(n);
									for (std::uint64_t b = 0; b < n; ++b)
									{
										const SmtExprId soff =
											b == 0 ? src_p->val
											       : sb.q.Binary(
														 SmtExprKind::BvAdd,
														 src_p->val,
														 sb.q.BvConst(64, b)
													 );
										tmp.push_back(
											SymVal{
												sb.ReadBytesLE(byte_mem, soff, 8),
												sb.ReadBytesDef(byte_def_mem, soff, 8),
												8,
												false,
												false,
												0,
											}
										);
									}
									for (std::uint64_t b = 0; b < n; ++b)
									{
										const SmtExprId doff =
											b == 0 ? dst->val
											       : sb.q.Binary(
														 SmtExprKind::BvAdd,
														 dst->val,
														 sb.q.BvConst(64, b)
													 );
										sb.WriteBytesLE(byte_mem, byte_def_mem, doff, tmp[b]);
									}
									if (n > 0 && stack_allocas.count(inst.operands[0].name) == 0)
										wrote_mem = true;
									break;
								}

								if (!inst.type.IsInt() || w == 0 || w > 128)
									return {};
								if ((inst.callee.rfind("@llvm.smin.i", 0) == 0
								     || inst.callee.rfind("@llvm.smax.i", 0) == 0
								     || inst.callee.rfind("@llvm.umin.i", 0) == 0
								     || inst.callee.rfind("@llvm.umax.i", 0) == 0)
								    && inst.operands.size() == 2)
								{
									auto a = eval_int_op(inst.operands[0], w);
									auto b = eval_int_op(inst.operands[1], w);
									if (!a || !b)
										return {};
									const SmtExprId def = sb.And(a->def, b->def);
									const bool      is_min =
										inst.callee.rfind("@llvm.smin.i", 0) == 0
										|| inst.callee.rfind("@llvm.umin.i", 0) == 0;
									const bool is_u =
										inst.callee.rfind("@llvm.umin.i", 0) == 0
										|| inst.callee.rfind("@llvm.umax.i", 0) == 0;
									const SmtExprId cond = is_min
									                         ? sb.q.Binary(
																   is_u ? SmtExprKind::BvULe
																        : SmtExprKind::BvSLe,
																   a->val,
																   b->val
															   )
									                         : sb.q.Binary(
																   is_u ? SmtExprKind::BvULe
																        : SmtExprKind::BvSLe,
																   b->val,
																   a->val
															   );
									regs[inst.result] =
										SymVal{sb.ValIte(cond, a->val, b->val), def, w, false, false, 0};
									break;
								}
								if (inst.callee.rfind("@llvm.abs.i", 0) == 0
								    && inst.operands.size() == 2)
								{
									auto a = eval_int_op(inst.operands[0], w);
									auto p = eval_int_op(inst.operands[1], 1);
									if (!a || !p)
										return {};
									SmtExprId def = sb.And(a->def, p->def);
									const UInt128 smin_u = UInt128{1} << (w - 1u);
									def = sb.And(
										def,
										sb.Or(
											sb.Not(sb.AsBool(*p)),
											sb.q.Binary(
												SmtExprKind::Ne,
												a->val,
												sb.q.BvConst(w, smin_u)
											)
										)
									);
									const SmtExprId is_neg = sb.q.Binary(
										SmtExprKind::BvSLt,
										a->val,
										sb.q.BvConst(w, 0)
									);
									const SmtExprId val = sb.ValIte(
										is_neg,
										sb.q.Unary(SmtExprKind::BvNeg, a->val),
										a->val
									);
									regs[inst.result] = SymVal{val, def, w, false, false, 0};
									break;
								}
								if ((inst.callee.rfind("@llvm.uadd.sat.i", 0) == 0
								     || inst.callee.rfind("@llvm.usub.sat.i", 0) == 0
								     || inst.callee.rfind("@llvm.sadd.sat.i", 0) == 0
								     || inst.callee.rfind("@llvm.ssub.sat.i", 0) == 0)
								    && inst.operands.size() == 2)
								{
									auto a = eval_int_op(inst.operands[0], w);
									auto b = eval_int_op(inst.operands[1], w);
									if (!a || !b)
										return {};
									const SmtExprId def = sb.And(a->def, b->def);
									SmtExprId       val = kInvalidSmtExpr;
									if (inst.callee.rfind("@llvm.uadd.sat.i", 0) == 0)
										val = sb.ValIte(
											sb.q.Binary(SmtExprKind::BvUAddOvf, a->val, b->val),
											sb.q.BvConst(w, BitMask(w)),
											sb.q.Binary(SmtExprKind::BvAdd, a->val, b->val)
										);
									else if (inst.callee.rfind("@llvm.usub.sat.i", 0) == 0)
										val = sb.ValIte(
											sb.q.Binary(SmtExprKind::BvUSubOvf, a->val, b->val),
											sb.q.BvConst(w, 0),
											sb.q.Binary(SmtExprKind::BvSub, a->val, b->val)
										);
									else
									{
										const bool      is_add =
											inst.callee.rfind("@llvm.sadd.sat.i", 0) == 0;
										const SmtExprId ovf = sb.q.Binary(
											is_add ? SmtExprKind::BvSAddOvf
											       : SmtExprKind::BvSSubOvf,
											a->val,
											b->val
										);
										const SmtExprId raw = sb.q.Binary(
											is_add ? SmtExprKind::BvAdd : SmtExprKind::BvSub,
											a->val,
											b->val
										);
										const UInt128   smin_u = UInt128{1} << (w - 1u);
										const UInt128   smax_u = smin_u - 1u;
										const SmtExprId sat = sb.ValIte(
											sb.q.Binary(SmtExprKind::BvSLt, a->val, sb.q.BvConst(w, 0)),
											sb.q.BvConst(w, smin_u),
											sb.q.BvConst(w, smax_u)
										);
										val = sb.ValIte(ovf, sat, raw);
									}
									regs[inst.result] = SymVal{val, def, w, false, false, 0};
									break;
								}
								if (inst.callee.rfind("@llvm.bswap.i", 0) == 0
								    && inst.operands.size() == 1 && (w % 16u == 0))
								{
									auto a = eval_int_op(inst.operands[0], w);
									if (!a)
										return {};
									regs[inst.result] = SymVal{
										sb.q.Unary(SmtExprKind::BvBswap, a->val),
										a->def,
										w,
										false,
										false,
										0,
									};
									break;
								}
								if (inst.callee.rfind("@llvm.ctpop.i", 0) == 0
								    && inst.operands.size() == 1)
								{
									auto a = eval_int_op(inst.operands[0], w);
									if (!a)
										return {};
									regs[inst.result] = SymVal{
										sb.q.Unary(SmtExprKind::BvPopcount, a->val),
										a->def,
										w,
										false,
										false,
										0,
									};
									break;
								}
								if ((inst.callee.rfind("@llvm.ctlz.i", 0) == 0
								     || inst.callee.rfind("@llvm.cttz.i", 0) == 0)
								    && inst.operands.size() == 2)
								{
									auto a = eval_int_op(inst.operands[0], w);
									auto p = eval_int_op(inst.operands[1], 1);
									if (!a || !p)
										return {};
									SmtExprId def = sb.And(
										sb.And(a->def, p->def),
										sb.Or(
											sb.Not(sb.AsBool(*p)),
											sb.q.Binary(SmtExprKind::Ne, a->val, sb.q.BvConst(w, 0))
										)
									);
									const SmtExprKind k =
										inst.callee.rfind("@llvm.ctlz.i", 0) == 0
											? SmtExprKind::BvCtlz
											: SmtExprKind::BvCttz;
									regs[inst.result] =
										SymVal{sb.q.Unary(k, a->val), def, w, false, false, 0};
									break;
								}
								if ((inst.callee.rfind("@llvm.fshl.i", 0) == 0
								     || inst.callee.rfind("@llvm.fshr.i", 0) == 0)
								    && inst.operands.size() == 3 && w <= 64)
								{
									auto a = eval_int_op(inst.operands[0], w);
									auto b = eval_int_op(inst.operands[1], w);
									auto s = eval_int_op(inst.operands[2], w);
									if (!a || !b || !s)
										return {};
									const SmtExprId def = sb.And(sb.And(a->def, b->def), s->def);
									const SmtExprId cat =
										sb.q.Binary(SmtExprKind::BvConcat, a->val, b->val);
									const bool      is_pow2 = (w & (w - 1u)) == 0u;
									const SmtExprId rem =
										is_pow2
											? sb.q.Binary(
												  SmtExprKind::BvAnd,
												  s->val,
												  sb.q.BvConst(w, w - 1u)
											  )
											: sb.q.Binary(
												  SmtExprKind::BvURem,
												  s->val,
												  sb.q.BvConst(w, w)
											  );
									const SmtExprId rem2 =
										sb.q.BvResize(SmtExprKind::BvZExt, rem, w * 2u);
									const bool      is_l =
										inst.callee.rfind("@llvm.fshl.i", 0) == 0;
									const SmtExprId shifted = sb.q.Binary(
										is_l ? SmtExprKind::BvShl : SmtExprKind::BvLShr,
										cat,
										rem2
									);
									const SmtExprId val = is_l
									                        ? sb.q.BvExtract(shifted, w * 2u - 1u, w)
									                        : sb.q.BvExtract(shifted, w - 1u, 0);
									regs[inst.result] = SymVal{val, def, w, false, false, 0};
									break;
								}
								if (inst.callee.rfind("@llvm.bitreverse.i", 0) == 0
								    && inst.operands.size() == 1 && w <= 64)
								{
									auto a = eval_int_op(inst.operands[0], w);
									if (!a)
										return {};
									SmtExprId acc = sb.q.BvExtract(a->val, 0, 0);
									for (std::uint32_t bit = 1; bit < w; ++bit)
										acc = sb.q.Binary(
											SmtExprKind::BvConcat,
											acc,
											sb.q.BvExtract(a->val, bit, bit)
										);
									regs[inst.result] = SymVal{acc, a->def, w, false, false, 0};
									break;
								}
								return {};
							}

						case IRInstKind::BrUncond:
							{
								const auto it = bmap.find(inst.target_true);
								if (it == bmap.end())
									return {};
								incoming[it->second].push_back(IncomingEdge{
									bi,
									alive,
									local_mem,
									byte_mem,
									byte_def_mem,
									byte_valid_mem,
								});
								break;
							}
						case IRInstKind::BrCond:
							{
								if (inst.operands.empty())
									return {};
								auto c = eval_int_op(inst.operands[0], 1);
								if (!c)
									return {};
								alive             = sb.And(alive, c->def);
								const SmtExprId t = sb.AsBool(*c);
								const auto it_t   = bmap.find(inst.target_true);
								const auto it_f   = bmap.find(inst.target_false);
								if (it_t == bmap.end() || it_f == bmap.end())
									return {};
								incoming[it_t->second].push_back(IncomingEdge{
									bi,
									sb.And(alive, t),
									local_mem,
									byte_mem,
									byte_def_mem,
									byte_valid_mem,
								});
								incoming[it_f->second].push_back(IncomingEdge{
									bi,
									sb.And(alive, sb.Not(t)),
									local_mem,
									byte_mem,
									byte_def_mem,
									byte_valid_mem,
								});
								break;
							}
						case IRInstKind::Switch:
							{
								if (inst.switch_parse_failed || inst.operands.empty())
									return {};
								auto v = eval_int_op(inst.operands[0], w);
								if (!v)
									return {};
								alive              = sb.And(alive, v->def);
								SmtExprId any_case = b_false;
								for (const SwitchCase& sc: inst.switch_cases)
								{
									const auto it = bmap.find(sc.target);
									if (it == bmap.end())
										return {};
									const UInt128   cu = TruncBits(static_cast<UInt128>(sc.value), w);
									const SmtExprId eq =
										sb.q.Binary(SmtExprKind::Eq, v->val, sb.q.BvConst(w, cu));
									any_case = sb.Or(any_case, eq);
									incoming[it->second].push_back(IncomingEdge{
										bi,
										sb.And(alive, eq),
										local_mem,
										byte_mem,
										byte_def_mem,
										byte_valid_mem,
									});
								}
								const auto dit = bmap.find(inst.target_false);
								if (dit == bmap.end())
									return {};
								incoming[dit->second].push_back(IncomingEdge{
									bi,
									sb.And(alive, sb.Not(any_case)),
									local_mem,
									byte_mem,
									byte_def_mem,
									byte_valid_mem,
								});
								break;
							}
						case IRInstKind::Ret:
							{
								if (is_void)
								{
									rets.push_back(
										RetSite{
											alive,
											SymVal{sb.q.BvConst(1, 0), b_true, 1, false, true, 0},
											byte_mem,
											byte_def_mem,
										}
									);
								}
								else
								{
									if (inst.operands.empty())
										return {};
									auto rv = eval_int_op(inst.operands[0], w);
									if (!rv)
										return {};
									rets.push_back(RetSite{alive, *rv, byte_mem, byte_def_mem});
								}
								break;
							}
						case IRInstKind::Unreachable:
							alive = b_false;
							break;
						default: return {};
					}
				}
			}

			if (rets.empty())
				return SymEncodeResult{
					true,
					is_void,
					wrote_mem,
					sb.q.BvConst(is_void ? 1u : fn.ret_type.bit_width, 0),
					b_false,
					b_false,
					init_mem,
					init_def_mem,
				};

			SmtExprId out_ub_free = rets[0].reach;
			SmtExprId out_ret_def = sb.And(rets[0].reach, rets[0].ret.def);
			SmtExprId out_val     = rets[0].ret.val;
			SmtExprId out_mem     = rets[0].byte_mem;
			SmtExprId out_def_mem = rets[0].byte_def_mem;
			for (std::size_t i = 1; i < rets.size(); ++i)
			{
				out_ub_free = sb.Or(out_ub_free, rets[i].reach);
				out_ret_def = sb.Or(out_ret_def, sb.And(rets[i].reach, rets[i].ret.def));
				out_val     = sb.ValIte(rets[i].reach, rets[i].ret.val, out_val);
				if (use_byte_mem)
				{
					out_mem     = sb.ValIte(rets[i].reach, rets[i].byte_mem, out_mem);
					out_def_mem = sb.ValIte(rets[i].reach, rets[i].byte_def_mem, out_def_mem);
				}
			}
			return SymEncodeResult{
				true,
				is_void,
				wrote_mem,
				out_val,
				out_ub_free,
				out_ret_def,
				out_mem,
				out_def_mem,
			};
		}

		enum class FormalStatus : std::uint8_t
		{
			NotApplicable,
			Proved,
			CounterexampleFound,
			Unknown,
		};

		struct FormalResult
		{
			FormalStatus status = FormalStatus::NotApplicable;
			std::string  detail;
		};

		std::string FormatCounterexampleDetail(
			const IRFunction&           src,
			const std::vector<UInt128>& args,
			const ExecOutcome&          s_out,
			const ExecOutcome&          t_out
		)
		{
			std::ostringstream oss;
			oss << "refinement counterexample: ";
			for (std::size_t i = 0; i < args.size(); ++i)
			{
				if (i > 0)
					oss << ", ";
				oss << src.params[i].name << " = "
				    << FormatInt128(SignExtend(args[i], src.params[i].type.bit_width));
			}
			oss << " -> src=";
			if (s_out.status == ExecOutcome::Status::Returned)
				oss << (s_out.value.is_poison
				            ? "poison"
				            : FormatInt128(SignExtend(s_out.value.bits, src.ret_type.bit_width)));
			else
				oss << "ub";
			oss << ", tgt=";
			if (t_out.status == ExecOutcome::Status::ImmediateUB)
				oss << "ub";
			else if (t_out.status == ExecOutcome::Status::Returned)
				oss << (t_out.value.is_poison
				            ? "poison"
				            : FormatInt128(SignExtend(t_out.value.bits, src.ret_type.bit_width)));
			else
				oss << "err";
			return oss.str();
		}

		FormalResult TryFormalSmtVerify(
			const IRFunction&                   src,
			const IRFunction&                   tgt,
			SmtBackend&                         backend,
			const TranslationValidationOptions& options
		)
		{
			SmtQuery q;
			q.obligation_kind = "llvm_translation_validation";
			SymBuilder sb{q, 0, false};

			const bool use_byte_mem   = FunctionNeedsByteMemory(src) || FunctionNeedsByteMemory(tgt);
			SmtExprId  init_mem       = kInvalidSmtExpr;
			SmtExprId  init_def_mem   = kInvalidSmtExpr;
			SmtExprId  init_valid_mem = kInvalidSmtExpr;
			if (use_byte_mem)
			{
				const SmtSortId addr_s = q.BitVecSort(64);
				const SmtSortId byte_s = q.BitVecSort(8);
				const SmtSortId bool_s = q.BoolSort();
				init_mem               = q.Var(q.AddArrayVar("mem0", addr_s, byte_s));
				// Symbolic initial byte definedness & validity: catches speculative widening
				// (`load i8` -> `load i32`) and poison-memory propagation!
				init_def_mem   = q.Var(q.AddArrayVar("mem_def0", addr_s, bool_s));
				init_valid_mem = q.Var(q.AddArrayVar("mem_valid0", addr_s, bool_s));
			}

			std::vector<SymVal> param_vals;
			param_vals.reserve(src.params.size());
			bool has_ptr_param = false;
			for (std::size_t i = 0; i < src.params.size(); ++i)
			{
				const IRParam& sp = src.params[i];
				// Model parameter definedness symbolically unless source carries `noundef`!
				const SmtExprId pdef =
					sp.is_noundef ? q.BoolConst(true)
					              : q.Var(q.AddSortedVar("arg_def_" + std::to_string(i), q.BoolSort()));
				if (sp.type.kind == IRType::Kind::Ptr)
				{
					has_ptr_param       = true;
					const SmtVarId  vid = q.AddBvVar("arg_" + std::to_string(i), 64);
					const SmtExprId pv  = q.Var(vid);
					if (sp.is_nonnull)
						q.AddPremise(q.Binary(SmtExprKind::Ne, pv, q.BvConst(64, 0)));
					param_vals.push_back(SymVal{pv, pdef, 64, true, false, 0});
				}
				else if (sp.type.IsInt() && sp.type.bit_width <= 128)
				{
					const std::uint32_t w   = sp.type.bit_width;
					const SmtVarId      vid = q.AddBvVar("arg_" + std::to_string(i), w);
					param_vals.push_back(SymVal{q.Var(vid), pdef, w, false, false, 0});
				}
				else
					return {};
			}

			const SymEncodeResult se = EncodeFunctionSymbolic(
				src, param_vals, true, use_byte_mem, init_mem, init_def_mem, init_valid_mem, sb
			);
			if (!se.ok)
				return {};
			const SymEncodeResult te = EncodeFunctionSymbolic(
				tgt, param_vals, false, use_byte_mem, init_mem, init_def_mem, init_valid_mem, sb
			);
			if (!te.ok)
				return {};

			// If target carries `range(iN lo, hi)` on return value, verify the returned value lies
			// in `[lo, hi)` (otherwise target return attribute produces poison!).
			SmtExprId te_ret_def = te.ret_def;
			if (!te.is_void && tgt.ret_has_range && tgt.ret_type.IsInt()
			    && tgt.ret_type.bit_width <= 128)
			{
				const std::uint32_t rw = tgt.ret_type.bit_width;
				const SmtExprId     lo_c =
					q.BvConst(rw, TruncBits(static_cast<UInt128>(tgt.ret_range_lo), rw));
				const SmtExprId hi_c =
					q.BvConst(rw, TruncBits(static_cast<UInt128>(tgt.ret_range_hi), rw));
				// LLVM `range(a, b)` is half-open `[a, b)` modulo 2^w (`(x - a) <_u (b - a)`).
				const SmtExprId in_rng = q.Binary(
					SmtExprKind::BvULt,
					q.Binary(SmtExprKind::BvSub, te.val, lo_c),
					q.Binary(SmtExprKind::BvSub, hi_c, lo_c)
				);
				te_ret_def = sb.And(te_ret_def, in_rng);
			}

			// Textbook Alive2 refinement:
			//   src_ub_free => (
			//     tgt_ub_free
			//     && (src_ret_def => (tgt_ret_def && src_val == tgt_val))
			//     && (init_valid[probe] && src_byte_def => (tgt_byte_def && src_byte == tgt_byte))
			//   )
			SmtExprId post = te.ub_free;
			if (!se.is_void)
			{
				const SmtExprId ret_refines = q.Binary(
					SmtExprKind::Implies,
					se.ret_def,
					sb.And(te_ret_def, q.Binary(SmtExprKind::Eq, se.val, te.val))
				);
				post = sb.And(post, ret_refines);
			}
			if (use_byte_mem && (se.wrote_mem || te.wrote_mem))
			{
				const SmtVarId  probe_v = q.AddBvVar("tv_probe_addr", 64);
				const SmtExprId probe   = q.Var(probe_v);
				// Compare ALL caller-visible memory (`init_valid_mem[probe] == true`, across full
				// 64-bit address space — automatically excluding local stack allocas!).
				q.AddPremise(q.ArraySelect(init_valid_mem, probe));
				const SmtExprId s_byte = q.ArraySelect(se.out_mem, probe);
				const SmtExprId t_byte = q.ArraySelect(te.out_mem, probe);
				const SmtExprId s_bdef = q.ArraySelect(se.out_def_mem, probe);
				const SmtExprId t_bdef = q.ArraySelect(te.out_def_mem, probe);
				const SmtExprId mem_refines = q.Binary(
					SmtExprKind::Implies,
					s_bdef,
					sb.And(t_bdef, q.Binary(SmtExprKind::Eq, s_byte, t_byte))
				);
				post = sb.And(post, mem_refines);
			}
			q.SetGoal(q.Binary(SmtExprKind::Implies, se.ub_free, post));

			const SmtResult smt_res = backend.Check(q, options.smt_rlimit);
			if (smt_res.verdict == SmtVerdict::Unsat)
			{
				if (options.require_exact_formal && !smt_res.proof_verified)
					return FormalResult{FormalStatus::Unknown, {}};
				return FormalResult{
					FormalStatus::Proved,
					smt_res.proof_verified
						? (use_byte_mem
						       ? "formally proved refined via QF_AUFBV SMT (with verified RUP proof)"
						       : "formally proved refined via QF_BV SMT (with verified RUP proof)")
						: (use_byte_mem
						       ? "proved refined via external QF_AUFBV SMT oracle (uncertified)"
						       : "proved refined via external QF_BV SMT oracle (uncertified)"),
				};
			}

			if (smt_res.verdict == SmtVerdict::Sat)
			{
				std::vector<UInt128> args(src.params.size(), 0);
				for (const SmtCounterexampleEntry& entry: smt_res.model)
				{
					if (entry.name.rfind("arg_", 0) == 0)
					{
						const std::size_t idx = static_cast<std::size_t>(
							std::strtoull(entry.name.c_str() + 4, nullptr, 10)
						);
						if (idx < args.size())
						{
							const std::uint32_t pw = src.params[idx].type.kind == IRType::Kind::Ptr
							                           ? 64u
							                           : src.params[idx].type.bit_width;
							UInt128             uv = 0;
							Int128              iv = 0;
							if (ParseDecimalUInt128(entry.value, uv))
								args[idx] = TruncBits(uv, pw);
							else if (ParseDecimalInt128(entry.value, iv))
								args[idx] = TruncBits(static_cast<UInt128>(iv), pw);
						}
					}
				}
				if (!has_ptr_param && !se.is_void && FunctionSupportsInterpreter(src)
				    && FunctionSupportsInterpreter(tgt))
				{
					const ExecOutcome so =
						ExecuteFunctionConcrete(src, args, options.interpreter_max_steps);
					const ExecOutcome to =
						ExecuteFunctionConcrete(tgt, args, options.interpreter_max_steps);
					if (so.status == ExecOutcome::Status::Returned && !so.value.is_poison)
					{
						const bool mismatch =
							to.status == ExecOutcome::Status::ImmediateUB
							|| (to.status == ExecOutcome::Status::Returned
							    && (to.value.is_poison || to.value.bits != so.value.bits));
						if (mismatch)
							return FormalResult{
								FormalStatus::CounterexampleFound,
								FormatCounterexampleDetail(src, args, so, to),
							};
					}
				}
				// For exact QF_BV / QF_AUFBV queries (zero uninterpreted approximations),
				// SmtBackendRhenium already verified the counterexample via EvaluateSmtQueryModel!
				if (!sb.used_uninterp_approx)
				{
					std::ostringstream oss;
					oss << "QF_AUFBV/QF_BV refinement counterexample:";
					for (const SmtCounterexampleEntry& entry: smt_res.model)
						oss << " " << entry.name << "=" << entry.value;
					return FormalResult{FormalStatus::CounterexampleFound, oss.str()};
				}
				return FormalResult{FormalStatus::Unknown, {}};
			}
			return FormalResult{FormalStatus::Unknown, {}};
		}

		// =====================================================================
		// Concrete differential fuzz/corner campaign for functions beyond QF_LIA
		// =====================================================================

		struct SplitMix64
		{
			std::uint64_t state;
			std::uint64_t Next()
			{
				std::uint64_t z = (state += 0x9e3779b97f4a7c15ULL);
				z               = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
				z               = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
				return z ^ (z >> 31);
			}
			UInt128 NextBits(std::uint32_t width)
			{
				const UInt128 hi = Next();
				const UInt128 lo = Next();
				return TruncBits((hi << 64) | lo, width);
			}
		};

		std::vector<UInt128> CornerValuesForWidth(std::uint32_t w)
		{
			std::vector<UInt128> out;
			auto                 add = [&](UInt128 v)
			{
				v = TruncBits(v, w);
				if (std::find(out.begin(), out.end(), v) == out.end())
					out.push_back(v);
			};
			add(0);
			add(1);
			add(2);
			add(3);
			add(static_cast<UInt128>(-1));
			add(static_cast<UInt128>(-2));
			add(static_cast<UInt128>(SignedMin(w)));
			add(static_cast<UInt128>(SignedMin(w)) + 1);
			add(static_cast<UInt128>(SignedMax(w)));
			add(static_cast<UInt128>(SignedMax(w)) - 1);
			add(w);
			if (w > 1)
				add(w - 1);
			add(7);
			add(16);
			add(64);
			add(100);
			add(500);
			add(static_cast<UInt128>(-500));
			return out;
		}

		bool RunConcreteDifferential(
			const IRFunction&                   src,
			const IRFunction&                   tgt,
			const TranslationValidationOptions& options,
			std::string&                        detail_out
		)
		{
			const std::size_t arity = src.params.size();
			SplitMix64        rng{options.seed ^ std::hash<std::string>{}(src.name)};
			std::size_t       verified_inputs = 0;

			auto check_one = [&](const std::vector<UInt128>& args) -> bool
			{
				const ExecOutcome so =
					ExecuteFunctionConcrete(src, args, options.interpreter_max_steps);
				if (so.status != ExecOutcome::Status::Returned)
					return true;  // Source UB or step-limit -> any target refines (or skipped).
				const ExecOutcome to =
					ExecuteFunctionConcrete(tgt, args, options.interpreter_max_steps);
				if (so.value.is_poison)
				{
					// Even when source returns poison, target MUST NOT introduce immediate UB!
					if (to.status == ExecOutcome::Status::ImmediateUB)
					{
						detail_out = FormatCounterexampleDetail(src, args, so, to);
						return false;
					}
					return true;
				}
				if (to.status == ExecOutcome::Status::StepLimit)
				{
					detail_out =
						"target function hit interpreter step limit while source terminated ("
						+ FormatCounterexampleDetail(src, args, so, to) + ")";
					return false;
				}
				if (to.status != ExecOutcome::Status::Returned || to.value.is_poison
				    || to.value.bits != so.value.bits)
				{
					detail_out = FormatCounterexampleDetail(src, args, so, to);
					return false;
				}
				++verified_inputs;
				return true;
			};

			if (arity == 0)
			{
				if (!check_one({}))
					return false;
			}
			else if (arity == 1)
			{
				const std::uint32_t  w       = src.params[0].type.bit_width;
				std::vector<UInt128> corners = CornerValuesForWidth(w);
				for (const IRBlock& blk: src.blocks)
					for (const IRInst& ins: blk.insts)
						for (const IROperand& op: ins.operands)
							if (op.kind == IROperand::Kind::IntConst && corners.size() < 64)
							{
								const UInt128 cv =
									TruncBits(static_cast<UInt128>(op.int_val), w);
								if (std::find(corners.begin(), corners.end(), cv) == corners.end())
									corners.push_back(cv);
							}
				for (UInt128 v: corners)
					if (!check_one({v}))
						return false;
				for (std::uint32_t k = 0; k <= 32; ++k)
					if (!check_one({TruncBits(k, w)}))
						return false;
				for (std::size_t s = 0; s < options.concrete_samples; ++s)
					if (!check_one({rng.NextBits(w)}))
						return false;
			}
			else if (arity == 2)
			{
				const auto c0 = CornerValuesForWidth(src.params[0].type.bit_width);
				const auto c1 = CornerValuesForWidth(src.params[1].type.bit_width);
				const std::size_t lim0 = std::min<std::size_t>(c0.size(), 10);
				const std::size_t lim1 = std::min<std::size_t>(c1.size(), 10);
				for (std::size_t i = 0; i < lim0; ++i)
					for (std::size_t j = 0; j < lim1; ++j)
						if (!check_one({c0[i], c1[j]}))
							return false;
				for (std::size_t s = 0; s < options.concrete_samples; ++s)
					if (!check_one(
							{
								rng.NextBits(src.params[0].type.bit_width),
								rng.NextBits(src.params[1].type.bit_width),
							}
						))
						return false;
			}
			else
			{
				std::vector<std::vector<UInt128>> pools(arity);
				for (std::size_t i = 0; i < arity; ++i)
					pools[i] = CornerValuesForWidth(src.params[i].type.bit_width);
				// Corner tuples across all arguments.
				for (std::size_t c = 0; c < 12; ++c)
				{
					std::vector<UInt128> vec(arity);
					for (std::size_t i = 0; i < arity; ++i)
						vec[i] = pools[i][c % pools[i].size()];
					if (!check_one(vec))
						return false;
				}
				// Randomized mix of corner values and uniform random bits.
				for (std::size_t s = 0; s < options.concrete_samples; ++s)
				{
					std::vector<UInt128> vec(arity);
					for (std::size_t i = 0; i < arity; ++i)
					{
						if ((rng.Next() & 3u) == 0)
							vec[i] = pools[i][rng.Next() % pools[i].size()];
						else
							vec[i] = rng.NextBits(src.params[i].type.bit_width);
					}
					if (!check_one(vec))
						return false;
				}
			}

			if (verified_inputs == 0)
			{
				detail_out = "differential validation tested 0 non-UB inputs";
				return false;
			}
			detail_out = "differentially verified across " + std::to_string(verified_inputs)
			           + " exact-width inputs";
			return true;
		}

		// =====================================================================
		// Layer 4: Optional external `alive-tv` subprocess delegation
		// =====================================================================

		TranslationValidationResult RunExternalAliveTv(
			const std::string&                  source_ir,
			const std::string&                  target_ir,
			const TranslationValidationOptions& options
		)
		{
			TranslationValidationResult res;
#if defined(_WIN32)
			char        tmp_buf[MAX_PATH + 1]{};
			const DWORD tmp_len = GetTempPathA(static_cast<DWORD>(sizeof(tmp_buf) - 1), tmp_buf);
			std::string base_tmp =
				(tmp_len > 0 && tmp_len < sizeof(tmp_buf)) ? std::string(tmp_buf, tmp_len) : ".";
			while (base_tmp.size() > 1 && (base_tmp.back() == '\\' || base_tmp.back() == '/')
			       && !(base_tmp.size() == 3 && base_tmp[1] == ':'))
				base_tmp.pop_back();
			const DWORD     pid = GetCurrentProcessId();
			std::mt19937_64 rng(
				static_cast<std::uint64_t>(
					std::chrono::steady_clock::now().time_since_epoch().count()
				)
				^ (static_cast<std::uint64_t>(pid) << 32u)
			);
			std::string dir;
			DWORD       dir_err = 0;
			for (int attempt = 0; attempt < 256; ++attempt)
			{
				std::string cand = base_tmp + "\\rhenium-alive-" + std::to_string(pid) + "-"
				                 + std::to_string(rng());
				if (CreateDirectoryA(cand.c_str(), nullptr))
				{
					dir = std::move(cand);
					break;
				}
				dir_err = GetLastError();
				if (dir_err != ERROR_ALREADY_EXISTS)
					break;
			}
			if (dir.empty())
			{
				AddCodegenError(
					res,
					"cannot create temporary directory for `alive-tv`",
					"Win32 error " + std::to_string(dir_err)
				);
				return res;
			}
			const std::string src_path = dir + "\\src.ll";
			const std::string tgt_path = dir + "\\tgt.ll";
			const std::string out_path = dir + "\\alive.out";
			auto              cleanup  = [&]()
			{
				DeleteFileA(src_path.c_str());
				DeleteFileA(tgt_path.c_str());
				DeleteFileA(out_path.c_str());
				RemoveDirectoryA(dir.c_str());
			};
			{
				std::ofstream sf(src_path, std::ios::binary);
				std::ofstream tf(tgt_path, std::ios::binary);
				sf << source_ir;
				tf << target_ir;
				if (!sf || !tf)
				{
					cleanup();
					AddCodegenError(res, "cannot write temporary IR files for `alive-tv`");
					return res;
				}
			}

			auto ends_with_ci = [](std::string_view s, std::string_view suf) -> bool
			{
				if (s.size() < suf.size())
					return false;
				const std::size_t off = s.size() - suf.size();
				for (std::size_t i = 0; i < suf.size(); ++i)
					if (std::tolower(static_cast<unsigned char>(s[off + i]))
					    != std::tolower(static_cast<unsigned char>(suf[i])))
						return false;
				return true;
			};
			auto file_exists = [](const std::string& p) -> bool
			{
				const DWORD attr = GetFileAttributesA(p.c_str());
				return attr != INVALID_FILE_ATTRIBUTES && (attr & FILE_ATTRIBUTE_DIRECTORY) == 0;
			};
			auto is_abs_dir = [](std::string_view d) -> bool
			{
				return (d.size() >= 3 && std::isalpha(static_cast<unsigned char>(d[0]))
				        && d[1] == ':' && (d[2] == '\\' || d[2] == '/'))
				    || (d.size() >= 2 && (d[0] == '\\' || d[0] == '/')
				        && (d[1] == '\\' || d[1] == '/'));
			};
			auto resolve_exe = [&](std::string_view exe) -> std::string
			{
				if (exe.empty() || ends_with_ci(exe, ".bat") || ends_with_ci(exe, ".cmd"))
					return {};
				if (exe.find_first_of("\\/") != std::string_view::npos)
				{
					auto try_full = [&](const std::string& p) -> std::string
					{
						char        full_buf[32768];
						const DWORD n = GetFullPathNameA(
							p.c_str(), static_cast<DWORD>(sizeof(full_buf)), full_buf, nullptr
						);
						if (n == 0 || n >= sizeof(full_buf))
							return {};
						std::string full(full_buf, n);
						if (ends_with_ci(full, ".bat") || ends_with_ci(full, ".cmd"))
							return {};
						return file_exists(full) ? full : std::string{};
					};
					const std::string raw(exe);
					if (std::string r = try_full(raw); !r.empty())
						return r;
					if (!ends_with_ci(raw, ".exe"))
					{
						if (std::string r = try_full(raw + ".exe"); !r.empty())
							return r;
					}
					return {};
				}
				const char* path_env = std::getenv("PATH");
				if (!path_env || !*path_env)
					return {};
				std::string_view rem(path_env);
				while (!rem.empty())
				{
					const std::size_t sep = rem.find(';');
					std::string_view  d =
						sep == std::string_view::npos ? rem : rem.substr(0, sep);
					while (d.size() >= 2 && d.front() == '"' && d.back() == '"')
					{
						d.remove_prefix(1);
						d.remove_suffix(1);
					}
					if (is_abs_dir(d))
					{
						std::string base(d);
						if (base.back() != '\\' && base.back() != '/')
							base.push_back('\\');
						base.append(exe.data(), exe.size());
						if (ends_with_ci(exe, ".exe"))
						{
							if (file_exists(base))
								return base;
						}
						else
						{
							if (file_exists(base + ".exe"))
								return base + ".exe";
							if (file_exists(base))
								return base;
						}
					}
					if (sep == std::string_view::npos)
						break;
					rem.remove_prefix(sep + 1);
				}
				return {};
			};

			const std::string resolved_alive = resolve_exe(options.alive_tv_path);
			if (resolved_alive.empty())
			{
				cleanup();
				AddCodegenError(
					res,
					"failed to launch external `alive-tv` (`" + options.alive_tv_path + "`)",
					"executable not found on PATH; install Alive2 or use "
					"`--translation-validator=builtin`"
				);
				return res;
			}

			auto quote_arg = [](std::string_view arg) -> std::string
			{
				if (!arg.empty() && arg.find_first_of(" \t\n\v\"") == std::string_view::npos)
					return std::string(arg);
				std::string out;
				out.push_back('"');
				for (std::size_t i = 0; i < arg.size();)
				{
					std::size_t bs = 0;
					while (i < arg.size() && arg[i] == '\\')
					{
						++bs;
						++i;
					}
					if (i == arg.size())
					{
						out.append(bs * 2u, '\\');
						break;
					}
					if (arg[i] == '"')
					{
						out.append(bs * 2u + 1u, '\\');
						out.push_back('"');
						++i;
					}
					else
					{
						out.append(bs, '\\');
						out.push_back(arg[i]);
						++i;
					}
				}
				out.push_back('"');
				return out;
			};

			SECURITY_ATTRIBUTES sa{};
			sa.nLength        = sizeof(sa);
			sa.bInheritHandle = TRUE;

			HANDLE read_pipe  = nullptr;
			HANDLE write_pipe = nullptr;
			if (!CreatePipe(&read_pipe, &write_pipe, &sa, 0))
			{
				const DWORD err = GetLastError();
				cleanup();
				AddCodegenError(
					res, "cannot create pipe for `alive-tv`", "Win32 error " + std::to_string(err)
				);
				return res;
			}
			SetHandleInformation(read_pipe, HANDLE_FLAG_INHERIT, 0);

			HANDLE nul_in = CreateFileA(
				"NUL",
				GENERIC_READ,
				FILE_SHARE_READ | FILE_SHARE_WRITE,
				&sa,
				OPEN_EXISTING,
				FILE_ATTRIBUTE_NORMAL,
				nullptr
			);

			std::string cmdline = quote_arg(resolved_alive) + " --quiet "
			                    + quote_arg(src_path) + " " + quote_arg(tgt_path);
			std::vector<char> cmd_buf(cmdline.begin(), cmdline.end());
			cmd_buf.push_back('\0');

			HANDLE inherit_list[2]{write_pipe, nullptr};
			DWORD  inherit_count = 1;
			if (nul_in != INVALID_HANDLE_VALUE)
				inherit_list[inherit_count++] = nul_in;

			STARTUPINFOEXA siex{};
			siex.StartupInfo.cb         = sizeof(siex);
			siex.StartupInfo.dwFlags    = STARTF_USESTDHANDLES;
			siex.StartupInfo.hStdInput  =
				nul_in != INVALID_HANDLE_VALUE ? nul_in : GetStdHandle(STD_INPUT_HANDLE);
			siex.StartupInfo.hStdOutput = write_pipe;
			siex.StartupInfo.hStdError  = write_pipe;

			std::vector<char> attr_buf;
			bool              has_attr_list = false;
			SIZE_T            attr_size     = 0;
			InitializeProcThreadAttributeList(nullptr, 1, 0, &attr_size);
			if (attr_size > 0)
			{
				attr_buf.resize(attr_size);
				auto* attr_list = reinterpret_cast<LPPROC_THREAD_ATTRIBUTE_LIST>(attr_buf.data());
				if (InitializeProcThreadAttributeList(attr_list, 1, 0, &attr_size))
				{
					if (UpdateProcThreadAttribute(
					        attr_list,
					        0,
					        PROC_THREAD_ATTRIBUTE_HANDLE_LIST,
					        inherit_list,
					        inherit_count * sizeof(HANDLE),
					        nullptr,
					        nullptr
					    ))
					{
						siex.lpAttributeList = attr_list;
						has_attr_list        = true;
					}
					else
					{
						DeleteProcThreadAttributeList(attr_list);
					}
				}
			}

			PROCESS_INFORMATION pi{};
			const DWORD         create_flags =
				CREATE_SUSPENDED | CREATE_NO_WINDOW
				| (has_attr_list ? EXTENDED_STARTUPINFO_PRESENT : 0u);
			const BOOL spawned = CreateProcessA(
				resolved_alive.c_str(),
				cmd_buf.data(),
				nullptr,
				nullptr,
				TRUE,
				create_flags,
				nullptr,
				nullptr,
				&siex.StartupInfo,
				&pi
			);
			const DWORD spawn_err = spawned ? 0u : GetLastError();
			if (has_attr_list)
				DeleteProcThreadAttributeList(siex.lpAttributeList);
			CloseHandle(write_pipe);
			if (nul_in != INVALID_HANDLE_VALUE)
				CloseHandle(nul_in);

			if (!spawned)
			{
				CloseHandle(read_pipe);
				cleanup();
				AddCodegenError(
					res,
					"failed to launch external `alive-tv` (`" + options.alive_tv_path + "`)",
					"Win32 error " + std::to_string(spawn_err)
						+ "; install Alive2 or use `--translation-validator=builtin`"
				);
				return res;
			}

			HANDLE job = CreateJobObjectA(nullptr, nullptr);
			if (job != nullptr)
			{
				JOBOBJECT_EXTENDED_LIMIT_INFORMATION jeli{};
				jeli.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
				if (!SetInformationJobObject(
				        job, JobObjectExtendedLimitInformation, &jeli, sizeof(jeli)
				    )
				    || !AssignProcessToJobObject(job, pi.hProcess))
				{
					CloseHandle(job);
					job = nullptr;
				}
			}
			ResumeThread(pi.hThread);
			CloseHandle(pi.hThread);

			std::string output;
			std::thread reader(
				[read_pipe, &output]()
				{
					char  buf[1024];
					DWORD got = 0;
					while (ReadFile(read_pipe, buf, static_cast<DWORD>(sizeof(buf)), &got, nullptr)
					       && got > 0)
						output.append(buf, static_cast<std::size_t>(got));
					CloseHandle(read_pipe);
				}
			);

			const DWORD wait_rc   = WaitForSingleObject(pi.hProcess, 60000u);
			bool        timed_out = (wait_rc != WAIT_OBJECT_0);
			if (timed_out)
			{
				if (job != nullptr)
					TerminateJobObject(job, 1u);
				TerminateProcess(pi.hProcess, 1u);
				WaitForSingleObject(pi.hProcess, 2000u);
			}
			DWORD      exit_code = 1;
			const BOOL got_code  = !timed_out && GetExitCodeProcess(pi.hProcess, &exit_code);
			CloseHandle(pi.hProcess);
			if (job != nullptr)
				CloseHandle(job);
			reader.join();
			cleanup();

			if (timed_out)
			{
				AddCodegenError(res, "external `alive-tv` timed out after 60s", output);
				return res;
			}
			const bool failed_exit = !got_code || exit_code != 0;
#else
			std::vector<char>           dir_tpl{
                '/', 't', 'm', 'p', '/', 'r', 'h', 'e', 'n', 'i', 'u', 'm', '-',
                'a', 'l', 'i', 'v', 'e', '-', 'X', 'X', 'X', 'X', 'X', 'X', '\0',
            };
			char* created = mkdtemp(dir_tpl.data());
			if (!created)
			{
				AddCodegenError(
					res,
					"cannot create temporary directory for `alive-tv`",
					std::strerror(errno)
				);
				return res;
			}
			const std::string dir(created);
			const std::string src_path = dir + "/src.ll";
			const std::string tgt_path = dir + "/tgt.ll";
			const std::string out_path = dir + "/alive.out";
			auto              cleanup  = [&]()
			{
				std::remove(src_path.c_str());
				std::remove(tgt_path.c_str());
				std::remove(out_path.c_str());
				rmdir(dir.c_str());
			};
			{
				std::ofstream sf(src_path, std::ios::binary);
				std::ofstream tf(tgt_path, std::ios::binary);
				sf << source_ir;
				tf << target_ir;
				if (!sf || !tf)
				{
					cleanup();
					AddCodegenError(res, "cannot write temporary IR files for `alive-tv`");
					return res;
				}
			}

			int pipe_fds[2] = {-1, -1};
			if (pipe(pipe_fds) != 0)
			{
				cleanup();
				AddCodegenError(res, "cannot create pipe for `alive-tv`", std::strerror(errno));
				return res;
			}

			posix_spawn_file_actions_t actions;
			posix_spawn_file_actions_init(&actions);
			posix_spawn_file_actions_addclose(&actions, pipe_fds[0]);
			posix_spawn_file_actions_adddup2(&actions, pipe_fds[1], STDOUT_FILENO);
			posix_spawn_file_actions_adddup2(&actions, pipe_fds[1], STDERR_FILENO);
			posix_spawn_file_actions_addclose(&actions, pipe_fds[1]);

			std::vector<std::string> argv_storage{
				options.alive_tv_path,
				"--quiet",
				src_path,
				tgt_path,
			};
			std::vector<char*> argv;
			for (std::string& a: argv_storage)
				argv.push_back(a.data());
			argv.push_back(nullptr);

			pid_t     pid      = -1;
			const int spawn_rc = posix_spawnp(
				&pid,
				options.alive_tv_path.c_str(),
				&actions,
				nullptr,
				argv.data(),
				environ
			);
			posix_spawn_file_actions_destroy(&actions);
			close(pipe_fds[1]);

			if (spawn_rc != 0)
			{
				close(pipe_fds[0]);
				cleanup();
				AddCodegenError(
					res,
					"failed to launch external `alive-tv` (`" + options.alive_tv_path + "`)",
					std::string(std::strerror(spawn_rc))
						+ "; install Alive2 or use `--translation-validator=builtin`"
				);
				return res;
			}

			std::string output;
			char        buf[1024];
			for (;;)
			{
				const ssize_t n = read(pipe_fds[0], buf, sizeof(buf));
				if (n <= 0)
					break;
				output.append(buf, static_cast<std::size_t>(n));
			}
			close(pipe_fds[0]);

			int status = 0;
			(void)waitpid(pid, &status, 0);
			cleanup();

			// Under some execution environments (e.g., glibc posix_spawnp under QEMU user-mode
			// emulation), a missing binary returns 0 from posix_spawnp and exits child with 127
			// without writing anything to stdout/stderr. Treat that identically to spawn failure.
			if (WIFEXITED(status) && WEXITSTATUS(status) == 127 && output.empty())
			{
				AddCodegenError(
					res,
					"failed to launch external `alive-tv` (`" + options.alive_tv_path + "`)",
					"executable not found (exit 127); install Alive2 or use "
					"`--translation-validator=builtin`"
				);
				return res;
			}
			const bool failed_exit = !WIFEXITED(status) || WEXITSTATUS(status) != 0;
#endif

			auto has_exact_zero_count = [&](std::string_view label) -> bool
			{
				std::size_t pos = 0;
				while ((pos = output.find(label, pos)) != std::string::npos)
				{
					// Expect `<ws or BOL>0 <label>` (never `10 <label>`!).
					if (pos >= 2 && output[pos - 1] == ' ' && output[pos - 2] == '0'
					    && (pos == 2
					        || !std::isdigit(static_cast<unsigned char>(output[pos - 3]))))
						return true;
					pos += label.size();
				}
				return false;
			};
			const bool has_mismatch =
				output.find("Transformation doesn't verify") != std::string::npos
				|| !has_exact_zero_count("incorrect transformations")
				|| !has_exact_zero_count("failed-to-prove transformations")
				|| !has_exact_zero_count("Alive2 errors");
			if (failed_exit || has_mismatch)
			{
				AddCodegenError(
					res,
					"external `alive-tv` rejected LLVM optimization",
					output.empty() ? "alive-tv exited non-zero" : output
				);
				return res;
			}
			res.functions_checked = 1;
			res.formally_verified = 1;
			res.reports.push_back(
				FunctionValidationReport{
					"<module>",
					FunctionValidationMethod::ExternalAliveTv,
					true,
					"verified by external alive-tv",
				}
			);
			return res;
		}
	}  // namespace

	TranslationValidationResult ValidateLLVMTranslation(
		const std::string&                  source_ir,
		const std::string&                  target_ir,
		const TranslationValidationOptions& options
	)
	{
		if (options.validator == TranslationValidatorKind::AliveTv)
			return RunExternalAliveTv(source_ir, target_ir, options);

		TranslationValidationResult res;
		const bool                  effective_require_formal =
			options.require_formal || options.require_exact_formal;
		const IRModule              src_mod = ParseLLVMModule(source_ir);
		const IRModule              tgt_mod = ParseLLVMModule(target_ir);

		if (src_mod.unparsed_defines > 0 || tgt_mod.unparsed_defines > 0)
		{
			AddCodegenError(
				res,
				"LLVM translation validation failed: unparseable function definition header",
				"refusing to skip malformed `define` directive"
			);
			return res;
		}

		// Module-wide check 0: exported (non-internal) globals must preserve their definitions
		// (ignoring benign address-significance annotations `local_unnamed_addr`/`unnamed_addr`
		// and `dso_local` added by LLVM GlobalOpt).
		auto normalize_global_def = [](const std::string& raw) -> std::string
		{
			std::string out;
			std::size_t p = 0;
			while (p < raw.size())
			{
				const std::string tok = ReadToken(raw, p);
				if (tok.empty())
					break;
				if (tok == "local_unnamed_addr" || tok == "unnamed_addr" || tok == "dso_local")
					continue;
				if (!out.empty())
					out.push_back(' ');
				out += tok;
			}
			return out;
		};
		for (const auto& [gname, sg]: src_mod.globals)
		{
			if (sg.is_internal)
				continue;
			const auto tit = tgt_mod.globals.find(gname);
			if (sg.is_external_decl)
			{
				// Unused external global declarations may be dead-stripped by LLVM -O2;
				// if one survives, verify its declaration signature was not altered.
				if (tit != tgt_mod.globals.end()
				    && normalize_global_def(tit->second.raw_line)
				           != normalize_global_def(sg.raw_line))
				{
					AddCodegenError(
						res,
						"LLVM translation validation failed for external global declaration `"
							+ gname + "`",
						"external global declaration changed across optimization"
					);
				}
				continue;
			}
			if (tit == tgt_mod.globals.end() || tit->second.is_internal || tit->second.is_external_decl
			    || normalize_global_def(tit->second.raw_line) != normalize_global_def(sg.raw_line))
			{
				AddCodegenError(
					res,
					"LLVM translation validation failed for exported global `" + gname + "`",
					"exported global linkage or initializer changed across optimization"
				);
			}
		}

		// Module-wide check 1: preserve `nobuiltin` on `@calloc` declaration if present in src.
		if (const auto sit = src_mod.decls.find("@calloc");
		    sit != src_mod.decls.end() && sit->second.has_nobuiltin)
		{
			if (const auto tit = tgt_mod.decls.find("@calloc");
			    tit != tgt_mod.decls.end() && tit->second.has_allockind && !tit->second.has_nobuiltin)
			{
				AddCodegenError(
					res,
					"LLVM translation validation failed for `@calloc` declaration",
					"optimizer added `allockind` while stripping `nobuiltin` from fallible `@calloc`"
				);
			}
		}

		// Module-wide check 1b: surviving external declarations & calls must preserve
		// `zeroext`/`signext` ABI attributes.
		for (const auto& [dname, sdecl]: src_mod.decls)
		{
			if (dname.rfind("@llvm.", 0) == 0)
				continue;
			const auto tit = tgt_mod.decls.find(dname);
			if (tit == tgt_mod.decls.end())
				continue;
			const IRDecl& tdecl = tit->second;
			if (sdecl.ret_ext_attr != tdecl.ret_ext_attr
			    || sdecl.param_ext_attrs != tdecl.param_ext_attrs)
			{
				AddCodegenError(
					res,
					"LLVM translation validation failed for external declaration `" + dname + "`",
					"external declaration ABI extension attributes changed across optimization"
				);
			}
		}

		// Module-wide check 2: every exported (non-internal) function in src must remain in tgt.
		for (const IRFunction& sfn: src_mod.functions)
		{
			if (!sfn.is_internal && tgt_mod.func_index.find(sfn.name) == tgt_mod.func_index.end())
			{
				AddCodegenError(
					res,
					"LLVM translation validation failed for `" + sfn.name + "`",
					"exported function was removed by optimization"
				);
				res.reports.push_back(
					FunctionValidationReport{
						sfn.name,
						FunctionValidationMethod::StructuralOnly,
						false,
						"exported function removed by optimization",
					}
				);
			}
		}

		// Create SMT backend for Layer 2 formal refinement proofs.
		SmtOptions smt_opts = options.smt;
		smt_opts.rlimit     = options.smt_rlimit;
		std::unique_ptr<SmtBackend> backend = CreateSmtBackend(smt_opts);

		// Per-function reachability of `!range` metadata in `src_mod`'s static call graph:
		// permits legal inlining of `!range`-bearing callees while rejecting optimizer-invented
		// `!range` metadata in unrelated functions.
		auto src_reaches_range_md = [&](const IRFunction& start) -> bool
		{
			if (start.has_load_range_md)
				return true;
			std::unordered_set<std::string> visited;
			std::vector<const IRFunction*>  worklist;
			visited.insert(start.name);
			worklist.push_back(&start);
			while (!worklist.empty())
			{
				const IRFunction* cur = worklist.back();
				worklist.pop_back();
				for (const IRBlock& bb: cur->blocks)
				{
					for (const IRInst& inst: bb.insts)
					{
						if (inst.kind != IRInstKind::Call || inst.callee.empty())
							continue;
						const auto cit = src_mod.func_index.find(inst.callee);
						if (cit == src_mod.func_index.end())
							continue;
						const IRFunction& callee = src_mod.functions[cit->second];
						if (callee.has_load_range_md)
							return true;
						if (visited.insert(callee.name).second)
							worklist.push_back(&callee);
					}
				}
			}
			return false;
		};

		// Validate every function present in BOTH src and tgt.
		for (const IRFunction& sfn: src_mod.functions)
		{
			const auto tit = tgt_mod.func_index.find(sfn.name);
			if (tit == tgt_mod.func_index.end())
				continue;  // Internal function dead-stripped by -O2 (legal!).
			const IRFunction& tfn = tgt_mod.functions[tit->second];
			++res.functions_checked;

			std::string struct_err;
			bool        sig_compat = true;
			if (!AuditFunctionStructure(
					sfn,
					tfn,
					src_reaches_range_md(sfn),
					res,
					struct_err,
					sig_compat
				))
			{
				res.reports.push_back(
					FunctionValidationReport{
						sfn.name,
						FunctionValidationMethod::StructuralOnly,
						false,
						std::move(struct_err),
					}
				);
				continue;
			}
			if (!sig_compat)
			{
				if (effective_require_formal)
				{
					AddCodegenError(
						res,
						"LLVM translation validation could not formally verify `" + sfn.name + "`",
						"internal IPO signature change cannot be formally checked by builtin validator"
					);
					res.reports.push_back(
						FunctionValidationReport{
							sfn.name,
							FunctionValidationMethod::StructuralOnly,
							false,
							"rejected under --require-formal-tv (internal IPO signature change)",
						}
					);
					continue;
				}
				// Internal function underwent legal IPO signature transformation
				// (e.g. DeadArgElim / ArgPromotion); structural safety audit passed.
				++res.structurally_verified;
				res.reports.push_back(
					FunctionValidationReport{
						sfn.name,
						FunctionValidationMethod::StructuralOnly,
						true,
						"internal IPO signature change; structural safety invariants verified",
					}
				);
				continue;
			}

			// Layer 2: Formal Alive2 SMT refinement proof for acyclic scalar integer functions.
			if (backend)
			{
				const FormalResult fr = TryFormalSmtVerify(sfn, tfn, *backend, options);
				if (fr.status == FormalStatus::Proved)
				{
					++res.formally_verified;
					res.reports.push_back(
						FunctionValidationReport{
							sfn.name,
							FunctionValidationMethod::FormalSmt,
							true,
							fr.detail,
						}
					);
					continue;
				}
				if (fr.status == FormalStatus::CounterexampleFound)
				{
					AddCodegenError(
						res,
						"LLVM translation validation failed for `" + sfn.name + "`",
						fr.detail
					);
					res.reports.push_back(
						FunctionValidationReport{
							sfn.name,
							FunctionValidationMethod::FormalSmt,
							false,
							fr.detail,
						}
					);
					continue;
				}
			}

			// Layer 3: Exact bit-width differential interpreter for loops, bitwise, wide ints.
			if (!options.require_exact_formal
			    && FunctionSupportsInterpreter(sfn) && FunctionSupportsInterpreter(tfn))
			{
				std::string diff_detail;
				if (RunConcreteDifferential(sfn, tfn, options, diff_detail))
				{
					++res.differentially_verified;
					res.reports.push_back(
						FunctionValidationReport{
							sfn.name,
							FunctionValidationMethod::ConcreteDifferential,
							true,
							std::move(diff_detail),
						}
					);
				}
				else
				{
					AddCodegenError(
						res,
						"LLVM translation validation failed for `" + sfn.name + "`",
						diff_detail
					);
					res.reports.push_back(
						FunctionValidationReport{
							sfn.name,
							FunctionValidationMethod::ConcreteDifferential,
							false,
							std::move(diff_detail),
						}
					);
				}
				continue;
			}

			// Memory / pointer / float / inter-procedural function: structural safety audit passed.
			if (effective_require_formal)
			{
				AddCodegenError(
					res,
					"LLVM translation validation could not formally verify `" + sfn.name + "`",
					"function uses memory/pointers/calls unsupported by the builtin formal/differential "
					"validator; use `--translation-validator=alive-tv` for full memory refinement"
				);
				res.reports.push_back(
					FunctionValidationReport{
						sfn.name,
						FunctionValidationMethod::StructuralOnly,
						false,
						"rejected under --require-formal-tv (structural-only audit insufficient)",
					}
				);
				continue;
			}
			++res.structurally_verified;
			res.reports.push_back(
				FunctionValidationReport{
					sfn.name,
					FunctionValidationMethod::StructuralOnly,
					true,
					"structural safety invariants verified (ABI, no injected @abort/poison, nobuiltin preserved)",
				}
			);
		}

		return res;
	}
}  // namespace Rhenium
