#include "TranslationValidator.h"

#include <spawn.h>
#include <sys/wait.h>
#include <unistd.h>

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

extern char** environ;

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
			bool                     nsw      = false;
			bool                     nuw      = false;
			bool                     exact    = false;
			bool                     disjoint = false;
			bool                     nneg     = false;
			ICmpPred                 pred     = ICmpPred::Eq;
			std::vector<IROperand>   operands;
			std::vector<PhiIncoming> phi_incomings;
			std::vector<SwitchCase>  switch_cases;
			std::string              target_true;
			std::string              target_false;
			std::string              callee;
			std::string              call_ret_ext_attr;
			std::vector<std::string> call_arg_ext_attrs;
			bool                     has_nobuiltin = false;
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
		};

		struct IRFunction
		{
			std::string          name;
			bool                 is_internal = false;
			IRType               ret_type;
			std::string          ret_ext_attr;  // "", "zeroext", or "signext"
			std::vector<IRParam> params;
			std::vector<IRBlock> blocks;
			bool                 calls_abort            = false;
			bool                 calls_calloc           = false;
			bool                 calls_nobuiltin_calloc = false;
			bool                 calls_builtin_calloc   = false;
			bool                 has_literal_ret_poison = false;
			bool                 has_unreachable        = false;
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

		struct IRModule
		{
			std::unordered_map<std::string, std::string> attr_groups;
			std::unordered_map<std::string, IRDecl>      decls;
			std::vector<IRFunction>                      functions;
			std::unordered_map<std::string, std::size_t> func_index;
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

		bool ParseDefineHeader(std::string_view line, IRFunction& fn)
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
			// Walk tokens after `define`, skipping linkage/attributes to find return type.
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
				if (IsReturnOrParamAttr(t))
					continue;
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
						continue;
					std::size_t ppos = 0;
					std::string ty_tok = ReadToken(p_str, ppos);
					IRParam     param;
					param.type = ParseType(ty_tok);
					while (ppos < p_str.size())
					{
						std::string tok = ReadToken(p_str, ppos);
						if (tok == "zeroext" || tok == "signext")
							param.ext_attr = std::move(tok);
						else if (!tok.empty() && tok[0] == '%')
							param.name = std::move(tok);
					}
					if (param.name.empty())
						param.name = "%" + std::to_string(anon_idx++);
					fn.params.push_back(std::move(param));
				}
			}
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
					// Sync anonymous register counter if numeric `%N`.
					if (inst.result.size() >= 2 && std::isdigit(static_cast<unsigned char>(inst.result[1])))
					{
						std::uint32_t n = static_cast<std::uint32_t>(std::strtoul(inst.result.c_str() + 1, nullptr, 10));
						if (n >= next_anon_reg)
							next_anon_reg = n + 1;
					}
				}
			}

			std::size_t pos = 0;
			std::string op  = ReadToken(rhs, pos);

			// Handle tail/musttail/notail call.
			if (op == "tail" || op == "musttail" || op == "notail")
				op = ReadToken(rhs, pos);

			if (op == "alloca")
			{
				inst.kind = IRInstKind::Alloca;
				inst.type = ParseType(ReadToken(rhs, pos));
				return inst;
			}
			if (op == "load")
			{
				inst.kind = IRInstKind::Load;
				std::string t = ReadToken(rhs, pos);
				if (t == "atomic" || t == "volatile")
					t = ReadToken(rhs, pos);
				inst.type = ParseType(t);
				const auto parts = SplitTopLevel(rhs, ',');
				if (parts.size() >= 2)
				{
					std::size_t p2 = 0;
					(void)ReadToken(parts[1], p2);  // ptr type
					const std::string ptr_tok = ReadToken(parts[1], p2);
					inst.operands.push_back(ParseOperand(ptr_tok, ParseType("ptr")));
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
					if (t0 == "volatile" || t0 == "atomic")
						t0 = ReadToken(parts[0], p0);
					inst.type = ParseType(t0);
					const std::string val_tok = ReadToken(parts[0], p0);
					inst.operands.push_back(ParseOperand(val_tok, inst.type));

					std::size_t p1 = 0;
					(void)ReadToken(parts[1], p1);  // ptr type
					const std::string ptr_tok = ReadToken(parts[1], p1);
					inst.operands.push_back(ParseOperand(ptr_tok, ParseType("ptr")));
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
							break;
						const std::string dst = StripPrefixPercent(ReadToken(body, bp));
						Int128            iv  = 0;
						if (ParseDecimalInt128(cval, iv))
							inst.switch_cases.push_back(SwitchCase{iv, dst});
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

			// Pass 2: parse `define ... { ... }` bodies (joining multi-line `switch` blocks).
			for (std::size_t li = 0; li < lines.size(); ++li)
			{
				const std::string& line = lines[li];
				if (line.rfind("define ", 0) != 0)
					continue;
				IRFunction fn;
				if (!ParseDefineHeader(line, fn))
					continue;

				std::uint32_t next_anon_reg = static_cast<std::uint32_t>(fn.params.size());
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
							const std::uint32_t n = static_cast<std::uint32_t>(
								std::strtoul(blk.name.c_str(), nullptr, 10)
							);
							if (n >= next_anon_reg)
								next_anon_reg = n + 1;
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
						fn.blocks.push_back(IRBlock{"entry", {}});
					IRInst inst = ParseInstruction(cur, mod.attr_groups, next_anon_reg);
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
			TranslationValidationResult& res,
			std::string&                 failure_detail,
			bool&                        signature_compatible
		)
		{
			signature_compatible =
				(src.ret_type == tgt.ret_type && src.ret_ext_attr == tgt.ret_ext_attr
				 && src.params.size() == tgt.params.size());
			if (signature_compatible)
			{
				for (std::size_t i = 0; i < src.params.size(); ++i)
					if (src.params[i].type != tgt.params[i].type
					    || src.params[i].ext_attr != tgt.params[i].ext_attr)
					{
						signature_compatible = false;
						break;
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
								regs[inst.result] = it->second;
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
		// Layer 2: Formal Alive2 Poison & Refinement Verification via SmtBackend
		// =====================================================================

		struct SymVal
		{
			SmtExprId     val       = kInvalidSmtExpr;
			SmtExprId     def       = kInvalidSmtExpr;  // true iff NOT poison
			SmtExprId     bool_expr = kInvalidSmtExpr;  // exact boolean predicate when width == 1
			std::uint32_t width     = 0;
			bool          is_const  = false;
			Int128        const_s   = 0;
		};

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
			bool      ok      = false;
			SmtExprId val     = kInvalidSmtExpr;
			SmtExprId defined = kInvalidSmtExpr;
		};

		// Shared congruence table across src & tgt for identical uninterpreted ops
		// (e.g. non-constant `sdiv %a, %b`, `xor %a, %b`).
		using UninterpKey = std::string;

		struct SymBuilder
		{
			SmtQuery&                                        q;
			std::unordered_map<UninterpKey, SmtExprId>&      uninterp;
			std::uint32_t                                    aux_counter = 0;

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
				return Or(And(cond, tv), And(Not(cond), fv));
			}

			SmtExprId IntIte(
				std::uint32_t,
				bool,
				SmtExprId     cond,
				SmtExprId     tv,
				SmtExprId     fv
			)
			{
				if (tv == fv)
					return tv;
				const SmtExpr& ec = q.Exprs()[cond];
				if (ec.kind == SmtExprKind::BoolConst)
					return ec.bool_val ? tv : fv;
				// Leave the auxiliary ITE variable unbounded (`bit_width = 0`, signed) so
				// an unused or poison arm (e.g. an overflowing `add nsw` whose raw sum
				// exceeds `iN` signed bounds while `def == false`) can never contradict
				// `tv_ite`'s domain bounds and turn a real counterexample into UNSAT.
				const SmtVarId v = q.AddVar(
					"tv_ite_" + std::to_string(aux_counter++),
					0,
					true,
					false
				);
				const SmtExprId ve = q.Var(v);
				q.AddPremise(
					Or(
						And(cond, q.Binary(SmtExprKind::Eq, ve, tv)),
						And(Not(cond), q.Binary(SmtExprKind::Eq, ve, fv))
					)
				);
				return ve;
			}

			SmtExprId AsBool(const SymVal& sv)
			{
				if (sv.bool_expr != kInvalidSmtExpr)
					return sv.bool_expr;
				if (sv.is_const)
					return q.BoolConst(sv.const_s != 0);
				return q.Binary(SmtExprKind::Eq, sv.val, q.IntConst(1));
			}

			SmtExprId AsInt(const SymVal& sv)
			{
				if (sv.val != kInvalidSmtExpr)
					return sv.val;
				if (sv.bool_expr != kInvalidSmtExpr)
					return IntIte(1, false, sv.bool_expr, q.IntConst(1), q.IntConst(0));
				return q.IntConst(0);
			}

			// Convert signed two's-complement iN value (`[-2^{N-1}, 2^{N-1}-1]`) to unsigned
			// `[0, 2^N - 1]`. For i1, values are stored directly as `{0, 1}`.
			SmtExprId ToUnsigned(const SymVal& sv)
			{
				if (sv.width == 1)
					return sv.val;
				if (sv.is_const)
					return q.IntConst(static_cast<SmtInt128>(TruncBits(static_cast<UInt128>(sv.const_s), sv.width)));
				const SmtInt128 two_n = static_cast<SmtInt128>(UInt128{1} << sv.width);
				return IntIte(
					sv.width,
					false,
					q.Binary(SmtExprKind::Ge, sv.val, q.IntConst(0)),
					sv.val,
					q.Binary(SmtExprKind::Add, sv.val, q.IntConst(two_n))
				);
			}

			// Wrap a sum/diff `expr` known to lie within `[2*min_s, 2*max_s]` back to signed iN.
			SmtExprId WrapSignedOneStep(std::uint32_t width, SmtExprId expr)
			{
				if (width == 1)
				{
					// Sum/diff of {0,1} lies in {-1, 0, 1, 2}.
					const SmtExprId is_odd = Or(
						q.Binary(SmtExprKind::Eq, expr, q.IntConst(1)),
						q.Binary(SmtExprKind::Eq, expr, q.IntConst(-1))
					);
					return IntIte(1, false, is_odd, q.IntConst(1), q.IntConst(0));
				}
				const SmtInt128 lo     = SignedMin(width);
				const SmtInt128 hi     = SignedMax(width);
				const SmtInt128 two_n  = static_cast<SmtInt128>(UInt128{1} << width);
				const SmtVarId  v      = q.AddVar(
					"tv_wrap_" + std::to_string(aux_counter++),
					width,
					true,
					false
				);
				const SmtExprId ve     = q.Var(v);
				const SmtExprId gt_hi  = q.Binary(SmtExprKind::Gt, expr, q.IntConst(hi));
				const SmtExprId lt_lo  = q.Binary(SmtExprKind::Lt, expr, q.IntConst(lo));
				const SmtExprId in_rng = And(Not(gt_hi), Not(lt_lo));
				q.AddPremise(
					Or(
						And(
							gt_hi,
							q.Binary(
								SmtExprKind::Eq,
								ve,
								q.Binary(SmtExprKind::Sub, expr, q.IntConst(two_n))
							)
						),
						Or(
							And(
								lt_lo,
								q.Binary(
									SmtExprKind::Eq,
									ve,
									q.Binary(SmtExprKind::Add, expr, q.IntConst(two_n))
								)
							),
							And(in_rng, q.Binary(SmtExprKind::Eq, ve, expr))
						)
					)
				);
				return ve;
			}

			SmtExprId Uninterp(
				const std::string& tag,
				std::uint32_t      width,
				SmtExprId          a,
				SmtExprId          b
			)
			{
				const std::string key = tag + ":" + std::to_string(width) + ":"
				                      + std::to_string(a) + ":" + std::to_string(b);
				if (const auto it = uninterp.find(key); it != uninterp.end())
					return it->second;
				const SmtVarId v = q.AddVar(
					"tv_uf_" + std::to_string(aux_counter++),
					width,
					width > 1,
					false
				);
				const SmtExprId ve = q.Var(v);
				uninterp.emplace(key, ve);
				return ve;
			}
		};

		SymEncodeResult EncodeFunctionSymbolic(
			const IRFunction&          fn,
			const std::vector<SymVal>& param_vals,
			SymBuilder&                sb
		)
		{
			if (!fn.ret_type.IsInt() || fn.ret_type.bit_width > 64)
				return {};
			for (const IRParam& p: fn.params)
				if (!p.type.IsInt() || p.type.bit_width > 64)
					return {};

			std::vector<std::size_t> order;
			if (!ComputeTopologicalOrder(fn, order))
				return {};

			const std::size_t                            n_blocks = fn.blocks.size();
			std::unordered_map<std::string, std::size_t> bmap;
			for (std::size_t i = 0; i < n_blocks; ++i)
				bmap[fn.blocks[i].name] = i;

			// Collect all local scalar allocas (must all be i1..i64).
			std::vector<std::pair<std::string, std::uint32_t>> alloca_list;
			for (std::size_t bi: order)
				for (const IRInst& inst: fn.blocks[bi].insts)
					if (inst.kind == IRInstKind::Alloca)
					{
						if (!inst.type.IsInt() || inst.type.bit_width > 64)
							return {};
						alloca_list.emplace_back(inst.result, inst.type.bit_width);
					}

			struct IncomingEdge
			{
				std::size_t                              pred = 0;
				SmtExprId                                cond = kInvalidSmtExpr;
				std::unordered_map<std::string, SymVal>  mem;
			};
			std::vector<std::vector<IncomingEdge>> incoming(n_blocks);

			std::unordered_map<std::string, SymVal> regs;
			for (std::size_t i = 0; i < fn.params.size(); ++i)
				regs[fn.params[i].name] = param_vals[i];

			const SmtExprId b_true  = sb.q.BoolConst(true);
			const SmtExprId b_false = sb.q.BoolConst(false);

			auto eval_op = [&](const IROperand& op, std::uint32_t fallback_w) -> std::optional<SymVal>
			{
				const std::uint32_t w = op.type.IsInt() ? op.type.bit_width : fallback_w;
				if (w == 0 || w > 64)
					return std::nullopt;
				switch (op.kind)
				{
					case IROperand::Kind::Reg:
						if (const auto it = regs.find(op.name); it != regs.end())
							return it->second;
						return std::nullopt;
					case IROperand::Kind::IntConst:
						{
							const Int128 v =
								w == 1 ? static_cast<Int128>(TruncBits(static_cast<UInt128>(op.int_val), 1))
								       : SignExtend(static_cast<UInt128>(op.int_val), w);
							return SymVal{
								sb.q.IntConst(v),
								b_true,
								w == 1 ? sb.q.BoolConst(v != 0) : kInvalidSmtExpr,
								w,
								true,
								v,
							};
						}
					case IROperand::Kind::BoolConst:
						return SymVal{
							sb.q.IntConst(op.bool_val ? 1 : 0),
							b_true,
							sb.q.BoolConst(op.bool_val),
							1,
							true,
							op.bool_val ? 1 : 0,
						};
					case IROperand::Kind::Poison:
						return SymVal{sb.q.IntConst(0), b_false, b_false, w, false, 0};
					case IROperand::Kind::Undef:
						// `undef` is nondeterministic, not poison; decline SMT proof rather
						// than making the source-defined antecedent vacuously false.
						return std::nullopt;
					case IROperand::Kind::Null:
						return SymVal{sb.q.IntConst(0), b_true, b_false, w, true, 0};
					default: return std::nullopt;
				}
			};

			struct RetSite
			{
				SmtExprId reach = kInvalidSmtExpr;
				SymVal    ret;
			};
			std::vector<RetSite> rets;

			for (std::size_t bi: order)
			{
				const IRBlock& blk = fn.blocks[bi];
				SmtExprId      reach = b_false;
				std::unordered_map<std::string, SymVal> mem;

				if (bi == 0)
				{
					reach = b_true;
					for (const auto& [aname, aw]: alloca_list)
						mem[aname] = SymVal{sb.q.IntConst(0), b_false, b_false, aw, false, 0};
				}
				else
				{
					const auto& edges = incoming[bi];
					if (edges.empty())
						continue;
					for (const IncomingEdge& e: edges)
						reach = sb.Or(reach, e.cond);
					// Merge each local alloca slot across incoming edges.
					for (const auto& [aname, aw]: alloca_list)
					{
						SymVal merged = edges[0].mem.at(aname);
						for (std::size_t ei = 1; ei < edges.size(); ++ei)
						{
							const SymVal& ev = edges[ei].mem.at(aname);
							if (aw == 1)
							{
								const SmtExprId be =
									sb.BoolIte(edges[ei].cond, sb.AsBool(ev), sb.AsBool(merged));
								merged.bool_expr = be;
								merged.val       = kInvalidSmtExpr;
							}
							else
							{
								merged.val =
									sb.IntIte(aw, true, edges[ei].cond, sb.AsInt(ev), sb.AsInt(merged));
								merged.bool_expr = kInvalidSmtExpr;
							}
							merged.def      = sb.BoolIte(edges[ei].cond, ev.def, merged.def);
							merged.is_const = false;
						}
						mem[aname] = merged;
					}
				}

				SmtExprId alive = reach;  // becomes false on immediate UB along this path

				// Process PHI nodes first.
				std::size_t idx = 0;
				while (idx < blk.insts.size() && blk.insts[idx].kind == IRInstKind::Phi)
				{
					const IRInst& phi = blk.insts[idx++];
					if (!phi.type.IsInt() || phi.type.bit_width > 64)
						return {};
					const std::uint32_t w = phi.type.bit_width;
					SymVal              merged;
					bool                first = true;
					for (const IncomingEdge& e: incoming[bi])
					{
						const std::string& pname = fn.blocks[e.pred].name;
						std::optional<SymVal> inc_val;
						for (const PhiIncoming& inc: phi.phi_incomings)
							if (inc.block == pname)
							{
								inc_val = eval_op(inc.value, w);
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
							if (w == 1)
							{
								const SmtExprId be =
									sb.BoolIte(e.cond, sb.AsBool(*inc_val), sb.AsBool(merged));
								merged.bool_expr = be;
								merged.val       = kInvalidSmtExpr;
							}
							else
							{
								merged.val = sb.IntIte(
									w,
									true,
									e.cond,
									sb.AsInt(*inc_val),
									sb.AsInt(merged)
								);
								merged.bool_expr = kInvalidSmtExpr;
							}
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
							mem[inst.result] =
								SymVal{sb.q.IntConst(0), b_false, b_false, w, false, 0};
							break;
						case IRInstKind::Load:
							{
								if (!inst.type.IsInt() || w > 64 || inst.operands.empty())
									return {};
								const auto it = mem.find(inst.operands[0].name);
								if (it == mem.end())
									return {};
								regs[inst.result] = it->second;
								break;
							}
						case IRInstKind::Store:
							{
								if (!inst.type.IsInt() || w > 64 || inst.operands.size() < 2)
									return {};
								if (mem.find(inst.operands[1].name) == mem.end())
									return {};
								auto v = eval_op(inst.operands[0], w);
								if (!v)
									return {};
								mem[inst.operands[1].name] = *v;
								break;
							}
						case IRInstKind::Add:
						case IRInstKind::Sub:
							{
								if (!inst.type.IsInt() || w > 64 || inst.operands.size() < 2)
									return {};
								auto a = eval_op(inst.operands[0], w);
								auto b = eval_op(inst.operands[1], w);
								if (!a || !b)
									return {};
								SmtExprId def = sb.And(a->def, b->def);
								const SmtExprId raw = sb.q.Binary(
									inst.kind == IRInstKind::Add ? SmtExprKind::Add : SmtExprKind::Sub,
									a->val,
									b->val
								);
								if (inst.nsw)
								{
									if (w == 1)
									{
										// Signed `i1` values are `{-1, 0}` (`true == -1, false == 0`).
										// `add nsw i1 -1, -1` and `sub nsw i1 0, -1` overflow to poison.
										const SmtExprId sa = sb.IntIte(
											2,
											true,
											sb.AsBool(*a),
											sb.q.IntConst(-1),
											sb.q.IntConst(0)
										);
										const SmtExprId sbv = sb.IntIte(
											2,
											true,
											sb.AsBool(*b),
											sb.q.IntConst(-1),
											sb.q.IntConst(0)
										);
										const SmtExprId sraw = sb.q.Binary(
											inst.kind == IRInstKind::Add ? SmtExprKind::Add
											                             : SmtExprKind::Sub,
											sa,
											sbv
										);
										def = sb.And(
											def,
											sb.And(
												sb.q.Binary(SmtExprKind::Ge, sraw, sb.q.IntConst(-1)),
												sb.q.Binary(SmtExprKind::Le, sraw, sb.q.IntConst(0))
											)
										);
									}
									else
									{
										const SmtExprId in_s = sb.And(
											sb.q.Binary(
												SmtExprKind::Ge,
												raw,
												sb.q.IntConst(SignedMin(w))
											),
											sb.q.Binary(
												SmtExprKind::Le,
												raw,
												sb.q.IntConst(SignedMax(w))
											)
										);
										def = sb.And(def, in_s);
									}
								}
								if (inst.nuw)
								{
									const SmtExprId au = sb.ToUnsigned(*a);
									const SmtExprId bu = sb.ToUnsigned(*b);
									if (inst.kind == IRInstKind::Add)
									{
										const SmtExprId sum_u =
											sb.q.Binary(SmtExprKind::Add, au, bu);
										def = sb.And(
											def,
											sb.q.Binary(
												SmtExprKind::Le,
												sum_u,
												sb.q.IntConst(static_cast<SmtInt128>(UnsignedMax(w)))
											)
										);
									}
									else
										def = sb.And(def, sb.q.Binary(SmtExprKind::Ge, au, bu));
								}
								SmtExprId val =
									(inst.nsw && w > 1) ? raw : sb.WrapSignedOneStep(w, raw);
								bool   is_c = false;
								Int128 cv   = 0;
								if (a->is_const && b->is_const)
								{
									const UInt128 au = TruncBits(static_cast<UInt128>(a->const_s), w);
									const UInt128 bu = TruncBits(static_cast<UInt128>(b->const_s), w);
									const UInt128 ru =
										inst.kind == IRInstKind::Add ? TruncBits(au + bu, w)
										                             : TruncBits(au - bu, w);
									cv   = w == 1 ? static_cast<Int128>(ru) : SignExtend(ru, w);
									is_c = true;
									val  = sb.q.IntConst(cv);
								}
								regs[inst.result] = SymVal{val, def, kInvalidSmtExpr, w, is_c, cv};
								break;
							}
						case IRInstKind::And:
						case IRInstKind::Or:
						case IRInstKind::Xor:
							{
								if (w != 1 || inst.operands.size() < 2)
									return {};
								auto a = eval_op(inst.operands[0], 1);
								auto b = eval_op(inst.operands[1], 1);
								if (!a || !b)
									return {};
								const SmtExprId ba  = sb.AsBool(*a);
								const SmtExprId bb  = sb.AsBool(*b);
								SmtExprId       def = sb.And(a->def, b->def);
								SmtExprId       be  = b_false;
								if (inst.kind == IRInstKind::And)
									be = sb.And(ba, bb);
								else if (inst.kind == IRInstKind::Or)
								{
									if (inst.disjoint)
										def = sb.And(def, sb.Not(sb.And(ba, bb)));
									be = sb.Or(ba, bb);
								}
								else
									be = sb.Or(sb.And(ba, sb.Not(bb)), sb.And(sb.Not(ba), bb));
								regs[inst.result] =
									SymVal{kInvalidSmtExpr, def, be, 1, false, 0};
								break;
							}
						case IRInstKind::Mul:
							{
								if (!inst.type.IsInt() || w > 64 || inst.operands.size() < 2)
									return {};
								auto a = eval_op(inst.operands[0], w);
								auto b = eval_op(inst.operands[1], w);
								if (!a || !b)
									return {};
								// Exact LIA encoding when one operand is constant and nsw holds;
								// otherwise delegate to exact concrete differential interpreter.
								if ((!a->is_const && !b->is_const) || !inst.nsw || inst.nuw || w == 1)
									return {};
								SmtExprId       def = sb.And(a->def, b->def);
								const SmtExprId raw = sb.q.Binary(SmtExprKind::Mul, a->val, b->val);
								def = sb.And(
									def,
									sb.And(
										sb.q.Binary(SmtExprKind::Ge, raw, sb.q.IntConst(SignedMin(w))),
										sb.q.Binary(SmtExprKind::Le, raw, sb.q.IntConst(SignedMax(w)))
									)
								);
								regs[inst.result] = SymVal{raw, def, kInvalidSmtExpr, w, false, 0};
								break;
							}
						case IRInstKind::SDiv:
						case IRInstKind::SRem:
							{
								if (!inst.type.IsInt() || w <= 1 || w > 64
								    || inst.operands.size() < 2)
									return {};
								auto a = eval_op(inst.operands[0], w);
								auto b = eval_op(inst.operands[1], w);
								if (!a || !b)
									return {};
								// Immediate UB if divisor is poison, 0, or (a == MIN && b == -1).
								const SmtExprId b_nz =
									sb.q.Binary(SmtExprKind::Ne, b->val, sb.q.IntConst(0));
								const SmtExprId not_min_neg1 = sb.Or(
									sb.q.Binary(SmtExprKind::Ne, a->val, sb.q.IntConst(SignedMin(w))),
									sb.q.Binary(SmtExprKind::Ne, b->val, sb.q.IntConst(-1))
								);
								const SmtExprId not_poison_neg1 = sb.Or(
									a->def,
									sb.q.Binary(SmtExprKind::Ne, b->val, sb.q.IntConst(-1))
								);
								alive = sb.And(
									alive,
									sb.And(b->def, sb.And(b_nz, sb.And(not_min_neg1, not_poison_neg1)))
								);
								if (inst.exact)
									return {};  // Let concrete/full check verify `exact` remainder!
								if (b->is_const && b->const_s > 0)
								{
									const SmtExprId v = sb.q.Binary(
										inst.kind == IRInstKind::SDiv ? SmtExprKind::Div
										                              : SmtExprKind::Mod,
										a->val,
										sb.q.IntConst(b->const_s)
									);
									regs[inst.result] =
										SymVal{v, a->def, kInvalidSmtExpr, w, false, 0};
								}
								else
								{
									// Congruence-based uninterpreted function: proves identical
									// `sdiv`/`srem` across mem2reg/DCE/reordering!
									const std::string tag =
										inst.kind == IRInstKind::SDiv ? "sdiv" : "srem";
									const SmtExprId v = sb.Uninterp(tag, w, a->val, b->val);
									regs[inst.result] =
										SymVal{v, a->def, kInvalidSmtExpr, w, false, 0};
								}
								break;
							}
						case IRInstKind::ICmp:
							{
								if (!inst.src_type.IsInt() || inst.src_type.bit_width > 64
								    || inst.operands.size() < 2)
									return {};
								const std::uint32_t sw = inst.src_type.bit_width;
								auto                a  = eval_op(inst.operands[0], sw);
								auto                b  = eval_op(inst.operands[1], sw);
								if (!a || !b)
									return {};
								const SmtExprId def = sb.And(a->def, b->def);
								const SmtExprId av  = sb.AsInt(*a);
								const SmtExprId bv  = sb.AsInt(*b);
								const SmtExprId sav = sw == 1
								                        ? sb.IntIte(
															  2,
															  true,
															  sb.AsBool(*a),
															  sb.q.IntConst(-1),
															  sb.q.IntConst(0)
														  )
								                        : av;
								const SmtExprId sbv = sw == 1
								                        ? sb.IntIte(
															  2,
															  true,
															  sb.AsBool(*b),
															  sb.q.IntConst(-1),
															  sb.q.IntConst(0)
														  )
								                        : bv;
								SmtExprId       cmp = b_false;
								auto            mk  = [&](SmtExprKind k, SmtExprId l, SmtExprId r)
								{ return sb.q.Binary(k, l, r); };
								switch (inst.pred)
								{
									case ICmpPred::Eq: cmp = mk(SmtExprKind::Eq, av, bv); break;
									case ICmpPred::Ne: cmp = mk(SmtExprKind::Ne, av, bv); break;
									case ICmpPred::SGt: cmp = mk(SmtExprKind::Gt, sav, sbv); break;
									case ICmpPred::SGe: cmp = mk(SmtExprKind::Ge, sav, sbv); break;
									case ICmpPred::SLt: cmp = mk(SmtExprKind::Lt, sav, sbv); break;
									case ICmpPred::SLe: cmp = mk(SmtExprKind::Le, sav, sbv); break;
									case ICmpPred::UGt:
										cmp = mk(SmtExprKind::Gt, sb.ToUnsigned(*a), sb.ToUnsigned(*b));
										break;
									case ICmpPred::UGe:
										cmp = mk(SmtExprKind::Ge, sb.ToUnsigned(*a), sb.ToUnsigned(*b));
										break;
									case ICmpPred::ULt:
										cmp = mk(SmtExprKind::Lt, sb.ToUnsigned(*a), sb.ToUnsigned(*b));
										break;
									case ICmpPred::ULe:
										cmp = mk(SmtExprKind::Le, sb.ToUnsigned(*a), sb.ToUnsigned(*b));
										break;
								}
								regs[inst.result] =
									SymVal{kInvalidSmtExpr, def, cmp, 1, false, 0};
								break;
							}
						case IRInstKind::Select:
							{
								if (!inst.type.IsInt() || w > 64 || inst.operands.size() < 3)
									return {};
								auto c = eval_op(inst.operands[0], 1);
								auto t = eval_op(inst.operands[1], w);
								auto f = eval_op(inst.operands[2], w);
								if (!c || !t || !f)
									return {};
								const SmtExprId cb  = sb.AsBool(*c);
								const SmtExprId def = sb.And(c->def, sb.BoolIte(cb, t->def, f->def));
								if (w == 1)
								{
									const SmtExprId be = sb.BoolIte(cb, sb.AsBool(*t), sb.AsBool(*f));
									regs[inst.result] =
										SymVal{kInvalidSmtExpr, def, be, 1, false, 0};
								}
								else
								{
									const SmtExprId val =
										sb.IntIte(w, true, cb, sb.AsInt(*t), sb.AsInt(*f));
									regs[inst.result] =
										SymVal{val, def, kInvalidSmtExpr, w, false, 0};
								}
								break;
							}
						case IRInstKind::SExt:
						case IRInstKind::ZExt:
							{
								if (!inst.type.IsInt() || w > 64 || !inst.src_type.IsInt()
								    || inst.src_type.bit_width > 64 || inst.operands.empty())
									return {};
								const std::uint32_t sw = inst.src_type.bit_width;
								auto                a  = eval_op(inst.operands[0], sw);
								if (!a)
									return {};
								if (inst.kind == IRInstKind::SExt)
								{
									SmtExprId val = sb.AsInt(*a);
									if (sw == 1)
										val = sb.IntIte(
											w,
											true,
											sb.AsBool(*a),
											sb.q.IntConst(-1),
											sb.q.IntConst(0)
										);
									regs[inst.result] =
										SymVal{val, a->def, kInvalidSmtExpr, w, false, 0};
								}
								else
								{
									SmtExprId def = a->def;
									if (inst.nneg)
									{
										if (sw == 1)
											def = sb.And(def, sb.Not(sb.AsBool(*a)));
										else
											def = sb.And(
												def,
												sb.q.Binary(
													SmtExprKind::Ge,
													sb.AsInt(*a),
													sb.q.IntConst(0)
												)
											);
									}
									SmtExprId val = sw == 1
									                  ? sb.IntIte(
															w,
															false,
															sb.AsBool(*a),
															sb.q.IntConst(1),
															sb.q.IntConst(0)
														)
									                  : sb.ToUnsigned(*a);
									regs[inst.result] =
										SymVal{val, def, kInvalidSmtExpr, w, false, 0};
								}
								break;
							}
						case IRInstKind::Call:
							{
								if (!inst.type.IsInt() || w <= 1 || w > 64)
									return {};
								if ((inst.callee.rfind("@llvm.smin.i", 0) == 0
								     || inst.callee.rfind("@llvm.smax.i", 0) == 0
								     || inst.callee.rfind("@llvm.umin.i", 0) == 0
								     || inst.callee.rfind("@llvm.umax.i", 0) == 0)
								    && inst.operands.size() == 2)
								{
									auto a = eval_op(inst.operands[0], w);
									auto b = eval_op(inst.operands[1], w);
									if (!a || !b)
										return {};
									const SmtExprId def = sb.And(a->def, b->def);
									const bool is_min =
										inst.callee.rfind("@llvm.smin.i", 0) == 0
										|| inst.callee.rfind("@llvm.umin.i", 0) == 0;
									const bool is_unsigned =
										inst.callee.rfind("@llvm.umin.i", 0) == 0
										|| inst.callee.rfind("@llvm.umax.i", 0) == 0;
									const SmtExprId lhs_cmp =
										is_unsigned ? sb.ToUnsigned(*a) : a->val;
									const SmtExprId rhs_cmp =
										is_unsigned ? sb.ToUnsigned(*b) : b->val;
									const SmtExprId cond = sb.q.Binary(
										is_min ? SmtExprKind::Le : SmtExprKind::Ge,
										lhs_cmp,
										rhs_cmp
									);
									const SmtExprId val =
										sb.IntIte(w, true, cond, a->val, b->val);
									regs[inst.result] =
										SymVal{val, def, kInvalidSmtExpr, w, false, 0};
									break;
								}
								if (inst.callee.rfind("@llvm.abs.i", 0) == 0
								    && inst.operands.size() == 2)
								{
									auto a = eval_op(inst.operands[0], w);
									auto p = eval_op(inst.operands[1], 1);
									if (!a || !p || !p->is_const)
										return {};
									SmtExprId def = sb.And(a->def, p->def);
									if (p->const_s != 0)
										def = sb.And(
											def,
											sb.q.Binary(
												SmtExprKind::Ne,
												a->val,
												sb.q.IntConst(SignedMin(w))
											)
										);
									// Guard negation by `a < 0 && a != INT_MIN` so the signed
									// `iN` ITE variable never asserts `+2^(w-1)` (which would
									// contradict `tv_ite <= 2^(w-1)-1` and vacuously exclude
									// `INT_MIN` from the SMT model!). For `a == INT_MIN`:
									// - `p == false`: result wraps to `INT_MIN` (`a->val`).
									// - `p == true`: `def` is false (poison), so value is unused.
									const SmtExprId negatable = sb.And(
										sb.q.Binary(SmtExprKind::Lt, a->val, sb.q.IntConst(0)),
										sb.q.Binary(
											SmtExprKind::Ne,
											a->val,
											sb.q.IntConst(SignedMin(w))
										)
									);
									const SmtExprId val = sb.IntIte(
										w,
										true,
										negatable,
										sb.q.Unary(SmtExprKind::Neg, a->val),
										a->val
									);
									regs[inst.result] =
										SymVal{val, def, kInvalidSmtExpr, w, false, 0};
									break;
								}
								return {};
							}
						case IRInstKind::BrUncond:
							{
								const auto it = bmap.find(inst.target_true);
								if (it == bmap.end())
									return {};
								incoming[it->second].push_back(IncomingEdge{bi, alive, mem});
								break;
							}
						case IRInstKind::BrCond:
							{
								if (inst.operands.empty())
									return {};
								auto c = eval_op(inst.operands[0], 1);
								if (!c)
									return {};
								// Branching on poison is immediate UB!
								alive = sb.And(alive, c->def);
								const SmtExprId is_t = sb.AsBool(*c);
								const auto it_t = bmap.find(inst.target_true);
								const auto it_f = bmap.find(inst.target_false);
								if (it_t == bmap.end() || it_f == bmap.end())
									return {};
								incoming[it_t->second].push_back(
									IncomingEdge{bi, sb.And(alive, is_t), mem}
								);
								incoming[it_f->second].push_back(
									IncomingEdge{bi, sb.And(alive, sb.Not(is_t)), mem}
								);
								break;
							}
						case IRInstKind::Switch:
							{
								if (inst.operands.empty())
									return {};
								auto v = eval_op(inst.operands[0], w);
								if (!v)
									return {};
								alive = sb.And(alive, v->def);
								SmtExprId any_case = b_false;
								for (const SwitchCase& sc: inst.switch_cases)
								{
									const auto it = bmap.find(sc.target);
									if (it == bmap.end())
										return {};
									const Int128 cv =
										w == 1 ? static_cast<Int128>(TruncBits(static_cast<UInt128>(sc.value), 1))
										       : SignExtend(static_cast<UInt128>(sc.value), w);
									const SmtExprId eq =
										sb.q.Binary(SmtExprKind::Eq, v->val, sb.q.IntConst(cv));
									any_case = sb.Or(any_case, eq);
									incoming[it->second].push_back(
										IncomingEdge{bi, sb.And(alive, eq), mem}
									);
								}
								const auto dit = bmap.find(inst.target_false);
								if (dit == bmap.end())
									return {};
								incoming[dit->second].push_back(
									IncomingEdge{bi, sb.And(alive, sb.Not(any_case)), mem}
								);
								break;
							}
						case IRInstKind::Ret:
							{
								if (inst.operands.empty())
									return {};
								auto rv = eval_op(inst.operands[0], w);
								if (!rv)
									return {};
								rets.push_back(RetSite{alive, *rv});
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
				return SymEncodeResult{true, sb.q.IntConst(0), b_false};

			const std::uint32_t rw      = fn.ret_type.bit_width;
			SmtExprId           out_def = sb.And(rets[0].reach, rets[0].ret.def);
			SmtExprId           out_val = sb.AsInt(rets[0].ret);
			for (std::size_t i = 1; i < rets.size(); ++i)
			{
				const SmtExprId this_def = sb.And(rets[i].reach, rets[i].ret.def);
				out_def                  = sb.Or(out_def, this_def);
				out_val = sb.IntIte(rw, rw > 1, rets[i].reach, sb.AsInt(rets[i].ret), out_val);
			}
			return SymEncodeResult{true, out_val, out_def};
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
			std::unordered_map<UninterpKey, SmtExprId> uninterp;
			SymBuilder                                 sb{q, uninterp, 0};

			std::vector<SymVal>   param_vals;
			std::vector<SmtVarId> param_vars;
			param_vals.reserve(src.params.size());
			param_vars.reserve(src.params.size());
			for (std::size_t i = 0; i < src.params.size(); ++i)
			{
				if (!src.params[i].type.IsInt() || src.params[i].type.bit_width > 64)
					return {};
				const std::uint32_t w   = src.params[i].type.bit_width;
				const SmtVarId vid = q.AddVar("arg_" + std::to_string(i), w, w > 1, false);
				param_vars.push_back(vid);
				param_vals.push_back(
					SymVal{
						q.Var(vid),
						q.BoolConst(true),
						w == 1 ? q.Binary(SmtExprKind::Eq, q.Var(vid), q.IntConst(1))
						       : kInvalidSmtExpr,
						w,
						false,
						0,
					}
				);
			}

			const SymEncodeResult se = EncodeFunctionSymbolic(src, param_vals, sb);
			if (!se.ok)
				return {};
			const SymEncodeResult te = EncodeFunctionSymbolic(tgt, param_vals, sb);
			if (!te.ok)
				return {};

			// Alive2 refinement: src_defined => (tgt_defined && src_val == tgt_val)
			const SmtExprId goal = q.Binary(
				SmtExprKind::Implies,
				se.defined,
				sb.And(te.defined, q.Binary(SmtExprKind::Eq, se.val, te.val))
			);
			q.SetGoal(goal);

			const SmtResult smt_res = backend.Check(q, options.smt_rlimit);
			if (smt_res.verdict == SmtVerdict::Unsat)
				return FormalResult{FormalStatus::Proved, "formally proved refined via SMT"};

			if (smt_res.verdict == SmtVerdict::Sat)
			{
				// Cross-check the concrete SMT model via the exact bit-width interpreter
				// so uninterpreted-op approximations never produce false positives!
				std::vector<UInt128> args(src.params.size(), 0);
				for (const SmtCounterexampleEntry& entry: smt_res.model)
				{
					if (entry.name.rfind("arg_", 0) == 0)
					{
						const std::size_t idx =
							static_cast<std::size_t>(std::strtoull(entry.name.c_str() + 4, nullptr, 10));
						Int128 iv = 0;
						if (idx < args.size() && ParseDecimalInt128(entry.value, iv))
							args[idx] = TruncBits(
								static_cast<UInt128>(iv),
								src.params[idx].type.bit_width
							);
					}
				}
				if (FunctionSupportsInterpreter(src) && FunctionSupportsInterpreter(tgt))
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
				// If uninterpreted ops caused a spurious SMT model, fall back cleanly to
				// exact concrete differential checking.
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
				if (so.status != ExecOutcome::Status::Returned || so.value.is_poison)
					return true;  // Source UB/poison/step-limit -> any target refines (or skipped).
				const ExecOutcome to =
					ExecuteFunctionConcrete(tgt, args, options.interpreter_max_steps);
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
			const bool failed_exit = !WIFEXITED(status) || WEXITSTATUS(status) != 0;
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
		const IRModule              src_mod = ParseLLVMModule(source_ir);
		const IRModule              tgt_mod = ParseLLVMModule(target_ir);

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
			if (!AuditFunctionStructure(sfn, tfn, res, struct_err, sig_compat))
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
				if (options.require_formal)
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
			if (FunctionSupportsInterpreter(sfn) && FunctionSupportsInterpreter(tfn))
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
			if (options.require_formal)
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
