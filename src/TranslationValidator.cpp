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
#include <functional>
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
			bool                     nsw                 = false;
			bool                     nuw                 = false;
			bool                     exact               = false;
			bool                     disjoint            = false;
			bool                     nneg                = false;
			bool                     inbounds            = false;
			bool                     nusw                = false;
			bool                     icmp_samesign       = false;
			bool                     is_volatile         = false;
			bool                     is_atomic           = false;
			bool                     has_dynamic_alloca  = false;
			bool                     switch_parse_failed = false;
			bool                     has_unmodeled_md    = false;
			bool                     has_unmodeled_flag  = false;
			std::uint64_t            align               = 1;
			ICmpPred                 pred                = ICmpPred::Eq;
			std::vector<IROperand>   operands;
			std::vector<PhiIncoming> phi_incomings;
			std::vector<SwitchCase>  switch_cases;
			std::string              target_true;
			std::string              target_false;
			std::string              callee;
			std::string              call_conv;
			std::string              call_ret_ext_attr;
			std::vector<std::string> call_arg_ext_attrs;
			bool                     call_ret_noundef        = false;
			bool                     call_ret_has_range      = false;
			std::uint32_t            call_ret_range_width    = 0;
			UInt128                  call_ret_range_lo       = 0;
			UInt128                  call_ret_range_hi       = 0;
			bool                     call_has_unmodeled_attr = false;
			std::vector<bool>        call_arg_noundef;
			std::vector<std::string> call_arg_range_attrs;
			bool                     has_nobuiltin        = false;
			bool                     has_range_md         = false;
			bool                     has_noundef_md       = false;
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
			IRType        type;
			std::string   name;
			std::string   ext_attr;  // "", "zeroext", or "signext"
			bool          is_noundef          = false;
			bool          is_nonnull          = false;
			bool          is_noalias          = false;
			bool          is_writable         = false;
			bool          is_readonly         = false;
			bool          is_writeonly        = false;
			bool          is_readnone         = false;
			bool          has_capture_attr    = false;
			bool          has_unmodeled_attr  = false;
			bool          is_inreg            = false;
			bool          is_sret_or_byval    = false;
			std::uint64_t deref_bytes         = 0;
			std::uint64_t deref_or_null_bytes = 0;
			std::string   range_attr;
			std::uint64_t align_bytes         = 0;
			std::string   abi_extra_attrs;
		};

		struct IRFunction
		{
			std::string          name;
			std::string          resolved_header;
			bool                 is_internal           = false;
			bool                 is_variadic           = false;
			bool                 null_pointer_is_valid = false;
			bool                 is_noreturn           = false;
			bool                 mem_arg_can_read      = true;
			bool                 mem_arg_can_write     = true;
			bool                 mem_other_can_read    = true;
			bool                 mem_other_can_write   = true;
			bool                 has_unmodeled_mem_attr = false;
			std::string          calling_conv;
			IRType               ret_type;
			std::string          ret_ext_attr;  // "", "zeroext", or "signext"
			bool                 ret_noundef             = false;
			bool                 ret_nonnull             = false;
			bool                 ret_has_range           = false;
			bool                 ret_has_unmodeled_attr  = false;
			std::uint32_t        ret_range_width         = 0;
			Int128               ret_range_lo            = 0;
			Int128               ret_range_hi            = 0;
			std::vector<IRParam> params;
			std::vector<IRBlock> blocks;
			bool                 calls_abort            = false;
			bool                 calls_calloc           = false;
			bool                 calls_nobuiltin_calloc = false;
			bool                 calls_builtin_calloc   = false;
			bool                 has_literal_ret_poison = false;
			bool                 has_unreachable        = false;
			bool                 has_load_range_md      = false;
			bool                 has_load_noundef_md    = false;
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
			    || tok == "ccc" || tok == "coldcc" || tok == "tailcc" || tok == "preserve_mostcc"
			    || tok == "preserve_allcc" || tok == "swiftcc" || tok == "ghccc"
			    || tok == "local_unnamed_addr" || tok == "unnamed_addr" || tok == "align")
				return true;
			if (tok.rfind("range(", 0) == 0 || tok.rfind("dereferenceable(", 0) == 0
			    || tok.rfind("dereferenceable_or_null(", 0) == 0 || tok.rfind("align(", 0) == 0
			    || tok.rfind("alignstack(", 0) == 0 || tok.rfind("sret(", 0) == 0
			    || tok.rfind("byval(", 0) == 0 || tok.rfind("byref(", 0) == 0
			    || tok.rfind("captures(", 0) == 0 || tok.rfind("nofpclass(", 0) == 0
			    || tok.rfind("memory(", 0) == 0 || tok.rfind("dead_on_return", 0) == 0
			    || tok.rfind("allocsize(", 0) == 0 || tok.rfind("initializes(", 0) == 0)
				return true;
			return false;
		}

		bool IsHarmlessMetadataTag(std::string_view tag)
		{
			return tag == "!dbg" || tag == "!prof" || tag == "!llvm.loop"
			    || tag == "!annotation" || tag == "!srcloc";
		}

		bool HasUnmodeledTrailingMetadata(std::string_view sv, bool allow_load_md = false)
		{
			bool in_str = false;
			int  depth  = 0;
			for (std::size_t i = 0; i < sv.size(); ++i)
			{
				const char c = sv[i];
				if (c == '"' && (i == 0 || sv[i - 1] != '\\'))
				{
					in_str = !in_str;
					continue;
				}
				if (in_str)
					continue;
				if (c == '(' || c == '[' || c == '{')
				{
					++depth;
					continue;
				}
				if ((c == ')' || c == ']' || c == '}') && depth > 0)
				{
					--depth;
					continue;
				}
				if (depth == 0 && c == ',')
				{
					std::size_t p = i + 1;
					while (p < sv.size() && std::isspace(static_cast<unsigned char>(sv[p])))
						++p;
					if (p < sv.size() && sv[p] == '!')
					{
						std::size_t q = p + 1;
						while (q < sv.size() && !std::isspace(static_cast<unsigned char>(sv[q]))
						       && sv[q] != ',' && sv[q] != '(' && sv[q] != '{')
							++q;
						const std::string_view tag = sv.substr(p, q - p);
						if (IsHarmlessMetadataTag(tag))
							continue;
						if (allow_load_md && (tag == "!range" || tag == "!noundef"))
							continue;
						return true;
					}
				}
			}
			return false;
		}

		bool IsSupportedIntrinsic(std::string_view callee);

		void ParseFunctionMemoryAttrs(
			std::string_view                                     header,
			const std::unordered_map<std::string, std::string>& attr_groups,
			IRFunction&                                          fn
		)
		{
			// Locate the function-level attribute list strictly after `@name(...)`.
			bool        in_str = false;
			std::size_t at_pos = std::string_view::npos;
			for (std::size_t i = 0; i < header.size(); ++i)
			{
				const char c = header[i];
				if (c == '"' && (i == 0 || header[i - 1] != '\\'))
				{
					in_str = !in_str;
					continue;
				}
				if (!in_str && c == '@')
				{
					at_pos = i;
					break;
				}
			}
			if (at_pos == std::string_view::npos)
				return;
			in_str             = false;
			std::size_t lparen = std::string_view::npos;
			for (std::size_t i = at_pos + 1; i < header.size(); ++i)
			{
				const char c = header[i];
				if (c == '"' && header[i - 1] != '\\')
				{
					in_str = !in_str;
					continue;
				}
				if (!in_str && c == '(')
				{
					lparen = i;
					break;
				}
			}
			if (lparen == std::string_view::npos)
				return;
			const std::size_t after_params = SkipBalanced(header, lparen);
			if (after_params <= lparen + 1 || after_params >= header.size())
				return;
			std::size_t body_brace = header.size();
			in_str                 = false;
			int dep                = 0;
			for (std::size_t i = after_params; i < header.size(); ++i)
			{
				const char c = header[i];
				if (c == '"' && header[i - 1] != '\\')
					in_str = !in_str;
				else if (!in_str)
				{
					if (c == '(')
						++dep;
					else if (c == ')' && dep > 0)
						--dep;
					else if (c == '{' && dep == 0)
					{
						body_brace = i;
						break;
					}
				}
			}
			const std::string_view suffix =
				Trim(header.substr(after_params, body_brace - after_params));

			auto parse_modref = [](std::string_view eff, bool& can_r, bool& can_w) -> bool
			{
				eff = Trim(eff);
				if (eff == "none")
				{
					can_r = false;
					can_w = false;
					return true;
				}
				if (eff == "read")
				{
					can_r = true;
					can_w = false;
					return true;
				}
				if (eff == "write")
				{
					can_r = false;
					can_w = true;
					return true;
				}
				if (eff == "readwrite")
				{
					can_r = true;
					can_w = true;
					return true;
				}
				return false;
			};

			auto apply_token = [&](std::string_view tok)
			{
				if (tok.empty() || tok == "{" || tok == "}")
					return;
				if (tok == "noreturn")
				{
					fn.is_noreturn = true;
					return;
				}
				if (tok == "readnone" || tok == "inaccessiblememonly")
				{
					fn.mem_arg_can_read    = false;
					fn.mem_arg_can_write   = false;
					fn.mem_other_can_read  = false;
					fn.mem_other_can_write = false;
					return;
				}
				if (tok == "readonly")
				{
					fn.mem_arg_can_write   = false;
					fn.mem_other_can_write = false;
					return;
				}
				if (tok == "writeonly")
				{
					fn.mem_arg_can_read   = false;
					fn.mem_other_can_read = false;
					return;
				}
				if (tok == "argmemonly" || tok == "inaccessiblemem_or_argmemonly")
				{
					fn.mem_other_can_read  = false;
					fn.mem_other_can_write = false;
					return;
				}
				if (tok.rfind("memory(", 0) == 0 && tok.back() == ')')
				{
					const std::string_view inner = Trim(tok.substr(7, tok.size() - 8));
					if (inner.empty())
					{
						fn.has_unmodeled_mem_attr = true;
						return;
					}
					bool def_r = false, def_w = false;
					bool has_def = false;
					bool has_arg = false, arg_r = false, arg_w = false;
					bool has_other = false, other_r = false, other_w = false;
					for (const std::string& clause: SplitTopLevel(inner, ','))
					{
						const std::string_view cv    = Trim(clause);
						const std::size_t      colon = cv.find(':');
						if (colon == std::string_view::npos)
						{
							if (has_def || !parse_modref(cv, def_r, def_w))
							{
								fn.has_unmodeled_mem_attr = true;
								return;
							}
							has_def = true;
						}
						else
						{
							const std::string_view loc = Trim(cv.substr(0, colon));
							const std::string_view eff = Trim(cv.substr(colon + 1));
							bool                   r = false, w = false;
							if (!parse_modref(eff, r, w))
							{
								fn.has_unmodeled_mem_attr = true;
								return;
							}
							if (loc == "argmem")
							{
								has_arg = true;
								arg_r   = r;
								arg_w   = w;
							}
							else if (loc == "other")
							{
								has_other = true;
								other_r   = r;
								other_w   = w;
							}
							else if (loc == "inaccessiblemem" || loc == "errnomem"
							         || loc == "target_mem0" || loc == "target_mem1")
							{
								// Non-observable / errno / target-private locations do not
								// grant `argmem` or `other` access.
							}
							else
							{
								fn.has_unmodeled_mem_attr = true;
								return;
							}
						}
					}
					fn.mem_arg_can_read    = fn.mem_arg_can_read && (has_arg ? arg_r : def_r);
					fn.mem_arg_can_write   = fn.mem_arg_can_write && (has_arg ? arg_w : def_w);
					fn.mem_other_can_read  = fn.mem_other_can_read && (has_other ? other_r : def_r);
					fn.mem_other_can_write = fn.mem_other_can_write && (has_other ? other_w : def_w);
					return;
				}
			};

			std::size_t pos = 0;
			while (pos < suffix.size())
			{
				const std::string tok = ReadToken(suffix, pos);
				if (tok.empty())
					break;
				if (tok[0] == '#')
				{
					const auto it = attr_groups.find(tok);
					if (it == attr_groups.end())
					{
						fn.has_unmodeled_mem_attr = true;
						continue;
					}
					std::string_view grp = Trim(it->second);
					if (grp.size() >= 2 && grp.front() == '{' && grp.back() == '}')
						grp = Trim(grp.substr(1, grp.size() - 2));
					std::size_t gp = 0;
					while (gp < grp.size())
					{
						const std::string gtok = ReadToken(grp, gp);
						if (gtok.empty())
							break;
						apply_token(gtok);
					}
					continue;
				}
				apply_token(tok);
			}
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

		// Normalize LLVM calling convention spellings (including `cc N` / `ccN` numeric IDs)
		// to a canonical form per LLVM 21 `CallingConv.h`.
		std::string NormalizeCallingConv(std::string_view raw)
		{
			raw = Trim(raw);
			if (raw.empty() || raw == "ccc")
				return "ccc";
			if (raw.size() >= 3 && raw.rfind("cc", 0) == 0)
			{
				std::string_view num = raw.substr(2);
				while (!num.empty() && std::isspace(static_cast<unsigned char>(num.front())))
					num.remove_prefix(1);
				UInt128 id = 0;
				if (!num.empty() && ParseDecimalUInt128(num, id))
				{
					switch (static_cast<std::uint64_t>(id))
					{
						case 0: return "ccc";
						case 8: return "fastcc";
						case 9: return "coldcc";
						case 10: return "ghccc";
						case 12: return "webkit_jscc";
						case 13: return "anyregcc";
						case 14: return "preserve_mostcc";
						case 15: return "preserve_allcc";
						case 16: return "swiftcc";
						case 18: return "tailcc";
						case 20: return "swifttailcc";
						case 21: return "preserve_nonecc";
						default: return "cc " + std::to_string(static_cast<std::uint64_t>(id));
					}
				}
			}
			return std::string(raw);
		}

		bool IsCompactNumericCallConvToken(std::string_view t)
		{
			if (t.size() < 3 || t[0] != 'c' || t[1] != 'c')
				return false;
			for (std::size_t i = 2; i < t.size(); ++i)
				if (!std::isdigit(static_cast<unsigned char>(t[i])))
					return false;
			return true;
		}

		bool IsKnownCallConvToken(std::string_view t)
		{
			return t == "ccc" || t == "fastcc" || t == "coldcc" || t == "ghccc"
			    || t == "webkit_jscc" || t == "anyregcc" || t == "preserve_mostcc"
			    || t == "preserve_allcc" || t == "swiftcc" || t == "tailcc"
			    || t == "swifttailcc" || t == "preserve_nonecc"
			    || IsCompactNumericCallConvToken(t);
		}

		bool ParseSingleRangeAttr(
			std::string_view attr,
			std::uint32_t&   w_out,
			UInt128&         lo_out,
			UInt128&         hi_out
		)
		{
			attr = Trim(attr);
			if (attr.size() < 8 || attr.rfind("range(", 0) != 0 || attr.back() != ')')
				return false;
			const std::string_view inner = Trim(attr.substr(6, attr.size() - 7));
			std::size_t            p     = 0;
			const IRType           rty   = ParseType(ReadToken(inner, p));
			if (!rty.IsInt() || rty.bit_width == 0 || rty.bit_width > 128)
				return false;
			const std::string lo_s = ReadToken(inner, p);
			while (p < inner.size()
			       && (std::isspace(static_cast<unsigned char>(inner[p])) || inner[p] == ','))
				++p;
			const std::string hi_s = ReadToken(inner, p);
			while (p < inner.size() && std::isspace(static_cast<unsigned char>(inner[p])))
				++p;
			if (p != inner.size())
				return false;
			Int128 lo_i = 0;
			Int128 hi_i = 0;
			if (!ParseDecimalInt128(lo_s, lo_i) || !ParseDecimalInt128(hi_s, hi_i))
				return false;
			w_out  = rty.bit_width;
			lo_out = TruncBits(static_cast<UInt128>(lo_i), w_out);
			hi_out = TruncBits(static_cast<UInt128>(hi_i), w_out);
			return lo_out != hi_out;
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
				if (IsKnownCallConvToken(t))
				{
					fn.calling_conv = NormalizeCallingConv(t);
					continue;
				}
				if (t == "cc" && i + 1 < toks.size())
				{
					fn.calling_conv = NormalizeCallingConv("cc " + toks[++i]);
					continue;
				}
				if (t == "align" && i + 1 < toks.size())
				{
					fn.ret_has_unmodeled_attr = true;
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
					std::uint32_t rw = 0;
					UInt128       lo_u = 0, hi_u = 0;
					if (!fn.ret_has_range && ParseSingleRangeAttr(t, rw, lo_u, hi_u))
					{
						fn.ret_has_range   = true;
						fn.ret_range_width = rw;
						fn.ret_range_lo    = SignExtend(lo_u, rw);
						fn.ret_range_hi    = SignExtend(hi_u, rw);
					}
					else
					{
						fn.ret_has_unmodeled_attr = true;
					}
					continue;
				}
				if (t == "dso_local" || t == "dso_preemptable" || t == "external" || t == "weak"
				    || t == "weak_odr" || t == "linkonce" || t == "linkonce_odr"
				    || t == "available_externally" || t == "hidden" || t == "protected"
				    || t == "default" || t == "local_unnamed_addr" || t == "unnamed_addr"
				    || t == "inreg")
					continue;
				if (IsReturnOrParamAttr(t))
				{
					fn.ret_has_unmodeled_attr = true;
					continue;
				}
				if (t == "ptr" && i + 1 < toks.size()
				    && toks[i + 1].rfind("addrspace(", 0) == 0)
				{
					ret_tok = t + " " + toks[++i];
					continue;
				}
				ret_tok = t;
			}
			fn.ret_type = ParseType(ret_tok);
			if (fn.ret_has_range
			    && (!fn.ret_type.IsInt() || fn.ret_range_width != fn.ret_type.bit_width))
				fn.ret_has_unmodeled_attr = true;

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
						else if (tok == "noalias")
							param.is_noalias = true;
						else if (tok == "writable")
							param.is_writable = true;
						else if (tok == "readonly")
							param.is_readonly = true;
						else if (tok == "writeonly")
							param.is_writeonly = true;
						else if (tok == "readnone")
							param.is_readnone = true;
						else if (tok == "nocapture" || tok.rfind("captures(", 0) == 0)
							param.has_capture_attr = true;
						else if (tok == "inreg")
							param.is_inreg = true;
						else if (tok == "sret" || tok.rfind("sret(", 0) == 0 || tok == "byval"
						         || tok.rfind("byval(", 0) == 0 || tok.rfind("byref(", 0) == 0)
						{
							param.is_sret_or_byval = true;
							param.abi_extra_attrs += tok + ";";
						}
						else if (tok.rfind("dereferenceable(", 0) == 0 && tok.back() == ')')
						{
							UInt128 n = 0;
							if (ParseDecimalUInt128(
									Trim(std::string_view(tok).substr(16, tok.size() - 17)), n
								))
								param.deref_bytes = static_cast<std::uint64_t>(n);
							else
								param.has_unmodeled_attr = true;
						}
						else if (tok.rfind("dereferenceable_or_null(", 0) == 0 && tok.back() == ')')
						{
							UInt128 n = 0;
							if (ParseDecimalUInt128(
									Trim(std::string_view(tok).substr(24, tok.size() - 25)), n
								))
								param.deref_or_null_bytes = static_cast<std::uint64_t>(n);
							else
								param.has_unmodeled_attr = true;
						}
						else if (tok.rfind("range(", 0) == 0)
						{
							if (!param.range_attr.empty())
								param.has_unmodeled_attr = true;
							else
								param.range_attr = tok;
						}
						else if (tok == "align" && ppos < p_str.size())
						{
							const std::size_t saved = ppos;
							std::string       num   = ReadToken(p_str, ppos);
							UInt128           n     = 0;
							if (ParseDecimalUInt128(num, n))
								param.align_bytes = static_cast<std::uint64_t>(n);
							else
							{
								ppos                     = saved;
								param.has_unmodeled_attr = true;
							}
						}
						else if (tok.rfind("align(", 0) == 0 && tok.back() == ')')
						{
							UInt128 n = 0;
							if (ParseDecimalUInt128(
									Trim(std::string_view(tok).substr(6, tok.size() - 7)), n
								))
								param.align_bytes = static_cast<std::uint64_t>(n);
							else
								param.has_unmodeled_attr = true;
						}
						else if (tok == "nofree")
						{
							// Acyclic functions without deallocation trivially preserve `nofree`.
						}
						else if (!tok.empty() && tok[0] == '%')
							param.name = std::move(tok);
						else if (!tok.empty())
							param.has_unmodeled_attr = true;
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

			auto finish = [&](IRInst out) -> IRInst
			{
				if (out.kind != IRInstKind::Other)
					out.has_unmodeled_md =
						out.has_unmodeled_md
						|| HasUnmodeledTrailingMetadata(rhs, out.kind == IRInstKind::Load);
				return out;
			};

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
				for (std::size_t i = 1; i < parts.size(); ++i)
				{
					std::size_t       pi  = 0;
					const std::string tok = ReadToken(parts[i], pi);
					if (tok == "addrspace" || tok.rfind("addrspace(", 0) == 0)
						inst.has_unmodeled_flag = true;
				}
				inst.align = parse_align_from_parts(parts, 1);
				return finish(std::move(inst));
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
						while (ty_tok == "inrange" || ty_tok.rfind("inrange(", 0) == 0)
						{
							inst.has_unmodeled_flag = true;
							ty_tok = ReadToken(p, pp);
						}
						if (ty_tok.empty() || ty_tok[0] == '!')
							break;
						const IRType      pt      = ParseType(ty_tok);
						const std::string val_tok = ReadToken(p, pp);
						inst.operands.push_back(ParseOperand(val_tok, pt));
					}
				}
				return finish(std::move(inst));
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
					else if (t1 == "!noundef")
					{
						inst.has_noundef_md = true;
					}
					else if (t1 == "align" || IsHarmlessMetadataTag(t1))
					{
					}
					else if (!t1.empty())
					{
						inst.has_unmodeled_md = true;
					}
				}
				return finish(std::move(inst));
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
					if (t1 == "align" || IsHarmlessMetadataTag(t1))
					{
					}
					else if (!t1.empty())
					{
						inst.has_unmodeled_md = true;
					}
				}
				return finish(std::move(inst));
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
				return finish(std::move(inst));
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
				inst.kind        = IRInstKind::ICmp;
				std::string pred = ReadToken(rhs, pos);
				if (pred == "samesign")
				{
					inst.icmp_samesign = true;
					pred               = ReadToken(rhs, pos);
				}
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
				else inst.has_unmodeled_flag = true;
				inst.src_type = ParseType(ReadToken(rhs, pos));
				inst.type     = ParseType("i1");
				const auto args = SplitTopLevel(Trim(rhs.substr(pos)), ',');
				if (args.size() >= 2)
				{
					inst.operands.push_back(ParseOperand(args[0], inst.src_type));
					std::size_t p2 = 0;
					inst.operands.push_back(ParseOperand(ReadToken(args[1], p2), inst.src_type));
				}
				return finish(std::move(inst));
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
				return finish(std::move(inst));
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
				return finish(std::move(inst));
			}
			if (op == "freeze")
			{
				inst.kind = IRInstKind::Freeze;
				inst.type = ParseType(ReadToken(rhs, pos));
				inst.operands.push_back(ParseOperand(ReadToken(rhs, pos), inst.type));
				return finish(std::move(inst));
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
				return finish(std::move(inst));
			}
			if (op == "br")
			{
				const std::string first = ReadToken(rhs, pos);
				if (first == "label")
				{
					inst.kind        = IRInstKind::BrUncond;
					inst.target_true = StripPrefixPercent(ReadToken(rhs, pos));
					return finish(std::move(inst));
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
				return finish(std::move(inst));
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
				return finish(std::move(inst));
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
				return finish(std::move(inst));
			}
			if (op == "unreachable")
			{
				inst.kind = IRInstKind::Unreachable;
				return finish(std::move(inst));
			}
			if (op == "call")
			{
				inst.kind          = IRInstKind::Call;
				inst.has_nobuiltin = LineHasAttrToken(rhs, "nobuiltin", attr_groups);
				auto parse_call_tail = [&](std::size_t rparen, bool allow_pure_mem_attrs)
				{
					if (rparen >= rhs.size())
						return;
					const std::string_view tail      = Trim(rhs.substr(rparen));
					std::size_t            comma_pos = std::string_view::npos;
					{
						bool in_s = false;
						int  dep  = 0;
						for (std::size_t ti = 0; ti < tail.size(); ++ti)
						{
							const char c = tail[ti];
							if (c == '"' && (ti == 0 || tail[ti - 1] != '\\'))
								in_s = !in_s;
							else if (!in_s)
							{
								if (c == '(' || c == '[' || c == '{')
									++dep;
								else if ((c == ')' || c == ']' || c == '}') && dep > 0)
									--dep;
								else if (c == ',' && dep == 0)
								{
									comma_pos = ti;
									break;
								}
							}
						}
					}
					const std::string_view attr_part =
						comma_pos == std::string_view::npos
							? tail
							: Trim(tail.substr(0, comma_pos));
					auto check_call_attr_tok = [&](std::string_view atok)
					{
						if (atok.empty() || atok == "{" || atok == "}")
							return;
						if (atok == "nounwind" || atok == "willreturn" || atok == "nofree"
						    || atok == "nosync" || atok == "nocallback" || atok == "speculatable"
						    || atok == "nobuiltin" || atok == "cold" || atok == "hot"
						    || atok == "alwaysinline" || atok == "noinline"
						    || atok == "mustprogress" || atok == "norecurse" || atok == "uwtable"
						    || atok.rfind("uwtable(", 0) == 0 || atok[0] == '"')
							return;
						if (allow_pure_mem_attrs
						    && (atok == "readnone" || atok == "readonly"
						        || atok == "memory(none)" || atok == "memory(read)"))
							return;
						inst.call_has_unmodeled_attr = true;
					};
					std::size_t tap = 0;
					while (tap < attr_part.size())
					{
						const std::string tok = ReadToken(attr_part, tap);
						if (tok.empty())
							break;
						if (tok[0] == '#')
						{
							const auto git = attr_groups.find(tok);
							if (git == attr_groups.end())
							{
								inst.call_has_unmodeled_attr = true;
								continue;
							}
							std::string_view grp = Trim(git->second);
							if (grp.size() >= 2 && grp.front() == '{' && grp.back() == '}')
								grp = Trim(grp.substr(1, grp.size() - 2));
							std::size_t gp = 0;
							while (gp < grp.size())
							{
								const std::string gtok = ReadToken(grp, gp);
								if (gtok.empty())
									break;
								if (gtok == "=")
								{
									(void)ReadToken(grp, gp);
									continue;
								}
								check_call_attr_tok(gtok);
							}
							continue;
						}
						check_call_attr_tok(tok);
					}
				};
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
							if (t.empty())
								continue;
							if (t == "align" && pp < pre.size())
							{
								(void)ReadToken(pre, pp);
								inst.call_has_unmodeled_attr = true;
								continue;
							}
							if (IsReturnOrParamAttr(t))
							{
								if (t == "noundef")
									inst.call_ret_noundef = true;
								else
									inst.call_has_unmodeled_attr = true;
								continue;
							}
							if (!rty.empty())
								inst.call_has_unmodeled_attr = true;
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
								bool         arg_nd = false;
								while (ap < arg_str.size())
								{
									std::string t = ReadToken(arg_str, ap);
									if (t == "noundef")
										arg_nd = true;
									else if (t == "zeroext" || t == "signext")
									{
									}
									else if (t == "align" && ap < arg_str.size())
									{
										(void)ReadToken(arg_str, ap);
										inst.call_has_unmodeled_attr = true;
									}
									else if (IsReturnOrParamAttr(t))
										inst.call_has_unmodeled_attr = true;
									else if (!t.empty())
										val = std::move(t);
								}
								inst.operands.push_back(ParseOperand(val, aty));
								inst.call_arg_noundef.push_back(arg_nd);
								inst.call_arg_range_attrs.emplace_back();
							}
						}
						parse_call_tail(rparen, false);
						if (inst.type.IsInt() && inst.operands.size() == 1)
						{
							inst.kind = IRInstKind::InlineAsmBarrier;
							return finish(std::move(inst));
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
							if (t.empty())
								continue;
							if (IsKnownCallConvToken(t))
							{
								inst.call_conv = NormalizeCallingConv(t);
								continue;
							}
							if (t == "cc" && pp < pre.size())
							{
								inst.call_conv = NormalizeCallingConv("cc " + ReadToken(pre, pp));
								continue;
							}
							if (t == "zeroext" || t == "signext")
							{
								inst.call_ret_ext_attr = t;
								continue;
							}
							if (t == "noundef")
							{
								inst.call_ret_noundef = true;
								continue;
							}
							if (t.rfind("range(", 0) == 0 && t.back() == ')')
							{
								std::uint32_t rw = 0;
								UInt128       rlo = 0, rhi = 0;
								if (!inst.call_ret_has_range
								    && ParseSingleRangeAttr(t, rw, rlo, rhi))
								{
									inst.call_ret_has_range   = true;
									inst.call_ret_range_width = rw;
									inst.call_ret_range_lo    = rlo;
									inst.call_ret_range_hi    = rhi;
								}
								else
								{
									inst.call_has_unmodeled_attr = true;
								}
								continue;
							}
							if (t == "align" && pp < pre.size())
							{
								(void)ReadToken(pre, pp);
								inst.call_has_unmodeled_attr = true;
								continue;
							}
							if (IsReturnOrParamAttr(t) || t == "fast" || t == "nnan"
							    || t == "ninf" || t == "nsz" || t == "arcp" || t == "contract"
							    || t == "afn" || t == "reassoc")
							{
								inst.call_has_unmodeled_attr = true;
								continue;
							}
							if (!rty.empty())
								inst.call_has_unmodeled_attr = true;
							rty = std::move(t);
						}
						inst.type = ParseType(rty);
						if (inst.call_ret_has_range
						    && (!inst.type.IsInt()
						        || inst.call_ret_range_width != inst.type.bit_width))
							inst.call_has_unmodeled_attr = true;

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
								std::string  arange;
								bool         arg_nd = false;
								while (ap < arg_str.size())
								{
									std::string t = ReadToken(arg_str, ap);
									if (t.empty())
										continue;
									if (t == "zeroext" || t == "signext")
										aext = t;
									else if (t == "noundef")
										arg_nd = true;
									else if (t == "immarg")
									{
										// Pure immediate-constant constraint marker.
									}
									else if (t.rfind("range(", 0) == 0 && t.back() == ')')
									{
										if (!arange.empty())
											inst.call_has_unmodeled_attr = true;
										else
											arange = t;
									}
									else if (t == "align" && ap < arg_str.size())
									{
										(void)ReadToken(arg_str, ap);
										inst.call_has_unmodeled_attr = true;
									}
									else if (IsReturnOrParamAttr(t))
										inst.call_has_unmodeled_attr = true;
									else
										val = std::move(t);
								}
								inst.operands.push_back(ParseOperand(val, aty));
								inst.call_arg_ext_attrs.push_back(std::move(aext));
								inst.call_arg_noundef.push_back(arg_nd);
								inst.call_arg_range_attrs.push_back(std::move(arange));
							}
						}
						parse_call_tail(rparen, IsSupportedIntrinsic(inst.callee));
					}
				}
				return finish(std::move(inst));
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
			// Locate the function body `{` strictly after `@name(...)` so aggregate return
			// types like `define { i32, i32 } @pair()` or quoted names containing `{` never
			// terminate multiline header joining prematurely.
			auto has_body_open_brace = [](std::string_view s) -> bool
			{
				bool        in_str = false;
				std::size_t at_pos = std::string_view::npos;
				for (std::size_t i = 0; i < s.size(); ++i)
				{
					const char c = s[i];
					if (c == '"' && (i == 0 || s[i - 1] != '\\'))
					{
						in_str = !in_str;
						continue;
					}
					if (!in_str && c == '@')
					{
						at_pos = i;
						break;
					}
				}
				if (at_pos == std::string_view::npos)
					return false;
				in_str             = false;
				std::size_t lparen = std::string_view::npos;
				for (std::size_t i = at_pos + 1; i < s.size(); ++i)
				{
					const char c = s[i];
					if (c == '"' && s[i - 1] != '\\')
					{
						in_str = !in_str;
						continue;
					}
					if (!in_str && c == '(')
					{
						lparen = i;
						break;
					}
				}
				if (lparen == std::string_view::npos)
					return false;
				const std::size_t after_params = SkipBalanced(s, lparen);
				if (after_params <= lparen + 1 || after_params >= s.size())
					return false;
				in_str          = false;
				int paren_depth = 0;
				for (std::size_t i = after_params; i < s.size(); ++i)
				{
					const char c = s[i];
					if (c == '"' && s[i - 1] != '\\')
					{
						in_str = !in_str;
						continue;
					}
					if (in_str)
						continue;
					if (c == '(')
						++paren_depth;
					else if (c == ')' && paren_depth > 0)
						--paren_depth;
					else if (c == '{' && paren_depth == 0)
						return true;
				}
				return false;
			};
			auto resolve_header_attrs = [&](std::string_view hdr) -> std::string
			{
				std::string out;
				std::size_t p = 0;
				while (p < hdr.size())
				{
					const std::string tok = ReadToken(hdr, p);
					if (tok.empty())
						break;
					if (!out.empty())
						out.push_back(' ');
					if (tok.size() >= 2 && tok[0] == '#')
					{
						if (const auto it = mod.attr_groups.find(tok); it != mod.attr_groups.end())
						{
							out += it->second;
							continue;
						}
					}
					out += tok;
				}
				return out;
			};
			for (std::size_t li = 0; li < lines.size(); ++li)
			{
				const std::string& line = lines[li];
				if (line.size() < 7 || line.rfind("define", 0) != 0
				    || !std::isspace(static_cast<unsigned char>(line[6])))
					continue;
				IRFunction    fn;
				std::uint32_t next_anon_reg = 0;
				// Join multi-line `define ... {` function headers before parsing signature
				// and function-level attributes (ignoring `{` in return types, quotes, or parens).
				std::string   header = line;
				while (!has_body_open_brace(header) && li + 1 < lines.size())
				{
					++li;
					if (!lines[li].empty())
					{
						header.push_back(' ');
						header += lines[li];
					}
				}
				if (!ParseDefineHeader(header, fn, next_anon_reg))
				{
					++mod.unparsed_defines;
					continue;
				}
				fn.resolved_header = resolve_header_attrs(header);
				fn.null_pointer_is_valid =
					LineHasAttrToken(header, "null_pointer_is_valid", mod.attr_groups);
				ParseFunctionMemoryAttrs(header, mod.attr_groups, fn);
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
					if (inst.kind == IRInstKind::Load && inst.has_noundef_md)
						fn.has_load_noundef_md = true;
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
				 && NormalizeCallingConv(src.calling_conv) == NormalizeCallingConv(tgt.calling_conv)
				 && src.is_variadic == tgt.is_variadic && src.params.size() == tgt.params.size());
			if (signature_compatible && src.null_pointer_is_valid && !tgt.null_pointer_is_valid)
			{
				if (src.is_internal)
				{
					signature_compatible = false;
				}
				else
				{
					failure_detail =
						"optimizer dropped `null_pointer_is_valid` precondition on `"
						+ src.name + "`";
					AddCodegenError(
						res,
						"LLVM translation validation failed for `" + src.name + "`",
						failure_detail
					);
					return false;
				}
			}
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
					// Reject target strengthening parameter preconditions on exported functions
					// (introduces new UB for external callers). Compare effective non-null
					// contracts using each function's own `null_pointer_is_valid` state and
					// address space, normalize nullable dereferenceability when effective
					// non-null holds, and verify semantic `range(iW lo, hi)` inclusion
					// (including wrapping modular intervals).
					const bool src_eff_nonnull =
						sp.is_nonnull
						|| (sp.type.raw == "ptr" && !src.null_pointer_is_valid
						    && sp.deref_bytes > 0u);
					const bool tgt_eff_nonnull =
						tp.is_nonnull
						|| (tp.type.raw == "ptr" && !tgt.null_pointer_is_valid
						    && tp.deref_bytes > 0u);
					const std::uint64_t src_nullable_deref =
						std::max(sp.deref_bytes, sp.deref_or_null_bytes);
					const std::uint64_t src_eff_deref =
						src_eff_nonnull ? src_nullable_deref : sp.deref_bytes;
					const std::uint64_t tgt_eff_deref =
						tgt_eff_nonnull ? std::max(tp.deref_bytes, tp.deref_or_null_bytes)
						                : tp.deref_bytes;
					const std::uint64_t src_align = sp.align_bytes == 0u ? 1u : sp.align_bytes;
					const std::uint64_t tgt_align = tp.align_bytes == 0u ? 1u : tp.align_bytes;
					bool                range_strengthened = false;
					if (!tp.range_attr.empty() && tp.range_attr != sp.range_attr)
					{
						if (sp.range_attr.empty())
							range_strengthened = true;
						else
						{
							std::uint32_t sw = 0, tw = 0;
							UInt128       slo = 0, shi = 0, tlo = 0, thi = 0;
							if (!ParseSingleRangeAttr(sp.range_attr, sw, slo, shi)
							    || !ParseSingleRangeAttr(tp.range_attr, tw, tlo, thi) || sw != tw)
								range_strengthened = true;
							else
							{
								const UInt128 t_len = TruncBits(thi - tlo, sw);
								const UInt128 s_len = TruncBits(shi - slo, sw);
								const UInt128 s_off = TruncBits(slo - tlo, sw);
								// Valid weakening iff modular interval `[slo, shi) ⊆ [tlo, thi)`.
								const bool contained =
									t_len > 0 && s_len > 0 && s_off < t_len
									&& s_len <= (t_len - s_off);
								range_strengthened = !contained;
							}
						}
					}
					// Note: under LLVM 21 LangRef, `dereferenceable(N)` without `noundef`
					// produces poison (not immediate UB) on an `undef`/poison argument, so
					// adding `noundef` when absent in `src` remains a precondition strengthening.
					if ((!sp.is_noundef && tp.is_noundef)
					    || (!src_eff_nonnull && tgt_eff_nonnull)
					    || (!sp.is_noalias && tp.is_noalias)
					    || (!sp.is_writable && tp.is_writable)
					    || (tgt_eff_deref > src_eff_deref)
					    || (tp.deref_or_null_bytes > src_nullable_deref)
					    || range_strengthened
					    || (tgt_align > src_align))
					{
						if (src.is_internal)
						{
							signature_compatible = false;
							break;
						}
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
			    || callee.rfind("@llvm.bitreverse.i", 0) == 0
			    || callee == "@llvm.x86.bmi.bzhi.32" || callee == "@llvm.x86.bmi.bzhi.64";
		}

		bool FunctionSupportsInterpreter(const IRFunction& fn)
		{
			if (!fn.ret_type.IsInt() || fn.blocks.empty() || fn.ret_has_unmodeled_attr
			    || fn.is_noreturn || fn.has_unmodeled_mem_attr)
				return false;
			for (const IRParam& p: fn.params)
			{
				if (!p.type.IsInt() || p.has_unmodeled_attr)
					return false;
				if (!p.range_attr.empty())
				{
					std::uint32_t rw = 0;
					UInt128       rlo = 0, rhi = 0;
					if (!ParseSingleRangeAttr(p.range_attr, rw, rlo, rhi)
					    || rw != p.type.bit_width)
						return false;
				}
			}
			std::unordered_map<std::string, std::uint32_t> local_alloca_widths;
			for (const IRBlock& b: fn.blocks)
				for (const IRInst& inst: b.insts)
					if (inst.kind == IRInstKind::Alloca)
					{
						if (!inst.type.IsInt() || inst.has_dynamic_alloca)
							return false;
						local_alloca_widths[inst.result] = inst.type.bit_width;
					}
			for (const IRBlock& b: fn.blocks)
			{
				for (const IRInst& inst: b.insts)
				{
					if (inst.has_unmodeled_md || inst.has_unmodeled_flag
					    || inst.call_has_unmodeled_attr)
						return false;
					switch (inst.kind)
					{
						case IRInstKind::Alloca: break;
						case IRInstKind::Load:
							if (!inst.type.IsInt() || inst.has_noundef_md || inst.is_volatile
							    || inst.is_atomic || inst.operands.empty()
							    || inst.operands[0].kind != IROperand::Kind::Reg)
								return false;
							if (const auto ait = local_alloca_widths.find(inst.operands[0].name);
							    ait == local_alloca_widths.end()
							    || ait->second != inst.type.bit_width)
								return false;
							break;
						case IRInstKind::Store:
							if (!inst.type.IsInt() || inst.has_noundef_md || inst.is_volatile
							    || inst.is_atomic || inst.operands.size() < 2
							    || inst.operands[1].kind != IROperand::Kind::Reg)
								return false;
							if (const auto ait = local_alloca_widths.find(inst.operands[1].name);
							    ait == local_alloca_widths.end()
							    || ait->second != inst.type.bit_width)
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
							for (std::size_t ai = 0; ai < inst.call_arg_range_attrs.size(); ++ai)
							{
								if (!inst.call_arg_range_attrs[ai].empty())
								{
									std::uint32_t rw = 0;
									UInt128       rlo = 0, rhi = 0;
									if (ai >= inst.operands.size()
									    || !inst.operands[ai].type.IsInt()
									    || !ParseSingleRangeAttr(
											   inst.call_arg_range_attrs[ai], rw, rlo, rhi
										   )
									    || rw != inst.operands[ai].type.bit_width)
										return false;
								}
							}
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
			if ((callee == "@llvm.x86.bmi.bzhi.32" || callee == "@llvm.x86.bmi.bzhi.64")
			    && args.size() == 2)
			{
				const std::uint32_t expected_w = (callee == "@llvm.x86.bmi.bzhi.64") ? 64u : 32u;
				if (w != expected_w)
				{
					out.valid = false;
					return out;
				}
				if (args[0].is_poison || args[1].is_poison)
				{
					out.is_poison = true;
					return out;
				}
				const UInt128       v = TruncBits(args[0].bits, w);
				const std::uint32_t n = static_cast<std::uint32_t>(args[1].bits & 0xffu);
				if (n >= w)
					out.bits = v;
				else
					out.bits = v & ((UInt128{1} << n) - 1u);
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
				const std::uint32_t w   = fn.params[i].type.bit_width;
				ConcreteVal         pv{TruncBits(arg_bits[i], w), w, false, true};
				if (!fn.params[i].range_attr.empty())
				{
					std::uint32_t rw = 0;
					UInt128       rlo = 0, rhi = 0;
					if (!ParseSingleRangeAttr(fn.params[i].range_attr, rw, rlo, rhi) || rw != w)
						return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
					const UInt128 off = TruncBits(pv.bits - rlo, w);
					const UInt128 len = TruncBits(rhi - rlo, w);
					if (!(off < len))
					{
						if (fn.params[i].is_noundef)
							return ExecOutcome{ExecOutcome::Status::ImmediateUB, {}};
						pv.is_poison = true;
					}
				}
				regs[fn.params[i].name] = pv;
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
									if (inst.icmp_samesign && ((as < 0) != (bs < 0)))
									{
										out.is_poison = true;
									}
									else
									{
										bool r = false;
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
								if (inst.call_has_unmodeled_attr || inst.has_unmodeled_md)
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								std::vector<ConcreteVal> cargs;
								cargs.reserve(inst.operands.size());
								for (std::size_t ai = 0; ai < inst.operands.size(); ++ai)
								{
									const IROperand& op = inst.operands[ai];
									ConcreteVal      v  = eval_op(op, op.type.bit_width);
									if (!v.valid)
										return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
									if (ai < inst.call_arg_range_attrs.size()
									    && !inst.call_arg_range_attrs[ai].empty())
									{
										std::uint32_t rw = 0;
										UInt128       rlo = 0, rhi = 0;
										if (!ParseSingleRangeAttr(
												inst.call_arg_range_attrs[ai], rw, rlo, rhi
											)
										    || rw != v.width)
											return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
										if (!v.is_poison)
										{
											const UInt128 off = TruncBits(v.bits - rlo, v.width);
											const UInt128 len = TruncBits(rhi - rlo, v.width);
											if (!(off < len))
												v.is_poison = true;
										}
									}
									if (ai < inst.call_arg_noundef.size()
									    && inst.call_arg_noundef[ai] && v.is_poison)
										return ExecOutcome{ExecOutcome::Status::ImmediateUB, {}};
									cargs.push_back(v);
								}
								ConcreteVal rv = EvalIntrinsicConcrete(inst.callee, w, cargs);
								if (!rv.valid)
									return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
								if (inst.call_ret_has_range)
								{
									if (inst.call_ret_range_width != w)
										return ExecOutcome{ExecOutcome::Status::Unsupported, {}};
									if (!rv.is_poison)
									{
										const UInt128 off =
											TruncBits(rv.bits - inst.call_ret_range_lo, w);
										const UInt128 len = TruncBits(
											inst.call_ret_range_hi - inst.call_ret_range_lo, w
										);
										if (!(off < len))
											rv.is_poison = true;
									}
								}
								if (inst.call_ret_noundef && rv.is_poison)
									return ExecOutcome{ExecOutcome::Status::ImmediateUB, {}};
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
								if (fn.ret_has_range && !rv.is_poison)
								{
									const UInt128 lo =
										TruncBits(static_cast<UInt128>(fn.ret_range_lo), w);
									const UInt128 hi =
										TruncBits(static_cast<UInt128>(fn.ret_range_hi), w);
									const UInt128 off = TruncBits(rv.bits - lo, w);
									const UInt128 len = TruncBits(hi - lo, w);
									if (!(off < len))
										rv.is_poison = true;
								}
								if (fn.ret_noundef && rv.is_poison)
									return ExecOutcome{ExecOutcome::Status::ImmediateUB, {}};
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

		constexpr std::size_t   kMaxNonNoundefParams = 63u;
		constexpr std::uint64_t kMemUndefBit         = std::uint64_t{1} << kMaxNonNoundefParams;

		struct SymVal
		{
			SmtExprId     val        = kInvalidSmtExpr;  // BV(width), or BV(64) for pointers
			SmtExprId     def        = kInvalidSmtExpr;  // Bool: true iff NOT poison
			std::uint32_t width      = 0;
			bool          is_ptr     = false;
			bool          is_const   = false;
			UInt128       const_u    = 0;
			// Pointer provenance for access validity & `noalias` modeling:
			// >=0 formal param index, <=-2 distinct local stack alloca `-(slot_idx + 2)`,
			// -1 unknown/mixed.
			std::int32_t  ptr_origin        = -1;
			// Bitmask of unfrozen non-`noundef` formal params (and `kMemUndefBit`) flowing
			// into `val`, plus `raw_param_idx >= 0` iff `val` directly refers to an unmodified
			// formal param, and `has_undef_overlap` iff any subexpression reconverged `undef`.
			std::uint64_t undef_mask        = 0;
			std::int32_t  raw_param_idx     = -1;
			bool          has_undef_overlap = false;
			// Boolean SMT expression: true iff this value (or its poison state) may depend on
			// an uninitialized local stack byte in `src` (used to distinguish genuine mismatches
			// from spurious counterexamples caused by existential source uninit stack reads).
			SmtExprId     uninit_cond       = kInvalidSmtExpr;
			// Exact non-wrapping signed byte offset from `ptr_origin`'s base address when known
			// statically (allows constant-offset `gep inbounds` and deref extent checks to fold
			// directly against `obj_neg`/`obj_pos` without 64-bit carry-chain bit-blasting).
			bool          has_ptr_const_off = false;
			Int128        ptr_const_off     = 0;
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

		enum class CfgOrderStatus : std::uint8_t
		{
			Acyclic,
			Cyclic,
			TooLarge,
		};

		CfgOrderStatus ClassifyCfgAcyclicity(
			const IRFunction&         fn,
			std::vector<std::size_t>& order,
			std::size_t               max_blocks = 64u
		)
		{
			order.clear();
			const std::size_t n = fn.blocks.size();
			if (n == 0 || n > max_blocks)
				return CfgOrderStatus::TooLarge;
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

			// Iterative 3-color DFS cycle check + reverse postorder from entry block 0.
			std::vector<std::uint8_t>                        color(n, 0);
			std::vector<std::pair<std::size_t, std::size_t>> stack;
			stack.reserve(n);
			color[0] = 1;
			stack.emplace_back(0, 0);
			while (!stack.empty())
			{
				auto& [u, next_idx] = stack.back();
				if (next_idx < succs[u].size())
				{
					const std::size_t v = succs[u][next_idx++];
					if (color[v] == 1)
						return CfgOrderStatus::Cyclic;
					if (color[v] == 0)
					{
						color[v] = 1;
						stack.emplace_back(v, 0);
					}
				}
				else
				{
					color[u] = 2;
					order.push_back(u);
					stack.pop_back();
				}
			}
			std::reverse(order.begin(), order.end());
			return CfgOrderStatus::Acyclic;
		}

		bool ComputeTopologicalOrder(
			const IRFunction&         fn,
			std::vector<std::size_t>& order,
			std::size_t               max_blocks = 64u
		)
		{
			return ClassifyCfgAcyclicity(fn, order, max_blocks) == CfgOrderStatus::Acyclic;
		}

		struct UndefBranchRec
		{
			SmtExprId     alive                = kInvalidSmtExpr;
			SmtExprId     cond                 = kInvalidSmtExpr;
			std::uint64_t undef_mask           = 0;
			bool          has_internal_overlap = false;
		};

		struct UndefSwitchRec
		{
			SmtExprId            alive                = kInvalidSmtExpr;
			SmtExprId            val                  = kInvalidSmtExpr;
			std::uint32_t        width                = 0;
			std::uint64_t        undef_mask           = 0;
			bool                 has_internal_overlap = false;
			std::vector<UInt128> case_vals;
		};

		struct SymEncodeResult
		{
			bool                        ok                           = false;
			bool                        is_void                      = false;
			bool                        wrote_mem                    = false;
			bool                        has_stack_alloca             = false;
			SmtExprId                   read_uninit_cond             = kInvalidSmtExpr;
			SmtExprId                   out_uninit_mem               = kInvalidSmtExpr;
			std::vector<SmtExprId>      init_uninit_false_addrs;
			bool                        has_undef_reconvergence      = false;
			bool                        has_interm_undef_multiuse    = false;
			bool                        has_non_reval_undef_multiuse = false;
			bool                        has_ptr_undef_reconvergence  = false;
			bool                        ret_has_non_const_undef      = false;
			SmtExprId                   val                          = kInvalidSmtExpr;
			SmtExprId                   ub_free                      = kInvalidSmtExpr;
			SmtExprId                   ret_def                      = kInvalidSmtExpr;
			SmtExprId                   out_mem                      = kInvalidSmtExpr;
			SmtExprId                   out_def_mem                  = kInvalidSmtExpr;
			std::vector<UndefBranchRec> undef_branches;
			std::vector<UndefSwitchRec> undef_switches;
			std::vector<std::pair<SmtExprId, std::uint64_t>> stack_slots;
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

		bool FunctionHasInboundsGep(const IRFunction& fn)
		{
			for (const IRBlock& blk: fn.blocks)
				for (const IRInst& inst: blk.insts)
					if (inst.kind == IRInstKind::GetElementPtr && inst.inbounds)
						return true;
			return false;
		}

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
			const IRFunction&                    fn,
			const std::vector<IRParam>&          src_params,
			const std::vector<SymVal>&           param_vals,
			bool                                 is_source,
			bool                                 use_byte_mem,
			SmtExprId                            init_mem,
			SmtExprId                            init_def_mem,
			SmtExprId                            init_stack_uninit,
			const std::vector<SmtExprId>&        init_origin_valid,
			const std::vector<SmtExprId>&        init_origin_writable,
			const std::vector<SmtExprId>&        init_origin_s_lo,
			const std::vector<SmtExprId>&        init_origin_s_hi,
			std::vector<std::vector<SmtExprId>>* undef_leaves,
			SymBuilder&                          sb
		)
		{
			const bool is_void = (fn.ret_type.kind == IRType::Kind::Void);
			if (!is_void && (!fn.ret_type.IsInt() || fn.ret_type.bit_width > 128))
				return {};
			if (fn.is_variadic || fn.is_noreturn)
				return {};
			if (!is_source && (fn.ret_has_unmodeled_attr || fn.has_unmodeled_mem_attr))
				return {};
			bool any_param_has_capture_attr = false;
			for (std::size_t pi = 0; pi < fn.params.size(); ++pi)
			{
				const IRParam& p = fn.params[pi];
				if (p.is_sret_or_byval || p.is_writable)
					return {};
				if (!is_source && p.has_unmodeled_attr)
					return {};
				if (p.has_capture_attr)
					any_param_has_capture_attr = true;
				if (!p.is_noundef && pi >= kMaxNonNoundefParams)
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
				std::size_t   slot_idx  = 0;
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
								for (std::size_t pi = 0; pi < init_origin_valid.size(); ++pi)
								{
									if (init_origin_valid[pi] != kInvalidSmtExpr)
										sb.q.AddPremise(
											sb.Not(sb.q.ArraySelect(init_origin_valid[pi], addr_b))
										);
									if (init_origin_writable[pi] != kInvalidSmtExpr)
										sb.q.AddPremise(
											sb.Not(sb.q.ArraySelect(init_origin_writable[pi], addr_b))
										);
								}
							}
							// Local stack slots are also strictly disjoint from incoming
							// parameter `dereferenceable(N)` / `dereferenceable_or_null(N)`
							// regions (prevents impossible stack/parameter aliasing in SMT).
							const SmtExprId s_last =
								sz == 1u
									? base
									: sb.q.Binary(SmtExprKind::BvAdd, base, sb.q.BvConst(64, sz - 1u));
							for (std::size_t pi = 0; pi < src_params.size(); ++pi)
							{
								if (src_params[pi].type.kind != IRType::Kind::Ptr)
									continue;
								const IRParam& sp_p = src_params[pi];
								const SymVal&  pv_p = param_vals[pi];
								if (sp_p.deref_bytes > 0u)
								{
									const SmtExprId p_last =
										sp_p.deref_bytes == 1u
											? pv_p.val
											: sb.q.Binary(
												  SmtExprKind::BvAdd,
												  pv_p.val,
												  sb.q.BvConst(64, sp_p.deref_bytes - 1u)
											  );
									const SmtExprId disj = sb.Or(
										sb.q.Binary(SmtExprKind::BvULt, s_last, pv_p.val),
										sb.q.Binary(SmtExprKind::BvULt, p_last, base)
									);
									sb.q.AddPremise(sb.q.Binary(SmtExprKind::Implies, pv_p.def, disj));
								}
								if (sp_p.deref_or_null_bytes > 0u)
								{
									const SmtExprId p_last =
										sp_p.deref_or_null_bytes == 1u
											? pv_p.val
											: sb.q.Binary(
												  SmtExprKind::BvAdd,
												  pv_p.val,
												  sb.q.BvConst(64, sp_p.deref_or_null_bytes - 1u)
											  );
									const SmtExprId disj = sb.Or(
										sb.q.Binary(SmtExprKind::BvULt, s_last, pv_p.val),
										sb.q.Binary(SmtExprKind::BvULt, p_last, base)
									);
									const SmtExprId g = sb.And(
										pv_p.def,
										sb.q.Binary(SmtExprKind::Ne, pv_p.val, sb.q.BvConst(64, 0))
									);
									sb.q.AddPremise(sb.q.Binary(SmtExprKind::Implies, g, disj));
								}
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
							StackSlotSpec spec{base, sz, stack_list.size()};
							stack_allocas[inst.result] = spec;
							stack_list.push_back(spec);
						}
					}

			struct IncomingEdge
			{
				std::size_t                                    pred = 0;
				SmtExprId                                      cond = kInvalidSmtExpr;
				std::unordered_map<std::string, SymVal>        local_mem;
				std::unordered_map<std::string, std::uint32_t> promoted_undef_loads;
				SmtExprId                                      byte_mem          = kInvalidSmtExpr;
				SmtExprId                                      byte_def_mem      = kInvalidSmtExpr;
				SmtExprId                                      stack_uninit_mem  = kInvalidSmtExpr;
				std::vector<SmtExprId>                         stack_live;
				std::vector<std::uint64_t>                     stack_undef_mask;
				std::vector<std::size_t>                       leaf_cursor;
				std::uint64_t                                  alive_undef_mask  = 0;
				std::uint64_t                                  freeze_undef_mask = 0;
				std::uint64_t                                  mem_undef_mask    = 0;
			};
			std::vector<std::vector<IncomingEdge>> incoming(n_blocks);

			std::unordered_map<std::string, SymVal> regs;
			for (std::size_t i = 0; i < fn.params.size(); ++i)
				regs[fn.params[i].name] = param_vals[i];

			const SmtExprId b_true  = sb.q.BoolConst(true);
			const SmtExprId b_false = sb.q.BoolConst(false);

			auto ucond = [&](const SymVal& sv) -> SmtExprId
			{
				return sv.uninit_cond == kInvalidSmtExpr ? b_false : sv.uninit_cond;
			};
			auto is_const_true = [&](SmtExprId e) -> bool
			{
				return e != kInvalidSmtExpr && sb.q.Exprs()[e].kind == SmtExprKind::BoolConst
				    && sb.q.Exprs()[e].bool_val;
			};

			// Bit 63 (`kMemUndefBit`) marks values loaded from byte memory (which may hold
			// `undef` bytes distinct from `poison`). Pointer-origin non-`noundef` formal
			// parameters and memory-`undef` values cannot be soundly DAG-unshared in Pass 2,
			// so any target reconvergence or multi-use on `non_reval_mask` fails closed!
			std::uint64_t ptr_param_mask = 0;
			for (std::size_t i = 0; i < fn.params.size() && i < kMaxNonNoundefParams; ++i)
				if (fn.params[i].type.kind == IRType::Kind::Ptr && !fn.params[i].is_noundef)
					ptr_param_mask |= (std::uint64_t{1} << i);
			const std::uint64_t non_reval_mask = ptr_param_mask | kMemUndefBit;

			std::vector<std::size_t>                       leaf_cursor(fn.params.size(), 0);
			std::unordered_map<std::string, std::uint32_t> interm_undef_uses;
			std::unordered_map<std::string, const IRInst*> pure_defs;
			std::uint32_t                                  reval_steps                  = 0;
			bool                                           has_undef_reconvergence      = false;
			bool                                           has_interm_undef_multiuse    = false;
			bool                                           has_non_reval_undef_multiuse = false;
			bool                                           has_ptr_undef_reconvergence  = false;
			bool                                           ret_has_non_const_undef      = false;
			bool                                           has_ptr_icmp                 = false;
			SmtExprId                                      call_arg_alive               = b_true;
			SmtExprId                                      obs_uninit_cond              = b_false;
			SmtExprId                                      inst_uninit_cond             = b_false;
			std::vector<SmtExprId>                         init_uninit_false_addrs;
			std::uint64_t                                  inst_undef_mask              = 0;
			bool                                           inst_undef_overlap           = false;
			bool                                           inst_ptr_undef_overlap       = false;
			bool                                           inst_has_expr_overlap        = false;
			std::vector<UndefBranchRec>                    undef_branches;
			std::vector<UndefSwitchRec>                    undef_switches;
			std::function<std::optional<SymVal>(const IRInst&)> eval_pure_inst;

			auto eval_op = [&](const IROperand& op,
			                   const IRType&    fallback_ty,
			                   bool             consume_leaf = true) -> std::optional<SymVal>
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
						{
							SymVal res = it->second;
							if (res.has_undef_overlap)
								inst_has_expr_overlap = true;
							if (!is_source && res.undef_mask != 0 && res.raw_param_idx < 0)
							{
								const std::uint32_t ucnt = ++interm_undef_uses[op.name];
								if (ucnt > 1u)
								{
									has_interm_undef_multiuse = true;
									if ((res.undef_mask & non_reval_mask) != 0)
									{
										has_non_reval_undef_multiuse = true;
										if ((res.undef_mask & ptr_param_mask) != 0)
											has_ptr_undef_reconvergence = true;
									}
									else if (consume_leaf && undef_leaves != nullptr)
									{
										const auto pdit = pure_defs.find(op.name);
										if (pdit != pure_defs.end() && ++reval_steps <= 64u)
										{
											const std::uint64_t saved_m  = inst_undef_mask;
											const bool          saved_ov = inst_undef_overlap;
											const bool          saved_po = inst_ptr_undef_overlap;
											const bool          saved_eo = inst_has_expr_overlap;
											const SmtExprId     saved_uc = inst_uninit_cond;
											auto                re = eval_pure_inst(*pdit->second);
											inst_undef_mask        = saved_m;
											inst_undef_overlap     = saved_ov;
											inst_ptr_undef_overlap = saved_po;
											inst_has_expr_overlap  = saved_eo;
											inst_uninit_cond       = saved_uc;
											if (!re)
											{
												has_non_reval_undef_multiuse = true;
												return std::nullopt;
											}
											re->undef_mask        = res.undef_mask;
											re->raw_param_idx     = -1;
											re->has_undef_overlap = res.has_undef_overlap;
											re->uninit_cond       = res.uninit_cond;
											inst_uninit_cond =
												sb.Or(inst_uninit_cond, ucond(res));
											const std::uint64_t ov =
												inst_undef_mask & res.undef_mask;
											if (ov != 0)
											{
												inst_undef_overlap = true;
												if ((ov & non_reval_mask) != 0)
													inst_ptr_undef_overlap = true;
											}
											inst_undef_mask |= res.undef_mask;
											return re;
										}
										has_non_reval_undef_multiuse = true;
									}
								}
							}
							inst_uninit_cond = sb.Or(inst_uninit_cond, ucond(res));
							if (res.undef_mask != 0)
							{
								const std::uint64_t ov = inst_undef_mask & res.undef_mask;
								if (ov != 0)
								{
									inst_undef_overlap = true;
									if ((ov & non_reval_mask) != 0)
										inst_ptr_undef_overlap = true;
								}
								inst_undef_mask |= res.undef_mask;
							}
							if (consume_leaf && undef_leaves != nullptr && res.raw_param_idx >= 0
							    && !res.is_ptr)
							{
								const std::size_t pi =
									static_cast<std::size_t>(res.raw_param_idx);
								if (pi < fn.params.size() && !fn.params[pi].is_noundef)
								{
									const std::size_t ui = leaf_cursor[pi]++;
									auto&             pv = (*undef_leaves)[pi];
									while (pv.size() <= ui)
									{
										const SmtVarId lv = sb.q.AddBvVar(
											"tv_undef_p" + std::to_string(pi) + "_u"
												+ std::to_string(pv.size()),
											res.width
										);
										pv.push_back(sb.q.Var(lv));
									}
									res.val      = pv[ui];
									res.is_const = false;
								}
							}
							return res;
						}
						return std::nullopt;
					case IROperand::Kind::IntConst:
						{
							const UInt128 u = TruncBits(static_cast<UInt128>(op.int_val), w);
							return SymVal{sb.q.BvConst(w, u), b_true, w, false, true, u, -1, 0, -1};
						}
					case IROperand::Kind::BoolConst:
						{
							const UInt128 u = op.bool_val ? 1u : 0u;
							return SymVal{sb.q.BvConst(1, u), b_true, 1, false, true, u, -1, 0, -1};
						}
					case IROperand::Kind::Poison:
						return SymVal{sb.q.BvConst(w, 0), b_false, w, is_ptr, false, 0, -1, 0, -1};
					case IROperand::Kind::Undef:
						return std::nullopt;
					case IROperand::Kind::Null:
						{
							const std::int32_t null_orig =
								(fn.null_pointer_is_valid && use_byte_mem
								 && src_params.size() < init_origin_valid.size()
								 && init_origin_valid[src_params.size()] != kInvalidSmtExpr)
									? static_cast<std::int32_t>(src_params.size())
									: -1;
							return SymVal{
								sb.q.BvConst(w, 0),
								b_true,
								w,
								true,
								true,
								0,
								null_orig,
								0,
								-1,
								false,
								kInvalidSmtExpr,
								null_orig >= 0,
								0,
							};
						}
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

			eval_pure_inst = [&](const IRInst& pinst) -> std::optional<SymVal>
			{
				const std::uint32_t pw = pinst.type.bit_width;
				switch (pinst.kind)
				{
					case IRInstKind::Add:
					case IRInstKind::Sub:
					case IRInstKind::Mul:
						{
							if (!pinst.type.IsInt() || pw > 128 || pinst.operands.size() < 2)
								return std::nullopt;
							auto a = eval_int_op(pinst.operands[0], pw);
							auto b = eval_int_op(pinst.operands[1], pw);
							if (!a || !b)
								return std::nullopt;
							SmtExprId def = sb.And(a->def, b->def);
							SmtExprId val = kInvalidSmtExpr;
							if (pinst.kind == IRInstKind::Add)
							{
								val = sb.q.Binary(SmtExprKind::BvAdd, a->val, b->val);
								if (pinst.nsw)
									def = sb.And(
										def,
										sb.Not(sb.q.Binary(SmtExprKind::BvSAddOvf, a->val, b->val))
									);
								if (pinst.nuw)
									def = sb.And(
										def,
										sb.Not(sb.q.Binary(SmtExprKind::BvUAddOvf, a->val, b->val))
									);
							}
							else if (pinst.kind == IRInstKind::Sub)
							{
								val = sb.q.Binary(SmtExprKind::BvSub, a->val, b->val);
								if (pinst.nsw)
									def = sb.And(
										def,
										sb.Not(sb.q.Binary(SmtExprKind::BvSSubOvf, a->val, b->val))
									);
								if (pinst.nuw)
									def = sb.And(
										def,
										sb.Not(sb.q.Binary(SmtExprKind::BvUSubOvf, a->val, b->val))
									);
							}
							else
							{
								val = sb.q.Binary(SmtExprKind::BvMul, a->val, b->val);
								if (pinst.nsw)
									def = sb.And(
										def,
										sb.Not(sb.q.Binary(SmtExprKind::BvSMulOvf, a->val, b->val))
									);
								if (pinst.nuw)
									def = sb.And(
										def,
										sb.Not(sb.q.Binary(SmtExprKind::BvUMulOvf, a->val, b->val))
									);
							}
							bool    is_c = false;
							UInt128 cu   = 0;
							if (a->is_const && b->is_const)
							{
								cu = pinst.kind == IRInstKind::Add
								       ? TruncBits(a->const_u + b->const_u, pw)
								       : (pinst.kind == IRInstKind::Sub
								              ? TruncBits(a->const_u - b->const_u, pw)
								              : TruncBits(a->const_u * b->const_u, pw));
								is_c = true;
								val  = sb.q.BvConst(pw, cu);
							}
							else if (pinst.kind == IRInstKind::Mul
							         && ((a->is_const && a->const_u == 0 && is_const_true(b->def))
							             || (b->is_const && b->const_u == 0
							                 && is_const_true(a->def))))
							{
								inst_uninit_cond = b_false;
							}
							return SymVal{val, def, pw, false, is_c, cu};
						}
					case IRInstKind::And:
					case IRInstKind::Or:
					case IRInstKind::Xor:
						{
							if (!pinst.type.IsInt() || pw > 128 || pinst.operands.size() < 2)
								return std::nullopt;
							auto a = eval_int_op(pinst.operands[0], pw);
							auto b = eval_int_op(pinst.operands[1], pw);
							if (!a || !b)
								return std::nullopt;
							SmtExprId def = sb.And(a->def, b->def);
							if (pinst.kind == IRInstKind::Or && pinst.disjoint)
							{
								const SmtExprId ov =
									sb.q.Binary(SmtExprKind::BvAnd, a->val, b->val);
								def = sb.And(
									def,
									sb.q.Binary(SmtExprKind::Eq, ov, sb.q.BvConst(pw, 0))
								);
							}
							const SmtExprKind k =
								pinst.kind == IRInstKind::And ? SmtExprKind::BvAnd
								: pinst.kind == IRInstKind::Or ? SmtExprKind::BvOr
								                               : SmtExprKind::BvXor;
							SmtExprId val  = sb.q.Binary(k, a->val, b->val);
							bool      is_c = false;
							UInt128   cu   = 0;
							if (a->is_const && b->is_const)
							{
								cu = pinst.kind == IRInstKind::And ? (a->const_u & b->const_u)
								   : pinst.kind == IRInstKind::Or  ? (a->const_u | b->const_u)
								                                   : (a->const_u ^ b->const_u);
								cu   = TruncBits(cu, pw);
								is_c = true;
								val  = sb.q.BvConst(pw, cu);
							}
							else if ((pinst.kind == IRInstKind::And
							          && ((a->is_const && a->const_u == 0
							               && is_const_true(b->def))
							              || (b->is_const && b->const_u == 0
							                  && is_const_true(a->def))))
							         || (pinst.kind == IRInstKind::Or && !pinst.disjoint
							             && ((a->is_const && a->const_u == BitMask(pw)
							                  && is_const_true(b->def))
							                 || (b->is_const && b->const_u == BitMask(pw)
							                     && is_const_true(a->def)))))
							{
								inst_uninit_cond = b_false;
							}
							return SymVal{val, def, pw, false, is_c, cu};
						}
					case IRInstKind::Shl:
					case IRInstKind::LShr:
					case IRInstKind::AShr:
						{
							if (!pinst.type.IsInt() || pw > 128 || pinst.operands.size() < 2)
								return std::nullopt;
							auto a = eval_int_op(pinst.operands[0], pw);
							auto b = eval_int_op(pinst.operands[1], pw);
							if (!a || !b)
								return std::nullopt;
							const SmtExprId in_rng =
								sb.q.Binary(SmtExprKind::BvULt, b->val, sb.q.BvConst(pw, pw));
							SmtExprId def = sb.And(sb.And(a->def, b->def), in_rng);
							const SmtExprKind k =
								pinst.kind == IRInstKind::Shl  ? SmtExprKind::BvShl
								: pinst.kind == IRInstKind::LShr ? SmtExprKind::BvLShr
								                                 : SmtExprKind::BvAShr;
							const SmtExprId val = sb.q.Binary(k, a->val, b->val);
							if (pinst.kind == IRInstKind::Shl)
							{
								// For any shift amount `b < pw`, `0 << b` never overflows
								// signed/unsigned and `(-1) << b` never signed-overflows
								// (`((-1) << b) >>_s b == -1`). Skipping the redundant inverse
								// barrel shifter avoids unnecessary SAT bloat on LLVM's `-1 << sh`
								// mask idiom.
								if (pinst.nsw
								    && !(a->is_const
								         && (a->const_u == 0 || a->const_u == BitMask(pw))))
									def = sb.And(
										def,
										sb.q.Binary(
											SmtExprKind::Eq,
											sb.q.Binary(SmtExprKind::BvAShr, val, b->val),
											a->val
										)
									);
								if (pinst.nuw && !(a->is_const && a->const_u == 0))
									def = sb.And(
										def,
										sb.q.Binary(
											SmtExprKind::Eq,
											sb.q.Binary(SmtExprKind::BvLShr, val, b->val),
											a->val
										)
									);
							}
							else if (pinst.exact)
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
							return SymVal{val, def, pw, false, false, 0};
						}
					case IRInstKind::ICmp:
						{
							const bool cmp_ptr = (pinst.src_type.kind == IRType::Kind::Ptr);
							if (!cmp_ptr
							    && (!pinst.src_type.IsInt() || pinst.src_type.bit_width > 128))
								return std::nullopt;
							if (cmp_ptr && pinst.icmp_samesign)
								return std::nullopt;
							if (pinst.operands.size() < 2)
								return std::nullopt;
							if (cmp_ptr)
								has_ptr_icmp = true;
							auto a = eval_op(pinst.operands[0], pinst.src_type);
							auto b = eval_op(pinst.operands[1], pinst.src_type);
							if (!a || !b)
								return std::nullopt;
							SmtExprId def = sb.And(a->def, b->def);
							if (pinst.icmp_samesign)
							{
								const SmtExprId zero = sb.q.BvConst(pinst.src_type.bit_width, 0);
								const SmtExprId a_neg =
									sb.q.Binary(SmtExprKind::BvSLt, a->val, zero);
								const SmtExprId b_neg =
									sb.q.Binary(SmtExprKind::BvSLt, b->val, zero);
								def = sb.And(def, sb.q.Binary(SmtExprKind::Eq, a_neg, b_neg));
							}
							SmtExprId       cmp = b_false;
							switch (pinst.pred)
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
							return SymVal{sb.FromBool(cmp), def, 1, false, false, 0};
						}
					case IRInstKind::Select:
						{
							const bool sel_ptr = (pinst.type.kind == IRType::Kind::Ptr);
							if (!sel_ptr && (!pinst.type.IsInt() || pw > 128))
								return std::nullopt;
							if (pinst.operands.size() < 3)
								return std::nullopt;
							auto c = eval_int_op(pinst.operands[0], 1);
							if (!c)
								return std::nullopt;
							// `select` true/false arms are mutually exclusive (only the selected
							// arm is observed, just like `phi` incoming edges): overlap with the
							// condition still counts as `undef` reconvergence, while independent
							// mentions in `t` and `f` do not reconverge with each other.
							const std::uint64_t            c_mask    = inst_undef_mask;
							const bool                     c_ov      = inst_undef_overlap;
							const bool                     c_ptr_ov  = inst_ptr_undef_overlap;
							const bool                     c_expr_ov = inst_has_expr_overlap;
							const SmtExprId                c_uc      = inst_uninit_cond;
							const std::vector<std::size_t> c_cursor  = leaf_cursor;
							inst_uninit_cond                         = b_false;
							auto                           t = eval_op(pinst.operands[1], pinst.type);
							if (!t)
								return std::nullopt;
							const std::uint64_t            t_mask    = inst_undef_mask;
							const bool                     t_ov      = inst_undef_overlap;
							const bool                     t_ptr_ov  = inst_ptr_undef_overlap;
							const bool                     t_expr_ov = inst_has_expr_overlap;
							const SmtExprId                t_uc      = inst_uninit_cond;
							const std::vector<std::size_t> t_cursor  = leaf_cursor;
							inst_undef_mask                          = c_mask;
							inst_undef_overlap                       = c_ov;
							inst_ptr_undef_overlap                   = c_ptr_ov;
							inst_has_expr_overlap                    = c_expr_ov;
							inst_uninit_cond                         = b_false;
							leaf_cursor                              = c_cursor;
							auto                           f = eval_op(pinst.operands[2], pinst.type);
							if (!f)
								return std::nullopt;
							const SmtExprId f_uc   = inst_uninit_cond;
							inst_undef_mask |= t_mask;
							inst_undef_overlap     = inst_undef_overlap || t_ov;
							inst_ptr_undef_overlap = inst_ptr_undef_overlap || t_ptr_ov;
							inst_has_expr_overlap  = inst_has_expr_overlap || t_expr_ov;
							for (std::size_t pi = 0; pi < leaf_cursor.size() && pi < t_cursor.size();
							     ++pi)
								leaf_cursor[pi] = std::max(leaf_cursor[pi], t_cursor[pi]);
							const SmtExprId    cb  = sb.AsBool(*c);
							inst_uninit_cond       = sb.Or(c_uc, sb.BoolIte(cb, t_uc, f_uc));
							const SmtExprId    def = sb.And(c->def, sb.BoolIte(cb, t->def, f->def));
							const SmtExprId    val = sb.ValIte(cb, t->val, f->val);
							const std::int32_t out_orig =
								(sel_ptr && t->ptr_origin == f->ptr_origin) ? t->ptr_origin : -1;
							return SymVal{val, def, sel_ptr ? 64u : pw, sel_ptr, false, 0, out_orig};
						}
					case IRInstKind::SExt:
					case IRInstKind::ZExt:
					case IRInstKind::Trunc:
					case IRInstKind::BitCast:
						{
							if (!pinst.type.IsInt() || pw > 128 || !pinst.src_type.IsInt()
							    || pinst.src_type.bit_width > 128 || pinst.operands.empty())
								return std::nullopt;
							const std::uint32_t sw = pinst.src_type.bit_width;
							auto                a  = eval_int_op(pinst.operands[0], sw);
							if (!a)
								return std::nullopt;
							SmtExprId def = a->def;
							SmtExprId val = a->val;
							if (pinst.kind == IRInstKind::BitCast)
							{
								if (sw != pw)
									return std::nullopt;
							}
							else if (pinst.kind == IRInstKind::SExt)
							{
								if (pw <= sw)
									return std::nullopt;
								val = sb.q.BvResize(SmtExprKind::BvSExt, a->val, pw);
							}
							else if (pinst.kind == IRInstKind::ZExt)
							{
								if (pw <= sw)
									return std::nullopt;
								if (pinst.nneg)
									def = sb.And(
										def,
										sb.Not(sb.q.Binary(
											SmtExprKind::BvSLt,
											a->val,
											sb.q.BvConst(sw, 0)
										))
									);
								val = sb.q.BvResize(SmtExprKind::BvZExt, a->val, pw);
							}
							else
							{
								if (pw >= sw)
									return std::nullopt;
								val = sb.q.BvResize(SmtExprKind::BvTrunc, a->val, pw);
								if (pinst.nuw)
									def = sb.And(
										def,
										sb.q.Binary(
											SmtExprKind::Eq,
											sb.q.BvResize(SmtExprKind::BvZExt, val, sw),
											a->val
										)
									);
								if (pinst.nsw)
									def = sb.And(
										def,
										sb.q.Binary(
											SmtExprKind::Eq,
											sb.q.BvResize(SmtExprKind::BvSExt, val, sw),
											a->val
										)
									);
							}
							return SymVal{val, def, pw, false, false, 0};
						}
					case IRInstKind::InlineAsmBarrier:
						{
							if (!pinst.type.IsInt() || pw > 128 || pinst.operands.size() != 1)
								return std::nullopt;
							auto a = eval_int_op(pinst.operands[0], pw);
							if (!a)
								return std::nullopt;
							if (!pinst.call_arg_noundef.empty() && pinst.call_arg_noundef[0])
							{
								if (!is_source && a->undef_mask != 0 && !a->is_const)
									return std::nullopt;
								call_arg_alive = sb.And(call_arg_alive, a->def);
							}
							return a;
						}
					case IRInstKind::Call:
						{
							if (!pinst.type.IsInt() || pw == 0 || pw > 128)
								return std::nullopt;
							auto eval_call_arg = [&](std::size_t   ai,
							                         std::uint32_t bw) -> std::optional<SymVal>
							{
								auto a = eval_int_op(pinst.operands[ai], bw);
								if (!a)
									return std::nullopt;
								if (ai < pinst.call_arg_range_attrs.size()
								    && !pinst.call_arg_range_attrs[ai].empty())
								{
									std::uint32_t rw = 0;
									UInt128       rlo = 0, rhi = 0;
									if (!ParseSingleRangeAttr(
											pinst.call_arg_range_attrs[ai], rw, rlo, rhi
										)
									    || rw != bw)
										return std::nullopt;
									const SmtExprId lo_c   = sb.q.BvConst(bw, rlo);
									const SmtExprId hi_c   = sb.q.BvConst(bw, rhi);
									const SmtExprId in_rng = sb.q.Binary(
										SmtExprKind::BvULt,
										sb.q.Binary(SmtExprKind::BvSub, a->val, lo_c),
										sb.q.Binary(SmtExprKind::BvSub, hi_c, lo_c)
									);
									a->def = sb.And(a->def, in_rng);
								}
								if (ai < pinst.call_arg_noundef.size()
								    && pinst.call_arg_noundef[ai])
								{
									if (!is_source && a->undef_mask != 0 && !a->is_const)
										return std::nullopt;
									call_arg_alive = sb.And(call_arg_alive, a->def);
								}
								return a;
							};
							auto finalize_call = [&](SymVal sv) -> std::optional<SymVal>
							{
								if (pinst.call_ret_has_range)
								{
									if (pinst.call_ret_range_width != pw)
										return std::nullopt;
									const SmtExprId lo_c =
										sb.q.BvConst(pw, pinst.call_ret_range_lo);
									const SmtExprId hi_c =
										sb.q.BvConst(pw, pinst.call_ret_range_hi);
									const SmtExprId in_rng = sb.q.Binary(
										SmtExprKind::BvULt,
										sb.q.Binary(SmtExprKind::BvSub, sv.val, lo_c),
										sb.q.Binary(SmtExprKind::BvSub, hi_c, lo_c)
									);
									sv.def = sb.And(sv.def, in_rng);
								}
								return sv;
							};
							if ((pinst.callee.rfind("@llvm.smin.i", 0) == 0
							     || pinst.callee.rfind("@llvm.smax.i", 0) == 0
							     || pinst.callee.rfind("@llvm.umin.i", 0) == 0
							     || pinst.callee.rfind("@llvm.umax.i", 0) == 0)
							    && pinst.operands.size() == 2)
							{
								auto a = eval_call_arg(0, pw);
								auto b = eval_call_arg(1, pw);
								if (!a || !b)
									return std::nullopt;
								const SmtExprId def = sb.And(a->def, b->def);
								const bool      is_min =
									pinst.callee.rfind("@llvm.smin.i", 0) == 0
									|| pinst.callee.rfind("@llvm.umin.i", 0) == 0;
								const bool is_u =
									pinst.callee.rfind("@llvm.umin.i", 0) == 0
									|| pinst.callee.rfind("@llvm.umax.i", 0) == 0;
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
								return finalize_call(
									SymVal{sb.ValIte(cond, a->val, b->val), def, pw, false, false, 0}
								);
							}
							if (pinst.callee.rfind("@llvm.abs.i", 0) == 0
							    && pinst.operands.size() == 2)
							{
								auto a = eval_call_arg(0, pw);
								auto p = eval_call_arg(1, 1);
								if (!a || !p)
									return std::nullopt;
								SmtExprId     def    = sb.And(a->def, p->def);
								const UInt128 smin_u = UInt128{1} << (pw - 1u);
								def = sb.And(
									def,
									sb.Or(
										sb.Not(sb.AsBool(*p)),
										sb.q.Binary(
											SmtExprKind::Ne, a->val, sb.q.BvConst(pw, smin_u)
										)
									)
								);
								const SmtExprId is_neg = sb.q.Binary(
									SmtExprKind::BvSLt, a->val, sb.q.BvConst(pw, 0)
								);
								const SmtExprId val = sb.ValIte(
									is_neg, sb.q.Unary(SmtExprKind::BvNeg, a->val), a->val
								);
								return finalize_call(SymVal{val, def, pw, false, false, 0});
							}
							if ((pinst.callee.rfind("@llvm.uadd.sat.i", 0) == 0
							     || pinst.callee.rfind("@llvm.usub.sat.i", 0) == 0
							     || pinst.callee.rfind("@llvm.sadd.sat.i", 0) == 0
							     || pinst.callee.rfind("@llvm.ssub.sat.i", 0) == 0)
							    && pinst.operands.size() == 2)
							{
								auto a = eval_call_arg(0, pw);
								auto b = eval_call_arg(1, pw);
								if (!a || !b)
									return std::nullopt;
								const SmtExprId def = sb.And(a->def, b->def);
								SmtExprId       val = kInvalidSmtExpr;
								if (pinst.callee.rfind("@llvm.uadd.sat.i", 0) == 0)
									val = sb.ValIte(
										sb.q.Binary(SmtExprKind::BvUAddOvf, a->val, b->val),
										sb.q.BvConst(pw, BitMask(pw)),
										sb.q.Binary(SmtExprKind::BvAdd, a->val, b->val)
									);
								else if (pinst.callee.rfind("@llvm.usub.sat.i", 0) == 0)
									val = sb.ValIte(
										sb.q.Binary(SmtExprKind::BvUSubOvf, a->val, b->val),
										sb.q.BvConst(pw, 0),
										sb.q.Binary(SmtExprKind::BvSub, a->val, b->val)
									);
								else
								{
									const bool is_add =
										pinst.callee.rfind("@llvm.sadd.sat.i", 0) == 0;
									const SmtExprId ovf = sb.q.Binary(
										is_add ? SmtExprKind::BvSAddOvf : SmtExprKind::BvSSubOvf,
										a->val,
										b->val
									);
									const SmtExprId raw = sb.q.Binary(
										is_add ? SmtExprKind::BvAdd : SmtExprKind::BvSub,
										a->val,
										b->val
									);
									const UInt128   smin_u = UInt128{1} << (pw - 1u);
									const UInt128   smax_u = smin_u - 1u;
									const SmtExprId sat = sb.ValIte(
										sb.q.Binary(
											SmtExprKind::BvSLt, a->val, sb.q.BvConst(pw, 0)
										),
										sb.q.BvConst(pw, smin_u),
										sb.q.BvConst(pw, smax_u)
									);
									val = sb.ValIte(ovf, sat, raw);
								}
								return finalize_call(SymVal{val, def, pw, false, false, 0});
							}
							if (pinst.callee.rfind("@llvm.bswap.i", 0) == 0
							    && pinst.operands.size() == 1 && (pw % 16u == 0))
							{
								auto a = eval_call_arg(0, pw);
								if (!a)
									return std::nullopt;
								return finalize_call(
									SymVal{
										sb.q.Unary(SmtExprKind::BvBswap, a->val),
										a->def,
										pw,
										false,
										false,
										0,
									}
								);
							}
							if (pinst.callee.rfind("@llvm.ctpop.i", 0) == 0
							    && pinst.operands.size() == 1)
							{
								auto a = eval_call_arg(0, pw);
								if (!a)
									return std::nullopt;
								return finalize_call(
									SymVal{
										sb.q.Unary(SmtExprKind::BvPopcount, a->val),
										a->def,
										pw,
										false,
										false,
										0,
									}
								);
							}
							if ((pinst.callee.rfind("@llvm.ctlz.i", 0) == 0
							     || pinst.callee.rfind("@llvm.cttz.i", 0) == 0)
							    && pinst.operands.size() == 2)
							{
								auto a = eval_call_arg(0, pw);
								auto p = eval_call_arg(1, 1);
								if (!a || !p)
									return std::nullopt;
								SmtExprId def = sb.And(
									sb.And(a->def, p->def),
									sb.Or(
										sb.Not(sb.AsBool(*p)),
										sb.q.Binary(SmtExprKind::Ne, a->val, sb.q.BvConst(pw, 0))
									)
								);
								const SmtExprKind k =
									pinst.callee.rfind("@llvm.ctlz.i", 0) == 0
										? SmtExprKind::BvCtlz
										: SmtExprKind::BvCttz;
								return finalize_call(
									SymVal{sb.q.Unary(k, a->val), def, pw, false, false, 0}
								);
							}
							if ((pinst.callee.rfind("@llvm.fshl.i", 0) == 0
							     || pinst.callee.rfind("@llvm.fshr.i", 0) == 0)
							    && pinst.operands.size() == 3 && pw <= 64)
							{
								auto a = eval_call_arg(0, pw);
								auto b = eval_call_arg(1, pw);
								auto s = eval_call_arg(2, pw);
								if (!a || !b || !s)
									return std::nullopt;
								const SmtExprId def     = sb.And(sb.And(a->def, b->def), s->def);
								const SmtExprId cat     = sb.q.Binary(SmtExprKind::BvConcat, a->val, b->val);
								const bool      is_pow2 = (pw & (pw - 1u)) == 0u;
								const SmtExprId rem =
									is_pow2
										? sb.q.Binary(
											  SmtExprKind::BvAnd, s->val, sb.q.BvConst(pw, pw - 1u)
										  )
										: sb.q.Binary(
											  SmtExprKind::BvURem, s->val, sb.q.BvConst(pw, pw)
										  );
								const SmtExprId rem2 =
									sb.q.BvResize(SmtExprKind::BvZExt, rem, pw * 2u);
								const bool      is_l = pinst.callee.rfind("@llvm.fshl.i", 0) == 0;
								const SmtExprId shifted = sb.q.Binary(
									is_l ? SmtExprKind::BvShl : SmtExprKind::BvLShr, cat, rem2
								);
								const SmtExprId val = is_l
								                        ? sb.q.BvExtract(shifted, pw * 2u - 1u, pw)
								                        : sb.q.BvExtract(shifted, pw - 1u, 0);
								return finalize_call(SymVal{val, def, pw, false, false, 0});
							}
							if ((pinst.callee == "@llvm.x86.bmi.bzhi.32"
							     || pinst.callee == "@llvm.x86.bmi.bzhi.64")
							    && pinst.operands.size() == 2)
							{
								const std::uint32_t expected_w =
									(pinst.callee == "@llvm.x86.bmi.bzhi.64") ? 64u : 32u;
								if (pw != expected_w)
									return std::nullopt;
								auto v   = eval_call_arg(0, pw);
								auto idx = eval_call_arg(1, pw);
								if (!v || !idx)
									return std::nullopt;
								const SmtExprId def  = sb.And(v->def, idx->def);
								const SmtExprId low8 = sb.q.Binary(
									SmtExprKind::BvAnd, idx->val, sb.q.BvConst(pw, 255u)
								);
								const SmtExprId ge_w = sb.q.Binary(
									SmtExprKind::BvULe, sb.q.BvConst(pw, pw), low8
								);
								const SmtExprId sh = sb.q.Binary(
									SmtExprKind::BvAnd, idx->val, sb.q.BvConst(pw, pw - 1u)
								);
								const SmtExprId mask = sb.q.Binary(
									SmtExprKind::BvSub,
									sb.q.Binary(SmtExprKind::BvShl, sb.q.BvConst(pw, 1u), sh),
									sb.q.BvConst(pw, 1u)
								);
								const SmtExprId masked =
									sb.q.Binary(SmtExprKind::BvAnd, v->val, mask);
								return finalize_call(
									SymVal{sb.ValIte(ge_w, v->val, masked), def, pw, false, false, 0}
								);
							}
							if (pinst.callee.rfind("@llvm.bitreverse.i", 0) == 0
							    && pinst.operands.size() == 1 && pw <= 64)
							{
								auto a = eval_call_arg(0, pw);
								if (!a)
									return std::nullopt;
								SmtExprId acc = sb.q.BvExtract(a->val, 0, 0);
								for (std::uint32_t bit = 1; bit < pw; ++bit)
									acc = sb.q.Binary(
										SmtExprKind::BvConcat,
										acc,
										sb.q.BvExtract(a->val, bit, bit)
									);
								return finalize_call(SymVal{acc, a->def, pw, false, false, 0});
							}
							return std::nullopt;
						}
					default: return std::nullopt;
				}
			};

			struct MemAccessRec
			{
				SmtExprId     cond     = kInvalidSmtExpr;
				std::int32_t  origin   = -1;
				SmtExprId     addr     = kInvalidSmtExpr;
				std::uint64_t nbytes   = 0;
				bool          is_write = false;
			};
			std::vector<MemAccessRec> mem_accesses;
			bool                      mem_accesses_incomplete = false;

			auto record_access = [&](SmtExprId     cond_e,
			                         std::int32_t  orig,
			                         SmtExprId     addr_e,
			                         std::uint64_t nbytes,
			                         bool          is_write)
			{
				if (!use_byte_mem || nbytes == 0u)
					return;
				if (orig == -1 || mem_accesses.size() >= 64u)
				{
					mem_accesses_incomplete = true;
					return;
				}
				mem_accesses.push_back(MemAccessRec{cond_e, orig, addr_e, nbytes, is_write});
			};

			struct RetSite
			{
				SmtExprId reach      = kInvalidSmtExpr;
				SymVal    ret;
				SmtExprId byte_mem   = kInvalidSmtExpr;
				SmtExprId byte_def_mem = kInvalidSmtExpr;
				SmtExprId uninit_mem = kInvalidSmtExpr;
			};
			std::vector<RetSite> rets;
			bool                 wrote_mem   = false;
			std::uint32_t        byte_writes = 0;

			for (std::size_t bi: order)
			{
				const IRBlock&                                 blk   = fn.blocks[bi];
				SmtExprId                                      reach = b_false;
				std::unordered_map<std::string, SymVal>        local_mem;
				std::unordered_map<std::string, std::uint32_t> promoted_undef_loads;
				SmtExprId                                      byte_mem          = init_mem;
				SmtExprId                                      byte_def_mem      = init_def_mem;
				SmtExprId                                      stack_uninit_mem  = init_stack_uninit;
				std::vector<SmtExprId>                         stack_live(stack_list.size(), b_false);
				std::vector<std::uint64_t>                     stack_undef_mask(stack_list.size(), 0);
				std::uint64_t                                  alive_undef_mask  = 0;
				std::uint64_t                                  freeze_undef_mask = 0;
				std::uint64_t                                  mem_undef_mask    = 0;

				auto origin_base_expr = [&](std::size_t oi) -> SmtExprId
				{
					return (oi < param_vals.size()) ? param_vals[oi].val : sb.q.BvConst(64, 0);
				};
				auto in_origin_extent = [&](std::size_t oi,
				                            SmtExprId   p,
				                            bool        has_c,
				                            Int128      c_off,
				                            bool        strict_hi = false) -> SmtExprId
				{
					// Allocation endpoints `(s_lo, s_hi)` are 65-bit signed displacements relative
					// to `origin_base_expr(oi)`, covering the exact full mathematical range
					// `[-(2^64 - 1), +(2^64 - 1)]` of `zext65(p) - zext65(ob)` without overflow!
					const SmtExprId s_lo = init_origin_s_lo[oi];
					const SmtExprId s_hi = init_origin_s_hi[oi];
					if (has_c)
					{
						const SmtExprId cc =
							sb.q.BvConst(65, TruncBits(static_cast<UInt128>(c_off), 65));
						return sb.And(
							sb.q.Binary(SmtExprKind::BvSLe, s_lo, cc),
							sb.q.Binary(
								strict_hi ? SmtExprKind::BvSLt : SmtExprKind::BvSLe, cc, s_hi
							)
						);
					}
					const SmtExprId ob      = origin_base_expr(oi);
					const SmtExprId delta65 = sb.q.Binary(
						SmtExprKind::BvSub,
						sb.q.BvResize(SmtExprKind::BvZExt, p, 65),
						sb.q.BvResize(SmtExprKind::BvZExt, ob, 65)
					);
					return sb.And(
						sb.q.Binary(SmtExprKind::BvSLe, s_lo, delta65),
						sb.q.Binary(
							strict_hi ? SmtExprKind::BvSLt : SmtExprKind::BvSLe, delta65, s_hi
						)
					);
				};

				auto check_access_valid_and_aligned = [&](SmtExprId&    alive_io,
				                                          std::int32_t  origin,
				                                          SmtExprId     addr,
				                                          bool          has_c_off,
				                                          Int128        c_off,
				                                          std::uint64_t nbytes,
				                                          std::uint64_t align,
				                                          bool          is_write) -> bool
				{
					if (nbytes == 0u)
						return true;
					if (origin <= -2)
					{
						// Distinct per-alloca provenance: access must stay strictly inside the
						// originating live stack allocation `[base_k, base_k + sz_k)`.
						const std::size_t slot_idx = static_cast<std::size_t>(-(origin + 2));
						if (slot_idx >= stack_list.size())
							return false;
						const StackSlotSpec& sp_slot = stack_list[slot_idx];
						alive_io = sb.And(alive_io, stack_live[slot_idx]);
						if (nbytes > sp_slot.size)
						{
							alive_io = b_false;
							return true;
						}
						alive_io = sb.And(
							alive_io,
							sb.q.Binary(SmtExprKind::BvULe, sp_slot.base_expr, addr)
						);
						alive_io = sb.And(
							alive_io,
							sb.q.Binary(
								SmtExprKind::BvULe,
								sb.q.Binary(SmtExprKind::BvSub, addr, sp_slot.base_expr),
								sb.q.BvConst(64, sp_slot.size - nbytes)
							)
						);
						if (align > 1u)
							alive_io = sb.And(
								alive_io,
								sb.q.Binary(
									SmtExprKind::Eq,
									sb.q.Binary(
										SmtExprKind::BvAnd,
										addr,
										sb.q.BvConst(64, align - 1u)
									),
									sb.q.BvConst(64, 0)
								)
							);
						return true;
					}
					if (origin >= 0
					    && static_cast<std::size_t>(origin) < init_origin_valid.size()
					    && init_origin_valid[static_cast<std::size_t>(origin)] != kInvalidSmtExpr)
					{
						const std::size_t oi = static_cast<std::size_t>(origin);
						if (!fn.null_pointer_is_valid)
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
									sb.q.Binary(
										SmtExprKind::BvAnd,
										addr,
										sb.q.BvConst(64, align - 1u)
									),
									sb.q.BvConst(64, 0)
								)
							);
						if (oi < init_origin_s_lo.size()
						    && init_origin_s_lo[oi] != kInvalidSmtExpr
						    && init_origin_s_hi[oi] != kInvalidSmtExpr)
						{
							if (has_c_off)
							{
								const Int128 end_off = c_off + static_cast<Int128>(nbytes);
								alive_io = sb.And(
									alive_io,
									sb.And(
										sb.q.Binary(
											SmtExprKind::BvSLe,
											init_origin_s_lo[oi],
											sb.q.BvConst(
												65, TruncBits(static_cast<UInt128>(c_off), 65)
											)
										),
										sb.q.Binary(
											SmtExprKind::BvSLe,
											sb.q.BvConst(
												65, TruncBits(static_cast<UInt128>(end_off), 65)
											),
											init_origin_s_hi[oi]
										)
									)
								);
							}
							else
							{
								// `[addr, last]` strictly inside `[ob + s_lo, ob + s_hi)`:
								alive_io = sb.And(
									alive_io, in_origin_extent(oi, addr, false, 0, true)
								);
								if (nbytes > 1u)
								{
									const SmtExprId last = sb.q.Binary(
										SmtExprKind::BvAdd, addr, sb.q.BvConst(64, nbytes - 1u)
									);
									alive_io = sb.And(
										alive_io, in_origin_extent(oi, last, false, 0, true)
									);
								}
							}
						}
						for (std::uint64_t b = 0; b < nbytes; ++b)
						{
							const SmtExprId off =
								b == 0 ? addr
								       : sb.q.Binary(SmtExprKind::BvAdd, addr, sb.q.BvConst(64, b));
							// Source `dereferenceable(N)` / `dereferenceable_or_null(N)` establish
							// readability symbolically for arbitrary `N` (without truncating at
							// 64 bytes!), while keeping writability strictly governed by
							// `init_origin_writable[oi]`.
							SmtExprId readable = sb.q.ArraySelect(init_origin_valid[oi], off);
							if (oi < src_params.size())
							{
								const IRParam& sp_o = src_params[oi];
								const SymVal&  pv_o = param_vals[oi];
								if (sp_o.deref_bytes > 0u)
								{
									if (has_c_off)
									{
										const Int128 boff = c_off + static_cast<Int128>(b);
										if (boff >= 0
										    && static_cast<UInt128>(boff) < sp_o.deref_bytes)
											readable = sb.Or(readable, pv_o.def);
									}
									else
									{
										const SmtExprId in_d = sb.And(
											pv_o.def,
											sb.And(
												sb.q.Binary(SmtExprKind::BvULe, pv_o.val, off),
												sb.q.Binary(
													SmtExprKind::BvULt,
													sb.q.Binary(SmtExprKind::BvSub, off, pv_o.val),
													sb.q.BvConst(64, sp_o.deref_bytes)
												)
											)
										);
										readable = sb.Or(readable, in_d);
									}
								}
								if (sp_o.deref_or_null_bytes > 0u)
								{
									if (has_c_off)
									{
										const Int128 boff = c_off + static_cast<Int128>(b);
										if (boff >= 0
										    && static_cast<UInt128>(boff)
										           < sp_o.deref_or_null_bytes)
											readable = sb.Or(
												readable,
												sb.And(
													pv_o.def,
													sb.q.Binary(
														SmtExprKind::Ne,
														pv_o.val,
														sb.q.BvConst(64, 0)
													)
												)
											);
									}
									else
									{
										const SmtExprId in_dn = sb.And(
											sb.And(
												pv_o.def,
												sb.q.Binary(
													SmtExprKind::Ne, pv_o.val, sb.q.BvConst(64, 0)
												)
											),
											sb.And(
												sb.q.Binary(SmtExprKind::BvULe, pv_o.val, off),
												sb.q.Binary(
													SmtExprKind::BvULt,
													sb.q.Binary(SmtExprKind::BvSub, off, pv_o.val),
													sb.q.BvConst(64, sp_o.deref_or_null_bytes)
												)
											)
										);
										readable = sb.Or(readable, in_dn);
									}
								}
							}
							alive_io = sb.And(alive_io, readable);
							if (is_write)
								alive_io =
									sb.And(alive_io, sb.q.ArraySelect(init_origin_writable[oi], off));
						}
						return true;
					}
					// Unknown / mixed pointer provenance: fail closed so permissions cannot
					// transfer across unrelated pointer origins via numerical address equality.
					return false;
				};

				if (bi == 0)
				{
					reach = b_true;
					leaf_cursor.assign(fn.params.size(), 0);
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
					leaf_cursor.assign(fn.params.size(), 0);
					for (const IncomingEdge& e: edges)
					{
						reach = sb.Or(reach, e.cond);
						alive_undef_mask |= e.alive_undef_mask;
						freeze_undef_mask |= e.freeze_undef_mask;
						mem_undef_mask |= e.mem_undef_mask;
						for (std::size_t pi = 0; pi < leaf_cursor.size() && pi < e.leaf_cursor.size();
						     ++pi)
							leaf_cursor[pi] = std::max(leaf_cursor[pi], e.leaf_cursor[pi]);
					}
					for (const auto& [aname, ainfo]: promoted_allocas)
					{
						(void)ainfo;
						std::uint32_t max_ul = 0;
						for (const IncomingEdge& e: edges)
							if (const auto pit = e.promoted_undef_loads.find(aname);
							    pit != e.promoted_undef_loads.end())
								max_ul = std::max(max_ul, pit->second);
						if (max_ul > 0u)
							promoted_undef_loads[aname] = max_ul;
					}
					if (use_byte_mem)
					{
						byte_mem         = edges[0].byte_mem;
						byte_def_mem     = edges[0].byte_def_mem;
						stack_uninit_mem = edges[0].stack_uninit_mem;
						stack_live       = edges[0].stack_live;
						stack_undef_mask = edges[0].stack_undef_mask;
						for (std::size_t ei = 1; ei < edges.size(); ++ei)
						{
							byte_mem     = sb.ValIte(edges[ei].cond, edges[ei].byte_mem, byte_mem);
							byte_def_mem = sb.ValIte(
								edges[ei].cond,
								edges[ei].byte_def_mem,
								byte_def_mem
							);
							stack_uninit_mem = sb.ValIte(
								edges[ei].cond,
								edges[ei].stack_uninit_mem,
								stack_uninit_mem
							);
							for (std::size_t si = 0; si < stack_live.size(); ++si)
							{
								stack_live[si] = sb.BoolIte(
									edges[ei].cond,
									edges[ei].stack_live[si],
									stack_live[si]
								);
								stack_undef_mask[si] |= edges[ei].stack_undef_mask[si];
							}
						}
					}
				}

				SmtExprId alive = reach;

				// Process all PHI nodes in this block as a simultaneous bundle:
				// incoming edges are mutually exclusive, whereas parallel PHIs evaluated
				// along the SAME incoming edge are simultaneously observable and MUST
				// advance that edge's cursor and check per-edge `undef` overlap.
				std::size_t idx = 0;
				if (idx < blk.insts.size() && blk.insts[idx].kind == IRInstKind::Phi)
				{
					const auto&                            edges = incoming[bi];
					std::vector<std::vector<std::size_t>>  edge_cursors;
					edge_cursors.reserve(edges.size());
					for (const IncomingEdge& e: edges)
						edge_cursors.push_back(e.leaf_cursor);
					std::vector<std::uint64_t> edge_phi_undef_masks(edges.size(), 0);
					while (idx < blk.insts.size() && blk.insts[idx].kind == IRInstKind::Phi)
					{
						const IRInst& phi   = blk.insts[idx++];
						const bool    p_ptr = (phi.type.kind == IRType::Kind::Ptr);
						if (!p_ptr && (!phi.type.IsInt() || phi.type.bit_width > 128))
							return {};
						inst_undef_mask        = 0;
						inst_undef_overlap     = false;
						inst_ptr_undef_overlap = false;
						inst_has_expr_overlap  = false;
						inst_uninit_cond       = b_false;
						SymVal merged;
						bool   first = true;
						for (std::size_t ei = 0; ei < edges.size(); ++ei)
						{
							const IncomingEdge&   e     = edges[ei];
							const std::string&    pname = fn.blocks[e.pred].name;
							std::optional<SymVal> inc_val;
							leaf_cursor      = edge_cursors[ei];
							inst_uninit_cond = b_false;
							for (const PhiIncoming& inc: phi.phi_incomings)
								if (inc.block == pname)
								{
									inc_val = eval_op(inc.value, phi.type);
									break;
								}
							edge_cursors[ei] = leaf_cursor;
							if (!inc_val)
								return {};
							bool edge_had_ov = inc_val->has_undef_overlap;
							if (!is_source)
							{
								const std::uint64_t edge_ov =
									edge_phi_undef_masks[ei] & inc_val->undef_mask;
								const std::uint64_t fr_ov =
									e.freeze_undef_mask & inc_val->undef_mask;
								if (edge_ov != 0 || fr_ov != 0)
								{
									edge_had_ov             = true;
									has_undef_reconvergence = true;
									if (((edge_ov | fr_ov) & non_reval_mask) != 0)
										has_non_reval_undef_multiuse = true;
								}
							}
							edge_phi_undef_masks[ei] |= inc_val->undef_mask;
							const SmtExprId edge_uc = ucond(*inc_val);
							if (first)
							{
								merged                   = *inc_val;
								merged.has_undef_overlap = edge_had_ov;
								merged.uninit_cond       = edge_uc;
								first                    = false;
							}
							else
							{
								merged.val      = sb.ValIte(e.cond, inc_val->val, merged.val);
								merged.def      = sb.BoolIte(e.cond, inc_val->def, merged.def);
								merged.is_const = false;
								merged.undef_mask |= inc_val->undef_mask;
								merged.has_undef_overlap =
									merged.has_undef_overlap || edge_had_ov;
								merged.uninit_cond =
									sb.BoolIte(e.cond, edge_uc, ucond(merged));
								merged.raw_param_idx = -1;
								if (merged.ptr_origin != inc_val->ptr_origin)
									merged.ptr_origin = -1;
								if (!merged.has_ptr_const_off || !inc_val->has_ptr_const_off
								    || merged.ptr_const_off != inc_val->ptr_const_off)
									merged.has_ptr_const_off = false;
							}
						}
						if (first)
							return {};
						if (!is_source)
						{
							const std::uint64_t ctrl_ov = alive_undef_mask & merged.undef_mask;
							if (ctrl_ov != 0)
							{
								merged.has_undef_overlap = true;
								has_undef_reconvergence  = true;
								if ((ctrl_ov & non_reval_mask) != 0)
									has_non_reval_undef_multiuse = true;
							}
						}
						regs[phi.result] = merged;
					}
					for (const auto& ec: edge_cursors)
						for (std::size_t pi = 0; pi < leaf_cursor.size() && pi < ec.size(); ++pi)
							leaf_cursor[pi] = std::max(leaf_cursor[pi], ec[pi]);
				}

				// Merge promoted-alloca slots AFTER the PHI bundle so any deferred raw-param
				// leaf materialized on an incompatible merge allocates from `leaf_cursor`
				// strictly past all PHI leaf consumptions!
				if (bi > 0)
				{
					const auto& edges = incoming[bi];
					for (const auto& [aname, ainfo]: promoted_allocas)
					{
						(void)ainfo;
						const std::int32_t first_raw =
							edges[0].local_mem.at(aname).raw_param_idx;
						bool same_raw = true;
						for (std::size_t ei = 1; ei < edges.size(); ++ei)
							if (edges[ei].local_mem.at(aname).raw_param_idx != first_raw)
							{
								same_raw = false;
								break;
							}
						auto materialize_if_needed = [&](SymVal ev) -> SymVal
						{
							if (!same_raw && ev.raw_param_idx >= 0)
							{
								const std::size_t pi =
									static_cast<std::size_t>(ev.raw_param_idx);
								if (pi < fn.params.size() && !fn.params[pi].is_noundef)
								{
									if (ev.is_ptr)
									{
										if (!is_source)
										{
											has_undef_reconvergence      = true;
											has_non_reval_undef_multiuse = true;
											has_ptr_undef_reconvergence  = true;
										}
									}
									else if (undef_leaves != nullptr)
									{
										const std::size_t ui = leaf_cursor[pi]++;
										auto&             pv = (*undef_leaves)[pi];
										while (pv.size() <= ui)
										{
											const SmtVarId lv = sb.q.AddBvVar(
												"tv_undef_p" + std::to_string(pi) + "_u"
													+ std::to_string(pv.size()),
												ev.width
											);
											pv.push_back(sb.q.Var(lv));
										}
										ev.val      = pv[ui];
										ev.is_const = false;
									}
								}
								ev.raw_param_idx = -1;
							}
							return ev;
						};
						SymVal merged = materialize_if_needed(edges[0].local_mem.at(aname));
						merged.uninit_cond = ucond(merged);
						for (std::size_t ei = 1; ei < edges.size(); ++ei)
						{
							const SymVal ev =
								materialize_if_needed(edges[ei].local_mem.at(aname));
							merged.val      = sb.ValIte(edges[ei].cond, ev.val, merged.val);
							merged.def      = sb.BoolIte(edges[ei].cond, ev.def, merged.def);
							merged.is_const = false;
							merged.undef_mask |= ev.undef_mask;
							merged.has_undef_overlap =
								merged.has_undef_overlap || ev.has_undef_overlap;
							merged.uninit_cond =
								sb.BoolIte(edges[ei].cond, ucond(ev), ucond(merged));
							if (!same_raw)
								merged.raw_param_idx = -1;
							if (merged.ptr_origin != ev.ptr_origin)
								merged.ptr_origin = -1;
							if (!merged.has_ptr_const_off || !ev.has_ptr_const_off
							    || merged.ptr_const_off != ev.ptr_const_off)
								merged.has_ptr_const_off = false;
						}
						if (!is_source
						    && ((alive_undef_mask | freeze_undef_mask) & merged.undef_mask) != 0)
							merged.has_undef_overlap = true;
						local_mem[aname] = merged;
					}
				}

				for (; idx < blk.insts.size(); ++idx)
				{
					const IRInst&       inst = blk.insts[idx];
					if (inst.has_unmodeled_flag || inst.call_has_unmodeled_attr
					    || inst.has_unmodeled_md)
						return {};
					const std::uint32_t w    = inst.type.bit_width;
					inst_undef_mask          = 0;
					inst_undef_overlap       = false;
					inst_ptr_undef_overlap   = false;
					inst_has_expr_overlap    = false;
					inst_uninit_cond         = b_false;
					call_arg_alive           = b_true;
					bool preserve_raw_result = false;
					switch (inst.kind)
					{
						case IRInstKind::Alloca:
							if (auto sit = stack_allocas.find(inst.result);
							    sit != stack_allocas.end())
							{
								const SmtExprId     base     = sit->second.base_expr;
								const std::uint64_t sz       = sit->second.size;
								const std::size_t   slot_idx = sit->second.slot_idx;
								// Mark newly allocated stack slot live with uninitialized `undef`
								// bytes (distinct from `poison`: `and %uninit, 0` yields `0`, while
								// multi-use of loaded `undef` bytes in `tgt` fails closed!).
								stack_live[slot_idx]       = b_true;
								stack_undef_mask[slot_idx] = kMemUndefBit;
								for (std::uint64_t b = 0; b < sz; ++b)
								{
									const SmtExprId off =
										b == 0 ? base
										       : sb.q.Binary(
													 SmtExprKind::BvAdd,
													 base,
													 sb.q.BvConst(64, b)
												 );
									const SmtVarId uv = sb.q.AddBvVar(
										"tv_stk_u_" + std::to_string(sb.aux_counter++),
										8
									);
									byte_mem         = sb.q.ArrayStore(byte_mem, off, sb.q.Var(uv));
									byte_def_mem     = sb.q.ArrayStore(byte_def_mem, off, b_true);
									stack_uninit_mem = sb.q.ArrayStore(stack_uninit_mem, off, b_true);
								}
								regs[inst.result] = SymVal{
									base,
									b_true,
									64,
									true,
									false,
									0,
									-static_cast<std::int32_t>(slot_idx + 2u),
									0,
									-1,
									false,
									kInvalidSmtExpr,
									true,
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
								SmtExprId addr         = base->val;
								SmtExprId def          = base->def;
								bool      any_nz_off   = false;
								SmtExprId all_idx_zero = b_true;
								SmtExprId total_off    = sb.q.BvConst(64, 0);
								IRType    cur_ty       = inst.src_type;
								struct GepStep
								{
									SmtExprId addr      = kInvalidSmtExpr;
									bool      has_c_off = false;
									Int128    c_off     = 0;
								};
								std::vector<GepStep> step_addrs;
								bool   cur_has_c_off = base->has_ptr_const_off;
								Int128 cur_c_off     = base->ptr_const_off;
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
									if (*elem_sz > 0u && (!idx_v->is_const || idx_v->const_u != 0u))
									{
										any_nz_off = true;
										if (idx_v->is_const)
											all_idx_zero = b_false;
										else
											all_idx_zero = sb.And(
												all_idx_zero,
												sb.q.Binary(
													SmtExprKind::Eq,
													idx_v->val,
													sb.q.BvConst(iw, 0)
												)
											);
										const SmtExprId idx64 = sb.ResizeTo64Signed(*idx_v);
										if (inst.nuw)
										{
											// Per LLVM 21 LangRef, GEP indices are first
											// sign-extended/truncated to pointer index width; `nuw`
											// requires no unsigned truncation overflow (`width > 64`),
											// no unsigned multiply overflow, no unsigned offset-sum
											// overflow, and no unsigned base+offset overflow.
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
										if (inst.nusw || inst.inbounds)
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
										{
											if (!step_addrs.empty())
												def = sb.And(
													def,
													sb.Not(sb.q.Binary(
														SmtExprKind::BvUAddOvf,
														total_off,
														off
													))
												);
											def = sb.And(
												def,
												sb.Not(sb.q.Binary(
													SmtExprKind::BvUAddOvf,
													addr,
													off
												))
											);
										}
										if (inst.nusw || inst.inbounds)
										{
											// Per LLVM 21 LangRef: successive addition of offsets
											// must not signed-overflow, and unsigned base + signed
											// offset must not wrap 64-bit address space.
											if (!step_addrs.empty())
												def = sb.And(
													def,
													sb.Not(sb.q.Binary(
														SmtExprKind::BvSAddOvf,
														total_off,
														off
													))
												);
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
										constexpr Int128 kMaxSafeOff = Int128{1} << 60;
										if (cur_has_c_off && idx_v->is_const && idx_v->width <= 64u
										    && *elem_sz <= 4096u
										    && (base->ptr_origin <= -2 || inst.inbounds || inst.nusw
										        || inst.nuw))
										{
											const Int128 sidx =
												SignExtend(idx_v->const_u, idx_v->width);
											if (sidx >= -kMaxSafeOff && sidx <= kMaxSafeOff)
											{
												const Int128 delta =
													sidx * static_cast<Int128>(*elem_sz);
												const Int128 next_c = cur_c_off + delta;
												if ((base->ptr_origin <= -2 || !inst.nuw
												     || delta >= 0)
												    && next_c >= -kMaxSafeOff
												    && next_c <= kMaxSafeOff)
													cur_c_off = next_c;
												else
													cur_has_c_off = false;
											}
											else
												cur_has_c_off = false;
										}
										else
										{
											cur_has_c_off = false;
										}
										step_addrs.push_back(
											GepStep{addr, cur_has_c_off, cur_c_off}
										);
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
									// Model LLVM `getelementptr inbounds` object-size bounds:
									// unless all scaled indices dynamically evaluate to zero
									// (LLVM's zero-index exception), base and every stepped pointer
									// must stay within the originating allocation's closed
									// one-past-end interval. Unknown provenance fails closed so
									// optimizer-added `inbounds` cannot ignore allocation extent.
									SmtExprId ib_ok = b_true;
									if (base->ptr_origin <= -2)
									{
										const std::size_t slot_idx =
											static_cast<std::size_t>(-(base->ptr_origin + 2));
										if (slot_idx >= stack_list.size())
											return {};
										const StackSlotSpec& sp_slot = stack_list[slot_idx];
										const SmtExprId      hi_c = sb.q.Binary(
											SmtExprKind::BvAdd,
											sp_slot.base_expr,
											sb.q.BvConst(64, sp_slot.size)
										);
										auto in_stk = [&](const GepStep& gs) -> SmtExprId
										{
											if (gs.has_c_off)
												return sb.q.BoolConst(
													gs.c_off >= 0
													&& gs.c_off <= static_cast<Int128>(sp_slot.size)
												);
											return sb.And(
												sb.q.Binary(
													SmtExprKind::BvULe, sp_slot.base_expr, gs.addr
												),
												sb.q.Binary(SmtExprKind::BvULe, gs.addr, hi_c)
											);
										};
										ib_ok = sb.And(ib_ok, stack_live[slot_idx]);
										ib_ok = sb.And(
											ib_ok,
											in_stk(GepStep{
												base->val,
												base->has_ptr_const_off,
												base->ptr_const_off,
											})
										);
										for (const GepStep& sa: step_addrs)
											ib_ok = sb.And(ib_ok, in_stk(sa));
									}
									else if (base->ptr_origin >= 0
									         && static_cast<std::size_t>(base->ptr_origin)
									                < init_origin_s_lo.size()
									         && init_origin_s_lo[static_cast<std::size_t>(
													base->ptr_origin
												)]
									                != kInvalidSmtExpr)
									{
										const std::size_t oi =
											static_cast<std::size_t>(base->ptr_origin);
										ib_ok = sb.And(
											ib_ok,
											in_origin_extent(
												oi,
												base->val,
												base->has_ptr_const_off,
												base->ptr_const_off
											)
										);
										for (const GepStep& sa: step_addrs)
											ib_ok = sb.And(
												ib_ok,
												in_origin_extent(
													oi, sa.addr, sa.has_c_off, sa.c_off
												)
											);
										if (!fn.null_pointer_is_valid)
										{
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
											ib_ok = sb.And(ib_ok, not_null_off);
										}
									}
									else
									{
										return {};
									}
									def = sb.And(def, sb.Or(all_idx_zero, ib_ok));
								}
								regs[inst.result] = SymVal{
									addr,
									def,
									64,
									true,
									false,
									0,
									base->ptr_origin,
									0,
									-1,
									false,
									kInvalidSmtExpr,
									cur_has_c_off,
									cur_c_off,
								};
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
									if (inst.has_range_md)
									{
										if (undef_leaves != nullptr && lv.raw_param_idx >= 0
										    && !lv.is_ptr)
										{
											const std::size_t pi =
												static_cast<std::size_t>(lv.raw_param_idx);
											if (pi < fn.params.size() && !fn.params[pi].is_noundef)
											{
												const std::size_t ui = leaf_cursor[pi]++;
												auto&             pv = (*undef_leaves)[pi];
												while (pv.size() <= ui)
												{
													const SmtVarId lv_id = sb.q.AddBvVar(
														"tv_undef_p" + std::to_string(pi) + "_u"
															+ std::to_string(pv.size()),
														lv.width
													);
													pv.push_back(sb.q.Var(lv_id));
												}
												lv.val      = pv[ui];
												lv.is_const = false;
											}
										}
										lv.raw_param_idx = -1;
									}
									auto nd = apply_load_range_smt(lv.val, lv.def, lv.width);
									if (!nd)
										return {};
									lv.def = *nd;
									if (inst.has_noundef_md)
									{
										if (!is_source && lv.undef_mask != 0)
											return {};
										alive = sb.And(alive, lv.def);
									}
									inst_undef_mask |= lv.undef_mask;
									inst_uninit_cond = sb.Or(inst_uninit_cond, ucond(lv));
									if (lv.has_undef_overlap)
										inst_has_expr_overlap = true;
									if (!is_source && lv.undef_mask != 0 && lv.raw_param_idx < 0)
									{
										if (++promoted_undef_loads[inst.operands[0].name] > 1u)
										{
											has_undef_reconvergence      = true;
											has_non_reval_undef_multiuse = true;
										}
									}
									regs[inst.result]   = lv;
									preserve_raw_result = true;
									break;
								}
								// Fail closed on non-promoted pointer loads from byte memory
								// (loaded pointer provenance is not modeled in byte memory).
								if (load_ptr)
									return {};
								const std::uint32_t lw = w;
								// Reject cross-width / non-byte-sized `i1` memory loads!
								if (!use_byte_mem
								    || !(lw == 8 || lw == 16 || lw == 32 || lw == 64))
									return {};
								auto ptr = eval_op(inst.operands[0], ParseType("ptr"));
								if (!ptr || !ptr->is_ptr)
									return {};
								const SmtExprId pre_alive = alive;
								alive = sb.And(alive, ptr->def);
								if (!check_access_valid_and_aligned(
										alive,
										ptr->ptr_origin,
										ptr->val,
										ptr->has_ptr_const_off,
										ptr->ptr_const_off,
										lw / 8u,
										inst.align,
										false
									))
									return {};
								obs_uninit_cond =
									sb.Or(obs_uninit_cond, sb.And(pre_alive, ucond(*ptr)));
								record_access(alive, ptr->ptr_origin, ptr->val, lw / 8u, false);
								const SmtExprId v  = sb.ReadBytesLE(byte_mem, ptr->val, lw);
								const SmtExprId d0 = sb.ReadBytesDef(byte_def_mem, ptr->val, lw);
								auto            d  = apply_load_range_smt(v, d0, lw);
								if (!d)
									return {};
								if (inst.has_noundef_md)
								{
									// Byte memory may hold `undef` bytes; decline proving an
									// optimizer-added target `!noundef` load, and model poison
									// UB on source `!noundef` loads.
									if (!is_source)
										return {};
									alive = sb.And(alive, *d);
								}
								// Any byte-memory load may observe an `undef` byte (distinct from
								// `poison`) or a previously stored `undef`-dependent parameter value
								// (`mem_undef_mask`). Check overlap with address `undef` dependencies
								// before unioning so `store %x, p[0]; load p[%x]` cannot skip Pass 2!
								std::uint64_t mem_taint = kMemUndefBit | mem_undef_mask;
								SmtExprId     val_uc    = ucond(*ptr);
								if (ptr->ptr_origin <= -2)
								{
									const std::size_t si =
										static_cast<std::size_t>(-(ptr->ptr_origin + 2));
									if (si < stack_undef_mask.size())
										mem_taint |= stack_undef_mask[si];
								}
								if (is_source && !stack_list.empty())
								{
									for (std::uint64_t b = 0; b < lw / 8u; ++b)
									{
										const SmtExprId off =
											b == 0 ? ptr->val
											       : sb.q.Binary(
														 SmtExprKind::BvAdd,
														 ptr->val,
														 sb.q.BvConst(64, b)
													 );
										if (ptr->ptr_origin >= 0)
											init_uninit_false_addrs.push_back(off);
										val_uc = sb.Or(
											val_uc, sb.q.ArraySelect(stack_uninit_mem, off)
										);
									}
								}
								inst_uninit_cond = val_uc;
								const std::uint64_t addr_mem_ov = inst_undef_mask & mem_taint;
								if (addr_mem_ov != 0)
								{
									inst_undef_overlap     = true;
									inst_ptr_undef_overlap = true;
								}
								inst_undef_mask |= mem_taint;
								regs[inst.result] = SymVal{v, *d, lw, false, false, 0};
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
								const bool is_promoted_store =
									local_mem.find(inst.operands[1].name) != local_mem.end();
								// Only defer leaf consumption on promoted stores of a RAW formal
								// parameter (e.g. `-O0` entry-block `store %x, ptr %x.addr`);
								// derived `undef`-tainted intermediates MUST still consume/re-evaluate
								// in Pass 2 so storing `%v` into two promoted slots cannot alias one
								// `undef` choice!
								bool is_raw_param_op = false;
								if (is_promoted_store && inst.operands[0].kind == IROperand::Kind::Reg)
								{
									if (const auto rit = regs.find(inst.operands[0].name);
									    rit != regs.end() && rit->second.raw_param_idx >= 0)
										is_raw_param_op = true;
								}
								auto v = eval_op(
									inst.operands[0],
									inst.type,
									/*consume_leaf=*/!(is_promoted_store && is_raw_param_op)
								);
								if (!v)
									return {};
								if (is_promoted_store)
								{
									local_mem[inst.operands[1].name]            = *v;
									promoted_undef_loads[inst.operands[1].name] = 0;
									break;
								}
								// Fail closed on non-promoted pointer stores to byte memory:
								// storing equal-address pointers with different provenances is
								// observable to callers and cannot be verified via raw bytes alone.
								if (store_ptr)
									return {};
								const std::uint32_t sw = w;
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
								const SmtExprId pre_alive = alive;
								alive = sb.And(alive, ptr->def);
								if (!check_access_valid_and_aligned(
										alive,
										ptr->ptr_origin,
										ptr->val,
										ptr->has_ptr_const_off,
										ptr->ptr_const_off,
										nbytes,
										inst.align,
										true
									))
									return {};
								obs_uninit_cond =
									sb.Or(obs_uninit_cond, sb.And(pre_alive, ucond(*ptr)));
								record_access(alive, ptr->ptr_origin, ptr->val, nbytes, true);
								sb.WriteBytesLE(byte_mem, byte_def_mem, ptr->val, *v);
								const SmtExprId stored_uc = sb.Or(ucond(*v), ucond(*ptr));
								for (std::uint64_t b = 0; b < nbytes; ++b)
								{
									const SmtExprId off =
										b == 0 ? ptr->val
										       : sb.q.Binary(
													 SmtExprKind::BvAdd,
													 ptr->val,
													 sb.q.BvConst(64, b)
												 );
									stack_uninit_mem =
										sb.q.ArrayStore(stack_uninit_mem, off, stored_uc);
								}
								// Both stored data AND destination address (plus enclosing
								// control-flow `undef` dependencies) influence subsequent memory!
								const std::uint64_t store_taint =
									v->undef_mask | ptr->undef_mask | alive_undef_mask;
								mem_undef_mask |= store_taint;
								if (ptr->ptr_origin <= -2)
								{
									const std::size_t si =
										static_cast<std::size_t>(-(ptr->ptr_origin + 2));
									if (si < stack_undef_mask.size())
										stack_undef_mask[si] |= store_taint;
								}
								if (ptr->ptr_origin >= 0)
									wrote_mem = true;
								break;
							}

						case IRInstKind::Add:
						case IRInstKind::Sub:
						case IRInstKind::Mul:
						case IRInstKind::And:
						case IRInstKind::Or:
						case IRInstKind::Xor:
						case IRInstKind::Shl:
						case IRInstKind::LShr:
						case IRInstKind::AShr:
						case IRInstKind::ICmp:
						case IRInstKind::Select:
						case IRInstKind::SExt:
						case IRInstKind::ZExt:
						case IRInstKind::Trunc:
						case IRInstKind::BitCast:
						case IRInstKind::InlineAsmBarrier:
							{
								auto pv = eval_pure_inst(inst);
								if (!pv)
									return {};
								alive = sb.And(alive, call_arg_alive);
								if (inst.call_ret_noundef)
								{
									if (!is_source && inst_undef_mask != 0 && !pv->is_const)
										return {};
									alive = sb.And(alive, pv->def);
								}
								regs[inst.result] = *pv;
								const bool has_arg_nd =
									!inst.call_arg_noundef.empty() && inst.call_arg_noundef[0];
								if (!inst.call_ret_noundef && !has_arg_nd)
									pure_defs[inst.result] = &inst;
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
								obs_uninit_cond =
									sb.Or(obs_uninit_cond, sb.And(alive, ucond(*b)));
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
								obs_uninit_cond = sb.Or(
									obs_uninit_cond,
									sb.And(alive, sb.Or(ucond(*a), ucond(*b)))
								);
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

						case IRInstKind::Freeze:
							{
								if (!inst.type.IsInt() || w > 128 || inst.operands.empty())
									return {};
								// Target `freeze undef` produces an arbitrary universally-quantified
								// defined value (same semantics as target `freeze poison`), so
								// invalid `0 -> freeze undef` is caught directly by Pass 1!
								if (!is_source && inst.operands[0].kind == IROperand::Kind::Undef)
								{
									const SmtVarId fv = sb.q.AddBvVar(
										"tv_freeze_" + std::to_string(sb.aux_counter++),
										w
									);
									regs[inst.result] = SymVal{
										sb.q.Var(fv), b_true, w, false, false, 0, -1, 0, -1, false
									};
									break;
								}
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
									SymVal fr        = *a;
									fr.undef_mask    = 0;
									fr.raw_param_idx = -1;
									regs[inst.result] = fr;
									break;
								}
								// Track independent `freeze` consumption along the current path:
								// two separate `freeze` sites consuming the same `undef` input
								// observe independent values (must enter Pass 2 / fail closed),
								// whereas one `freeze` whose result is used twice stays defined!
								const std::uint64_t f_ov =
									(freeze_undef_mask | alive_undef_mask) & a->undef_mask;
								if (f_ov != 0 || inst_undef_overlap || a->has_undef_overlap)
								{
									has_undef_reconvergence = true;
									if ((f_ov & non_reval_mask) != 0 || inst_ptr_undef_overlap)
									{
										has_non_reval_undef_multiuse = true;
										if ((f_ov & ptr_param_mask) != 0 || inst_ptr_undef_overlap)
											has_ptr_undef_reconvergence = true;
									}
								}
								freeze_undef_mask |= a->undef_mask;
								const SmtVarId fv = sb.q.AddBvVar(
									"tv_freeze_" + std::to_string(sb.aux_counter++),
									w
								);
								const SmtExprId val = sb.ValIte(a->def, a->val, sb.q.Var(fv));
								regs[inst.result] =
									SymVal{val, b_true, w, false, false, 0, -1, 0, -1, false};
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
									for (const std::string& ra: inst.call_arg_range_attrs)
										if (!ra.empty())
											return {};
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
									const SymVal* ms_args[4] = {&*dst, &*val, &*len, &*isv};
									for (std::size_t ai = 0; ai < 4u && ai < inst.call_arg_noundef.size(); ++ai)
										if (inst.call_arg_noundef[ai])
										{
											if (!is_source && ms_args[ai]->undef_mask != 0
											    && !ms_args[ai]->is_const)
												return {};
											alive = sb.And(alive, ms_args[ai]->def);
										}
									const std::uint64_t n = static_cast<std::uint64_t>(len->const_u);
									byte_writes += static_cast<std::uint32_t>(n);
									if (byte_writes > 48u)
										return {};
									const SmtExprId pre_alive = alive;
									alive = sb.And(alive, dst->def);
									if (!check_access_valid_and_aligned(
											alive,
											dst->ptr_origin,
											dst->val,
											dst->has_ptr_const_off,
											dst->ptr_const_off,
											n,
											1u,
											true
										))
										return {};
									obs_uninit_cond =
										sb.Or(obs_uninit_cond, sb.And(pre_alive, ucond(*dst)));
									const SmtExprId ms_uc = sb.Or(ucond(*val), ucond(*dst));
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
										stack_uninit_mem =
											sb.q.ArrayStore(stack_uninit_mem, off, ms_uc);
									}
									record_access(alive, dst->ptr_origin, dst->val, n, true);
									if (n > 0)
									{
										const std::uint64_t ms_taint =
											val->undef_mask | dst->undef_mask | alive_undef_mask;
										mem_undef_mask |= ms_taint;
										if (dst->ptr_origin <= -2)
										{
											const std::size_t si =
												static_cast<std::size_t>(-(dst->ptr_origin + 2));
											if (si < stack_undef_mask.size())
												stack_undef_mask[si] |= ms_taint;
										}
										if (dst->ptr_origin >= 0)
											wrote_mem = true;
									}
									break;
								}
								if (use_byte_mem && inst.callee.rfind("@llvm.memcpy.", 0) == 0
								    && inst.operands.size() >= 4)
								{
									for (const std::string& ra: inst.call_arg_range_attrs)
										if (!ra.empty())
											return {};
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
									const SymVal* mc_args[4] = {&*dst, &*src_p, &*len, &*isv};
									for (std::size_t ai = 0; ai < 4u && ai < inst.call_arg_noundef.size(); ++ai)
										if (inst.call_arg_noundef[ai])
										{
											if (!is_source && mc_args[ai]->undef_mask != 0
											    && !mc_args[ai]->is_const)
												return {};
											alive = sb.And(alive, mc_args[ai]->def);
										}
									const std::uint64_t n = static_cast<std::uint64_t>(len->const_u);
									byte_writes += static_cast<std::uint32_t>(n);
									if (byte_writes > 48u)
										return {};
									const SmtExprId pre_alive = alive;
									alive = sb.And(alive, sb.And(dst->def, src_p->def));
									if (!check_access_valid_and_aligned(
											alive,
											dst->ptr_origin,
											dst->val,
											dst->has_ptr_const_off,
											dst->ptr_const_off,
											n,
											1u,
											true
										)
									    || !check_access_valid_and_aligned(
											alive,
											src_p->ptr_origin,
											src_p->val,
											src_p->has_ptr_const_off,
											src_p->ptr_const_off,
											n,
											1u,
											false
										))
										return {};
									obs_uninit_cond = sb.Or(
										obs_uninit_cond,
										sb.And(pre_alive, sb.Or(ucond(*dst), ucond(*src_p)))
									);
									record_access(alive, src_p->ptr_origin, src_p->val, n, false);
									record_access(alive, dst->ptr_origin, dst->val, n, true);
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
									std::vector<SymVal>    tmp;
									std::vector<SmtExprId> tmp_uninit;
									tmp.reserve(n);
									tmp_uninit.reserve(n);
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
										SmtExprId bu = ucond(*src_p);
										if (is_source && !stack_list.empty())
										{
											if (src_p->ptr_origin >= 0)
												init_uninit_false_addrs.push_back(soff);
											bu = sb.Or(
												bu, sb.q.ArraySelect(stack_uninit_mem, soff)
											);
										}
										tmp_uninit.push_back(bu);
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
										stack_uninit_mem = sb.q.ArrayStore(
											stack_uninit_mem,
											doff,
											sb.Or(tmp_uninit[b], ucond(*dst))
										);
									}
									if (n > 0)
									{
										std::uint64_t src_stack_taint = 0;
										if (src_p->ptr_origin <= -2)
										{
											const std::size_t si =
												static_cast<std::size_t>(-(src_p->ptr_origin + 2));
											if (si < stack_undef_mask.size())
												src_stack_taint = stack_undef_mask[si];
										}
										const std::uint64_t src_mem_taint =
											kMemUndefBit | mem_undef_mask | src_stack_taint;
										if (((src_p->undef_mask | dst->undef_mask) & src_mem_taint)
										    != 0)
										{
											inst_undef_overlap     = true;
											inst_ptr_undef_overlap = true;
										}
										const std::uint64_t cp_taint =
											dst->undef_mask | src_p->undef_mask | alive_undef_mask
											| src_stack_taint;
										mem_undef_mask |= cp_taint;
										if (dst->ptr_origin <= -2)
										{
											const std::size_t di =
												static_cast<std::size_t>(-(dst->ptr_origin + 2));
											if (di < stack_undef_mask.size())
												stack_undef_mask[di] |= (cp_taint | mem_undef_mask);
										}
										if (dst->ptr_origin >= 0)
											wrote_mem = true;
									}
									break;
								}

								auto pv = eval_pure_inst(inst);
								if (!pv)
									return {};
								alive = sb.And(alive, call_arg_alive);
								if (inst.call_ret_noundef)
								{
									if (!is_source && inst_undef_mask != 0 && !pv->is_const)
										return {};
									alive = sb.And(alive, pv->def);
								}
								regs[inst.result] = *pv;
								bool has_any_arg_nd = false;
								for (bool b: inst.call_arg_noundef)
									if (b)
										has_any_arg_nd = true;
								if (!inst.call_ret_noundef && !has_any_arg_nd)
									pure_defs[inst.result] = &inst;
								break;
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
									promoted_undef_loads,
									byte_mem,
									byte_def_mem,
									stack_uninit_mem,
									stack_live,
									stack_undef_mask,
									leaf_cursor,
									alive_undef_mask,
									freeze_undef_mask,
									mem_undef_mask,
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
								const SmtExprId pre_alive = alive;
								obs_uninit_cond =
									sb.Or(obs_uninit_cond, sb.And(pre_alive, ucond(*c)));
								alive                     = sb.And(alive, c->def);
								const SmtExprId t         = sb.AsBool(*c);
								if (c->undef_mask != 0 && !c->is_const)
									undef_branches.push_back(
										UndefBranchRec{
											pre_alive,
											t,
											c->undef_mask,
											c->has_undef_overlap || inst_undef_overlap
												|| inst_has_expr_overlap
												|| ((alive_undef_mask | freeze_undef_mask)
												    & c->undef_mask)
												       != 0,
										}
									);
								const auto it_t = bmap.find(inst.target_true);
								const auto it_f = bmap.find(inst.target_false);
								if (it_t == bmap.end() || it_f == bmap.end())
									return {};
								const std::uint64_t next_um = alive_undef_mask | inst_undef_mask;
								incoming[it_t->second].push_back(IncomingEdge{
									bi,
									sb.And(alive, t),
									local_mem,
									promoted_undef_loads,
									byte_mem,
									byte_def_mem,
									stack_uninit_mem,
									stack_live,
									stack_undef_mask,
									leaf_cursor,
									next_um,
									freeze_undef_mask,
									mem_undef_mask,
								});
								incoming[it_f->second].push_back(IncomingEdge{
									bi,
									sb.And(alive, sb.Not(t)),
									local_mem,
									promoted_undef_loads,
									byte_mem,
									byte_def_mem,
									stack_uninit_mem,
									stack_live,
									stack_undef_mask,
									leaf_cursor,
									next_um,
									freeze_undef_mask,
									mem_undef_mask,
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
								const SmtExprId pre_alive = alive;
								obs_uninit_cond =
									sb.Or(obs_uninit_cond, sb.And(pre_alive, ucond(*v)));
								alive                     = sb.And(alive, v->def);
								if (v->undef_mask != 0 && !v->is_const)
								{
									std::vector<UInt128> cvals;
									cvals.reserve(inst.switch_cases.size());
									for (const SwitchCase& sc: inst.switch_cases)
										cvals.push_back(
											TruncBits(static_cast<UInt128>(sc.value), w)
										);
									undef_switches.push_back(
										UndefSwitchRec{
											pre_alive,
											v->val,
											w,
											v->undef_mask,
											v->has_undef_overlap || inst_undef_overlap
												|| inst_has_expr_overlap
												|| ((alive_undef_mask | freeze_undef_mask)
												    & v->undef_mask)
												       != 0,
											std::move(cvals),
										}
									);
								}
								SmtExprId           any_case = b_false;
								const std::uint64_t next_um  = alive_undef_mask | inst_undef_mask;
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
										promoted_undef_loads,
										byte_mem,
										byte_def_mem,
										stack_uninit_mem,
										stack_live,
										stack_undef_mask,
										leaf_cursor,
										next_um,
										freeze_undef_mask,
										mem_undef_mask,
									});
								}
								const auto dit = bmap.find(inst.target_false);
								if (dit == bmap.end())
									return {};
								incoming[dit->second].push_back(IncomingEdge{
									bi,
									sb.And(alive, sb.Not(any_case)),
									local_mem,
									promoted_undef_loads,
									byte_mem,
									byte_def_mem,
									stack_uninit_mem,
									stack_live,
									stack_undef_mask,
									leaf_cursor,
									next_um,
									freeze_undef_mask,
									mem_undef_mask,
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
											stack_uninit_mem,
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
									obs_uninit_cond =
										sb.Or(obs_uninit_cond, sb.And(alive, ucond(*rv)));
									if (fn.ret_noundef)
									{
										// Returning poison or `undef` from a `noundef` function is
										// immediate UB in LLVM.
										alive = sb.And(alive, rv->def);
										if (rv->undef_mask != 0 && !rv->is_const)
											ret_has_non_const_undef = true;
									}
									rets.push_back(
										RetSite{
											alive, *rv, byte_mem, byte_def_mem, stack_uninit_mem
										}
									);
								}
								break;
							}
						case IRInstKind::Unreachable:
							alive = b_false;
							break;
						default: return {};
					}
					// Centralized `undef` dependency propagation & reconvergence tracking
					// (applies uniformly to every instruction & intrinsic so none can drop taint).
					// `Freeze` handles its own overlap against the PRE-freeze `freeze_undef_mask`
					// so a single `freeze` never spuriously overlaps with itself.
					if (inst.kind != IRInstKind::Freeze && inst.kind != IRInstKind::Alloca
					    && !preserve_raw_result && !inst.result.empty())
					{
						if (auto rit = regs.find(inst.result); rit != regs.end())
						{
							rit->second.undef_mask =
								rit->second.is_const ? 0 : inst_undef_mask;
							rit->second.raw_param_idx = -1;
							rit->second.has_undef_overlap =
								rit->second.is_const
									? false
									: (inst_undef_overlap || inst_has_expr_overlap
									   || ((alive_undef_mask | freeze_undef_mask) & inst_undef_mask)
									          != 0);
							rit->second.uninit_cond =
								rit->second.is_const ? b_false : inst_uninit_cond;
						}
					}
					if (!is_source && inst.kind != IRInstKind::Freeze)
					{
						const std::uint64_t path_ov =
							(alive_undef_mask | freeze_undef_mask) & inst_undef_mask;
						if (inst_undef_overlap || path_ov != 0)
						{
							has_undef_reconvergence = true;
							if (inst_ptr_undef_overlap || (path_ov & non_reval_mask) != 0)
							{
								has_non_reval_undef_multiuse = true;
								if (inst_ptr_undef_overlap || (path_ov & ptr_param_mask) != 0)
									has_ptr_undef_reconvergence = true;
							}
						}
					}
				}
			}

			std::vector<std::pair<SmtExprId, std::uint64_t>> out_stack_slots;
			out_stack_slots.reserve(stack_list.size());
			for (const StackSlotSpec& sp: stack_list)
				out_stack_slots.emplace_back(sp.base_expr, sp.size);
			if (rets.empty())
				return SymEncodeResult{
					true,
					is_void,
					wrote_mem,
					!stack_list.empty(),
					obs_uninit_cond,
					init_stack_uninit,
					std::move(init_uninit_false_addrs),
					has_undef_reconvergence,
					has_interm_undef_multiuse,
					has_non_reval_undef_multiuse,
					has_ptr_undef_reconvergence,
					ret_has_non_const_undef,
					sb.q.BvConst(is_void ? 1u : fn.ret_type.bit_width, 0),
					b_false,
					b_false,
					init_mem,
					init_def_mem,
					std::move(undef_branches),
					std::move(undef_switches),
					std::move(out_stack_slots),
				};

			if (!is_source && any_param_has_capture_attr && has_ptr_icmp)
				return {};

			// Enforce LLVM LangRef `noalias`, parameter `readonly`/`writeonly`/`readnone`,
			// and function `memory(...)` contracts on BOTH source and target accesses:
			//   - On source: violating an attribute is source UB (weakens source definedness).
			//   - On target: violating an attribute on a source-defined execution is target UB
			//     (causes refinement `se.ub_free => te.ub_free` to reject!). If target has any
			//     restrictive attribute and access tracking is incomplete (unknown provenance
			//     or cap reached), fail closed to inconclusive instead of falsely certifying.
			bool fn_has_noalias_param   = false;
			bool fn_has_mem_restriction =
				!fn.mem_arg_can_read || !fn.mem_arg_can_write || !fn.mem_other_can_read
				|| !fn.mem_other_can_write;
			for (const IRParam& p: fn.params)
			{
				if (p.is_noalias)
					fn_has_noalias_param = true;
				if (p.is_readonly || p.is_writeonly || p.is_readnone)
					fn_has_mem_restriction = true;
			}
			if (!is_source && use_byte_mem
			    && (fn_has_noalias_param || fn_has_mem_restriction) && mem_accesses_incomplete)
				return {};

			SmtExprId mem_attr_ok = b_true;
			if (use_byte_mem && fn_has_mem_restriction)
			{
				for (const MemAccessRec& a: mem_accesses)
				{
					if (a.origin < 0)
						continue;  // Local stack allocas are not externally visible memory.
					bool       forbidden = false;
					const bool is_param  = static_cast<std::size_t>(a.origin) < fn.params.size();
					if (is_param)
					{
						const IRParam& p = fn.params[static_cast<std::size_t>(a.origin)];
						if (a.is_write && (!fn.mem_arg_can_write || p.is_readonly || p.is_readnone))
							forbidden = true;
						if (!a.is_write
						    && (!fn.mem_arg_can_read || p.is_writeonly || p.is_readnone))
							forbidden = true;
					}
					else
					{
						if (a.is_write && !fn.mem_other_can_write)
							forbidden = true;
						if (!a.is_write && !fn.mem_other_can_read)
							forbidden = true;
					}
					if (forbidden)
						mem_attr_ok = sb.And(mem_attr_ok, sb.Not(a.cond));
				}
			}

			SmtExprId noalias_ok = b_true;
			if (use_byte_mem && mem_accesses.size() >= 2u)
			{
				auto origin_is_noalias = [&](std::int32_t o) -> bool
				{
					// Local stack allocas (`o <= -2`) are disjoint from incoming formal
					// parameters at runtime: use this as a source precondition, but do not
					// treat unconstrained target alloca addresses as target `noalias` UB.
					if (o <= -2)
						return is_source;
					return o >= 0 && static_cast<std::size_t>(o) < fn.params.size()
					    && fn.params[static_cast<std::size_t>(o)].is_noalias;
				};
				for (std::size_t i = 0; i < mem_accesses.size(); ++i)
				{
					const MemAccessRec& a = mem_accesses[i];
					for (std::size_t j = i + 1; j < mem_accesses.size(); ++j)
					{
						const MemAccessRec& b = mem_accesses[j];
						if (!is_source && (a.origin <= -2 || b.origin <= -2))
							continue;
						if (a.origin == b.origin || (!a.is_write && !b.is_write))
							continue;
						if (!origin_is_noalias(a.origin) && !origin_is_noalias(b.origin))
							continue;
						SmtExprId disj = kInvalidSmtExpr;
						if (a.nbytes == 1u && b.nbytes == 1u)
						{
							disj = sb.q.Binary(SmtExprKind::Ne, a.addr, b.addr);
						}
						else
						{
							// Wrap-free closed-interval disjointness `[a, a + nbytes - 1]` vs
							// `[b, b + nbytes - 1]`: `check_range_valid_and_aligned` guarantees
							// `addr <= UINT64_MAX - (nbytes - 1)`, so `a_last`/`b_last` never wrap.
							const SmtExprId a_last =
								a.nbytes == 1u
									? a.addr
									: sb.q.Binary(
										  SmtExprKind::BvAdd,
										  a.addr,
										  sb.q.BvConst(64, a.nbytes - 1u)
									  );
							const SmtExprId b_last =
								b.nbytes == 1u
									? b.addr
									: sb.q.Binary(
										  SmtExprKind::BvAdd,
										  b.addr,
										  sb.q.BvConst(64, b.nbytes - 1u)
									  );
							disj = sb.Or(
								sb.q.Binary(SmtExprKind::BvULt, a_last, b.addr),
								sb.q.Binary(SmtExprKind::BvULt, b_last, a.addr)
							);
						}
						noalias_ok = sb.And(
							noalias_ok,
							sb.q.Binary(SmtExprKind::Implies, sb.And(a.cond, b.cond), disj)
						);
					}
				}
			}

			SmtExprId out_ub_free    = rets[0].reach;
			SmtExprId out_ret_def    = sb.And(rets[0].reach, rets[0].ret.def);
			SmtExprId out_val        = rets[0].ret.val;
			SmtExprId out_mem        = rets[0].byte_mem;
			SmtExprId out_def_mem    = rets[0].byte_def_mem;
			SmtExprId out_uninit_mem = rets[0].uninit_mem;
			for (std::size_t i = 1; i < rets.size(); ++i)
			{
				out_ub_free = sb.Or(out_ub_free, rets[i].reach);
				out_ret_def = sb.Or(out_ret_def, sb.And(rets[i].reach, rets[i].ret.def));
				out_val     = sb.ValIte(rets[i].reach, rets[i].ret.val, out_val);
				if (use_byte_mem)
				{
					out_mem     = sb.ValIte(rets[i].reach, rets[i].byte_mem, out_mem);
					out_def_mem = sb.ValIte(rets[i].reach, rets[i].byte_def_mem, out_def_mem);
					out_uninit_mem =
						sb.ValIte(rets[i].reach, rets[i].uninit_mem, out_uninit_mem);
				}
			}
			const SmtExprId all_mem_ok = sb.And(noalias_ok, mem_attr_ok);
			out_ub_free                = sb.And(out_ub_free, all_mem_ok);
			out_ret_def                = sb.And(out_ret_def, all_mem_ok);
			return SymEncodeResult{
				true,
				is_void,
				wrote_mem,
				!stack_list.empty(),
				obs_uninit_cond,
				out_uninit_mem,
				std::move(init_uninit_false_addrs),
				has_undef_reconvergence,
				has_interm_undef_multiuse,
				has_non_reval_undef_multiuse,
				has_ptr_undef_reconvergence,
				ret_has_non_const_undef,
				out_val,
				out_ub_free,
				out_ret_def,
				out_mem,
				out_def_mem,
				std::move(undef_branches),
				std::move(undef_switches),
				std::move(out_stack_slots),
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
			FormalStatus status         = FormalStatus::NotApplicable;
			std::string  detail;
			bool         undef_unproved = false;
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

		// Reflexivity of refinement: identical self-contained resolved header (with `#N`
		// attribute groups expanded, no variadic/byval/sret/writable/extra ABI attrs, no
		// `!metadata`, no `@global` other than the function name itself, and no named
		// aggregate `%type` tokens anywhere in header or body), identical basic blocks and
		// instruction text, and only primitive self-contained instructions (`!= Call/Other`)
		// guarantees `src` and `tgt` are module-independent identical functions, so `src ⊑ tgt`.
		bool AreFunctionsIdentical(const IRFunction& src, const IRFunction& tgt)
		{
			if (src.resolved_header.empty() || src.resolved_header != tgt.resolved_header)
				return false;
			if (src.is_variadic || src.resolved_header.find('!') != std::string::npos)
				return false;
			if (src.ret_type.kind == IRType::Kind::Other)
				return false;
			std::unordered_set<std::string> param_names;
			for (const IRParam& p: src.params)
			{
				if (p.type.kind == IRType::Kind::Other || p.is_sret_or_byval || p.is_writable
				    || !p.abi_extra_attrs.empty())
					return false;
				if (!p.name.empty())
					param_names.insert(p.name);
			}
			// Reject any `@global` in the header other than the function name itself, and
			// reject any `%ident` token in the header that is not a declared parameter name
			// (catches `byval(%T)`, `sret(%T)`, named aggregate types, personality globals, etc.).
			{
				std::size_t at_count = 0;
				const std::string_view hdr = src.resolved_header;
				bool in_str = false;
				for (std::size_t i = 0; i < hdr.size(); ++i)
				{
					const char c = hdr[i];
					if (c == '"' && (i == 0 || hdr[i - 1] != '\\'))
					{
						in_str = !in_str;
						continue;
					}
					if (in_str)
						continue;
					if (c == '@')
					{
						++at_count;
						if (at_count > 1u || hdr.substr(i, src.name.size()) != src.name)
							return false;
					}
					else if (c == '%')
					{
						std::size_t end = i + 1;
						if (end < hdr.size() && hdr[end] == '"')
						{
							++end;
							while (end < hdr.size() && hdr[end] != '"')
								++end;
							if (end < hdr.size())
								++end;
						}
						else
						{
							while (end < hdr.size()
							       && (std::isalnum(static_cast<unsigned char>(hdr[end]))
							           || hdr[end] == '_' || hdr[end] == '.' || hdr[end] == '-'
							           || hdr[end] == '$'))
								++end;
						}
						const std::string tok(hdr.substr(i, end - i));
						if (param_names.count(tok) == 0)
							return false;
						i = end - 1;
					}
				}
			}
			if (src.blocks.size() != tgt.blocks.size())
				return false;
			for (std::size_t bi = 0; bi < src.blocks.size(); ++bi)
			{
				const IRBlock& sb = src.blocks[bi];
				const IRBlock& tb = tgt.blocks[bi];
				if (sb.name != tb.name || sb.insts.size() != tb.insts.size())
					return false;
				for (std::size_t ii = 0; ii < sb.insts.size(); ++ii)
				{
					const IRInst& si = sb.insts[ii];
					const IRInst& ti = tb.insts[ii];
					if (si.kind == IRInstKind::Call || ti.kind == IRInstKind::Call
					    || si.kind == IRInstKind::Other || ti.kind == IRInstKind::Other)
						return false;
					if (si.raw_line != ti.raw_line)
						return false;
					// Refuse module-level entity references (`!metadata`, `@global`) and
					// non-primitive/named aggregate types anywhere in instruction operands.
					if (si.raw_line.find('!') != std::string::npos
					    || si.raw_line.find('@') != std::string::npos)
						return false;
					auto has_other_ty = [](const IRType& ty) -> bool
					{
						return ty.kind == IRType::Kind::Other && !ty.raw.empty();
					};
					if (has_other_ty(si.type) || has_other_ty(si.src_type))
						return false;
					for (const IROperand& op: si.operands)
						if (has_other_ty(op.type))
							return false;
					for (const PhiIncoming& inc: si.phi_incomings)
						if (has_other_ty(inc.value.type))
							return false;
				}
			}
			return true;
		}

		// Syntactic, SMT-independent detector for target functions that may exhibit
		// independent `undef` multi-use, reconvergence, or control-flow dependence.
		// Iterates to fixed-point convergence (or conservatively returns `true` if the
		// iteration cap is reached before convergence).
		bool TargetHasPotentialUndefHazard(const IRFunction& tgt)
		{
			std::unordered_set<std::string> undef_regs;
			for (const IRParam& p: tgt.params)
				if (!p.is_noundef && !p.name.empty())
					undef_regs.insert(p.name);
			std::size_t total_insts  = 0;
			bool        has_any_load = false;
			for (const IRBlock& bb: tgt.blocks)
			{
				total_insts += bb.insts.size();
				for (const IRInst& inst: bb.insts)
				{
					if (inst.kind == IRInstKind::Load)
						has_any_load = true;
					for (const IROperand& op: inst.operands)
						if (op.kind == IROperand::Kind::Undef)
							return true;
					for (const PhiIncoming& inc: inst.phi_incomings)
						if (inc.value.kind == IROperand::Kind::Undef)
							return true;
				}
			}
			if (undef_regs.empty() && !has_any_load)
				return false;

			// Fixed-point propagation of `undef`-tainted SSA values (excluding `freeze`,
			// which clears taint on its result while still counting a use of its input).
			const std::size_t max_iters = std::min<std::size_t>(total_insts + 2u, 256u);
			bool              changed   = true;
			for (std::size_t iter = 0; iter < max_iters && changed; ++iter)
			{
				changed = false;
				for (const IRBlock& bb: tgt.blocks)
				{
					for (const IRInst& inst: bb.insts)
					{
						if (inst.result.empty() || inst.kind == IRInstKind::Freeze)
							continue;
						if (undef_regs.count(inst.result))
							continue;
						bool tainted = (inst.kind == IRInstKind::Load);
						for (const IROperand& op: inst.operands)
							if (op.kind == IROperand::Kind::Reg && undef_regs.count(op.name))
								tainted = true;
						for (const PhiIncoming& inc: inst.phi_incomings)
							if (inc.value.kind == IROperand::Kind::Reg
							    && undef_regs.count(inc.value.name))
								tainted = true;
						if (tainted)
						{
							undef_regs.insert(inst.result);
							changed = true;
						}
					}
				}
			}
			// Fail closed if propagation did not converge within the iteration budget.
			if (changed)
				return true;

			std::unordered_map<std::string, std::uint32_t> uses;
			for (const IRBlock& bb: tgt.blocks)
			{
				for (const IRInst& inst: bb.insts)
				{
					std::uint32_t inst_tainted_ops = 0;
					for (const IROperand& op: inst.operands)
					{
						if (op.kind == IROperand::Kind::Reg && undef_regs.count(op.name))
						{
							++inst_tainted_ops;
							if (++uses[op.name] >= 2u)
								return true;
						}
					}
					for (const PhiIncoming& inc: inst.phi_incomings)
					{
						if (inc.value.kind == IROperand::Kind::Reg
						    && undef_regs.count(inc.value.name))
						{
							if (++uses[inc.value.name] >= 2u)
								return true;
						}
					}
					if (inst_tainted_ops >= 2u)
						return true;
					if ((inst.kind == IRInstKind::BrCond || inst.kind == IRInstKind::Switch)
					    && inst_tainted_ops >= 1u)
						return true;
				}
			}
			return false;
		}

		FormalResult TryFormalSmtVerify(
			const IRFunction&                   src,
			const IRFunction&                   tgt,
			SmtBackend&                         backend,
			const TranslationValidationOptions& options
		)
		{
			if (AreFunctionsIdentical(src, tgt))
				return FormalResult{
					FormalStatus::Proved,
					"formally proved refined by syntactic reflexivity (identical IR and attributes)",
					false,
				};

			// Cyclic CFGs (loops) are outside Layer 2 acyclic formal SMT encoding; return
			// `NotApplicable` cleanly so Layer 3 differential verification can still check
			// concrete loop equivalence when `--require-formal-tv` is not enabled.
			{
				std::vector<std::size_t> s_ord, t_ord;
				if (!ComputeTopologicalOrder(src, s_ord) || !ComputeTopologicalOrder(tgt, t_ord))
					return FormalResult{FormalStatus::NotApplicable, {}, false};
			}

			const bool use_byte_mem = FunctionNeedsByteMemory(src) || FunctionNeedsByteMemory(tgt);

			auto run_pass = [&](bool             fresh_undef_mode,
			                    SymEncodeResult& se_out,
			                    SymEncodeResult& te_out,
			                    bool&            has_ptr_out,
			                    bool&            used_uninterp_out,
			                    bool&            undef_br_ok_out,
			                    bool&            undef_br_proof_ok_out,
			                    bool&            sat_is_uninit_only_out) -> std::optional<SmtResult>
			{
				undef_br_ok_out        = true;
				undef_br_proof_ok_out  = true;
				sat_is_uninit_only_out = false;
				SmtQuery q;
				q.obligation_kind = "llvm_translation_validation";
				SymBuilder sb{q, 0, false};

				SmtExprId              init_mem          = kInvalidSmtExpr;
				SmtExprId              init_def_mem      = kInvalidSmtExpr;
				SmtExprId              init_stack_uninit = kInvalidSmtExpr;
				const bool             allow_null_origin =
					use_byte_mem && (src.null_pointer_is_valid || tgt.null_pointer_is_valid);
				const bool             track_obj_bounds =
					use_byte_mem && (FunctionHasInboundsGep(src) || FunctionHasInboundsGep(tgt));
				const std::size_t      origin_count =
					src.params.size() + (allow_null_origin ? 1u : 0u);
				std::vector<SmtExprId> init_origin_valid(origin_count, kInvalidSmtExpr);
				std::vector<SmtExprId> init_origin_writable(origin_count, kInvalidSmtExpr);
				std::vector<SmtExprId> init_origin_s_lo(origin_count, kInvalidSmtExpr);
				std::vector<SmtExprId> init_origin_s_hi(origin_count, kInvalidSmtExpr);
				if (use_byte_mem)
				{
					const SmtSortId addr_s = q.BitVecSort(64);
					const SmtSortId byte_s = q.BitVecSort(8);
					const SmtSortId bool_s = q.BoolSort();
					init_mem               = q.Var(q.AddArrayVar("mem0", addr_s, byte_s));
					// Symbolic initial byte definedness and per-origin readable & writable
					// permissions (prevents provenance transfer across numerically equal
					// pointers and catches writes to read-only memory!).
					init_def_mem      = q.Var(q.AddArrayVar("mem_def0", addr_s, bool_s));
					init_stack_uninit = q.Var(q.AddArrayVar("stk_uninit0", addr_s, bool_s));
					for (std::size_t i = 0; i < src.params.size(); ++i)
					{
						if (src.params[i].type.kind == IRType::Kind::Ptr)
						{
							init_origin_valid[i] = q.Var(
								q.AddArrayVar("mem_valid_p" + std::to_string(i), addr_s, bool_s)
							);
							init_origin_writable[i] = q.Var(
								q.AddArrayVar("mem_writable_p" + std::to_string(i), addr_s, bool_s)
							);
							if (track_obj_bounds)
							{
								init_origin_s_lo[i] =
									q.Var(q.AddBvVar("obj_slo_p" + std::to_string(i), 65));
								init_origin_s_hi[i] =
									q.Var(q.AddBvVar("obj_shi_p" + std::to_string(i), 65));
							}
						}
					}
					if (allow_null_origin)
					{
						const std::size_t null_oi     = src.params.size();
						init_origin_valid[null_oi]    = q.Var(
							q.AddArrayVar("mem_valid_null", addr_s, bool_s)
						);
						init_origin_writable[null_oi] = q.Var(
							q.AddArrayVar("mem_writable_null", addr_s, bool_s)
						);
						if (track_obj_bounds)
						{
							init_origin_s_lo[null_oi] = q.Var(q.AddBvVar("obj_slo_null", 65));
							init_origin_s_hi[null_oi] = q.Var(q.AddBvVar("obj_shi_null", 65));
							q.AddPremise(q.Binary(
								SmtExprKind::BvSLe, q.BvConst(65, 0), init_origin_s_lo[null_oi]
							));
							q.AddPremise(q.Binary(
								SmtExprKind::BvSLe,
								init_origin_s_lo[null_oi],
								init_origin_s_hi[null_oi]
							));
						}
					}
				}

				std::vector<SymVal> param_vals;
				param_vals.reserve(src.params.size());
				has_ptr_out = false;
				for (std::size_t i = 0; i < src.params.size(); ++i)
				{
					const IRParam& sp = src.params[i];
					// Bit 63 is reserved for `kMemUndefBit`, so non-`noundef` formal params
					// must have index < `kMaxNonNoundefParams`.
					if (!sp.is_noundef && i >= kMaxNonNoundefParams)
						return std::nullopt;
					const std::uint64_t umask = sp.is_noundef ? 0ULL : (std::uint64_t{1} << i);
					SmtExprId           pdef =
						sp.is_noundef
							? q.BoolConst(true)
							: q.Var(q.AddSortedVar("arg_def_" + std::to_string(i), q.BoolSort()));
					if (sp.type.kind == IRType::Kind::Ptr)
					{
						has_ptr_out           = true;
						const SmtVarId  vid   = q.AddBvVar("arg_" + std::to_string(i), 64);
						const SmtExprId pv    = q.Var(vid);
						const bool      is_as0 = (sp.type.raw == "ptr");
						const SmtExprId nz     = q.Binary(SmtExprKind::Ne, pv, q.BvConst(64, 0));
						// Per LLVM 21 LangRef:
						// - `nonnull` (+ `noundef` => immediate UB, else poison) forbids null.
						// - `dereferenceable(N)` implies non-null in addrspace(0) without
						//   `null_pointer_is_valid`, and establishes readability (NOT writability).
						// - `dereferenceable_or_null(N)` establishes readability when non-null.
						// - `align N` produces immediate UB with `noundef` (else poison).
						const bool eff_nn =
							sp.is_nonnull
							|| (is_as0 && !src.null_pointer_is_valid && sp.deref_bytes > 0u);
						if (eff_nn)
						{
							if (sp.is_noundef)
								q.AddPremise(nz);
							else
								pdef = sb.And(pdef, nz);
						}
						if (sp.align_bytes > 1u
						    && (sp.align_bytes & (sp.align_bytes - 1u)) == 0u)
						{
							const SmtExprId aligned = q.Binary(
								SmtExprKind::Eq,
								q.Binary(SmtExprKind::BvAnd, pv, q.BvConst(64, sp.align_bytes - 1u)),
								q.BvConst(64, 0)
							);
							if (sp.is_noundef)
								q.AddPremise(aligned);
							else
								pdef = sb.And(pdef, aligned);
						}
						if (use_byte_mem && init_origin_valid[i] != kInvalidSmtExpr)
						{
							// Establish wrap-free address-space bounds and 65-bit signed relative
							// object-extent endpoints `[pv + s_lo, pv + s_hi]` (covering the full
							// exact mathematical displacement range `[-(2^64-1), +(2^64-1)]`, so
							// arbitrarily distant out-of-bounds pointer recovery is representable).
							if (track_obj_bounds && init_origin_s_lo[i] != kInvalidSmtExpr)
							{
								const SmtExprId s_lo = init_origin_s_lo[i];
								const SmtExprId s_hi = init_origin_s_hi[i];
								const SmtExprId z65  = q.BvConst(65, 0);
								q.AddPremise(q.Binary(SmtExprKind::BvSLe, s_lo, s_hi));
								if (sp.deref_bytes > 0u)
								{
									if (sp.deref_bytes == ~std::uint64_t{0})
										return std::nullopt;
									q.AddPremise(q.Binary(
										SmtExprKind::Implies,
										pdef,
										sb.And(
											q.Binary(SmtExprKind::BvSLe, s_lo, z65),
											q.Binary(
												SmtExprKind::BvSLe,
												q.BvConst(65, sp.deref_bytes),
												s_hi
											)
										)
									));
								}
								if (sp.deref_or_null_bytes > 0u)
								{
									if (sp.deref_or_null_bytes == ~std::uint64_t{0})
										return std::nullopt;
									q.AddPremise(q.Binary(
										SmtExprKind::Implies,
										sb.And(pdef, nz),
										sb.And(
											q.Binary(SmtExprKind::BvSLe, s_lo, z65),
											q.Binary(
												SmtExprKind::BvSLe,
												q.BvConst(65, sp.deref_or_null_bytes),
												s_hi
											)
										)
									));
								}
							}
							if (sp.deref_bytes > 1u)
								q.AddPremise(q.Binary(
									SmtExprKind::Implies,
									pdef,
									q.Binary(
										SmtExprKind::BvULe,
										pv,
										q.BvConst(64, ~std::uint64_t{0} - (sp.deref_bytes - 1u))
									)
								));
							if (track_obj_bounds && sp.deref_bytes > 0u)
								q.AddPremise(q.Binary(
									SmtExprKind::Implies,
									pdef,
									q.Binary(
										SmtExprKind::BvULe,
										pv,
										q.BvConst(64, ~std::uint64_t{0} - sp.deref_bytes)
									)
								));
							if (sp.deref_or_null_bytes > 1u)
								q.AddPremise(q.Binary(
									SmtExprKind::Implies,
									sb.And(pdef, nz),
									q.Binary(
										SmtExprKind::BvULe,
										pv,
										q.BvConst(
											64, ~std::uint64_t{0} - (sp.deref_or_null_bytes - 1u)
										)
									)
								));
							if (track_obj_bounds && sp.deref_or_null_bytes > 0u)
								q.AddPremise(q.Binary(
									SmtExprKind::Implies,
									sb.And(pdef, nz),
									q.Binary(
										SmtExprKind::BvULe,
										pv,
										q.BvConst(64, ~std::uint64_t{0} - sp.deref_or_null_bytes)
									)
								));
						}
						param_vals.push_back(
							SymVal{
								pv,
								pdef,
								64,
								true,
								false,
								0,
								static_cast<std::int32_t>(i),
								umask,
								static_cast<std::int32_t>(i),
								false,
								kInvalidSmtExpr,
								true,
								0,
							}
						);
					}
					else if (sp.type.IsInt() && sp.type.bit_width <= 128)
					{
						const std::uint32_t w   = sp.type.bit_width;
						const SmtVarId      vid = q.AddBvVar("arg_" + std::to_string(i), w);
						const SmtExprId     pv  = q.Var(vid);
						if (!sp.range_attr.empty())
						{
							std::uint32_t rw = 0;
							UInt128       rlo = 0, rhi = 0;
							if (!ParseSingleRangeAttr(sp.range_attr, rw, rlo, rhi) || rw != w)
								return std::nullopt;
							const SmtExprId lo_c   = q.BvConst(w, rlo);
							const SmtExprId hi_c   = q.BvConst(w, rhi);
							const SmtExprId in_rng = q.Binary(
								SmtExprKind::BvULt,
								q.Binary(SmtExprKind::BvSub, pv, lo_c),
								q.Binary(SmtExprKind::BvSub, hi_c, lo_c)
							);
							if (sp.is_noundef)
								q.AddPremise(in_rng);
							else
								pdef = sb.And(pdef, in_rng);
						}
						param_vals.push_back(
							SymVal{
								pv,
								pdef,
								w,
								false,
								false,
								0,
								-1,
								umask,
								static_cast<std::int32_t>(i),
							}
						);
					}
					else
						return std::nullopt;
				}

				std::vector<std::vector<SmtExprId>> undef_leaves(src.params.size());
				std::vector<std::vector<SmtExprId>>* leaves_ptr =
					fresh_undef_mode ? &undef_leaves : nullptr;

				se_out = EncodeFunctionSymbolic(
					src,
					src.params,
					param_vals,
					true,
					use_byte_mem,
					init_mem,
					init_def_mem,
					init_stack_uninit,
					init_origin_valid,
					init_origin_writable,
					init_origin_s_lo,
					init_origin_s_hi,
					leaves_ptr,
					sb
				);
				if (!se_out.ok)
					return std::nullopt;
				te_out = EncodeFunctionSymbolic(
					tgt,
					src.params,
					param_vals,
					false,
					use_byte_mem,
					init_mem,
					init_def_mem,
					init_stack_uninit,
					init_origin_valid,
					init_origin_writable,
					init_origin_s_lo,
					init_origin_s_hi,
					leaves_ptr,
					sb
				);
				if (!te_out.ok)
					return std::nullopt;

				SmtExprId te_ret_def = te_out.ret_def;
				if (!te_out.is_void && tgt.ret_has_range && tgt.ret_type.IsInt()
				    && tgt.ret_type.bit_width <= 128)
				{
					const std::uint32_t rw = tgt.ret_type.bit_width;
					const SmtExprId     lo_c =
						q.BvConst(rw, TruncBits(static_cast<UInt128>(tgt.ret_range_lo), rw));
					const SmtExprId hi_c =
						q.BvConst(rw, TruncBits(static_cast<UInt128>(tgt.ret_range_hi), rw));
					const SmtExprId in_rng = q.Binary(
						SmtExprKind::BvULt,
						q.Binary(SmtExprKind::BvSub, te_out.val, lo_c),
						q.Binary(SmtExprKind::BvSub, hi_c, lo_c)
					);
					te_ret_def = sb.And(te_ret_def, in_rng);
				}

				SmtExprId post = te_out.ub_free;
				if (!se_out.is_void)
				{
					const SmtExprId ret_refines = q.Binary(
						SmtExprKind::Implies,
						se_out.ret_def,
						sb.And(te_ret_def, q.Binary(SmtExprKind::Eq, se_out.val, te_out.val))
					);
					post = sb.And(post, ret_refines);
				}
				const SmtExprId post_no_mem = post;
				SmtExprId       mem_refines_expr = kInvalidSmtExpr;
				SmtExprId       probe_expr       = kInvalidSmtExpr;
				if (use_byte_mem && (has_ptr_out || allow_null_origin)
				    && (se_out.wrote_mem || te_out.wrote_mem))
				{
					const SmtVarId  probe_v        = q.AddBvVar("tv_probe_addr", 64);
					const SmtExprId probe          = q.Var(probe_v);
					probe_expr                     = probe;
					SmtExprId       caller_visible = q.BoolConst(false);
					bool            any_ptr_valid  = false;
					for (std::size_t pi = 0; pi < init_origin_valid.size(); ++pi)
						if (init_origin_valid[pi] != kInvalidSmtExpr)
						{
							SmtExprId vis = q.ArraySelect(init_origin_valid[pi], probe);
							if (pi < src.params.size())
							{
								const IRParam& sp_p = src.params[pi];
								const SymVal&  pv_p = param_vals[pi];
								if (sp_p.deref_bytes > 0u)
								{
									const SmtExprId p_last =
										sp_p.deref_bytes == 1u
											? pv_p.val
											: q.Binary(
												  SmtExprKind::BvAdd,
												  pv_p.val,
												  q.BvConst(64, sp_p.deref_bytes - 1u)
											  );
									vis = sb.Or(
										vis,
										sb.And(
											pv_p.def,
											sb.And(
												q.Binary(SmtExprKind::BvULe, pv_p.val, probe),
												q.Binary(SmtExprKind::BvULe, probe, p_last)
											)
										)
									);
								}
								if (sp_p.deref_or_null_bytes > 0u)
								{
									const SmtExprId p_last =
										sp_p.deref_or_null_bytes == 1u
											? pv_p.val
											: q.Binary(
												  SmtExprKind::BvAdd,
												  pv_p.val,
												  q.BvConst(64, sp_p.deref_or_null_bytes - 1u)
											  );
									vis = sb.Or(
										vis,
										sb.And(
											sb.And(
												pv_p.def,
												q.Binary(SmtExprKind::Ne, pv_p.val, q.BvConst(64, 0))
											),
											sb.And(
												q.Binary(SmtExprKind::BvULe, pv_p.val, probe),
												q.Binary(SmtExprKind::BvULe, probe, p_last)
											)
										)
									);
								}
							}
							caller_visible = sb.Or(caller_visible, vis);
							any_ptr_valid  = true;
						}
					if (any_ptr_valid)
					{
						q.AddPremise(caller_visible);
						// Caller-visible addresses are logically disjoint from all local stack
						// allocas (already entailed by `!init_origin_valid[base + b]` and
						// `dereferenceable` interval disjointness); instantiate directly for the
						// bit-blaster to avoid redundant 64-bit carry-chain search.
						auto add_probe_disj =
							[&](const std::vector<std::pair<SmtExprId, std::uint64_t>>& slots)
						{
							for (const auto& [sbase, ssz]: slots)
								for (std::uint64_t b = 0; b < ssz; ++b)
								{
									const SmtExprId sb_addr =
										b == 0 ? sbase
										       : q.Binary(
													 SmtExprKind::BvAdd, sbase, q.BvConst(64, b)
												 );
									q.AddPremise(q.Binary(SmtExprKind::Ne, probe, sb_addr));
								}
						};
						add_probe_disj(se_out.stack_slots);
						add_probe_disj(te_out.stack_slots);
					}
					const SmtExprId s_byte = q.ArraySelect(se_out.out_mem, probe);
					const SmtExprId t_byte = q.ArraySelect(te_out.out_mem, probe);
					const SmtExprId s_bdef = q.ArraySelect(se_out.out_def_mem, probe);
					const SmtExprId t_bdef = q.ArraySelect(te_out.out_def_mem, probe);
					const SmtExprId mem_refines = q.Binary(
						SmtExprKind::Implies,
						s_bdef,
						sb.And(t_bdef, q.Binary(SmtExprKind::Eq, s_byte, t_byte))
					);
					mem_refines_expr = mem_refines;
					post             = sb.And(post, mem_refines);
				}
				q.SetGoal(q.Binary(SmtExprKind::Implies, se_out.ub_free, post));
				used_uninterp_out = sb.used_uninterp_approx;
				auto res          = backend.Check(q, options.smt_rlimit);

				// If Pass 1 finds a SAT counterexample and `src` has local stack allocas whose
				// uninitialized bytes could influence observable return/control/memory behavior,
				// check whether a genuine mismatch still exists when observable return/control
				// inputs are initialized (`!read_uninit_cond`) and final caller-visible memory at
				// `probe` is initialized (`!out_uninit_mem[probe] => mem_refines`).
				// Overwritten external stores clear `out_uninit_mem[probe]`, preserving genuine
				// counterexamples while cleanly downgrading uninitialized-only mismatches to Unknown!
				if (!fresh_undef_mode && res.verdict == SmtVerdict::Sat && se_out.has_stack_alloca)
				{
					const bool has_obs_u =
						se_out.read_uninit_cond != kInvalidSmtExpr
						&& !(q.Exprs()[se_out.read_uninit_cond].kind == SmtExprKind::BoolConst
						     && !q.Exprs()[se_out.read_uninit_cond].bool_val);
					const bool has_mem_u =
						mem_refines_expr != kInvalidSmtExpr && probe_expr != kInvalidSmtExpr
						&& se_out.out_uninit_mem != kInvalidSmtExpr;
					if (has_obs_u || has_mem_u)
					{
						SmtQuery q_init = q;
						for (SmtExprId a: se_out.init_uninit_false_addrs)
							q_init.AddPremise(q_init.Unary(
								SmtExprKind::Not, q_init.ArraySelect(init_stack_uninit, a)
							));
						if (has_obs_u)
							q_init.AddPremise(
								q_init.Unary(SmtExprKind::Not, se_out.read_uninit_cond)
							);
						if (has_mem_u)
						{
							q_init.AddPremise(q_init.Unary(
								SmtExprKind::Not, q_init.ArraySelect(init_stack_uninit, probe_expr)
							));
							const SmtExprId probe_uninit =
								q_init.ArraySelect(se_out.out_uninit_mem, probe_expr);
							const SmtExprId guarded_mem = q_init.Binary(
								SmtExprKind::Implies,
								q_init.Unary(SmtExprKind::Not, probe_uninit),
								mem_refines_expr
							);
							q_init.SetGoal(q_init.Binary(
								SmtExprKind::Implies,
								se_out.ub_free,
								q_init.Binary(SmtExprKind::And, post_no_mem, guarded_mem)
							));
						}
						const SmtResult ir = backend.Check(q_init, options.smt_rlimit);
						if (ir.verdict == SmtVerdict::Sat)
							res = ir;
						else
							sat_is_uninit_only_out = true;
					}
				}

				// Returning an unfrozen `undef`-dependent non-constant value from a target
				// with `ret noundef` can introduce immediate UB on `undef` even when source
				// also carries `ret noundef` (e.g. `select %x, %f, %f -> %x`); fail closed
				// rather than falsely certifying.
				if (res.verdict == SmtVerdict::Unsat && tgt.ret_noundef && !te_out.is_void
				    && te_out.ret_has_non_const_undef)
					undef_br_ok_out = false;

				// Under LLVM 21 `undef` semantics, branching or switching on an unresolved
				// `undef` value is immediate UB. Verify in BOTH Pass 1 and Pass 2 that every
				// target `br`/`switch` with `undef_mask != 0` has zero internal `undef`
				// overlap and is either provably constant on all live source-defined
				// executions or matched by an equivalent source `br`/`switch`!
				if (res.verdict == SmtVerdict::Unsat
				    && (!te_out.undef_branches.empty() || !te_out.undef_switches.empty()))
				{
					auto check_goal = [&](SmtExprId goal) -> bool
					{
						q.SetGoal(goal);
						const SmtResult r = backend.Check(q, options.smt_rlimit);
						if (r.verdict != SmtVerdict::Unsat)
							return false;
						if (options.require_exact_formal && !r.proof_verified)
							return false;
						undef_br_proof_ok_out = undef_br_proof_ok_out && r.proof_verified;
						return true;
					};
					for (const UndefBranchRec& tb: te_out.undef_branches)
					{
						if (tb.has_internal_overlap)
						{
							undef_br_ok_out = false;
							break;
						}
						const SmtExprId guard = sb.And(se_out.ub_free, tb.alive);
						bool            matched =
							check_goal(q.Binary(SmtExprKind::Implies, guard, tb.cond))
							|| check_goal(q.Binary(SmtExprKind::Implies, guard, sb.Not(tb.cond)));
						for (const UndefBranchRec& sbr: se_out.undef_branches)
						{
							if (matched)
								break;
							const SmtExprId same_pol = sb.And(
								sbr.alive, q.Binary(SmtExprKind::Eq, tb.cond, sbr.cond)
							);
							const SmtExprId flip_pol = sb.And(
								sbr.alive, q.Binary(SmtExprKind::Eq, tb.cond, sb.Not(sbr.cond))
							);
							if (check_goal(q.Binary(SmtExprKind::Implies, guard, same_pol))
							    || check_goal(q.Binary(SmtExprKind::Implies, guard, flip_pol)))
								matched = true;
						}
						if (!matched)
						{
							undef_br_ok_out = false;
							break;
						}
					}
					for (const UndefSwitchRec& ts: te_out.undef_switches)
					{
						if (!undef_br_ok_out || ts.has_internal_overlap)
						{
							undef_br_ok_out = false;
							break;
						}
						const SmtExprId guard   = sb.And(se_out.ub_free, ts.alive);
						bool            matched = false;
						// Check if selector is provably constant across all live executions:
						// first try common values (`0`, `1`, all-ones) and explicit switch case
						// constants, then probe one reachable value via a shadow query and
						// RUP-certify universal equality against that extracted constant.
						std::vector<UInt128> cand_vals = {0u, 1u, BitMask(ts.width)};
						for (UInt128 cv: ts.case_vals)
							if (std::find(cand_vals.begin(), cand_vals.end(), cv) == cand_vals.end())
								cand_vals.push_back(cv);
						for (UInt128 cv: cand_vals)
						{
							if (check_goal(q.Binary(
									SmtExprKind::Implies,
									guard,
									q.Binary(SmtExprKind::Eq, ts.val, q.BvConst(ts.width, cv))
								)))
							{
								matched = true;
								break;
							}
						}
						if (!matched)
						{
							SmtQuery       q_probe = q;
							const SmtVarId pv      = q_probe.AddBvVar("tv_sw_probe", ts.width);
							q_probe.AddPremise(
								q_probe.Binary(SmtExprKind::Eq, q_probe.Var(pv), ts.val)
							);
							q_probe.SetGoal(q_probe.Unary(SmtExprKind::Not, guard));
							const SmtResult pr = backend.Check(q_probe, options.smt_rlimit);
							if (pr.verdict == SmtVerdict::Unsat)
							{
								// Guard is unreachable (`guard => false`); verify on `q` directly.
								if (check_goal(q.Unary(SmtExprKind::Not, guard)))
									matched = true;
							}
							else if (pr.verdict == SmtVerdict::Sat)
							{
								for (const SmtCounterexampleEntry& entry: pr.model)
								{
									if (entry.name == "tv_sw_probe")
									{
										UInt128 uv = 0;
										Int128  iv = 0;
										bool    ok_p = false;
										if (ParseDecimalUInt128(entry.value, uv))
										{
											uv   = TruncBits(uv, ts.width);
											ok_p = true;
										}
										else if (ParseDecimalInt128(entry.value, iv))
										{
											uv   = TruncBits(static_cast<UInt128>(iv), ts.width);
											ok_p = true;
										}
										if (ok_p
										    && check_goal(q.Binary(
												SmtExprKind::Implies,
												guard,
												q.Binary(
													SmtExprKind::Eq,
													ts.val,
													q.BvConst(ts.width, uv)
												)
											)))
											matched = true;
										break;
									}
								}
							}
						}
						for (const UndefSwitchRec& ssw: se_out.undef_switches)
						{
							if (matched)
								break;
							if (ssw.width != ts.width)
								continue;
							const SmtExprId same_sw = sb.And(
								ssw.alive, q.Binary(SmtExprKind::Eq, ts.val, ssw.val)
							);
							if (check_goal(q.Binary(SmtExprKind::Implies, guard, same_sw)))
								matched = true;
						}
						if (!matched)
						{
							undef_br_ok_out = false;
							break;
						}
					}
				}
				return res;
			};

			SymEncodeResult se;
			SymEncodeResult te;
			bool            has_ptr_param        = false;
			bool            used_uninterp_approx = false;
			bool            undef_br_ok          = true;
			bool            undef_br_proof_ok    = true;
			bool            sat_is_uninit_only   = false;
			const auto      pass1                = run_pass(
				false,
				se,
				te,
				has_ptr_param,
				used_uninterp_approx,
				undef_br_ok,
				undef_br_proof_ok,
				sat_is_uninit_only
			);
			if (!pass1)
				return FormalResult{
					FormalStatus::Unknown,
					{},
					TargetHasPotentialUndefHazard(tgt),
				};
			const SmtResult& smt_res = *pass1;
			if (smt_res.verdict == SmtVerdict::Unsat)
			{
				if (options.require_exact_formal && !smt_res.proof_verified)
					return FormalResult{
						FormalStatus::Unknown,
						{},
						TargetHasPotentialUndefHazard(tgt),
					};
				// Fail closed on unproved target `undef` branches/switches, pointer-derived
				// or memory-derived `undef` reconvergence/multi-use!
				if (!undef_br_ok || te.has_ptr_undef_reconvergence
				    || te.has_non_reval_undef_multiuse)
					return FormalResult{
						FormalStatus::Unknown,
						"QF_AUFBV/QF_BV undef branch/memory/pointer refinement unproved",
						true,
					};
				bool proof_ok = smt_res.proof_verified && undef_br_proof_ok;
				if (te.has_undef_reconvergence || te.has_interm_undef_multiuse)
				{
					SymEncodeResult se2;
					SymEncodeResult te2;
					bool            hp2   = false;
					bool            ua2   = false;
					bool            ubr2  = true;
					bool            ubrp2 = true;
					bool            su2   = false;
					const auto      p2    = run_pass(true, se2, te2, hp2, ua2, ubr2, ubrp2, su2);
					if (!p2 || p2->verdict != SmtVerdict::Unsat)
						return FormalResult{
							FormalStatus::Unknown,
							"QF_AUFBV/QF_BV undef multi-use refinement unproved",
							true,
						};
					if (!ubr2 || te2.has_non_reval_undef_multiuse
					    || te2.has_ptr_undef_reconvergence)
						return FormalResult{FormalStatus::Unknown, {}, true};
					if (options.require_exact_formal && (!p2->proof_verified || !ubrp2))
						return FormalResult{FormalStatus::Unknown, {}, true};
					proof_ok = proof_ok && p2->proof_verified && ubrp2;
				}
				return FormalResult{
					FormalStatus::Proved,
					proof_ok
						? (use_byte_mem
						       ? "formally proved refined via QF_AUFBV SMT (with verified RUP proof)"
						       : "formally proved refined via QF_BV SMT (with verified RUP proof)")
						: (use_byte_mem
						       ? "proved refined via external QF_AUFBV SMT oracle (uncertified)"
						       : "proved refined via external QF_BV SMT oracle (uncertified)"),
					false,
				};
			}

			if (smt_res.verdict == SmtVerdict::Sat)
			{
				// If a SAT mismatch only occurred on uninitialized stack bytes (`tv_stk_u_*`),
				// downgrade cleanly to `Unknown` instead of emitting a spurious counterexample!
				if (sat_is_uninit_only)
					return FormalResult{
						FormalStatus::Unknown,
						{},
						true,
					};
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
				if (!used_uninterp_approx)
				{
					std::ostringstream oss;
					oss << "QF_AUFBV/QF_BV refinement counterexample:";
					for (const SmtCounterexampleEntry& entry: smt_res.model)
						oss << " " << entry.name << "=" << entry.value;
					return FormalResult{FormalStatus::CounterexampleFound, oss.str()};
				}
				return FormalResult{
					FormalStatus::Unknown,
					{},
					TargetHasPotentialUndefHazard(tgt),
				};
			}
			return FormalResult{
				FormalStatus::Unknown,
				{},
				TargetHasPotentialUndefHazard(tgt),
			};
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

		// Verify intra-module direct call-site calling conventions match callee definitions
		// (a mismatch between call CC and callee define CC is immediate UB in LLVM).
		auto audit_call_convs = [&](const IRModule& mod, const char* stage)
		{
			for (const IRFunction& fn: mod.functions)
			{
				for (const IRBlock& bb: fn.blocks)
				{
					for (const IRInst& inst: bb.insts)
					{
						if (inst.kind != IRInstKind::Call || inst.callee.empty())
							continue;
						const auto cit = mod.func_index.find(inst.callee);
						if (cit == mod.func_index.end())
							continue;
						const IRFunction& callee   = mod.functions[cit->second];
						const std::string call_cc  = NormalizeCallingConv(inst.call_conv);
						const std::string def_cc   = NormalizeCallingConv(callee.calling_conv);
						if (call_cc != def_cc)
						{
							AddCodegenError(
								res,
								"LLVM translation validation failed for `" + fn.name + "`",
								std::string(stage) + " call to `" + callee.name
									+ "` uses calling convention `" + call_cc
									+ "` but callee is defined with `" + def_cc + "`"
							);
						}
					}
				}
			}
		};
		audit_call_convs(src_mod, "pre-opt");
		audit_call_convs(tgt_mod, "post-opt");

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
			// Under `--require-formal-tv` / `require_exact_formal`, never fall back to Layer 3
			// concrete differential validation; under default mode, suppress Layer 3 fallback
			// when acyclicity could not be established (`TooLarge`) or when an acyclic target
			// may have unresolved `undef` dependence (independently of source cyclicity).
			std::vector<std::size_t> s_ord, t_ord;
			const CfgOrderStatus     s_cfg = ClassifyCfgAcyclicity(sfn, s_ord, 4096u);
			const CfgOrderStatus     t_cfg = ClassifyCfgAcyclicity(tfn, t_ord, 4096u);
			bool tgt_noundef_sink_on_undef = false;
			{
				bool any_non_noundef_param = false;
				for (const IRParam& p: tfn.params)
					if (!p.is_noundef)
						any_non_noundef_param = true;
				if (any_non_noundef_param)
				{
					if (tfn.ret_noundef || tfn.has_load_noundef_md)
						tgt_noundef_sink_on_undef = true;
					for (const IRBlock& tb: tfn.blocks)
						for (const IRInst& ti: tb.insts)
						{
							if (ti.call_ret_noundef)
								tgt_noundef_sink_on_undef = true;
							for (bool b: ti.call_arg_noundef)
								if (b)
									tgt_noundef_sink_on_undef = true;
						}
				}
			}
			bool skip_concrete_diff =
				effective_require_formal
				|| s_cfg == CfgOrderStatus::TooLarge
				|| t_cfg == CfgOrderStatus::TooLarge
				|| tgt_noundef_sink_on_undef
				|| (t_cfg == CfgOrderStatus::Acyclic && TargetHasPotentialUndefHazard(tfn));
			if (backend)
			{
				const FormalResult fr = TryFormalSmtVerify(sfn, tfn, *backend, options);
				skip_concrete_diff    = skip_concrete_diff || fr.undef_unproved;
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
			if (!options.require_exact_formal && !skip_concrete_diff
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
