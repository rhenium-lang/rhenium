#include "ModuleInterface.h"

#include "DocComments.h"
#include "Literals.h"
#include "Source.h"

#include <algorithm>
#include <cerrno>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <string>
#if defined(_WIN32)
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
#else
#include <sys/stat.h>
#include <unistd.h>
#endif
#include <unordered_set>
#include <utility>

namespace Rhenium
{
	namespace
	{
		constexpr std::uint8_t  kMagic[4]     = {'R', 'H', 'I', '\0'};
		constexpr std::uint32_t kFormatVer    = 7;
		constexpr std::uint32_t kNativeAbiVer = 2;  // v2: `__rhn_` module symbol mangling
		constexpr std::size_t   kMaxDepth     = 128;
		constexpr std::uint32_t kMaxVecItems  = 65536;

		class BinaryWriter
		{
		public:
			BinaryWriter() = default;
			BinaryWriter(
				const std::unordered_map<std::string, std::string>* alias_to_canonical,
				const std::unordered_map<std::string, bool>*        cfg_flags,
				bool                                                has_user_cfg_fn = false
			)
				: m_alias_to_canonical(alias_to_canonical)
				, m_cfg_flags(cfg_flags)
				, m_has_user_cfg_fn(has_user_cfg_fn)
			{}

			bool               Ok() const { return m_ok; }
			const std::string& Error() const { return m_error; }

			void Fail(std::string msg)
			{
				if (m_ok)
				{
					m_ok    = false;
					m_error = std::move(msg);
				}
			}

			bool CheckCount(std::size_t count, const char* what)
			{
				if (count > kMaxVecItems)
				{
					Fail(std::string("excessive ") + what + " count in module interface");
					return false;
				}
				return true;
			}

			void PushShadow(const std::string& name)
			{
				if (!name.empty())
					++m_shadowed[name];
			}

			void PopShadow(const std::string& name)
			{
				if (name.empty())
					return;
				auto it = m_shadowed.find(name);
				if (it != m_shadowed.end())
				{
					if (it->second <= 1)
						m_shadowed.erase(it);
					else
						--it->second;
				}
			}

			void U8(std::uint8_t value) { m_buf.push_back(value); }

			void Bool(bool value) { U8(value ? 1u : 0u); }

			void U32(std::uint32_t value)
			{
				for (unsigned shift = 0; shift < 32; shift += 8)
					m_buf.push_back(static_cast<std::uint8_t>((value >> shift) & 0xffu));
			}

			void U64(std::uint64_t value)
			{
				for (unsigned shift = 0; shift < 64; shift += 8)
					m_buf.push_back(static_cast<std::uint8_t>((value >> shift) & 0xffu));
			}

			void String(std::string_view text)
			{
				U32(static_cast<std::uint32_t>(text.size()));
				for (char c: text)
					m_buf.push_back(static_cast<std::uint8_t>(c));
			}

			std::string CanonicalizeTypeName(const std::string& name) const
			{
				if (!m_alias_to_canonical || m_alias_to_canonical->empty())
					return name;
				const std::size_t dot = name.rfind('.');
				if (dot == std::string::npos)
					return name;
				const std::string prefix = name.substr(0, dot);
				const auto        it     = m_alias_to_canonical->find(prefix);
				if (it != m_alias_to_canonical->end())
					return it->second + name.substr(dot);
				return name;
			}

			void WriteCanonicalModuleChain(std::string_view canonical, std::size_t depth)
			{
				if (depth > kMaxDepth)
				{
					Fail("expression nesting depth exceeded in module interface");
					return;
				}
				const std::size_t last_dot = canonical.rfind('.');
				if (last_dot == std::string_view::npos)
				{
					U8(static_cast<std::uint8_t>(Expr::Kind::Name));
					String(canonical);
					U64(0);
					U32(0);
					Bool(false);
					Bool(false);
					Bool(false);
					Bool(false);
					Bool(false);
					Bool(false);
					U32(0);
					U32(0);
					return;
				}
				U8(static_cast<std::uint8_t>(Expr::Kind::Member));
				String(canonical.substr(last_dot + 1));
				U64(0);
				U32(0);
				Bool(false);
				Bool(false);
				Bool(true);
				WriteCanonicalModuleChain(canonical.substr(0, last_dot), depth + 1);
				Bool(false);
				Bool(false);
				Bool(false);
				U32(0);
				U32(0);
			}

			void WriteType(const TypeSyntax& type, std::size_t depth = 0)
			{
				if (!m_ok)
					return;
				if (depth > kMaxDepth)
				{
					Fail("type nesting depth exceeded in module interface");
					return;
				}
				U8(static_cast<std::uint8_t>(type.kind));
				String(
					type.kind == TypeSyntax::Kind::Named ? CanonicalizeTypeName(type.name)
					                                     : type.name
				);
				U64(type.array_length);
				Bool(type.is_const);
				Bool(type.is_secret);
				Bool(type.element != nullptr);
				if (type.element)
					WriteType(*type.element, depth + 1);
				WriteExprOpt(type.array_length_expr.get(), depth + 1);
			}

			void WriteExprOpt(const Expr* expr, std::size_t depth = 0)
			{
				if (!m_ok)
					return;
				Bool(expr != nullptr);
				if (expr)
					WriteExpr(*expr, depth);
			}

			void WriteExpr(const Expr& expr, std::size_t depth = 0)
			{
				if (!m_ok)
					return;
				if (depth > kMaxDepth)
				{
					Fail("expression nesting depth exceeded in module interface");
					return;
				}
				// Freeze `cfg("...")` calls using the producer's active compile-time flags
				// so consumers always observe the producer's evaluated contract value.
				if (expr.kind == Expr::Kind::Call && expr.first
				    && expr.first->kind == Expr::Kind::Name && expr.first->text == "cfg"
				    && expr.arguments.size() == 1 && expr.arguments[0]
				    && expr.arguments[0]->kind == Expr::Kind::String && !m_has_user_cfg_fn)
				{
					const DecodedByteLiteral decoded = DecodeByteLiteral(expr.arguments[0]->text);
					if (decoded.valid)
					{
						const std::string flag(
							reinterpret_cast<const char*>(decoded.bytes.data()),
							decoded.bytes.size()
						);
						bool enabled = false;
						if (m_cfg_flags)
						{
							if (const auto it = m_cfg_flags->find(flag); it != m_cfg_flags->end())
								enabled = it->second;
						}
						U8(static_cast<std::uint8_t>(Expr::Kind::Bool));
						String(enabled ? "true" : "false");
						U64(0);
						U32(0);
						Bool(false);
						Bool(enabled);
						Bool(false);
						Bool(false);
						Bool(false);
						Bool(false);
						U32(0);
						U32(0);
						return;
					}
				}
				// Canonicalize producer-local import aliases in qualified member chains
				// (e.g. `dep.MIN` or `dep.Kind.A` -> `<canonical_module>.MIN` / `.Kind.A`).
				if (expr.kind == Expr::Kind::Member && expr.first && m_alias_to_canonical
				    && !m_alias_to_canonical->empty())
				{
					auto flatten = [](auto&& self, const Expr* e, std::string& out) -> bool
					{
						if (!e)
							return false;
						if (e->kind == Expr::Kind::Name)
						{
							out = e->text;
							return true;
						}
						if (e->kind == Expr::Kind::Member && e->first
						    && self(self, e->first.get(), out))
						{
							out += '.';
							out += e->text;
							return true;
						}
						return false;
					};
					std::string base_chain;
					if (flatten(flatten, expr.first.get(), base_chain))
					{
						const std::size_t first_dot = base_chain.find('.');
						const std::string root      = first_dot == std::string::npos
						                                ? base_chain
						                                : base_chain.substr(0, first_dot);
						const auto        it        = m_alias_to_canonical->find(base_chain);
						if (it != m_alias_to_canonical->end() && m_shadowed.count(root) == 0)
						{
							U8(static_cast<std::uint8_t>(expr.kind));
							String(expr.text);
							U64(expr.integer_value);
							U32(expr.integer_suffix_offset);
							Bool(expr.integer_literal_valid);
							Bool(expr.bool_value);
							Bool(true);
							WriteCanonicalModuleChain(it->second, depth + 1);
							WriteExprOpt(expr.second.get(), depth + 1);
							WriteExprOpt(expr.third.get(), depth + 1);
							Bool(expr.type_operand != nullptr);
							if (expr.type_operand)
								WriteType(*expr.type_operand, depth + 1);
							if (!CheckCount(expr.arguments.size(), "argument"))
								return;
							U32(static_cast<std::uint32_t>(expr.arguments.size()));
							for (const auto& arg: expr.arguments)
								WriteExprOpt(arg.get(), depth + 1);
							if (!CheckCount(expr.initializers.size(), "initializer"))
								return;
							U32(static_cast<std::uint32_t>(expr.initializers.size()));
							for (const auto& item: expr.initializers)
							{
								String(item.field_name);
								WriteExprOpt(item.value.get(), depth + 1);
							}
							return;
						}
					}
				}
				U8(static_cast<std::uint8_t>(expr.kind));
				String(expr.text);
				U64(expr.integer_value);
				U32(expr.integer_suffix_offset);
				Bool(expr.integer_literal_valid);
				Bool(expr.bool_value);
				WriteExprOpt(expr.first.get(), depth + 1);
				WriteExprOpt(expr.second.get(), depth + 1);
				const bool bind_forall = expr.kind == Expr::Kind::Forall && !expr.text.empty();
				if (bind_forall)
					PushShadow(expr.text);
				WriteExprOpt(expr.third.get(), depth + 1);
				if (bind_forall)
					PopShadow(expr.text);
				Bool(expr.type_operand != nullptr);
				if (expr.type_operand)
					WriteType(*expr.type_operand, depth + 1);
				if (!CheckCount(expr.arguments.size(), "argument"))
					return;
				U32(static_cast<std::uint32_t>(expr.arguments.size()));
				for (const auto& arg: expr.arguments)
					WriteExprOpt(arg.get(), depth + 1);
				if (!CheckCount(expr.initializers.size(), "initializer"))
					return;
				U32(static_cast<std::uint32_t>(expr.initializers.size()));
				for (const auto& item: expr.initializers)
				{
					String(item.field_name);
					WriteExprOpt(item.value.get(), depth + 1);
				}
			}

			void WriteStmtOpt(const Stmt* stmt, std::size_t depth = 0)
			{
				if (!m_ok)
					return;
				Bool(stmt != nullptr);
				if (stmt)
					WriteStmt(*stmt, depth);
			}

			void WriteStmt(const Stmt& stmt, std::size_t depth = 0)
			{
				if (!m_ok)
					return;
				if (depth > kMaxDepth)
				{
					Fail("statement nesting depth exceeded in module interface");
					return;
				}
				U8(static_cast<std::uint8_t>(stmt.kind));
				String(stmt.name);
				String(stmt.operation);
				WriteType(stmt.type, depth + 1);
				Bool(stmt.is_const);
				WriteExprOpt(stmt.array_extent.get(), depth + 1);
				WriteExprOpt(stmt.expression.get(), depth + 1);
				WriteExprOpt(stmt.condition.get(), depth + 1);
				if (!CheckCount(stmt.invariants.size(), "invariant"))
					return;
				U32(static_cast<std::uint32_t>(stmt.invariants.size()));
				for (const auto& inv: stmt.invariants)
					WriteExprOpt(inv.get(), depth + 1);
				WriteExprOpt(stmt.decreases.get(), depth + 1);
				WriteStmtOpt(stmt.initializer.get(), depth + 1);
				WriteStmtOpt(stmt.iteration.get(), depth + 1);
				WriteStmtOpt(stmt.then_branch.get(), depth + 1);
				WriteStmtOpt(stmt.else_branch.get(), depth + 1);
				if (!CheckCount(stmt.statements.size(), "statement"))
					return;
				U32(static_cast<std::uint32_t>(stmt.statements.size()));
				std::vector<std::string> block_locals;
				for (const auto& child: stmt.statements)
				{
					WriteStmtOpt(child.get(), depth + 1);
					if (child && child->kind == Stmt::Kind::Variable && !child->name.empty())
					{
						PushShadow(child->name);
						block_locals.push_back(child->name);
					}
				}
				for (const std::string& local: block_locals)
					PopShadow(local);
				if (!CheckCount(stmt.patterns.size(), "pattern"))
					return;
				U32(static_cast<std::uint32_t>(stmt.patterns.size()));
				for (const auto& pat: stmt.patterns)
					WriteExprOpt(pat.get(), depth + 1);
				if (!CheckCount(stmt.arms.size(), "arm"))
					return;
				U32(static_cast<std::uint32_t>(stmt.arms.size()));
				for (const auto& arm: stmt.arms)
					WriteStmtOpt(arm.get(), depth + 1);
			}

			const std::vector<std::uint8_t>& Bytes() const { return m_buf; }

		private:
			std::vector<std::uint8_t>                           m_buf;
			const std::unordered_map<std::string, std::string>* m_alias_to_canonical = nullptr;
			const std::unordered_map<std::string, bool>*        m_cfg_flags          = nullptr;
			bool                                                m_has_user_cfg_fn    = false;
			std::unordered_map<std::string, std::size_t>        m_shadowed;
			bool                                                m_ok = true;
			std::string                                         m_error;
		};

		class BinaryReader
		{
		public:
			BinaryReader(const std::uint8_t* data, std::size_t size)
				: m_data(data)
				, m_size(size)
			{}

			bool Ok() const { return m_ok; }
			bool AtEnd() const { return m_pos == m_size; }

			std::uint8_t U8()
			{
				if (!m_ok || m_pos + 1 > m_size)
				{
					Fail("unexpected end of module interface");
					return 0;
				}
				return m_data[m_pos++];
			}

			bool Bool()
			{
				const std::uint8_t v = U8();
				if (v > 1)
				{
					Fail("invalid boolean byte in module interface");
					return false;
				}
				return v != 0;
			}

			std::uint32_t U32()
			{
				if (!m_ok || m_pos + 4 > m_size)
				{
					Fail("unexpected end of module interface");
					return 0;
				}
				std::uint32_t result = 0;
				for (unsigned i = 0; i < 4; ++i)
					result |= static_cast<std::uint32_t>(m_data[m_pos++]) << (i * 8u);
				return result;
			}

			std::uint64_t U64()
			{
				if (!m_ok || m_pos + 8 > m_size)
				{
					Fail("unexpected end of module interface");
					return 0;
				}
				std::uint64_t result = 0;
				for (unsigned i = 0; i < 8; ++i)
					result |= static_cast<std::uint64_t>(m_data[m_pos++]) << (i * 8u);
				return result;
			}

			std::string String()
			{
				const std::uint32_t len = U32();
				if (!m_ok || len > m_size - m_pos)
				{
					Fail("invalid string length in module interface");
					return {};
				}
				std::string out(reinterpret_cast<const char*>(m_data + m_pos), len);
				m_pos += len;
				return out;
			}

			TypeSyntax ReadType(std::size_t depth = 0)
			{
				if (depth > kMaxDepth)
				{
					Fail("type nesting depth exceeded in module interface");
					return {};
				}
				TypeSyntax type;
				const std::uint8_t kind = U8();
				if (kind > static_cast<std::uint8_t>(TypeSyntax::Kind::Pointer))
				{
					Fail("invalid type kind in module interface");
					return {};
				}
				type.kind         = static_cast<TypeSyntax::Kind>(kind);
				type.name         = String();
				type.array_length = U64();
				type.is_const     = Bool();
				type.is_secret    = Bool();
				if (Bool())
					type.element = std::make_unique<TypeSyntax>(ReadType(depth + 1));
				type.array_length_expr = ReadExprOpt(depth + 1);
				return type;
			}

			std::unique_ptr<Expr> ReadExprOpt(std::size_t depth = 0)
			{
				if (!Bool())
					return nullptr;
				return ReadExpr(depth);
			}

			std::unique_ptr<Expr> ReadExpr(std::size_t depth = 0)
			{
				if (depth > kMaxDepth)
				{
					Fail("expression nesting depth exceeded in module interface");
					return nullptr;
				}
				const std::uint8_t kind = U8();
				if (kind > static_cast<std::uint8_t>(Expr::Kind::CompoundLiteral))
				{
					Fail("invalid expression kind in module interface");
					return nullptr;
				}
				auto expr                    = std::make_unique<Expr>();
				expr->kind                   = static_cast<Expr::Kind>(kind);
				expr->text                   = String();
				expr->integer_value          = U64();
				expr->integer_suffix_offset  = U32();
				expr->integer_literal_valid  = Bool();
				expr->bool_value             = Bool();
				expr->first                  = ReadExprOpt(depth + 1);
				expr->second                 = ReadExprOpt(depth + 1);
				expr->third                  = ReadExprOpt(depth + 1);
				if (Bool())
					expr->type_operand = std::make_unique<TypeSyntax>(ReadType(depth + 1));
				const std::uint32_t arg_count = U32();
				if (arg_count > kMaxVecItems)
				{
					Fail("excessive argument count in module interface");
					return nullptr;
				}
				expr->arguments.reserve(arg_count);
				for (std::uint32_t i = 0; i < arg_count && m_ok; ++i)
					expr->arguments.push_back(ReadExprOpt(depth + 1));
				const std::uint32_t init_count = U32();
				if (init_count > kMaxVecItems)
				{
					Fail("excessive initializer count in module interface");
					return nullptr;
				}
				expr->initializers.reserve(init_count);
				for (std::uint32_t i = 0; i < init_count && m_ok; ++i)
				{
					Expr::InitializerItem item;
					item.field_name = String();
					item.value      = ReadExprOpt(depth + 1);
					expr->initializers.push_back(std::move(item));
				}
				return expr;
			}

			std::unique_ptr<Stmt> ReadStmtOpt(std::size_t depth = 0)
			{
				if (!Bool())
					return nullptr;
				return ReadStmt(depth);
			}

			std::unique_ptr<Stmt> ReadStmt(std::size_t depth = 0)
			{
				if (depth > kMaxDepth)
				{
					Fail("statement nesting depth exceeded in module interface");
					return nullptr;
				}
				const std::uint8_t kind = U8();
				if (kind > static_cast<std::uint8_t>(Stmt::Kind::Assert))
				{
					Fail("invalid statement kind in module interface");
					return nullptr;
				}
				auto stmt          = std::make_unique<Stmt>();
				stmt->kind         = static_cast<Stmt::Kind>(kind);
				stmt->name         = String();
				stmt->operation    = String();
				stmt->type         = ReadType(depth + 1);
				stmt->is_const     = Bool();
				stmt->array_extent = ReadExprOpt(depth + 1);
				stmt->expression   = ReadExprOpt(depth + 1);
				stmt->condition    = ReadExprOpt(depth + 1);
				const std::uint32_t inv_count = U32();
				if (inv_count > kMaxVecItems)
				{
					Fail("excessive invariant count in module interface");
					return nullptr;
				}
				stmt->invariants.reserve(inv_count);
				for (std::uint32_t i = 0; i < inv_count && m_ok; ++i)
					stmt->invariants.push_back(ReadExprOpt(depth + 1));
				stmt->decreases   = ReadExprOpt(depth + 1);
				stmt->initializer = ReadStmtOpt(depth + 1);
				stmt->iteration   = ReadStmtOpt(depth + 1);
				stmt->then_branch = ReadStmtOpt(depth + 1);
				stmt->else_branch = ReadStmtOpt(depth + 1);
				const std::uint32_t stmt_count = U32();
				if (stmt_count > kMaxVecItems)
				{
					Fail("excessive statement count in module interface");
					return nullptr;
				}
				stmt->statements.reserve(stmt_count);
				for (std::uint32_t i = 0; i < stmt_count && m_ok; ++i)
					stmt->statements.push_back(ReadStmtOpt(depth + 1));
				const std::uint32_t pat_count = U32();
				if (pat_count > kMaxVecItems)
				{
					Fail("excessive pattern count in module interface");
					return nullptr;
				}
				stmt->patterns.reserve(pat_count);
				for (std::uint32_t i = 0; i < pat_count && m_ok; ++i)
					stmt->patterns.push_back(ReadExprOpt(depth + 1));
				const std::uint32_t arm_count = U32();
				if (arm_count > kMaxVecItems)
				{
					Fail("excessive arm count in module interface");
					return nullptr;
				}
				stmt->arms.reserve(arm_count);
				for (std::uint32_t i = 0; i < arm_count && m_ok; ++i)
					stmt->arms.push_back(ReadStmtOpt(depth + 1));
				return stmt;
			}

			void               Fail(std::string msg)
			{
				if (m_ok)
				{
					m_ok    = false;
					m_error = std::move(msg);
				}
			}
			const std::string& Error() const { return m_error; }

		private:
			const std::uint8_t* m_data = nullptr;
			std::size_t         m_size = 0;
			std::size_t         m_pos  = 0;
			bool                m_ok   = true;
			std::string         m_error;
		};

		bool IsPublicDecl(const Decl& decl)
		{
			switch (decl.kind)
			{
				case Decl::Kind::Function:
					return decl.function && decl.function->is_pub;
				case Decl::Kind::Enum: return decl.enumeration && decl.enumeration->is_pub;
				case Decl::Kind::Struct: return decl.structure && decl.structure->is_pub;
				case Decl::Kind::Union: return decl.tagged_union && decl.tagged_union->is_pub;
				case Decl::Kind::TypeAlias: return decl.type_alias && decl.type_alias->is_pub;
				case Decl::Kind::Global: return decl.global && decl.global->is_pub;
			}
			return false;
		}

		bool FileExists(const std::string& path)
		{
#if defined(_WIN32)
			const DWORD attr = GetFileAttributesA(path.c_str());
			return attr != INVALID_FILE_ATTRIBUTES && (attr & FILE_ATTRIBUTE_DIRECTORY) == 0;
#else
			struct stat st{};
			return stat(path.c_str(), &st) == 0 && S_ISREG(st.st_mode);
#endif
		}
	}  // namespace

	std::string MangleModuleSymbol(std::string_view module_name, std::string_view symbol_name)
	{
		std::string out = "__rhn_";
		if (module_name.empty())
		{
			out += "0";
		}
		else
		{
			std::size_t start = 0;
			while (start <= module_name.size())
			{
				const std::size_t      dot = module_name.find('.', start);
				const std::string_view seg = dot == std::string_view::npos
				                               ? module_name.substr(start)
				                               : module_name.substr(start, dot - start);
				out += std::to_string(seg.size());
				out += seg;
				if (dot == std::string_view::npos)
					break;
				start = dot + 1;
			}
		}
		out += "__";
		out += symbol_name;
		return out;
	}

	InterfaceEmitResult SerializeModuleInterface(
		const Module&                                         module,
		const std::vector<InterfaceDependency>&               dependencies,
		const InterfaceMetadata&                              metadata,
		const std::unordered_map<std::string, std::uint64_t>& fn_stack_bytes,
		const FunctionOutFieldMaskMap&                        fn_out_field_masks,
		const std::unordered_map<std::string, bool>&          cfg_flags
	)
	{
		std::unordered_map<std::string, std::string> alias_to_canonical;
		for (const ImportDecl& imp: module.imports)
		{
			if (!imp.alias.empty() && !imp.module_name.empty())
				alias_to_canonical[imp.alias] = imp.module_name;
		}
		bool has_user_cfg_fn = false;
		for (const auto& decl: module.declarations)
			if (decl && decl->kind == Decl::Kind::Function && decl->function
			    && decl->function->name == "cfg")
				has_user_cfg_fn = true;
		BinaryWriter payload(&alias_to_canonical, &cfg_flags, has_user_cfg_fn);
		payload.U32(kNativeAbiVer);
		payload.String(module.name);
		payload.String(metadata.target_triple);
		payload.CheckCount(metadata.link_libraries.size(), "link library");
		payload.U32(static_cast<std::uint32_t>(metadata.link_libraries.size()));
		for (const std::string& lib: metadata.link_libraries)
			payload.String(lib);
		payload.CheckCount(metadata.link_objects.size(), "link object");
		payload.U32(static_cast<std::uint32_t>(metadata.link_objects.size()));
		for (const std::string& obj: metadata.link_objects)
			payload.String(obj);

		std::vector<InterfaceDependency> sorted_deps = dependencies;
		std::sort(
			sorted_deps.begin(),
			sorted_deps.end(),
			[](const InterfaceDependency& a, const InterfaceDependency& b)
			{ return a.module_name < b.module_name; }
		);
		payload.CheckCount(sorted_deps.size(), "dependency");
		payload.U32(static_cast<std::uint32_t>(sorted_deps.size()));
		for (const auto& dep: sorted_deps)
		{
			payload.String(dep.module_name);
			payload.U64(dep.interface_hash);
		}

		std::vector<const Decl*> pub_decls;
		for (const auto& decl: module.declarations)
			if (decl && IsPublicDecl(*decl))
				pub_decls.push_back(decl.get());

		payload.CheckCount(pub_decls.size(), "declaration");
		payload.U32(static_cast<std::uint32_t>(pub_decls.size()));
		// Record body-derived verification guarantees (computed stack frames and
		// `out`-param field write masks) in the trailer and include them in the
		// interface fingerprint so dependent proofs invalidate whenever they change.
		BinaryWriter                     body_meta;
		std::vector<const FunctionDecl*> pub_funcs;
		for (const Decl* decl: pub_decls)
		{
			if (!payload.Ok())
				break;
			payload.U8(static_cast<std::uint8_t>(decl->kind));
			switch (decl->kind)
			{
				case Decl::Kind::Enum:
					{
						const EnumDecl& e = *decl->enumeration;
						payload.String(e.name);
						payload.Bool(e.is_must_use);
						payload.WriteType(e.underlying_type);
						payload.CheckCount(e.cases.size(), "enum case");
						payload.U32(static_cast<std::uint32_t>(e.cases.size()));
						for (const auto& c: e.cases)
						{
							payload.String(c.name);
							payload.WriteExprOpt(c.value.get());
						}
						break;
					}
				case Decl::Kind::Struct:
					{
						const StructDecl& s = *decl->structure;
						payload.String(s.name);
						payload.Bool(s.is_consume);
						payload.Bool(s.is_opaque);
						payload.Bool(s.is_must_use);
						payload.CheckCount(s.fields.size(), "struct field");
						payload.U32(static_cast<std::uint32_t>(s.fields.size()));
						for (const auto& f: s.fields)
						{
							payload.String(f.name);
							payload.WriteType(f.type);
							payload.Bool(f.is_const);
						}
						payload.CheckCount(s.invariants.size(), "struct invariant");
						payload.U32(static_cast<std::uint32_t>(s.invariants.size()));
						for (const auto& f: s.fields)
							payload.PushShadow(f.name);
						for (const auto& inv: s.invariants)
							payload.WriteExprOpt(inv.get());
						for (const auto& f: s.fields)
							payload.PopShadow(f.name);
						break;
					}
				case Decl::Kind::Union:
					{
						const UnionDecl& u = *decl->tagged_union;
						payload.String(u.name);
						payload.Bool(u.is_must_use);
						payload.CheckCount(u.variants.size(), "union variant");
						payload.U32(static_cast<std::uint32_t>(u.variants.size()));
						for (const auto& v: u.variants)
						{
							payload.String(v.name);
							payload.WriteType(v.type);
						}
						break;
					}
				case Decl::Kind::TypeAlias:
					{
						const TypeAliasDecl& a = *decl->type_alias;
						payload.String(a.name);
						payload.Bool(a.is_must_use);
						payload.WriteType(a.base_type);
						payload.PushShadow("self");
						payload.WriteExprOpt(a.predicate.get());
						payload.PopShadow("self");
						break;
					}
				case Decl::Kind::Global:
					{
						const GlobalDecl& g = *decl->global;
						payload.String(g.name);
						payload.WriteType(g.type);
						payload.WriteExprOpt(g.value.get());
						break;
					}
				case Decl::Kind::Function:
					{
						const FunctionDecl& f = *decl->function;
						pub_funcs.push_back(&f);
						payload.String(f.name);
						payload.WriteType(f.return_type);
						payload.U8(static_cast<std::uint8_t>(f.export_linkage));
						payload.Bool(f.is_pub);
						payload.Bool(f.is_must_use);
						payload.Bool(f.is_inline);
						payload.Bool(f.is_noinline);
						payload.Bool(f.is_cold);
						payload.Bool(f.is_extern);
						payload.Bool(f.is_unsafe);
						payload.Bool(f.is_spec);
						payload.Bool(f.is_lemma);
						payload.Bool(f.has_modifies);
						payload.Bool(f.has_reads);
						payload.CheckCount(f.target_features.size(), "target_feature");
						payload.U32(static_cast<std::uint32_t>(f.target_features.size()));
						for (const std::string& feat: f.target_features)
							payload.String(feat);
						payload.CheckCount(f.parameters.size(), "parameter");
						payload.U32(static_cast<std::uint32_t>(f.parameters.size()));
						for (const auto& p: f.parameters)
						{
							payload.String(p.name);
							payload.WriteType(p.type);
							payload.Bool(p.noalias);
							payload.Bool(p.out);
							payload.Bool(p.is_consume);
						}
						for (const auto& p: f.parameters)
							payload.PushShadow(p.name);
						payload.CheckCount(f.contracts.size(), "requires clause");
						payload.U32(static_cast<std::uint32_t>(f.contracts.size()));
						for (const auto& c: f.contracts)
							payload.WriteExprOpt(c.get());
						payload.CheckCount(f.ensures.size(), "ensures clause");
						payload.U32(static_cast<std::uint32_t>(f.ensures.size()));
						payload.PushShadow("result");
						for (const auto& e: f.ensures)
							payload.WriteExprOpt(e.get());
						payload.PopShadow("result");
						payload.CheckCount(f.modifies.size(), "modifies clause");
						payload.U32(static_cast<std::uint32_t>(f.modifies.size()));
						for (const auto& m: f.modifies)
							payload.WriteExprOpt(m.get());
						payload.CheckCount(f.reads.size(), "reads clause");
						payload.U32(static_cast<std::uint32_t>(f.reads.size()));
						for (const auto& r: f.reads)
							payload.WriteExprOpt(r.get());
						payload.WriteExprOpt(f.decreases.get());
						payload.Bool(f.stack_limit.has_value());
						if (f.stack_limit)
							payload.U64(*f.stack_limit);
						// Runtime bodies and lemma bodies are intentionally omitted (opaque
						// contract boundary); pure spec bodies are included for evaluation/unfolding.
						payload.WriteStmtOpt(f.is_spec ? f.body.get() : nullptr);
						for (const auto& p: f.parameters)
							payload.PopShadow(p.name);
						break;
					}
			}
		}

		if (!payload.Ok())
		{
			InterfaceEmitResult failed;
			failed.error = payload.Error();
			return failed;
		}

		body_meta.U32(static_cast<std::uint32_t>(pub_funcs.size()));
		for (const FunctionDecl* f: pub_funcs)
		{
			const auto stack_it = fn_stack_bytes.find(f->name);
			body_meta.U64(
				stack_it != fn_stack_bytes.end() ? stack_it->second : f->computed_stack_bytes
			);
			const auto mask_it = fn_out_field_masks.find(f->name);
			body_meta.U32(static_cast<std::uint32_t>(f->parameters.size()));
			for (std::size_t pi = 0; pi < f->parameters.size(); ++pi)
			{
				bool          fields_known = f->parameters[pi].out_fields_known;
				std::uint64_t written_mask = f->parameters[pi].out_written_field_mask;
				if (mask_it != fn_out_field_masks.end() && pi < mask_it->second.size())
				{
					fields_known = mask_it->second[pi].first;
					written_mask = mask_it->second[pi].second;
				}
				body_meta.Bool(fields_known);
				body_meta.U64(written_mask);
			}
		}

		const auto& contract_bytes = payload.Bytes();
		const auto& meta_bytes     = body_meta.Bytes();

		std::vector<std::uint8_t> combined;
		combined.reserve(4 + contract_bytes.size() + meta_bytes.size());
		const std::uint32_t contract_len = static_cast<std::uint32_t>(contract_bytes.size());
		for (unsigned shift = 0; shift < 32; shift += 8)
			combined.push_back(static_cast<std::uint8_t>((contract_len >> shift) & 0xffu));
		combined.insert(combined.end(), contract_bytes.begin(), contract_bytes.end());
		combined.insert(combined.end(), meta_bytes.begin(), meta_bytes.end());
		const std::uint64_t interface_hash = Sha256U64(combined.data(), combined.size());
		const auto          file_digest    = Sha256(combined.data(), combined.size());

		BinaryWriter full;
		for (std::uint8_t b: kMagic)
			full.U8(b);
		full.U32(kFormatVer);
		full.U64(interface_hash);
		for (std::uint8_t b: file_digest)
			full.U8(b);

		InterfaceEmitResult result;
		result.interface_hash = interface_hash;
		result.bytes          = full.Bytes();
		result.bytes.insert(result.bytes.end(), combined.begin(), combined.end());
		return result;
	}

	std::optional<LoadedModuleInterface> DeserializeModuleInterface(
		const std::uint8_t* data,
		std::size_t         size,
		std::string&        error_out
	)
	{
		if (size < 52)
		{
			error_out = "module interface is truncated (header smaller than 52 bytes)";
			return std::nullopt;
		}
		if (std::memcmp(data, kMagic, 4) != 0)
		{
			error_out = "invalid module interface magic header";
			return std::nullopt;
		}
		BinaryReader header(data + 4, 44);
		const std::uint32_t version = header.U32();
		const std::uint64_t hash    = header.U64();
		if (version != kFormatVer)
		{
			error_out = "unsupported module interface format version " + std::to_string(version);
			return std::nullopt;
		}
		const auto actual_digest = Sha256(data + 48, size - 48);
		if (std::memcmp(data + 16, actual_digest.data(), 32) != 0)
		{
			error_out = "module interface integrity hash mismatch (file is corrupted)";
			return std::nullopt;
		}

		BinaryReader        len_reader(data + 48, 4);
		const std::uint32_t contract_len = len_reader.U32();
		if (static_cast<std::size_t>(contract_len) > size - 52)
		{
			error_out = "module interface contract section length exceeds file size";
			return std::nullopt;
		}
		const std::uint64_t computed_interface_hash = Sha256U64(data + 48, size - 48);
		if (computed_interface_hash != hash)
		{
			error_out = "module interface hash mismatch (file is corrupted)";
			return std::nullopt;
		}

		BinaryReader reader(data + 52, contract_len);
		const std::uint32_t native_abi_ver = reader.U32();
		if (!reader.Ok() || native_abi_ver != kNativeAbiVer)
		{
			error_out = "unsupported module interface native ABI version "
			          + std::to_string(native_abi_ver);
			return std::nullopt;
		}
		LoadedModuleInterface loaded;
		loaded.interface_hash = hash;
		loaded.module         = std::make_unique<Module>();
		loaded.module_name    = reader.String();
		loaded.module->name   = loaded.module_name;
		loaded.target_triple  = reader.String();
		const std::uint32_t lib_count = reader.U32();
		if (lib_count > kMaxVecItems)
		{
			error_out = "excessive link library count in module interface";
			return std::nullopt;
		}
		loaded.link_libraries.reserve(lib_count);
		for (std::uint32_t i = 0; i < lib_count && reader.Ok(); ++i)
			loaded.link_libraries.push_back(reader.String());
		const std::uint32_t obj_count = reader.U32();
		if (obj_count > kMaxVecItems)
		{
			error_out = "excessive link object count in module interface";
			return std::nullopt;
		}
		loaded.link_objects.reserve(obj_count);
		for (std::uint32_t i = 0; i < obj_count && reader.Ok(); ++i)
			loaded.link_objects.push_back(reader.String());

		const std::uint32_t dep_count = reader.U32();
		if (dep_count > kMaxVecItems)
		{
			error_out = "excessive dependency count in module interface";
			return std::nullopt;
		}
		loaded.dependencies.reserve(dep_count);
		for (std::uint32_t i = 0; i < dep_count && reader.Ok(); ++i)
		{
			InterfaceDependency dep;
			dep.module_name    = reader.String();
			dep.interface_hash = reader.U64();
			loaded.dependencies.push_back(std::move(dep));
		}

		const std::uint32_t decl_count = reader.U32();
		if (decl_count > kMaxVecItems)
		{
			error_out = "excessive declaration count in module interface";
			return std::nullopt;
		}
		loaded.module->declarations.reserve(decl_count);
		for (std::uint32_t i = 0; i < decl_count && reader.Ok(); ++i)
		{
			const std::uint8_t kind_raw = reader.U8();
			if (kind_raw > static_cast<std::uint8_t>(Decl::Kind::Global))
			{
				reader.Fail("invalid declaration kind in module interface");
				break;
			}
			auto decl  = std::make_unique<Decl>();
			decl->kind = static_cast<Decl::Kind>(kind_raw);
			switch (decl->kind)
			{
				case Decl::Kind::Enum:
					{
						auto e             = std::make_unique<EnumDecl>();
						e->is_pub          = true;
						e->name            = reader.String();
						e->is_must_use     = reader.Bool();
						e->underlying_type = reader.ReadType();
						const std::uint32_t case_count = reader.U32();
						if (case_count > kMaxVecItems)
						{
							reader.Fail("excessive enum case count in module interface");
							break;
						}
						e->cases.reserve(case_count);
						for (std::uint32_t c = 0; c < case_count && reader.Ok(); ++c)
						{
							EnumCase ec;
							ec.name  = reader.String();
							ec.value = reader.ReadExprOpt();
							e->cases.push_back(std::move(ec));
						}
						decl->enumeration = std::move(e);
						break;
					}
				case Decl::Kind::Struct:
					{
						auto s         = std::make_unique<StructDecl>();
						s->is_pub      = true;
						s->name        = reader.String();
						s->is_consume  = reader.Bool();
						s->is_opaque   = reader.Bool();
						s->is_must_use = reader.Bool();
						const std::uint32_t field_count = reader.U32();
						if (field_count > kMaxVecItems)
						{
							reader.Fail("excessive struct field count in module interface");
							break;
						}
						s->fields.reserve(field_count);
						for (std::uint32_t fi = 0; fi < field_count && reader.Ok(); ++fi)
						{
							StructField f;
							f.name     = reader.String();
							f.type     = reader.ReadType();
							f.is_const = reader.Bool();
							s->fields.push_back(std::move(f));
						}
						const std::uint32_t inv_count = reader.U32();
						if (inv_count > kMaxVecItems)
						{
							reader.Fail("excessive struct invariant count in module interface");
							break;
						}
						s->invariants.reserve(inv_count);
						for (std::uint32_t ii = 0; ii < inv_count && reader.Ok(); ++ii)
							if (auto inv = reader.ReadExprOpt())
								s->invariants.push_back(std::move(inv));
						decl->structure = std::move(s);
						break;
					}
				case Decl::Kind::Union:
					{
						auto u         = std::make_unique<UnionDecl>();
						u->is_pub      = true;
						u->name        = reader.String();
						u->is_must_use = reader.Bool();
						const std::uint32_t var_count = reader.U32();
						if (var_count > kMaxVecItems)
						{
							reader.Fail("excessive union variant count in module interface");
							break;
						}
						u->variants.reserve(var_count);
						for (std::uint32_t vi = 0; vi < var_count && reader.Ok(); ++vi)
						{
							UnionVariant v;
							v.name = reader.String();
							v.type = reader.ReadType();
							u->variants.push_back(std::move(v));
						}
						decl->tagged_union = std::move(u);
						break;
					}
				case Decl::Kind::TypeAlias:
					{
						auto a         = std::make_unique<TypeAliasDecl>();
						a->is_pub      = true;
						a->name        = reader.String();
						a->is_must_use = reader.Bool();
						a->base_type   = reader.ReadType();
						a->predicate   = reader.ReadExprOpt();
						decl->type_alias = std::move(a);
						break;
					}
				case Decl::Kind::Global:
					{
						auto g    = std::make_unique<GlobalDecl>();
						g->is_pub = true;
						g->name   = reader.String();
						g->type   = reader.ReadType();
						g->value  = reader.ReadExprOpt();
						decl->global = std::move(g);
						break;
					}
				case Decl::Kind::Function:
					{
						auto f        = std::make_unique<FunctionDecl>();
						f->name       = reader.String();
						f->return_type = reader.ReadType();
						const std::uint8_t linkage_raw = reader.U8();
						if (linkage_raw > static_cast<std::uint8_t>(ExportLinkage::Cxx))
						{
							reader.Fail("invalid export linkage in module interface");
							break;
						}
						f->export_linkage = static_cast<ExportLinkage>(linkage_raw);
						f->is_pub         = reader.Bool();
						f->is_must_use    = reader.Bool();
						f->is_inline      = reader.Bool();
						f->is_noinline    = reader.Bool();
						f->is_cold        = reader.Bool();
						f->is_extern      = reader.Bool();
						f->is_unsafe      = reader.Bool();
						f->is_spec        = reader.Bool();
						f->is_lemma       = reader.Bool();
						f->has_modifies   = reader.Bool();
						f->has_reads      = reader.Bool();
						const std::uint32_t feat_count = reader.U32();
						if (feat_count > kMaxVecItems)
						{
							reader.Fail("excessive target_feature count in module interface");
							break;
						}
						f->target_features.reserve(feat_count);
						for (std::uint32_t fi = 0; fi < feat_count && reader.Ok(); ++fi)
							f->target_features.push_back(reader.String());
						const std::uint32_t param_count = reader.U32();
						if (param_count > kMaxVecItems)
						{
							reader.Fail("excessive parameter count in module interface");
							break;
						}
						f->parameters.reserve(param_count);
						for (std::uint32_t pi = 0; pi < param_count && reader.Ok(); ++pi)
						{
							Parameter p;
							p.name       = reader.String();
							p.type       = reader.ReadType();
							p.noalias    = reader.Bool();
							p.out        = reader.Bool();
							p.is_consume = reader.Bool();
							f->parameters.push_back(std::move(p));
						}
						auto read_expr_vec = [&](std::vector<std::unique_ptr<Expr>>& out)
						{
							const std::uint32_t count = reader.U32();
							if (count > kMaxVecItems)
							{
								reader.Fail("excessive clause count in module interface");
								return;
							}
							out.reserve(count);
							for (std::uint32_t ci = 0; ci < count && reader.Ok(); ++ci)
								if (auto e = reader.ReadExprOpt())
									out.push_back(std::move(e));
						};
						read_expr_vec(f->contracts);
						read_expr_vec(f->ensures);
						read_expr_vec(f->modifies);
						read_expr_vec(f->reads);
						f->decreases = reader.ReadExprOpt();
						if (reader.Bool())
							f->stack_limit = reader.U64();
						f->body        = reader.ReadStmtOpt();
						decl->function = std::move(f);
						break;
					}
			}
			loaded.module->declarations.push_back(std::move(decl));
		}

		if (!reader.Ok())
		{
			error_out = reader.Error();
			return std::nullopt;
		}
		if (!reader.AtEnd())
		{
			error_out = "trailing bytes at end of module interface contract section";
			return std::nullopt;
		}

		// Read body-derived metadata trailer (stack sizes & out-field write masks).
		BinaryReader meta_reader(data + 52 + contract_len, size - 52 - contract_len);
		const std::uint32_t meta_fn_count = meta_reader.U32();
		std::vector<FunctionDecl*> loaded_funcs;
		for (auto& d: loaded.module->declarations)
			if (d && d->kind == Decl::Kind::Function && d->function)
				loaded_funcs.push_back(d->function.get());
		if (!meta_reader.Ok() || meta_fn_count != loaded_funcs.size())
		{
			error_out = "module interface body metadata count mismatch";
			return std::nullopt;
		}
		for (FunctionDecl* f: loaded_funcs)
		{
			f->computed_stack_bytes = meta_reader.U64();
			const std::uint32_t p_count = meta_reader.U32();
			if (!meta_reader.Ok() || p_count != f->parameters.size())
			{
				error_out = "module interface parameter metadata mismatch";
				return std::nullopt;
			}
			for (std::uint32_t pi = 0; pi < p_count && meta_reader.Ok(); ++pi)
			{
				f->parameters[pi].out_fields_known       = meta_reader.Bool();
				f->parameters[pi].out_written_field_mask = meta_reader.U64();
			}
		}
		if (!meta_reader.Ok())
		{
			error_out = meta_reader.Error();
			return std::nullopt;
		}
		if (!meta_reader.AtEnd())
		{
			error_out = "trailing bytes at end of module interface";
			return std::nullopt;
		}
		return loaded;
	}

	std::optional<std::string> ResolveModuleInterfacePath(
		std::string_view                module_name,
		const std::vector<std::string>& search_paths
	)
	{
		std::string nested(module_name);
		std::replace(nested.begin(), nested.end(), '.', '/');
		nested += ".rhi";
		const std::string flat = std::string(module_name) + ".rhi";
		for (const std::string& dir: search_paths)
		{
#if defined(_WIN32)
			const std::string prefix =
				(dir.empty() || dir.back() == '/' || dir.back() == '\\') ? dir : dir + "/";
#else
			const std::string prefix = dir.empty() || dir.back() == '/' ? dir : dir + "/";
#endif
			if (FileExists(prefix + nested))
				return prefix + nested;
			if (FileExists(prefix + flat))
				return prefix + flat;
		}
		return std::nullopt;
	}

	bool WriteModuleInterfaceFile(
		const std::string&               path,
		const std::vector<std::uint8_t>& bytes,
		std::string&                     error_out
	)
	{
#if defined(_WIN32)
		const DWORD pid = GetCurrentProcessId();
		std::mt19937_64 rng(
			static_cast<std::uint64_t>(
				std::chrono::steady_clock::now().time_since_epoch().count()
			)
			^ (static_cast<std::uint64_t>(pid) << 32u)
		);
		HANDLE      handle = INVALID_HANDLE_VALUE;
		std::string tmp_path;
		DWORD       last_err = 0;
		for (int attempt = 0; attempt < 256; ++attempt)
		{
			tmp_path = path + ".tmp." + std::to_string(pid) + "." + std::to_string(rng());
			handle   = CreateFileA(
				tmp_path.c_str(),
				GENERIC_WRITE,
				0,
				nullptr,
				CREATE_NEW,
				FILE_ATTRIBUTE_NORMAL,
				nullptr
			);
			if (handle != INVALID_HANDLE_VALUE)
				break;
			last_err = GetLastError();
			if (last_err != ERROR_FILE_EXISTS)
				break;
		}
		if (handle == INVALID_HANDLE_VALUE)
		{
			error_out = "cannot create temporary interface file for `" + path + "`: Win32 error "
			          + std::to_string(last_err);
			return false;
		}
		std::size_t written = 0;
		while (written < bytes.size())
		{
			const DWORD chunk =
				static_cast<DWORD>(std::min<std::size_t>(bytes.size() - written, 0x7fff0000u));
			DWORD got = 0;
			if (!WriteFile(handle, bytes.data() + written, chunk, &got, nullptr) || got == 0)
			{
				const DWORD err = GetLastError();
				CloseHandle(handle);
				DeleteFileA(tmp_path.c_str());
				error_out = "failed while writing interface file `" + path + "`: Win32 error "
				          + std::to_string(err);
				return false;
			}
			written += static_cast<std::size_t>(got);
		}
		if (!CloseHandle(handle))
		{
			const DWORD err = GetLastError();
			DeleteFileA(tmp_path.c_str());
			error_out = "failed while closing interface file `" + path + "`: Win32 error "
			          + std::to_string(err);
			return false;
		}
		bool  moved = false;
		DWORD mv_err = 0;
		for (int retry = 0; retry < 20; ++retry)
		{
			if (MoveFileExA(tmp_path.c_str(), path.c_str(), MOVEFILE_REPLACE_EXISTING))
			{
				moved = true;
				break;
			}
			mv_err = GetLastError();
			if (mv_err != ERROR_SHARING_VIOLATION && mv_err != ERROR_ACCESS_DENIED)
				break;
			Sleep(50u);
		}
		if (!moved)
		{
			DeleteFileA(tmp_path.c_str());
			error_out = "failed while publishing interface file `" + path + "`: Win32 error "
			          + std::to_string(mv_err);
			return false;
		}
		return true;
#else
		// Atomic write via sibling mkstemp + rename so concurrent builds and LSP
		// readers never observe a half-written `.rhi` file.
		std::string tmpl = path + ".tmp.XXXXXX";
		std::vector<char> tmpl_buf(tmpl.begin(), tmpl.end());
		tmpl_buf.push_back('\0');
		const int fd = mkstemp(tmpl_buf.data());
		if (fd < 0)
		{
			error_out = "cannot create temporary interface file for `" + path + "`: "
			          + std::strerror(errno);
			return false;
		}
		const std::string tmp_path(tmpl_buf.data());
		std::size_t       written = 0;
		while (written < bytes.size())
		{
			const ssize_t n = write(fd, bytes.data() + written, bytes.size() - written);
			if (n < 0)
			{
				if (errno == EINTR)
					continue;
				const int saved_err = errno;
				close(fd);
				unlink(tmp_path.c_str());
				error_out = "failed while writing interface file `" + path + "`: "
				          + std::strerror(saved_err);
				return false;
			}
			written += static_cast<std::size_t>(n);
		}
		if (close(fd) != 0)
		{
			const int saved_err = errno;
			unlink(tmp_path.c_str());
			error_out = "failed while closing interface file `" + path + "`: "
			          + std::strerror(saved_err);
			return false;
		}
		if (std::rename(tmp_path.c_str(), path.c_str()) != 0)
		{
			const int saved_err = errno;
			unlink(tmp_path.c_str());
			error_out = "failed while publishing interface file `" + path + "`: "
			          + std::strerror(saved_err);
			return false;
		}
		return true;
#endif
	}

	std::optional<LoadedModuleInterface> ReadModuleInterfaceFile(
		const std::string& path,
		std::string&       error_out
	)
	{
		std::ifstream in(path, std::ios::binary | std::ios::ate);
		if (!in)
		{
			error_out = "cannot open interface file `" + path + "`: " + std::strerror(errno);
			return std::nullopt;
		}
		const std::streamsize file_size = in.tellg();
		if (file_size < 0)
		{
			error_out = "cannot determine size of interface file `" + path + "`";
			return std::nullopt;
		}
		std::vector<std::uint8_t> bytes(static_cast<std::size_t>(file_size));
		in.seekg(0, std::ios::beg);
		if (file_size > 0
		    && !in.read(reinterpret_cast<char*>(bytes.data()), file_size))
		{
			error_out = "failed while reading interface file `" + path + "`";
			return std::nullopt;
		}
		auto loaded = DeserializeModuleInterface(bytes.data(), bytes.size(), error_out);
		if (loaded)
			loaded->source_path = path;
		return loaded;
	}

	std::string CompanionDocPathForInterface(std::string_view rhi_path)
	{
		if (rhi_path.size() >= 4
		    && rhi_path.compare(rhi_path.size() - 4, 4, ".rhi") == 0)
			return std::string(rhi_path.substr(0, rhi_path.size() - 4)) + ".rhidoc";
		return std::string(rhi_path) + ".rhidoc";
	}

	std::vector<std::uint8_t> SerializeModuleDocCompanion(
		const Module&    module,
		std::string_view source,
		std::uint64_t    interface_hash
	)
	{
		constexpr std::uint8_t  kDocMagic[4] = {'R', 'H', 'I', 'D'};
		constexpr std::uint32_t kDocVer      = 1;

		BinaryWriter w;
		for (std::uint8_t b: kDocMagic)
			w.U8(b);
		w.U32(kDocVer);
		w.U64(interface_hash);
		w.String(module.name);
		w.String(NormalizeDocumentation(source, module.doc));

		std::vector<std::pair<std::string, std::string>> entries;
		auto push_doc = [&](std::string path, DocRange range)
		{
			std::string norm = NormalizeDocumentation(source, range);
			if (!norm.empty())
				entries.emplace_back(std::move(path), std::move(norm));
		};
		for (const auto& decl: module.declarations)
		{
			if (!decl)
				continue;
			if (decl->function && decl->function->is_pub)
				push_doc(decl->function->name, decl->doc);
			else if (decl->structure && decl->structure->is_pub)
			{
				const StructDecl& st = *decl->structure;
				push_doc(st.name, decl->doc);
				for (const StructField& f: st.fields)
					push_doc(st.name + "." + f.name, f.doc);
			}
			else if (decl->enumeration && decl->enumeration->is_pub)
			{
				const EnumDecl& en = *decl->enumeration;
				push_doc(en.name, decl->doc);
				for (const EnumCase& c: en.cases)
					push_doc(en.name + "." + c.name, c.doc);
			}
			else if (decl->tagged_union && decl->tagged_union->is_pub)
			{
				const UnionDecl& un = *decl->tagged_union;
				push_doc(un.name, decl->doc);
				for (const UnionVariant& v: un.variants)
					push_doc(un.name + "." + v.name, v.doc);
			}
			else if (decl->type_alias && decl->type_alias->is_pub)
				push_doc(decl->type_alias->name, decl->doc);
			else if (decl->global && decl->global->is_pub)
				push_doc(decl->global->name, decl->doc);
		}
		std::sort(
			entries.begin(),
			entries.end(),
			[](const auto& a, const auto& b) { return a.first < b.first; }
		);
		w.U32(static_cast<std::uint32_t>(entries.size()));
		for (const auto& [k, v]: entries)
		{
			w.String(k);
			w.String(v);
		}
		return w.Bytes();
	}

	std::optional<ModuleDocCompanion> DeserializeModuleDocCompanion(
		const std::uint8_t* data,
		std::size_t         size,
		std::string&        error_out
	)
	{
		if (!data || size < 16)
		{
			error_out = "module documentation companion is truncated";
			return std::nullopt;
		}
		if (data[0] != 'R' || data[1] != 'H' || data[2] != 'I' || data[3] != 'D')
		{
			error_out = "invalid module documentation companion magic";
			return std::nullopt;
		}
		BinaryReader r(data + 4, size - 4);
		const std::uint32_t ver = r.U32();
		if (!r.Ok() || ver != 1)
		{
			error_out = "unsupported module documentation companion version";
			return std::nullopt;
		}
		ModuleDocCompanion out;
		out.interface_hash       = r.U64();
		out.module_name          = r.String();
		out.module_documentation = r.String();
		const std::uint32_t count = r.U32();
		if (!r.Ok() || count > kMaxVecItems)
		{
			error_out = "invalid documentation entry count in companion";
			return std::nullopt;
		}
		for (std::uint32_t i = 0; i < count && r.Ok(); ++i)
		{
			std::string key = r.String();
			std::string doc = r.String();
			if (!r.Ok())
				break;
			if (!out.item_documentation.emplace(std::move(key), std::move(doc)).second)
			{
				error_out = "duplicate entry in module documentation companion";
				return std::nullopt;
			}
		}
		if (!r.Ok() || !r.AtEnd())
		{
			error_out = r.Ok() ? "trailing bytes in module documentation companion" : r.Error();
			return std::nullopt;
		}
		return out;
	}

	std::optional<ModuleDocCompanion> ReadModuleDocCompanionFile(
		const std::string& path,
		std::string&       error_out
	)
	{
		std::ifstream in(path, std::ios::binary | std::ios::ate);
		if (!in)
		{
			error_out = "cannot open documentation companion `" + path + "`";
			return std::nullopt;
		}
		const std::streamsize file_size = in.tellg();
		if (file_size < 0 || file_size > 32 * 1024 * 1024)
		{
			error_out = "invalid documentation companion file size";
			return std::nullopt;
		}
		std::vector<std::uint8_t> bytes(static_cast<std::size_t>(file_size));
		in.seekg(0, std::ios::beg);
		if (file_size > 0 && !in.read(reinterpret_cast<char*>(bytes.data()), file_size))
		{
			error_out = "failed while reading documentation companion";
			return std::nullopt;
		}
		return DeserializeModuleDocCompanion(bytes.data(), bytes.size(), error_out);
	}
}  // namespace Rhenium
