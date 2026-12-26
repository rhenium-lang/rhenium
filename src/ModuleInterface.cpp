#include "ModuleInterface.h"

#include <algorithm>
#include <cerrno>
#include <cstring>
#include <fstream>
#include <string>
#include <sys/stat.h>
#include <utility>

namespace Rhenium
{
	namespace
	{
		constexpr std::uint8_t  kMagic[4]    = {'R', 'H', 'I', '\0'};
		constexpr std::uint32_t kFormatVer   = 3;
		constexpr std::size_t   kMaxDepth    = 128;
		constexpr std::uint32_t kMaxVecItems = 65536;

		std::uint64_t Fnv1a64(const std::uint8_t* data, std::size_t size)
		{
			std::uint64_t hash = 14695981039346656037ULL;
			for (std::size_t idx = 0; idx < size; ++idx)
			{
				hash ^= static_cast<std::uint64_t>(data[idx]);
				hash *= 1099511628211ULL;
			}
			return hash;
		}

		class BinaryWriter
		{
		public:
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

			void WriteType(const TypeSyntax& type)
			{
				U8(static_cast<std::uint8_t>(type.kind));
				String(type.name);
				U64(type.array_length);
				Bool(type.is_const);
				Bool(type.element != nullptr);
				if (type.element)
					WriteType(*type.element);
			}

			void WriteExprOpt(const Expr* expr)
			{
				Bool(expr != nullptr);
				if (expr)
					WriteExpr(*expr);
			}

			void WriteExpr(const Expr& expr)
			{
				U8(static_cast<std::uint8_t>(expr.kind));
				String(expr.text);
				U64(expr.integer_value);
				U32(expr.integer_suffix_offset);
				Bool(expr.integer_literal_valid);
				Bool(expr.bool_value);
				WriteExprOpt(expr.first.get());
				WriteExprOpt(expr.second.get());
				WriteExprOpt(expr.third.get());
				Bool(expr.type_operand != nullptr);
				if (expr.type_operand)
					WriteType(*expr.type_operand);
				U32(static_cast<std::uint32_t>(expr.arguments.size()));
				for (const auto& arg: expr.arguments)
					WriteExprOpt(arg.get());
				U32(static_cast<std::uint32_t>(expr.initializers.size()));
				for (const auto& item: expr.initializers)
				{
					String(item.field_name);
					WriteExprOpt(item.value.get());
				}
			}

			void WriteStmtOpt(const Stmt* stmt)
			{
				Bool(stmt != nullptr);
				if (stmt)
					WriteStmt(*stmt);
			}

			void WriteStmt(const Stmt& stmt)
			{
				U8(static_cast<std::uint8_t>(stmt.kind));
				String(stmt.name);
				String(stmt.operation);
				WriteType(stmt.type);
				Bool(stmt.is_const);
				WriteExprOpt(stmt.array_extent.get());
				WriteExprOpt(stmt.expression.get());
				WriteExprOpt(stmt.condition.get());
				U32(static_cast<std::uint32_t>(stmt.invariants.size()));
				for (const auto& inv: stmt.invariants)
					WriteExprOpt(inv.get());
				WriteExprOpt(stmt.decreases.get());
				WriteStmtOpt(stmt.initializer.get());
				WriteStmtOpt(stmt.iteration.get());
				WriteStmtOpt(stmt.then_branch.get());
				WriteStmtOpt(stmt.else_branch.get());
				U32(static_cast<std::uint32_t>(stmt.statements.size()));
				for (const auto& child: stmt.statements)
					WriteStmtOpt(child.get());
				U32(static_cast<std::uint32_t>(stmt.patterns.size()));
				for (const auto& pat: stmt.patterns)
					WriteExprOpt(pat.get());
				U32(static_cast<std::uint32_t>(stmt.arms.size()));
				for (const auto& arm: stmt.arms)
					WriteStmtOpt(arm.get());
			}

			const std::vector<std::uint8_t>& Bytes() const { return m_buf; }

		private:
			std::vector<std::uint8_t> m_buf;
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
				if (Bool())
					type.element = std::make_unique<TypeSyntax>(ReadType(depth + 1));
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
			struct stat st{};
			return stat(path.c_str(), &st) == 0 && S_ISREG(st.st_mode);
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
		const FunctionOutFieldMaskMap&                        fn_out_field_masks
	)
	{
		BinaryWriter payload;
		payload.String(module.name);
		payload.String(metadata.target_triple);
		payload.U32(static_cast<std::uint32_t>(metadata.link_libraries.size()));
		for (const std::string& lib: metadata.link_libraries)
			payload.String(lib);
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

		payload.U32(static_cast<std::uint32_t>(pub_decls.size()));
		for (const Decl* decl: pub_decls)
		{
			payload.U8(static_cast<std::uint8_t>(decl->kind));
			switch (decl->kind)
			{
				case Decl::Kind::Enum:
					{
						const EnumDecl& e = *decl->enumeration;
						payload.String(e.name);
						payload.Bool(e.is_must_use);
						payload.WriteType(e.underlying_type);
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
						payload.U32(static_cast<std::uint32_t>(s.fields.size()));
						for (const auto& f: s.fields)
						{
							payload.String(f.name);
							payload.WriteType(f.type);
							payload.Bool(f.is_const);
						}
						payload.U32(static_cast<std::uint32_t>(s.invariants.size()));
						for (const auto& inv: s.invariants)
							payload.WriteExprOpt(inv.get());
						break;
					}
				case Decl::Kind::Union:
					{
						const UnionDecl& u = *decl->tagged_union;
						payload.String(u.name);
						payload.Bool(u.is_must_use);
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
						payload.WriteExprOpt(a.predicate.get());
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
						payload.String(f.name);
						payload.WriteType(f.return_type);
						payload.U8(static_cast<std::uint8_t>(f.export_linkage));
						payload.Bool(f.is_pub);
						payload.Bool(f.is_must_use);
						payload.Bool(f.is_inline);
						payload.Bool(f.is_extern);
						payload.Bool(f.is_unsafe);
						payload.Bool(f.is_spec);
						payload.Bool(f.is_lemma);
						payload.Bool(f.has_modifies);
						payload.Bool(f.has_reads);
						const auto mask_it = fn_out_field_masks.find(f.name);
						payload.U32(static_cast<std::uint32_t>(f.parameters.size()));
						for (std::size_t pi = 0; pi < f.parameters.size(); ++pi)
						{
							const auto& p = f.parameters[pi];
							payload.String(p.name);
							payload.WriteType(p.type);
							payload.Bool(p.noalias);
							payload.Bool(p.out);
							payload.Bool(p.is_consume);
							bool          fields_known = p.out_fields_known;
							std::uint64_t written_mask = p.out_written_field_mask;
							if (mask_it != fn_out_field_masks.end()
							    && pi < mask_it->second.size())
							{
								fields_known = mask_it->second[pi].first;
								written_mask = mask_it->second[pi].second;
							}
							payload.Bool(fields_known);
							payload.U64(written_mask);
						}
						payload.U32(static_cast<std::uint32_t>(f.contracts.size()));
						for (const auto& c: f.contracts)
							payload.WriteExprOpt(c.get());
						payload.U32(static_cast<std::uint32_t>(f.ensures.size()));
						for (const auto& e: f.ensures)
							payload.WriteExprOpt(e.get());
						payload.U32(static_cast<std::uint32_t>(f.modifies.size()));
						for (const auto& m: f.modifies)
							payload.WriteExprOpt(m.get());
						payload.U32(static_cast<std::uint32_t>(f.reads.size()));
						for (const auto& r: f.reads)
							payload.WriteExprOpt(r.get());
						payload.WriteExprOpt(f.decreases.get());
						payload.Bool(f.stack_limit.has_value());
						if (f.stack_limit)
							payload.U64(*f.stack_limit);
						const auto stack_it = fn_stack_bytes.find(f.name);
						payload.U64(
							stack_it != fn_stack_bytes.end() ? stack_it->second
							                                 : f.computed_stack_bytes
						);
						// Runtime bodies and lemma bodies are intentionally omitted (opaque
						// contract boundary); pure spec bodies are included for evaluation/unfolding.
						payload.WriteStmtOpt(f.is_spec ? f.body.get() : nullptr);
						break;
					}
			}
		}

		const auto&         payload_bytes = payload.Bytes();
		const std::uint64_t hash          = Fnv1a64(payload_bytes.data(), payload_bytes.size());

		BinaryWriter full;
		for (std::uint8_t b: kMagic)
			full.U8(b);
		full.U32(kFormatVer);
		full.U64(hash);

		InterfaceEmitResult result;
		result.interface_hash = hash;
		result.bytes          = full.Bytes();
		result.bytes.insert(result.bytes.end(), payload_bytes.begin(), payload_bytes.end());
		return result;
	}

	std::optional<LoadedModuleInterface> DeserializeModuleInterface(
		const std::uint8_t* data,
		std::size_t         size,
		std::string&        error_out
	)
	{
		if (size < 16)
		{
			error_out = "module interface is truncated (header smaller than 16 bytes)";
			return std::nullopt;
		}
		if (std::memcmp(data, kMagic, 4) != 0)
		{
			error_out = "invalid module interface magic header";
			return std::nullopt;
		}
		BinaryReader header(data + 4, 12);
		const std::uint32_t version = header.U32();
		const std::uint64_t hash    = header.U64();
		if (version != kFormatVer)
		{
			error_out = "unsupported module interface format version " + std::to_string(version);
			return std::nullopt;
		}
		const std::uint64_t computed_hash = Fnv1a64(data + 16, size - 16);
		if (computed_hash != hash)
		{
			error_out = "module interface integrity hash mismatch (file is corrupted)";
			return std::nullopt;
		}

		BinaryReader reader(data + 16, size - 16);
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
						f->is_extern      = reader.Bool();
						f->is_unsafe      = reader.Bool();
						f->is_spec        = reader.Bool();
						f->is_lemma       = reader.Bool();
						f->has_modifies   = reader.Bool();
						f->has_reads      = reader.Bool();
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
							p.name                   = reader.String();
							p.type                   = reader.ReadType();
							p.noalias                = reader.Bool();
							p.out                    = reader.Bool();
							p.is_consume             = reader.Bool();
							p.out_fields_known       = reader.Bool();
							p.out_written_field_mask = reader.U64();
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
						f->computed_stack_bytes = reader.U64();
						f->body      = reader.ReadStmtOpt();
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
			const std::string prefix = dir.empty() || dir.back() == '/' ? dir : dir + "/";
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
		std::ofstream out(path, std::ios::binary | std::ios::trunc);
		if (!out)
		{
			error_out = "cannot open interface file `" + path + "` for writing: "
			          + std::strerror(errno);
			return false;
		}
		out.write(
			reinterpret_cast<const char*>(bytes.data()),
			static_cast<std::streamsize>(bytes.size())
		);
		if (!out)
		{
			error_out = "failed while writing interface file `" + path + "`";
			return false;
		}
		return true;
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
}  // namespace Rhenium
