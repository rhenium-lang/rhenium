#pragma once

#include "ProofKernel.h"

#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace Rhenium
{
	__extension__ using SmtInt128  = __int128;
	__extension__ using SmtUInt128 = unsigned __int128;

	using SmtVarId  = std::uint32_t;
	using SmtExprId = std::uint32_t;

	constexpr SmtVarId  kInvalidSmtVar  = 0xffffffffu;
	constexpr SmtExprId kInvalidSmtExpr = 0xffffffffu;

	struct SmtVarDecl
	{
		SmtVarId      id        = kInvalidSmtVar;
		std::string   name;
		std::uint32_t bit_width = 64;
		bool          is_signed = false;
		bool          is_bool   = false;
	};

	enum class SmtExprKind : std::uint8_t
	{
		Var,
		IntConst,
		BoolConst,
		Add,
		Sub,
		Mul,
		Div,  // Truncating toward zero (C / Rhenium `/` semantics)
		Mod,  // Truncating remainder (C / Rhenium `%` semantics)
		Neg,
		BitAnd,
		BitOr,
		BitXor,
		Shl,
		Shr,
		Eq,
		Ne,
		Lt,
		Le,
		Gt,
		Ge,
		Not,
		And,
		Or,
		Implies,
		Ite,
	};

	struct SmtExpr
	{
		SmtExprKind kind      = SmtExprKind::BoolConst;
		SmtVarId    var       = kInvalidSmtVar;
		SmtInt128   int_value = 0;
		bool        bool_val  = false;
		SmtExprId   a         = kInvalidSmtExpr;
		SmtExprId   b         = kInvalidSmtExpr;
		SmtExprId   c         = kInvalidSmtExpr;
	};

	class SmtQuery
	{
	public:
		std::string obligation_kind;

		SmtVarId AddVar(
			std::string   name,
			std::uint32_t bit_width = 64,
			bool          is_signed = false,
			bool          is_bool   = false
		);

		SmtExprId Var(SmtVarId id);
		SmtExprId IntConst(SmtInt128 value);
		SmtExprId BoolConst(bool value);
		SmtExprId Unary(SmtExprKind kind, SmtExprId a);
		SmtExprId Binary(SmtExprKind kind, SmtExprId a, SmtExprId b);
		SmtExprId Ite(SmtExprId cond, SmtExprId then_expr, SmtExprId else_expr);

		void AddPremise(SmtExprId expr);
		void SetGoal(SmtExprId expr);

		const std::vector<SmtVarDecl>& Vars() const { return m_vars; }
		const std::vector<SmtExpr>&    Exprs() const { return m_exprs; }
		const std::vector<SmtExprId>&  Premises() const { return m_premises; }
		SmtExprId                      Goal() const { return m_goal; }

	private:
		std::vector<SmtVarDecl> m_vars;
		std::vector<SmtExpr>    m_exprs;
		std::vector<SmtExprId>  m_premises;
		SmtExprId               m_goal = kInvalidSmtExpr;
	};

	enum class SmtVerdict : std::uint8_t
	{
		Unsat,    // Premises => Goal proved!
		Sat,      // Verified concrete counterexample violating Goal under Premises.
		Unknown,  // Resource budget exhausted, unsupported theory, or solver failure (fail closed).
	};

	struct SmtCounterexampleEntry
	{
		std::string name;
		std::string value;
	};

	struct SmtResult
	{
		SmtVerdict                              verdict = SmtVerdict::Unknown;
		std::vector<SmtCounterexampleEntry>     model;
		std::optional<KernelFarkasCertificate>  proof;
		std::string                             solver_version;
		std::uint64_t                           rlimit_used = 0;
		std::uint64_t                           vc_hash     = 0;
		bool                                    cache_hit   = false;
	};

	struct CanonicalSmtVC
	{
		std::string   smtlib2;
		std::uint64_t hash     = 0;
		bool          uses_bv  = false;
		bool          uses_nia = false;
	};

	struct SmtOptions
	{
		// "auto" (uses $RHENIUM_SMT_SOLVER if set, else "builtin"),
		// "builtin", "none", "z3", "cvc5", "bitwuzla", or explicit executable path.
		std::string   solver = "auto";
		std::uint64_t rlimit = 20000;
	};

	// Emits a deterministic, alpha-normalized (canonical variable names v0, v1, ...)
	// SMT-LIB2 representation and 64-bit FNV-1a content hash for caching and external solvers.
	CanonicalSmtVC CanonicalizeSmtQuery(const SmtQuery& query, std::uint64_t rlimit = 0);

	// Returns the query's variable IDs ordered in canonical first-use order (v0, v1, ...).
	std::vector<SmtVarId> CanonicalSmtVarOrder(const SmtQuery& query);

	// Format a signed 128-bit integer in decimal.
	std::string FormatSmtInt128(SmtInt128 value);

	// Backend-neutral incremental SMT solver interface.
	class SmtBackend
	{
	public:
		virtual ~SmtBackend() = default;

		virtual std::string Version() const                                       = 0;
		virtual SmtResult   Check(const SmtQuery& query, std::uint64_t rlimit)    = 0;
	};

	// Factory creating the configured SMT backend (`nullptr` when solver == "none").
	std::unique_ptr<SmtBackend> CreateSmtBackend(const SmtOptions& options);

	// Direct factory helpers for testing specific backends explicitly.
	std::unique_ptr<SmtBackend> CreateBuiltinSmtBackend();
	std::unique_ptr<SmtBackend> CreateExternalSmtLibBackend(
		std::string              executable,
		std::vector<std::string> extra_args = {}
	);
}  // namespace Rhenium
