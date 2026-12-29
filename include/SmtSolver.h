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

	using SmtVarId    = std::uint32_t;
	using SmtExprId   = std::uint32_t;
	using SmtSortId   = std::uint32_t;
	using SmtUfDeclId = std::uint32_t;

	constexpr SmtVarId    kInvalidSmtVar    = 0xffffffffu;
	constexpr SmtExprId   kInvalidSmtExpr   = 0xffffffffu;
	constexpr SmtSortId   kInvalidSmtSort   = 0xffffffffu;
	constexpr SmtUfDeclId kInvalidSmtUfDecl = 0xffffffffu;

	enum class SmtSortKind : std::uint8_t
	{
		Bool,
		Int,
		BitVec,
		Array,
		Uninterpreted,
	};

	struct SmtSort
	{
		SmtSortKind   kind   = SmtSortKind::Int;
		std::uint32_t param0 = 0;  // BitVec: width (1..128); Array: index SmtSortId; Uninterpreted: symbol id
		std::uint32_t param1 = 0;  // Array: element SmtSortId

		bool operator==(const SmtSort& o) const
		{
			return kind == o.kind && param0 == o.param0 && param1 == o.param1;
		}
		bool operator!=(const SmtSort& o) const { return !(*this == o); }
	};

	struct SmtUfDecl
	{
		SmtUfDeclId            id          = kInvalidSmtUfDecl;
		std::string            name;
		std::vector<SmtSortId> param_sorts;
		SmtSortId              result_sort = kInvalidSmtSort;
	};

	struct SmtVarDecl
	{
		SmtVarId      id        = kInvalidSmtVar;
		std::string   name;
		std::uint32_t bit_width = 64;
		bool          is_signed = false;
		bool          is_bool   = false;
		SmtSortId     sort      = kInvalidSmtSort;
	};

	enum class SmtExprKind : std::uint8_t
	{
		Var,
		IntConst,
		BoolConst,
		Add,
		Sub,
		Mul,
		Div,        // Truncating toward zero (C / Rhenium `/` semantics)
		Mod,        // Truncating remainder (C / Rhenium `%` semantics)
		Neg,
		BitAnd,     // Legacy integer-domain bitwise op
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
		// Extended typed operations (QF_BV, QF_LIA/QF_NIA, QF_UF, QF_ALIA, bounded forall)
		Xor,        // Boolean exclusive-or
		DivEuclid,  // SMT-LIB Euclidean integer division
		ModEuclid,  // SMT-LIB Euclidean integer remainder
		BvConst,
		BvAdd,
		BvSub,
		BvNeg,
		BvMul,
		BvUDiv,
		BvURem,
		BvSDiv,
		BvSRem,
		BvAnd,
		BvOr,
		BvXor,
		BvNot,
		BvShl,
		BvLShr,
		BvAShr,
		BvULt,
		BvULe,
		BvSLt,
		BvSLe,
		BvZExt,
		BvSExt,
		BvTrunc,
		BvExtract,
		BvConcat,
		BvUAddOvf,
		BvSAddOvf,
		BvUSubOvf,
		BvSSubOvf,
		BvUMulOvf,
		BvSMulOvf,
		BvToUInt,
		BvToSInt,
		IntToBv,
		BvPopcount,
		BvBswap,
		BvCtlz,
		BvCttz,
		UfApp,
		ArraySelect,
		ArrayStore,
		ArrayConst,
		ForallRange,
	};

	struct SmtExpr
	{
		SmtExprKind            kind      = SmtExprKind::BoolConst;
		SmtVarId               var       = kInvalidSmtVar;
		SmtInt128              int_value = 0;
		bool                   bool_val  = false;
		SmtExprId              a         = kInvalidSmtExpr;
		SmtExprId              b         = kInvalidSmtExpr;
		SmtExprId              c         = kInvalidSmtExpr;
		// Extended typed payloads:
		SmtSortId              sort      = kInvalidSmtSort;
		std::uint32_t          bit_width = 0;
		SmtUInt128             bv_value  = 0;
		std::uint32_t          hi        = 0;
		std::uint32_t          lo        = 0;
		SmtUfDeclId            uf_decl   = kInvalidSmtUfDecl;
		std::vector<SmtExprId> args;
	};

	class SmtQuery
	{
	public:
		std::string obligation_kind;

		// Sort registration (interned)
		SmtSortId BoolSort();
		SmtSortId IntSort();
		SmtSortId BitVecSort(std::uint32_t width);
		SmtSortId ArraySort(SmtSortId index_sort, SmtSortId elem_sort);
		SmtSortId UninterpretedSort(std::uint32_t symbol_id);

		// Legacy-compatible Int/Bool variable declaration
		SmtVarId AddVar(
			std::string   name,
			std::uint32_t bit_width = 64,
			bool          is_signed = false,
			bool          is_bool   = false
		);

		// Typed variable & UF declarations
		SmtVarId    AddBvVar(std::string name, std::uint32_t bit_width);
		SmtVarId    AddArrayVar(std::string name, SmtSortId index_sort, SmtSortId elem_sort);
		SmtVarId    AddSortedVar(std::string name, SmtSortId sort);
		SmtUfDeclId AddUfDecl(
			std::string            name,
			std::vector<SmtSortId> param_sorts,
			SmtSortId              result_sort
		);

		// Core expression builders
		SmtExprId Var(SmtVarId id);
		SmtExprId IntConst(SmtInt128 value);
		SmtExprId BoolConst(bool value);
		SmtExprId BvConst(std::uint32_t bit_width, SmtUInt128 value);
		SmtExprId Unary(SmtExprKind kind, SmtExprId a);
		SmtExprId Binary(SmtExprKind kind, SmtExprId a, SmtExprId b);
		SmtExprId Ite(SmtExprId cond, SmtExprId then_expr, SmtExprId else_expr);

		// Extended bitvector / UF / Array / Quantifier builders
		SmtExprId BvExtract(SmtExprId expr, std::uint32_t hi, std::uint32_t lo);
		SmtExprId BvResize(SmtExprKind kind, SmtExprId expr, std::uint32_t target_width);
		SmtExprId IntToBv(SmtExprId expr, std::uint32_t target_width);
		SmtExprId UfApp(SmtUfDeclId decl, std::vector<SmtExprId> args);
		SmtExprId ArraySelect(SmtExprId arr, SmtExprId idx);
		SmtExprId ArrayStore(SmtExprId arr, SmtExprId idx, SmtExprId val);
		SmtExprId ArrayConst(SmtSortId index_sort, SmtSortId elem_sort, SmtExprId default_val);
		SmtExprId ForallRange(
			SmtVarId  bound_var,
			SmtExprId lo_inclusive,
			SmtExprId hi_exclusive,
			SmtExprId body
		);

		void AddPremise(SmtExprId expr);
		void SetGoal(SmtExprId expr);

		const std::vector<SmtSort>&    Sorts() const { return m_sorts; }
		const std::vector<SmtUfDecl>&  UfDecls() const { return m_uf_decls; }
		const std::vector<SmtVarDecl>& Vars() const { return m_vars; }
		const std::vector<SmtExpr>&    Exprs() const { return m_exprs; }
		const std::vector<SmtExprId>&  Premises() const { return m_premises; }
		SmtExprId                      Goal() const { return m_goal; }

		SmtSortId ExprSort(SmtExprId id) const;

	private:
		SmtSortId InternSort(SmtSort sort);

		std::vector<SmtSort>    m_sorts;
		std::vector<SmtUfDecl>  m_uf_decls;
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
		SmtVerdict                             verdict = SmtVerdict::Unknown;
		std::vector<SmtCounterexampleEntry>    model;
		std::optional<KernelFarkasCertificate> proof;
		std::optional<KernelRupCertificate>    rup_proof;
		// Exact RSMR v1 reply bytes verified against the query (used by ProofCache v4 replay).
		std::vector<std::uint8_t>              verified_reply_wire;
		bool                                   proof_verified = false;
		std::string                            solver_version;
		std::uint64_t                          rlimit_used = 0;
		std::uint64_t                          vc_hash     = 0;
		bool                                   cache_hit   = false;
	};

	struct CanonicalSmtVC
	{
		std::string   smtlib2;
		std::uint64_t hash       = 0;
		bool          uses_bv    = false;
		bool          uses_nia   = false;
		bool          uses_array = false;
		bool          uses_uf    = false;
		bool          uses_quant = false;
		bool          legacy_int_bv = false;
	};

	struct SmtOptions
	{
		// "auto" (uses $RHENIUM_SMT_SOLVER if set, else "builtin"),
		// "builtin", "rhenium", "none", "z3", "cvc5", "bitwuzla",
		// or explicit executable path.
		std::string   solver = "auto";
		std::uint64_t rlimit = 20000;
	};

	// Emits a deterministic, alpha-normalized (canonical variable names v0, v1, ...)
	// SMT-LIB2 representation and 64-bit FNV-1a content hash for caching and external solvers.
	// Pass `emit_smtlib2 = false` when only the structural hash and theory flags are needed.
	CanonicalSmtVC CanonicalizeSmtQuery(
		const SmtQuery& query,
		std::uint64_t   rlimit       = 0,
		bool            emit_smtlib2 = true
	);

	// Returns the query's variable IDs ordered in canonical first-use order (v0, v1, ...).
	std::vector<SmtVarId> CanonicalSmtVarOrder(const SmtQuery& query);

	// Format a signed 128-bit integer in decimal.
	std::string FormatSmtInt128(SmtInt128 value);

	// Format an unsigned 128-bit integer in decimal.
	std::string FormatSmtUInt128(SmtUInt128 value);

	// Backend-neutral incremental SMT solver interface.
	class SmtBackend
	{
	public:
		virtual ~SmtBackend() = default;

		virtual std::string Version() const                                    = 0;
		virtual SmtResult   Check(const SmtQuery& query, std::uint64_t rlimit) = 0;
	};

	// Factory creating the configured SMT backend (`nullptr` when solver == "none").
	std::unique_ptr<SmtBackend> CreateSmtBackend(const SmtOptions& options);

	// Direct factory helpers for testing specific backends explicitly.
	std::unique_ptr<SmtBackend> CreateBuiltinSmtBackend();
	std::unique_ptr<SmtBackend> CreateRheniumSmtBackend();
	std::unique_ptr<SmtBackend> CreateExternalSmtLibBackend(
		std::string              executable,
		std::vector<std::string> extra_args = {}
	);
}  // namespace Rhenium
