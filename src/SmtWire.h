#pragma once

#include "ProofKernel.h"
#include "SmtSolver.h"

#include <cstdint>
#include <optional>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace Rhenium
{
	// =========================================================================
	// RSMT v1 / RSMR v1 / RSPF v1 Binary Protocol (C++ <-> Verified Rhenium)
	// =========================================================================
	// Every integer is little-endian; all offsets/counts are u32; zero padding
	// aligns sections to 4 bytes. Opcodes and sort kinds are permanent wire IDs
	// mirrored identically in `src/smt/status.rhn`.

	constexpr std::uint32_t kWireQueryMagic  = 0x544d5352u;  // "RSMT" LE
	constexpr std::uint32_t kWireReplyMagic  = 0x524d5352u;  // "RSMR" LE
	constexpr std::uint32_t kWireProofMagic  = 0x46505352u;  // "RSPF" LE
	constexpr std::uint16_t kWireVersion     = 1u;
	constexpr std::uint16_t kWireHeaderBytes = 64u;

	// Transport status returned directly by `rhn_smt_solve(...)`.
	enum class SmtWireTransportStatus : std::uint32_t
	{
		Ok                  = 0,
		MalformedQuery      = 1,
		ReplyTooSmallHeader = 2,
		UnsupportedVersion  = 3,
		InvalidLimits       = 4,
		InternalError       = 5,
	};

	// Verdict written in RSMR header.
	enum class SmtWireVerdict : std::uint32_t
	{
		Unknown = 0,
		Sat     = 1,
		Unsat   = 2,
	};

	// Reason code written in RSMR header.
	enum class SmtWireReason : std::uint32_t
	{
		None                   = 0,
		ResourceLimit          = 1,
		WorkspaceExhausted     = 2,
		ReplyBufferExhausted   = 3,
		ArithmeticCapacity     = 4,
		UnsupportedTheory      = 5,
		UnsupportedOperation   = 6,
		IncompleteInstantiation = 7,
		ModelConstructionFailed = 8,
		InternalInvariantFailed = 9,
	};

	// Permanent wire sort kinds.
	enum class SmtWireSortKind : std::uint16_t
	{
		Bool          = 1,
		Int           = 2,
		BitVec        = 3,
		Array         = 4,
		Uninterpreted = 5,
	};

	// Permanent wire declaration kinds.
	enum class SmtWireDeclKind : std::uint16_t
	{
		Var = 1,
		Uf  = 2,
	};

	// Permanent wire opcodes (never rely on C++ enum ordinals!).
	enum class SmtWireOpcode : std::uint16_t
	{
		Invalid     = 0,
		Var         = 1,
		BoolConst   = 2,
		IntConst    = 3,
		BvConst     = 4,
		// Boolean
		Not         = 10,
		And         = 11,
		Or          = 12,
		Xor         = 13,
		Implies     = 14,
		Ite         = 15,
		Eq          = 16,
		Ne          = 17,
		// Mathematical Integer (QF_LIA / QF_NIA)
		IntNeg      = 20,
		IntAdd      = 21,
		IntSub      = 22,
		IntMul      = 23,
		IntDivTrunc = 24,
		IntModTrunc = 25,
		IntDivEuclid = 26,
		IntModEuclid = 27,
		IntLt       = 28,
		IntLe       = 29,
		IntGt       = 30,
		IntGe       = 31,
		// Legacy int-domain bitwise (kept for backward compatibility)
		IntBitAnd   = 32,
		IntBitOr    = 33,
		IntBitXor   = 34,
		IntShl      = 35,
		IntShr      = 36,
		// Fixed-width BitVector (QF_BV)
		BvNeg       = 40,
		BvNot       = 41,
		BvAdd       = 42,
		BvSub       = 43,
		BvMul       = 44,
		BvUDiv      = 45,
		BvURem      = 46,
		BvSDiv      = 47,
		BvSRem      = 48,
		BvAnd       = 49,
		BvOr        = 50,
		BvXor       = 51,
		BvShl       = 52,
		BvLShr      = 53,
		BvAShr      = 54,
		BvULt       = 55,
		BvULe       = 56,
		BvSLt       = 57,
		BvSLe       = 58,
		BvZExt      = 59,
		BvSExt      = 60,
		BvTrunc     = 61,
		BvExtract   = 62,
		BvConcat    = 63,
		BvUAddOvf   = 64,
		BvSAddOvf   = 65,
		BvUSubOvf   = 66,
		BvSSubOvf   = 67,
		BvUMulOvf   = 68,
		BvSMulOvf   = 69,
		BvToUInt    = 70,
		BvToSInt    = 71,
		IntToBv     = 72,
		BvPopcount  = 73,
		BvBswap     = 74,
		BvCtlz      = 75,
		BvCttz      = 76,
		// UF / Array / Quantifier
		UfApp       = 80,
		ArraySelect = 81,
		ArrayStore  = 82,
		ArrayConst  = 83,
		ForallRange = 84,
	};

	// Proof payload tags inside RSPF v1 section.
	enum class SmtWireProofKind : std::uint32_t
	{
		None   = 0,
		Rup    = 1,
		Farkas = 2,
	};

	enum class SmtProofBindingKind : std::uint32_t
	{
		None         = 0,
		BoolTseitin  = 1,
		BvAig        = 2,
		LiaFarkas    = 3,
		IntViaBv     = 4,
		TrivialConst = 5,
	};

	struct SmtBvDivAuxBinding
	{
		std::uint32_t              node_id   = 0;
		bool                       is_signed = false;
		std::uint32_t              width     = 0;
		std::vector<std::uint32_t> uq_sat_vars;
		std::vector<std::uint32_t> ur_sat_vars;
	};

	struct SmtLiaAuxBinding
	{
		std::uint32_t kind    = 0;  // 1=ITE, 2=DIV_CONST, 3=DIV_SYM, 4=MUL
		std::uint32_t v0      = 0;
		std::uint32_t v1      = 0;
		std::uint32_t v2      = 0;
		std::uint32_t node_id = 0;
		std::uint32_t flag    = 0;
	};

	struct SmtLiaDisjOrigin
	{
		std::uint32_t kind = 0;  // 1=FORMULA, 2=ITE_AUX, 3=DIV_SIGN
		std::uint32_t a    = 0;
		std::uint32_t b    = 0;
	};

	struct SmtProofBinding
	{
		SmtProofBindingKind                        kind          = SmtProofBindingKind::None;
		std::uint32_t                              int_bv_width  = 0;
		bool                                       int_bv_signed = false;
		std::vector<std::vector<std::uint32_t>>    var_sat_vars;
		std::vector<std::pair<SmtUInt128, SmtUInt128>> int_bv_bounds;
		std::vector<SmtBvDivAuxBinding>            div_aux;
		std::vector<SmtLiaAuxBinding>              lia_aux;
		std::vector<SmtLiaDisjOrigin>              lia_disj_origins;
	};

	struct SmtUfOriginRec
	{
		std::uint32_t kind = 0;  // 1=VAR, 2=BIND, 3=BASE_READ, 4=APP, 5=EXT_KEY, 6=FORALL_SK
		std::uint32_t a    = 0;
		std::uint32_t b    = 0;
	};

	struct SmtUfBaseReadRec
	{
		std::uint32_t arr_var   = 0;
		std::uint32_t idx_lnode = 0;
		std::uint32_t idx_lvar  = 0;
		std::uint32_t val_lvar  = 0;
	};

	struct SmtUfAppRec
	{
		std::uint32_t              uf_id    = 0;
		std::uint32_t              res_lvar = 0;
		std::vector<std::uint32_t> arg_lvars;
	};

	struct SmtUfExtPairRec
	{
		std::uint32_t lhs_orig = 0;
		std::uint32_t rhs_orig = 0;
		std::uint32_t w_lvar   = 0;
	};

	struct SmtUfLoweringWrapper
	{
		std::vector<std::uint8_t>     sub_query_bytes;
		std::vector<SmtUfOriginRec>   lvar_origins;
		std::vector<SmtUfBaseReadRec> base_reads;
		std::vector<SmtUfAppRec>      uf_apps;
		std::vector<SmtUfExtPairRec>  ext_pairs;
	};

	struct SmtModelValue
	{
		SmtSortKind kind      = SmtSortKind::Int;
		std::uint32_t bit_width = 0;
		bool        bool_val  = false;
		SmtInt128   int_val   = 0;
		SmtUInt128  bv_val    = 0;
		// For Array values: default value + finite (index -> value) overrides
		SmtUInt128                                  array_default = 0;
		std::vector<std::pair<SmtUInt128, SmtUInt128>> array_overrides;
	};

	struct DecodedSmtModel
	{
		// Indexed by original SmtQuery var ID.
		std::vector<std::optional<SmtModelValue>> vars;
		// UF interpretation tables: uf_decl_id -> list of (args, result) + default.
		struct UfTable
		{
			SmtModelValue default_val;
			std::vector<std::pair<std::vector<SmtUInt128>, SmtModelValue>> entries;
		};
		std::unordered_map<SmtUfDeclId, UfTable> ufs;
	};

	struct DecodedSmtReply
	{
		SmtWireVerdict                         verdict               = SmtWireVerdict::Unknown;
		SmtWireReason                          reason                = SmtWireReason::None;
		std::uint64_t                          rlimit_used           = 0;
		std::uint32_t                          work_high_water_words = 0;
		std::uint32_t                          required_reply_bytes  = 0;
		std::uint32_t                          solver_version        = 0;
		DecodedSmtModel                        model;
		bool                                   has_model = false;
		std::optional<KernelRupCertificate>    rup_proof;
		std::optional<KernelFarkasCertificate> farkas_proof;
		SmtProofBinding                        proof_binding;
		std::optional<SmtUfLoweringWrapper>    uf_wrapper;
	};

	// Encode a typed `SmtQuery` into canonical RSMT v1 binary wire bytes.
	// `canonical_vars` records the mapping `wire_var_idx -> query_var_id`.
	bool EncodeSmtQueryWire(
		const SmtQuery&             query,
		std::uint64_t               vc_hash,
		std::vector<std::uint8_t>&  out_bytes,
		std::vector<SmtVarId>&      canonical_vars,
		std::string&                error_out
	);

	// Decode an RSMT v1 binary query packet back into a typed `SmtQuery`.
	bool DecodeSmtQueryWire(
		const std::uint8_t*    data,
		std::size_t            size,
		SmtQuery&              out_query,
		std::vector<SmtVarId>& out_canonical_vars,
		std::uint64_t&         out_vc_hash,
		std::string&           error_out,
		std::size_t*           out_consumed = nullptr
	);

	// Decode an RSMR v1 binary reply emitted by `rhn_smt_solve`.
	bool DecodeSmtReplyWire(
		const std::uint8_t*          data,
		std::size_t                  size,
		const SmtQuery&              query,
		const std::vector<SmtVarId>& canonical_vars,
		std::uint64_t                expected_vc_hash,
		DecodedSmtReply&             out_reply,
		std::string&                 error_out
	);

	// Solver-independent exact model evaluator: returns true iff every premise holds
	// and the goal evaluates to false (a genuine counterexample to Premises => Goal!).
	bool EvaluateSmtQueryModel(
		const SmtQuery&         query,
		const DecodedSmtModel&  model,
		std::string&            error_out
	);

	// Format a decoded counterexample model into user-facing `SmtCounterexampleEntry` list.
	std::vector<SmtCounterexampleEntry> FormatDecodedSmtModel(
		const SmtQuery&        query,
		const DecodedSmtModel& model
	);

	// Remap a Farkas certificate's variable IDs from canonical wire order (or UF-lowered
	// sub-query variable space when `uf_wrapper != nullptr`) back into the original
	// `SmtQuery`'s `SmtVarId` space, shifting solver-internal and lowered auxiliary vars
	// above `query_var_count` to avoid collisions. Call after `VerifySmtProofAgainstQuery`.
	void RemapFarkasCertificateVarsToQuery(
		KernelFarkasCertificate&     cert,
		std::uint32_t                query_var_count,
		const std::vector<SmtVarId>& canonical_vars,
		const SmtUfLoweringWrapper*  uf_wrapper = nullptr
	);
}  // namespace Rhenium
