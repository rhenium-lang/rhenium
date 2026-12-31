#include "TranslationValidator.h"

#include <gtest/gtest.h>

#include <string>

namespace
{
	using namespace Rhenium;

	TEST(RheniumTranslationValidator, FormallyVerifiesClampedAddSminSmaxOptimization)
	{
		const std::string src = R"ll(
define i32 @clamped_add(i32 %a, i32 %b) {
entry:
  %s = alloca i32, align 4
  %b2 = alloca i32, align 4
  %a1 = alloca i32, align 4
  store i32 %a, ptr %a1, align 4
  store i32 %b, ptr %b2, align 4
  %a3 = load i32, ptr %a1, align 4
  %b4 = load i32, ptr %b2, align 4
  %binary = add nsw i32 %a3, %b4
  store i32 %binary, ptr %s, align 4
  %s5 = load i32, ptr %s, align 4
  %gt = icmp sgt i32 %s5, 500
  br i1 %gt, label %if.then, label %if.else

if.then:
  ret i32 500

if.else:
  br label %if.end

if.end:
  %s6 = load i32, ptr %s, align 4
  %lt = icmp slt i32 %s6, -500
  br i1 %lt, label %if.then7, label %if.else8

if.then7:
  ret i32 -500

if.else8:
  br label %if.end9

if.end9:
  %s10 = load i32, ptr %s, align 4
  ret i32 %s10
}
)ll";

		const std::string tgt = R"ll(
define range(i32 -500, 501) i32 @clamped_add(i32 %a, i32 %b) local_unnamed_addr #0 {
entry:
  %binary = add nsw i32 %b, %a
  %spec.select = tail call i32 @llvm.smax.i32(i32 %binary, i32 -500)
  %common.ret.op = tail call i32 @llvm.smin.i32(i32 %spec.select, i32 500)
  ret i32 %common.ret.op
}

declare i32 @llvm.smax.i32(i32, i32) #1
declare i32 @llvm.smin.i32(i32, i32) #1
attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) }
attributes #1 = { nocallback nofree nosync nounwind speculatable willreturn memory(none) }
)ll";

		const TranslationValidationResult res = ValidateLLVMTranslation(src, tgt);
		EXPECT_TRUE(res.ok) << (res.diagnostics.empty() ? "" : res.diagnostics[0].detail);
		EXPECT_EQ(res.functions_checked, 1u);
		EXPECT_EQ(res.formally_verified, 1u);
		ASSERT_EQ(res.reports.size(), 1u);
		EXPECT_EQ(res.reports[0].method, FunctionValidationMethod::FormalSmt);
	}

	TEST(RheniumTranslationValidator, FormallyVerifiesGuardedDivMem2Reg)
	{
		const std::string src = R"ll(
define i64 @guarded_div(i64 %a, i64 %b) {
entry:
  %b2 = alloca i64, align 8
  %a1 = alloca i64, align 8
  store i64 %a, ptr %a1, align 8
  store i64 %b, ptr %b2, align 8
  %a3 = load i64, ptr %a1, align 8
  %b4 = load i64, ptr %b2, align 8
  %binary = sdiv i64 %a3, %b4
  ret i64 %binary
}
)ll";
		const std::string tgt = R"ll(
define i64 @guarded_div(i64 %a, i64 %b) local_unnamed_addr #0 {
entry:
  %binary = sdiv i64 %a, %b
  ret i64 %binary
}
attributes #0 = { nounwind }
)ll";
		const TranslationValidationResult res = ValidateLLVMTranslation(src, tgt);
		EXPECT_TRUE(res.ok) << (res.diagnostics.empty() ? "" : res.diagnostics[0].detail);
		EXPECT_EQ(res.formally_verified, 1u);
	}

	TEST(RheniumTranslationValidator, Alive2PoisonRefinementAsymmetry)
	{
		const std::string with_nsw = R"ll(
define i32 @add_fn(i32 %a, i32 %b) {
entry:
  %r = add nsw i32 %a, %b
  ret i32 %r
}
)ll";
		const std::string wrapping = R"ll(
define i32 @add_fn(i32 %a, i32 %b) {
entry:
  %r = add i32 %a, %b
  ret i32 %r
}
)ll";

		// Dropping `nsw` makes target MORE defined than source -> legal refinement!
		const TranslationValidationResult drop_nsw = ValidateLLVMTranslation(with_nsw, wrapping);
		EXPECT_TRUE(drop_nsw.ok);
		EXPECT_EQ(drop_nsw.formally_verified, 1u);

		// Adding `nsw` makes target MORE poisonous than source -> illegal miscompilation!
		const TranslationValidationResult add_nsw = ValidateLLVMTranslation(wrapping, with_nsw);
		EXPECT_FALSE(add_nsw.ok);
		ASSERT_FALSE(add_nsw.diagnostics.empty());
		EXPECT_NE(add_nsw.diagnostics[0].detail.find("poison"), std::string::npos)
			<< add_nsw.diagnostics[0].detail;
	}

	TEST(RheniumTranslationValidator, DifferentiallyVerifiesScevClosedFormLoopWithI33AndTruncNuw)
	{
		const std::string src = R"ll(
define i32 @sum_to(i32 %n) {
entry:
  %i = alloca i32, align 4
  %acc = alloca i32, align 4
  %n1 = alloca i32, align 4
  store i32 %n, ptr %n1, align 4
  store i32 0, ptr %acc, align 4
  store i32 0, ptr %i, align 4
  br label %cfor.cond

cfor.cond:
  %i2 = load i32, ptr %i, align 4
  %n3 = load i32, ptr %n1, align 4
  %lt = icmp ult i32 %i2, %n3
  br i1 %lt, label %cfor.body, label %cfor.end

cfor.body:
  %i4 = load i32, ptr %i, align 4
  %assign.old = load i32, ptr %acc, align 4
  %assign.value = add nuw i32 %assign.old, %i4
  store i32 %assign.value, ptr %acc, align 4
  br label %cfor.iter

cfor.iter:
  %step.old = load i32, ptr %i, align 4
  %step.value = add nuw i32 %step.old, 1
  store i32 %step.value, ptr %i, align 4
  br label %cfor.cond

cfor.end:
  %acc5 = load i32, ptr %acc, align 4
  ret i32 %acc5
}
)ll";

		const std::string good_tgt = R"ll(
define i32 @sum_to(i32 %n) local_unnamed_addr {
entry:
  %lt9.not = icmp eq i32 %n, 0
  br i1 %lt9.not, label %cfor.end, label %cfor.body.preheader

cfor.body.preheader:
  %0 = add i32 %n, -1
  %1 = zext i32 %0 to i33
  %2 = add i32 %n, -2
  %3 = zext i32 %2 to i33
  %4 = mul i33 %1, %3
  %5 = lshr i33 %4, 1
  %6 = trunc nuw i33 %5 to i32
  %7 = add i32 %n, %6
  %8 = add i32 %7, -1
  br label %cfor.end

cfor.end:
  %acc.0.lcssa = phi i32 [ 0, %entry ], [ %8, %cfor.body.preheader ]
  ret i32 %acc.0.lcssa
}
)ll";

		const TranslationValidationResult ok_res = ValidateLLVMTranslation(src, good_tgt);
		EXPECT_TRUE(ok_res.ok) << (ok_res.diagnostics.empty() ? "" : ok_res.diagnostics[0].detail);
		EXPECT_EQ(ok_res.differentially_verified, 1u);

		// Inject off-by-one bug in SCEV closed form: `add i32 %7, -2` instead of `-1`.
		std::string bad_tgt = good_tgt;
		const std::size_t pos = bad_tgt.find("%8 = add i32 %7, -1");
		ASSERT_NE(pos, std::string::npos);
		bad_tgt.replace(pos, 19, "%8 = add i32 %7, -2");
		const TranslationValidationResult bad_res = ValidateLLVMTranslation(src, bad_tgt);
		EXPECT_FALSE(bad_res.ok);
		ASSERT_FALSE(bad_res.diagnostics.empty());
		EXPECT_NE(bad_res.diagnostics[0].detail.find("counterexample"), std::string::npos);
	}

	TEST(RheniumTranslationValidator, RejectsAdversarialMiscompilations)
	{
		// 1. Off-by-one constant fold.
		{
			const std::string src = "define i32 @inc(i32 %x) { entry:\n %r = add nsw i32 %x, 1\n ret i32 %r\n }\n";
			const std::string tgt = "define i32 @inc(i32 %x) { entry:\n %r = add nsw i32 %x, 2\n ret i32 %r\n }\n";
			const auto        res = ValidateLLVMTranslation(src, tgt);
			EXPECT_FALSE(res.ok) << "off-by-one miscompilation accepted!";
		}

		// 2. Newly-introduced `sdiv exact` poison.
		{
			const std::string src = "define i32 @d(i32 %a, i32 %b) { entry:\n %r = sdiv i32 %a, %b\n ret i32 %r\n }\n";
			const std::string tgt = "define i32 @d(i32 %a, i32 %b) { entry:\n %r = sdiv exact i32 %a, %b\n ret i32 %r\n }\n";
			const auto        res = ValidateLLVMTranslation(src, tgt);
			EXPECT_FALSE(res.ok) << "newly-introduced sdiv exact accepted!";
		}

		// 3. Dropped MIN / -1 guard introducing immediate UB in target.
		{
			const std::string src = R"ll(
define i32 @safe_div(i32 %a, i32 %b) {
entry:
  %z = icmp eq i32 %b, 0
  br i1 %z, label %zero, label %chk
zero:
  ret i32 0
chk:
  %ismin = icmp eq i32 %a, -2147483648
  %isneg = icmp eq i32 %b, -1
  %bad = and i1 %ismin, %isneg
  br i1 %bad, label %zero, label %go
go:
  %q = sdiv i32 %a, %b
  ret i32 %q
}
)ll";
			const std::string tgt = R"ll(
define i32 @safe_div(i32 %a, i32 %b) {
entry:
  %z = icmp eq i32 %b, 0
  br i1 %z, label %zero, label %go
zero:
  ret i32 0
go:
  %q = sdiv i32 %a, %b
  ret i32 %q
}
)ll";
			const auto res = ValidateLLVMTranslation(src, tgt);
			EXPECT_FALSE(res.ok) << "dropped MIN/-1 guard accepted!";
		}

		// 4. Newly-injected @abort call.
		{
			const std::string src = "define void @f(ptr %p) { entry:\n ret void\n }\n";
			const std::string tgt = "define void @f(ptr %p) { entry:\n call void @abort()\n unreachable\n }\n";
			const auto        res = ValidateLLVMTranslation(src, tgt);
			EXPECT_FALSE(res.ok) << "injected @abort accepted!";
		}

		// 5. Stripped `nobuiltin` on fallible `@calloc` + added `allockind`.
		{
			const std::string src = R"ll(
declare ptr @calloc(i64, i64) #0
define i32 @alloc_fn(i64 %n) {
entry:
  %p = call ptr @calloc(i64 %n, i64 1) #0
  ret i32 0
}
attributes #0 = { nobuiltin }
)ll";
			const std::string tgt = R"ll(
declare ptr @calloc(i64, i64) #0
define i32 @alloc_fn(i64 %n) {
entry:
  %p = call ptr @calloc(i64 %n, i64 1)
  ret i32 0
}
attributes #0 = { allockind("alloc,zeroed") }
)ll";
			const auto res = ValidateLLVMTranslation(src, tgt);
			EXPECT_FALSE(res.ok) << "stripped nobuiltin on @calloc accepted!";
		}

		// 6. Newly-introduced literal `ret i32 poison`.
		{
			const std::string src = "define i32 @g(ptr %p) { entry:\n ret i32 7\n }\n";
			const std::string tgt = "define i32 @g(ptr %p) { entry:\n ret i32 poison\n }\n";
			const auto        res = ValidateLLVMTranslation(src, tgt);
			EXPECT_FALSE(res.ok) << "introduced ret poison accepted!";
		}

		// 7. Exported function removed by optimization.
		{
			const std::string src = "define i32 @pub_api(i32 %x) { entry:\n ret i32 %x\n }\n";
			const std::string tgt = "; empty module\n";
			const auto        res = ValidateLLVMTranslation(src, tgt);
			EXPECT_FALSE(res.ok) << "removed exported function accepted!";
		}

		// 8. Exported function signature silently changed.
		{
			const std::string src = "define i32 @pub_api(i32 %x) { entry:\n ret i32 %x\n }\n";
			const std::string tgt = "define i64 @pub_api(i32 %x) { entry:\n %e = sext i32 %x to i64\n ret i64 %e\n }\n";
			const auto        res = ValidateLLVMTranslation(src, tgt);
			EXPECT_FALSE(res.ok) << "ABI return-type change accepted!";
		}
	}

	TEST(RheniumTranslationValidator, MissingExternalAliveTvReportsCleanDiagnostic)
	{
		TranslationValidationOptions opts;
		opts.validator     = TranslationValidatorKind::AliveTv;
		opts.alive_tv_path = "/nonexistent/rhenium-alive-tv-binary";
		const auto res     = ValidateLLVMTranslation("define void @f() { entry:\n ret void\n }\n",
                                                 "define void @f() { entry:\n ret void\n }\n",
                                                 opts);
		EXPECT_FALSE(res.ok);
		ASSERT_FALSE(res.diagnostics.empty());
		EXPECT_NE(res.diagnostics[0].message.find("alive-tv"), std::string::npos);
		EXPECT_NE(res.diagnostics[0].detail.find("--translation-validator=builtin"), std::string::npos);
	}

	TEST(RheniumTranslationValidator, AuditRemediationAbsWrapStepLimitAndRequireFormalRegressions)
	{
		// 1. `@llvm.abs.i8(x, i1 false)` wraps INT8_MIN (-128) to -128 (NOT poison and NOT +128).
		{
			const std::string src = R"ir(
declare i8 @llvm.abs.i8(i8, i1)
define i8 @abs_wrap(i8 %x) {
entry:
  %r = call i8 @llvm.abs.i8(i8 %x, i1 false)
  ret i8 %r
}
)ir";
			const std::string bad_tgt = R"ir(
declare i8 @llvm.abs.i8(i8, i1)
define i8 @abs_wrap(i8 %x) {
entry:
  %r = call i8 @llvm.abs.i8(i8 %x, i1 true)
  ret i8 %r
}
)ir";
			// Turning `false` into `true` (poison on INT8_MIN) is an invalid refinement!
			EXPECT_FALSE(ValidateLLVMTranslation(src, bad_tgt).ok);
			// Preserving `false` verifies formally!
			EXPECT_TRUE(ValidateLLVMTranslation(src, src).ok);
		}

		// 1b. Signed wrapping add underflow (-100 + -100 == +56) must NOT be vacuously excluded
		//     when rejecting an illegal `add` -> `add nsw` refinement.
		{
			const std::string src = R"ir(
define i8 @wrap_add(i8 %a, i8 %b) {
entry:
  %r = add i8 %a, %b
  ret i8 %r
}
)ir";
			const std::string bad_tgt = R"ir(
define i8 @wrap_add(i8 %a, i8 %b) {
entry:
  %r = add nsw i8 %a, %b
  ret i8 %r
}
)ir";
			EXPECT_FALSE(ValidateLLVMTranslation(src, bad_tgt).ok);
			EXPECT_TRUE(ValidateLLVMTranslation(src, src).ok);
		}

		// 2. Concrete differential rejects target hitting StepLimit while source terminates.
		{
			const std::string src = R"ir(
define i32 @terminates(i32 %x) {
entry:
  ret i32 %x
}
)ir";
			const std::string inf_tgt = R"ir(
define i32 @terminates(i32 %x) {
entry:
  br label %loop
loop:
  br label %loop
}
)ir";
			TranslationValidationOptions opts;
			opts.interpreter_max_steps = 200;
			EXPECT_FALSE(ValidateLLVMTranslation(src, inf_tgt, opts).ok);
		}

		// 3. Pointer load now verifies formally via native QF_AUFBV, while opaque external calls
		//    fall back to StructuralOnly and are rejected when `require_formal = true`.
		{
			const std::string mem_ir = R"ir(
define i8 @read_ptr(ptr %p) {
entry:
  %v = load i8, ptr %p
  ret i8 %v
}
)ir";
			TranslationValidationOptions strict;
			strict.require_formal = true;
			const TranslationValidationResult mem_res =
				ValidateLLVMTranslation(mem_ir, mem_ir, strict);
			EXPECT_TRUE(mem_res.ok);
			EXPECT_EQ(mem_res.formally_verified, 1u);

			const std::string ext_ir = R"ir(
declare i8 @unknown_ext(ptr)
define i8 @call_ext(ptr %p) {
entry:
  %v = call i8 @unknown_ext(ptr %p)
  ret i8 %v
}
)ir";
			TranslationValidationOptions relaxed;
			EXPECT_TRUE(ValidateLLVMTranslation(ext_ir, ext_ir, relaxed).ok);
			EXPECT_FALSE(ValidateLLVMTranslation(ext_ir, ext_ir, strict).ok);
		}
	}

	TEST(RheniumTranslationValidator, Pass11ChecksI1SignedSelectPoisonDbgRecordsAndAbiExtAttrs)
	{
		// 1. i1 signed icmp (`slt i1 true, false` is true because i1 true == -1).
		{
			const std::string src = R"ir(
define zeroext i1 @cmp_i1(i1 zeroext %a) {
entry:
  %r = icmp slt i1 %a, false
  ret i1 %r
}
)ir";
			const std::string bad_tgt = R"ir(
define zeroext i1 @cmp_i1(i1 zeroext %a) {
entry:
  ret i1 false
}
)ir";
			EXPECT_TRUE(ValidateLLVMTranslation(src, src).ok);
			EXPECT_FALSE(ValidateLLVMTranslation(src, bad_tgt).ok);
		}

		// 2. Selecting a poison arm is rejected even when the other arm is defined.
		{
			const std::string src = R"ir(
define i32 @sel_ok(i1 %c, i32 %x) {
entry:
  ret i32 %x
}
)ir";
			const std::string bad_tgt = R"ir(
define i32 @sel_ok(i1 %c, i32 %x) {
entry:
  %p = add nsw i32 2147483647, 1
  %r = select i1 %c, i32 %p, i32 %x
  ret i32 %r
}
)ir";
			EXPECT_FALSE(ValidateLLVMTranslation(src, bad_tgt).ok);
		}

		// 3. `#dbg_value` records are ignored without breaking parsing or verification.
		{
			const std::string src = R"ir(
define i32 @with_dbg(i32 %x) {
entry:
    #dbg_value(i32 %x, !1, !DIExpression(), !2)
  %r = add i32 %x, 1
  ret i32 %r
}
)ir";
			EXPECT_TRUE(ValidateLLVMTranslation(src, src).ok);
		}

		// 4. Exported `zeroext` vs `signext` ABI attribute mismatch is rejected.
		{
			const std::string u8_ir = R"ir(
define zeroext i8 @id(i8 zeroext %x) {
entry:
  ret i8 %x
}
)ir";
			const std::string i8_ir = R"ir(
define signext i8 @id(i8 signext %x) {
entry:
  ret i8 %x
}
)ir";
			EXPECT_TRUE(ValidateLLVMTranslation(u8_ir, u8_ir).ok);
			EXPECT_FALSE(ValidateLLVMTranslation(u8_ir, i8_ir).ok);
		}
	}

	TEST(RheniumTranslationValidator, Pass12FreezePoisonPhiAndUbPreservation)
	{
		// T1: `freeze i32 undef` / `freeze i32 poison` is arbitrary; source `ret 0` MUST NOT
		// validate against target `freeze undef` and vice-versa!
		{
			const std::string freeze_src = R"ir(
define i32 @f() {
entry:
  %v = freeze i32 undef
  ret i32 %v
}
)ir";
			const std::string const_tgt = R"ir(
define i32 @f() {
entry:
  ret i32 0
}
)ir";
			// Refining `freeze undef` -> `0` is valid in LLVM, whereas `0` -> `freeze undef` is INVALID!
			EXPECT_FALSE(ValidateLLVMTranslation(const_tgt, freeze_src).ok);
			// Also a `freeze` of an uninitialized value cannot validate against a different constant
			// when source is NOT poison/undef.
			const std::string add_src = R"ir(
define i32 @g(i32 %x) {
entry:
  %r = add i32 %x, 1
  ret i32 %r
}
)ir";
			const std::string freeze_tgt = R"ir(
define i32 @g(i32 %x) {
entry:
  %v = freeze i32 poison
  ret i32 %v
}
)ir";
			EXPECT_FALSE(ValidateLLVMTranslation(add_src, freeze_tgt).ok);
		}

		// T2: Introducing `nsw` on an add where source did NOT have `nsw` is rejected.
		{
			const std::string src = R"ir(
define i8 @wrap_add(i8 %a, i8 %b) {
entry:
  %r = add i8 %a, %b
  ret i8 %r
}
)ir";
			const std::string bad_tgt = R"ir(
define i8 @wrap_add(i8 %a, i8 %b) {
entry:
  %r = add nsw i8 %a, %b
  ret i8 %r
}
)ir";
			EXPECT_FALSE(ValidateLLVMTranslation(src, bad_tgt).ok);
		}

		// T4: Boolean/integer diamond PHI equivalence validates formally when equivalent and fails when swapped.
		{
			const std::string phi_src = R"ir(
define i8 @choose(i1 %c, i8 %a, i8 %b) {
entry:
  br i1 %c, label %t, label %f
t:
  br label %join
f:
  br label %join
join:
  %r = phi i8 [ %a, %t ], [ %b, %f ]
  ret i8 %r
}
)ir";
			const std::string sel_ok = R"ir(
define i8 @choose(i1 %c, i8 %a, i8 %b) {
entry:
  %r = select i1 %c, i8 %a, i8 %b
  ret i8 %r
}
)ir";
			const std::string sel_bad = R"ir(
define i8 @choose(i1 %c, i8 %a, i8 %b) {
entry:
  %r = select i1 %c, i8 %b, i8 %a
  ret i8 %r
}
)ir";
			const TranslationValidationResult ok_res = ValidateLLVMTranslation(phi_src, sel_ok);
			EXPECT_TRUE(ok_res.ok);
			EXPECT_GE(ok_res.formally_verified, 1u);
			EXPECT_FALSE(ValidateLLVMTranslation(phi_src, sel_bad).ok);
		}
	}

	TEST(RheniumTranslationValidator, Step7NativeQfBvAndQfAufbvFormalValidation)
	{
		TranslationValidationOptions strict;
		strict.require_formal = true;

		// 1. 32-bit bitwise/shift algebraic identity: (a & b) + (a | b) == a + b.
		{
			const std::string src = R"ir(
define i32 @add_ident(i32 %a, i32 %b) {
entry:
  %x = and i32 %a, %b
  %y = or i32 %a, %b
  %r = add i32 %x, %y
  ret i32 %r
}
)ir";
			const std::string tgt = R"ir(
define i32 @add_ident(i32 %a, i32 %b) {
entry:
  %r = add i32 %a, %b
  ret i32 %r
}
)ir";
			const auto res = ValidateLLVMTranslation(src, tgt, strict);
			EXPECT_TRUE(res.ok) << (res.diagnostics.empty() ? "" : res.diagnostics[0].detail);
			EXPECT_EQ(res.formally_verified, 1u);
		}

		// 2. `or disjoint` vs `add` (valid when bits are disjoint; rejected if newly introduced).
		{
			const std::string src_ok = R"ir(
define i32 @shl_or(i32 %x) {
entry:
  %s = shl i32 %x, 1
  %r = add i32 %s, 1
  ret i32 %r
}
)ir";
			const std::string tgt_ok = R"ir(
define i32 @shl_or(i32 %x) {
entry:
  %s = shl i32 %x, 1
  %r = or disjoint i32 %s, 1
  ret i32 %r
}
)ir";
			EXPECT_TRUE(ValidateLLVMTranslation(src_ok, tgt_ok, strict).ok);

			const std::string src_bad = R"ir(
define i32 @bad_disjoint(i32 %x, i32 %y) {
entry:
  %r = or i32 %x, %y
  ret i32 %r
}
)ir";
			const std::string tgt_bad = R"ir(
define i32 @bad_disjoint(i32 %x, i32 %y) {
entry:
  %r = or disjoint i32 %x, %y
  ret i32 %r
}
)ir";
			EXPECT_FALSE(ValidateLLVMTranslation(src_bad, tgt_bad).ok);
		}

		// 3. `shl nsw` illegal introduction is rejected.
		{
			const std::string src = R"ir(
define i32 @s(i32 %x) {
entry:
  %r = shl i32 %x, 1
  ret i32 %r
}
)ir";
			const std::string bad = R"ir(
define i32 @s(i32 %x) {
entry:
  %r = shl nsw i32 %x, 1
  ret i32 %r
}
)ir";
			EXPECT_FALSE(ValidateLLVMTranslation(src, bad).ok);
		}

		// 4. LLVM bit-manipulation intrinsics: rotate -> fshl, bswap double-cancel, ctlz poison.
		{
			const std::string rot_src = R"ir(
define i32 @rotl5(i32 %x) {
entry:
  %a = shl i32 %x, 5
  %b = lshr i32 %x, 27
  %r = or i32 %a, %b
  ret i32 %r
}
)ir";
			const std::string rot_tgt = R"ir(
declare i32 @llvm.fshl.i32(i32, i32, i32)
define i32 @rotl5(i32 %x) {
entry:
  %r = call i32 @llvm.fshl.i32(i32 %x, i32 %x, i32 5)
  ret i32 %r
}
)ir";
			const std::string rot_bad = R"ir(
declare i32 @llvm.fshl.i32(i32, i32, i32)
define i32 @rotl5(i32 %x) {
entry:
  %r = call i32 @llvm.fshl.i32(i32 %x, i32 %x, i32 6)
  ret i32 %r
}
)ir";
			EXPECT_TRUE(ValidateLLVMTranslation(rot_src, rot_tgt, strict).ok);
			EXPECT_FALSE(ValidateLLVMTranslation(rot_src, rot_bad).ok);

			const std::string bswap_src = R"ir(
declare i32 @llvm.bswap.i32(i32)
define i32 @bswap2(i32 %x) {
entry:
  %a = call i32 @llvm.bswap.i32(i32 %x)
  %b = call i32 @llvm.bswap.i32(i32 %a)
  ret i32 %b
}
)ir";
			const std::string bswap_tgt = R"ir(
define i32 @bswap2(i32 %x) {
entry:
  ret i32 %x
}
)ir";
			EXPECT_TRUE(ValidateLLVMTranslation(bswap_src, bswap_tgt, strict).ok);

			const std::string ctlz_ok = R"ir(
declare i32 @llvm.ctlz.i32(i32, i1)
define i32 @lz(i32 %x) {
entry:
  %r = call i32 @llvm.ctlz.i32(i32 %x, i1 false)
  ret i32 %r
}
)ir";
			const std::string ctlz_bad = R"ir(
declare i32 @llvm.ctlz.i32(i32, i1)
define i32 @lz(i32 %x) {
entry:
  %r = call i32 @llvm.ctlz.i32(i32 %x, i1 true)
  ret i32 %r
}
)ir";
			EXPECT_TRUE(ValidateLLVMTranslation(ctlz_ok, ctlz_ok, strict).ok);
			EXPECT_FALSE(ValidateLLVMTranslation(ctlz_ok, ctlz_bad).ok);
		}

		// 5. Poison return vs immediate UB asymmetry (textbook Alive2).
		{
			const std::string ret_poison = R"ir(
define i32 @p(i32 %x) {
entry:
  %v = add nsw i32 2147483647, 1
  ret i32 %v
}
)ir";
			const std::string ret_const = R"ir(
define i32 @p(i32 %x) {
entry:
  ret i32 42
}
)ir";
			const std::string imm_ub = R"ir(
define i32 @p(i32 %x) {
entry:
  %q = sdiv i32 %x, 0
  ret i32 %q
}
)ir";
			EXPECT_TRUE(ValidateLLVMTranslation(ret_poison, ret_const, strict).ok);
			EXPECT_FALSE(ValidateLLVMTranslation(ret_poison, imm_ub).ok);
		}

		// 6. Native QF_AUFBV memory: little-endian i32 store -> GEP +2 i8 load forwarding.
		{
			const std::string mem_src = R"ir(
define i8 @le_byte2(ptr %p, i32 %v) {
entry:
  store i32 %v, ptr %p
  %q = getelementptr inbounds i8, ptr %p, i64 2
  %b = load i8, ptr %q
  ret i8 %b
}
)ir";
			const std::string mem_tgt = R"ir(
define i8 @le_byte2(ptr %p, i32 %v) {
entry:
  store i32 %v, ptr %p
  %s = lshr i32 %v, 16
  %b = trunc i32 %s to i8
  ret i8 %b
}
)ir";
			const std::string mem_bad = R"ir(
define i8 @le_byte2(ptr %p, i32 %v) {
entry:
  store i32 %v, ptr %p
  %s = lshr i32 %v, 24
  %b = trunc i32 %s to i8
  ret i8 %b
}
)ir";
			const auto res = ValidateLLVMTranslation(mem_src, mem_tgt, strict);
			EXPECT_TRUE(res.ok) << (res.diagnostics.empty() ? "" : res.diagnostics[0].detail);
			EXPECT_EQ(res.formally_verified, 1u);
			EXPECT_FALSE(ValidateLLVMTranslation(mem_src, mem_bad).ok);
		}

		// 7. Void pointer-mutating function: redundant store elimination vs illegal dead-store drop.
		{
			const std::string void_src = R"ir(
define void @write_pair(ptr %p, i32 %x) {
entry:
  store i32 0, ptr %p
  store i32 %x, ptr %p
  ret void
}
)ir";
			const std::string void_ok = R"ir(
define void @write_pair(ptr %p, i32 %x) {
entry:
  store i32 %x, ptr %p
  ret void
}
)ir";
			const std::string void_bad = R"ir(
define void @write_pair(ptr %p, i32 %x) {
entry:
  ret void
}
)ir";
			EXPECT_TRUE(ValidateLLVMTranslation(void_src, void_ok, strict).ok);
			EXPECT_FALSE(ValidateLLVMTranslation(void_src, void_bad).ok);
		}

		// 8. Speculative null-pointer load hoisting is rejected.
		{
			const std::string null_src = R"ir(
define i8 @safe_load(ptr %p) {
entry:
  %is_null = icmp eq ptr %p, null
  br i1 %is_null, label %ret0, label %do_load
ret0:
  ret i8 0
do_load:
  %v = load i8, ptr %p
  ret i8 %v
}
)ir";
			const std::string null_bad = R"ir(
define i8 @safe_load(ptr %p) {
entry:
  %v = load i8, ptr %p
  %is_null = icmp eq ptr %p, null
  %r = select i1 %is_null, i8 0, i8 %v
  ret i8 %r
}
)ir";
			EXPECT_TRUE(ValidateLLVMTranslation(null_src, null_src, strict).ok);
			EXPECT_FALSE(ValidateLLVMTranslation(null_src, null_bad).ok);
		}

		// 9. `llvm.memset` 4-byte zeroing == `store i32 0` and `llvm.memcpy` 4-byte == load+store.
		{
			const std::string memset_src = R"ir(
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
define void @zero4(ptr %p) {
entry:
  call void @llvm.memset.p0.i64(ptr %p, i8 0, i64 4, i1 false)
  ret void
}
)ir";
			const std::string memset_tgt = R"ir(
define void @zero4(ptr %p) {
entry:
  store i32 0, ptr %p
  ret void
}
)ir";
			EXPECT_TRUE(ValidateLLVMTranslation(memset_src, memset_tgt, strict).ok);

			const std::string memcpy_ir = R"ir(
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define void @copy4(ptr %dst, ptr %src) {
entry:
  call void @llvm.memcpy.p0.p0.i64(ptr %dst, ptr %src, i64 4, i1 false)
  ret void
}
)ir";
			const std::string load_store_i32 = R"ir(
define void @copy4(ptr %dst, ptr %src) {
entry:
  %v = load i32, ptr %src
  store i32 %v, ptr %dst
  ret void
}
)ir";
			// Alive2 poison-smearing asymmetry!
			// - `memcpy(4)` -> `load i32 + store i32` is UNSOUND when one byte is poison (i32 smears poison across all 4 bytes) -> REJECTED!
			// - `load i32 + store i32` -> `memcpy(4)` when non-overlapping (same addr or disjoint) is caught properly, and `memcpy(4)` -> 4× byte load/store is 100% SOUND!
			EXPECT_FALSE(ValidateLLVMTranslation(memcpy_ir, load_store_i32, strict).ok);
			const std::string byte_copy4 = R"ir(
define void @copy4(ptr %dst, ptr %src) {
entry:
  %s1 = getelementptr i8, ptr %src, i64 1
  %s2 = getelementptr i8, ptr %src, i64 2
  %s3 = getelementptr i8, ptr %src, i64 3
  %b0 = load i8, ptr %src
  %b1 = load i8, ptr %s1
  %b2 = load i8, ptr %s2
  %b3 = load i8, ptr %s3
  %d1 = getelementptr i8, ptr %dst, i64 1
  %d2 = getelementptr i8, ptr %dst, i64 2
  %d3 = getelementptr i8, ptr %dst, i64 3
  store i8 %b0, ptr %dst
  store i8 %b1, ptr %d1
  store i8 %b2, ptr %d2
  store i8 %b3, ptr %d3
  ret void
}
)ir";
			const auto mres = ValidateLLVMTranslation(memcpy_ir, byte_copy4, strict);
			EXPECT_TRUE(mres.ok)
				<< (mres.diagnostics.empty() ? "" : mres.diagnostics[0].detail);
		}

		// 10. `ct_select` inline-asm optimization barrier: preserved passes, stripped fails!
		{
			const std::string ct_src = R"ir(
define i64 @ct_sel(i64 %mask, i64 %a, i64 %b) {
entry:
  %m = call i64 asm sideeffect "", "=r,0"(i64 %mask)
  %x = xor i64 %a, %b
  %t = and i64 %x, %m
  %r = xor i64 %b, %t
  ret i64 %r
}
)ir";
			const std::string ct_stripped = R"ir(
define i64 @ct_sel(i64 %mask, i64 %a, i64 %b) {
entry:
  %x = xor i64 %a, %b
  %t = and i64 %x, %mask
  %r = xor i64 %b, %t
  ret i64 %r
}
)ir";
			EXPECT_TRUE(ValidateLLVMTranslation(ct_src, ct_src, strict).ok);
			EXPECT_FALSE(ValidateLLVMTranslation(ct_src, ct_stripped).ok);
		}
	}

	TEST(RheniumTranslationValidator, AuditHardeningRejectsAllReproducedUnsoundTransformations)
	{
		TranslationValidationOptions strict;
		strict.require_formal       = true;
		strict.require_exact_formal = true;

		// #15: `switch i1` Boolean case `true` must not be silently dropped.
		{
			const std::string src = R"ir(
define i8 @f(i1 %x) {
  switch i1 %x, label %z [
    i1 true, label %o
  ]
o:
  ret i8 1
z:
  ret i8 0
}
)ir";
			const std::string bad = "define i8 @f(i1 %x) {\n  ret i8 0\n}\n";
			EXPECT_FALSE(ValidateLLVMTranslation(src, bad, strict).ok);
		}

		// #16: Non-`noundef` parameter may be poison (`and i8 %x, 0` does NOT refine `ret 0`).
		{
			const std::string src = "define i8 @f(i8 %x) {\n  ret i8 0\n}\n";
			const std::string bad = "define i8 @f(i8 %x) {\n  %r = and i8 %x, 0\n  ret i8 %r\n}\n";
			EXPECT_FALSE(ValidateLLVMTranslation(src, bad, strict).ok);
		}

		// #17: Calling convention, variadic, and strengthened `noundef` param attr rejected.
		{
			const std::string src = "define i8 @f(i8 %x) {\n  ret i8 %x\n}\n";
			EXPECT_FALSE(ValidateLLVMTranslation(src, "define fastcc i8 @f(i8 %x) {\n  ret i8 %x\n}\n", strict).ok);
			EXPECT_FALSE(ValidateLLVMTranslation(src, "define i8 @f(i8 %x, ...) {\n  ret i8 %x\n}\n", strict).ok);
			EXPECT_FALSE(ValidateLLVMTranslation(src, "define i8 @f(i8 noundef %x) {\n  ret i8 %x\n}\n", strict).ok);
		}

		// #18: Volatile and atomic loads are NOT formally erased.
		{
			const std::string vol_src = "define i8 @f(ptr %p) {\n  %x = load volatile i8, ptr %p, align 1\n  ret i8 0\n}\n";
			const std::string atm_src = "define i8 @f(ptr %p) {\n  %x = load atomic i8, ptr %p seq_cst, align 1\n  ret i8 0\n}\n";
			const std::string tgt     = "define i8 @f(ptr %p) {\n  ret i8 0\n}\n";
			EXPECT_FALSE(ValidateLLVMTranslation(vol_src, tgt, strict).ok);
			EXPECT_FALSE(ValidateLLVMTranslation(atm_src, tgt, strict).ok);
		}

		// #19: Widening `load i8` -> `load i32` and tightening `align 1` -> `align 8` rejected!
		{
			const std::string s1 = "define i8 @f(ptr %p) {\n  %x = load i8, ptr %p, align 1\n  ret i8 0\n}\n";
			const std::string b1 = "define i8 @f(ptr %p) {\n  %x = load i32, ptr %p, align 1\n  ret i8 0\n}\n";
			const std::string b2 = "define i8 @f(ptr %p) {\n  %x = load i8, ptr %p, align 8\n  ret i8 0\n}\n";
			EXPECT_FALSE(ValidateLLVMTranslation(s1, b1, strict).ok);
			EXPECT_FALSE(ValidateLLVMTranslation(s1, b2, strict).ok);
		}

		// #20: Non-unit dynamic `alloca i8, i64 65537` rejected instead of fixed 64KiB overlap!
		{
			const std::string src = R"ir(
define i1 @f() {
  %p = alloca i8, i64 65537
  %q = alloca i8
  %r = getelementptr i8, ptr %p, i64 65536
  %x = icmp eq ptr %q, %r
  ret i1 %x
}
)ir";
			const std::string bad = "define i1 @f() {\n  ret i1 true\n}\n";
			EXPECT_FALSE(ValidateLLVMTranslation(src, bad, strict).ok);
		}

		// #21: No artificial `0x7000000000000000` pointer ceiling!
		{
			const std::string src = R"ir(
define i1 @f(ptr %p) {
  %q = getelementptr i8, ptr null, i64 8070450532247928832
  %r = icmp ult ptr %p, %q
  ret i1 %r
}
)ir";
			const std::string bad = "define i1 @f(ptr %p) {\n  ret i1 true\n}\n";
			EXPECT_FALSE(ValidateLLVMTranslation(src, bad, strict).ok);
		}

		// #22: `gep inbounds null, 1` poison and non-power-of-2 `gep i24` stride rejected!
		{
			const std::string src = "define i1 @f() {\n  ret i1 false\n}\n";
			const std::string bad = R"ir(
define i1 @f() {
  %q = getelementptr inbounds i8, ptr null, i64 1
  %x = icmp eq ptr %q, null
  ret i1 %x
}
)ir";
			EXPECT_FALSE(ValidateLLVMTranslation(src, bad, strict).ok);

			const std::string i24_src = R"ir(
define i1 @g(ptr %p) {
  %q = getelementptr i24, ptr %p, i64 1
  %r = getelementptr i8, ptr %p, i64 3
  %x = icmp eq ptr %q, %r
  ret i1 %x
}
)ir";
			EXPECT_FALSE(ValidateLLVMTranslation(i24_src, "define i1 @g(ptr %p) {\n  ret i1 true\n}\n", strict).ok);
		}

		// #23: Introducing overlapping `memcpy` is rejected!
		{
			const std::string src = "define i8 @f() {\n  ret i8 0\n}\n";
			const std::string bad = R"ir(
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define i8 @f() {
  %p = alloca [3 x i8]
  %q = getelementptr i8, ptr %p, i64 1
  call void @llvm.memcpy.p0.p0.i64(ptr %q, ptr %p, i64 2, i1 false)
  ret i8 0
}
)ir";
			EXPECT_FALSE(ValidateLLVMTranslation(src, bad, strict).ok);
		}

		// #24: Cross-width `i1` byte-memory store rejected!
		{
			const std::string src = "define void @f(ptr %p) {\n  store i8 1, ptr %p, align 1\n  ret void\n}\n";
			const std::string bad = "define void @f(ptr %p) {\n  store i1 true, ptr %p, align 1\n  ret void\n}\n";
			EXPECT_FALSE(ValidateLLVMTranslation(src, bad, strict).ok);
		}

		// #25: Uninitialized address-taken stack alloca (`xor %x, %x`) does NOT refine `ret 0`!
		{
			const std::string src = "define i8 @f() {\n  ret i8 0\n}\n";
			const std::string bad = R"ir(
define i8 @f() {
  %p = alloca i8
  %q = getelementptr i8, ptr %p, i64 0
  %x = load i8, ptr %q
  %r = xor i8 %x, %x
  ret i8 %r
}
)ir";
			EXPECT_FALSE(ValidateLLVMTranslation(src, bad, strict).ok);
		}

		// #26: Arbitrary inline asm `"={al},{cl}"` NOT misclassified as identity barrier!
		{
			const std::string src = "define i8 @f() {\n  ret i8 0\n}\n";
			const std::string bad = "define i8 @f() {\n  %r = call i8 asm sideeffect \"\", \"={al},{cl}\"(i8 0)\n  ret i8 %r\n}\n";
			EXPECT_FALSE(ValidateLLVMTranslation(src, bad, strict).ok);
		}

		// #27: Tab-separated `define\ti8 @f()` and mutated exported global `@g` both caught!
		{
			const std::string src = "define\ti8 @f() {\n  ret i8 0\n}\n";
			const std::string bad = "define\ti8 @f() {\n  ret i8 1\n}\n";
			EXPECT_FALSE(ValidateLLVMTranslation(src, bad, strict).ok);

			const std::string gsrc = "@g = global i32 1\ndefine i32 @f() {\n  ret i32 0\n}\n";
			const std::string gbad = "@g = global i32 2\ndefine i32 @f() {\n  ret i32 0\n}\n";
			EXPECT_FALSE(ValidateLLVMTranslation(gsrc, gbad, strict).ok);
		}

		// #40: Valid `freeze i8 poison` -> `ret i8 0` is NOT falsely flagged as a counterexample.
		{
			const std::string src = "define i8 @f() {\n  %x = freeze i8 poison\n  ret i8 %x\n}\n";
			const std::string tgt = "define i8 @f() {\n  ret i8 0\n}\n";
			EXPECT_TRUE(ValidateLLVMTranslation(src, tgt).ok);
		}

		// Unnamed entry block numbering (`%0` after named param, `%1` after unnamed param `%0`)
		// must match phi predecessor labels instead of hardcoding `"entry"`.
		{
			const std::string named_param_src = R"ir(
define i32 @unnamed_entry_named_param(i1 %c, i32 %x) {
  br i1 %c, label %mid, label %join
mid:
  %y = add i32 %x, 1
  br label %join
join:
  %r = phi i32 [ %x, %0 ], [ %y, %mid ]
  ret i32 %r
}
)ir";
			const std::string named_param_tgt = R"ir(
define i32 @unnamed_entry_named_param(i1 %c, i32 %x) {
  %y = add i32 %x, 1
  %r = select i1 %c, i32 %y, i32 %x
  ret i32 %r
}
)ir";
			const std::string named_param_bad = R"ir(
define i32 @unnamed_entry_named_param(i1 %c, i32 %x) {
  %y = add i32 %x, 1
  %r = select i1 %c, i32 %x, i32 %y
  ret i32 %r
}
)ir";
			const auto ok_res = ValidateLLVMTranslation(named_param_src, named_param_tgt, strict);
			EXPECT_TRUE(ok_res.ok)
				<< (ok_res.diagnostics.empty() ? "" : ok_res.diagnostics[0].detail);
			EXPECT_FALSE(ValidateLLVMTranslation(named_param_src, named_param_bad, strict).ok);

			const std::string unnamed_param_src = R"ir(
define i32 @unnamed_entry_unnamed_param(i1, i32) {
  br i1 %0, label %mid, label %join
mid:
  %3 = add i32 %1, 1
  br label %join
join:
  %4 = phi i32 [ %1, %2 ], [ %3, %mid ]
  ret i32 %4
}
)ir";
			const std::string unnamed_param_tgt = R"ir(
define i32 @unnamed_entry_unnamed_param(i1, i32) {
  %3 = add i32 %1, 1
  %4 = select i1 %0, i32 %3, i32 %1
  ret i32 %4
}
)ir";
			const auto ok_res2 =
				ValidateLLVMTranslation(unnamed_param_src, unnamed_param_tgt, strict);
			EXPECT_TRUE(ok_res2.ok)
				<< (ok_res2.diagnostics.empty() ? "" : ok_res2.diagnostics[0].detail);
		}
	}

	TEST(RheniumTranslationValidator, ValidatesLoadRangeMetadataAndRejectsInventedRange)
	{
		TranslationValidationOptions strict;
		strict.require_formal = true;

		// Source load carries `!range !{i16 0, i16 4096}`; target folds `v < 4096` to `true`.
		const std::string src_range = R"ir(
define i1 @lt4096_ranged(i16 %x) {
entry:
  %p = alloca i16, align 2
  store i16 %x, ptr %p, align 2
  %v = load i16, ptr %p, align 2, !range !0
  %c = icmp ult i16 %v, 4096
  ret i1 %c
}
!0 = !{i16 0, i16 4096}
)ir";
		const std::string tgt_true = R"ir(
define i1 @lt4096_ranged(i16 %x) {
entry:
  ret i1 true
}
)ir";
		const std::string tgt_invented_range = R"ir(
define i1 @lt4096_ranged(i16 %x) {
entry:
  %p = alloca i16, align 2
  store i16 %x, ptr %p, align 2
  %v = load i16, ptr %p, align 2, !range !0
  %c = icmp ult i16 %v, 4096
  ret i1 %c
}
!0 = !{i16 0, i16 4096}
)ir";
		const std::string src_no_range = R"ir(
define i1 @lt4096_ranged(i16 %x) {
entry:
  %p = alloca i16, align 2
  store i16 %x, ptr %p, align 2
  %v = load i16, ptr %p, align 2
  %c = icmp ult i16 %v, 4096
  ret i1 %c
}
)ir";
		const auto ok_res = ValidateLLVMTranslation(src_range, tgt_true, strict);
		EXPECT_TRUE(ok_res.ok)
			<< (ok_res.diagnostics.empty() ? "" : ok_res.diagnostics[0].detail);
		// Without source !range, folding `v < 4096` to `true` is unsound (wrong for x >= 4096)
		// and optimizer-invented !range must be rejected!
		EXPECT_FALSE(ValidateLLVMTranslation(src_no_range, tgt_true, strict).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src_no_range, tgt_invented_range, strict).ok);

		// Per-function call-graph reachability: `!range` in `@f` does NOT allow optimizer to
		// invent `!range` in unrelated function `@g` that never calls `@f`.
		const std::string src_unrelated = R"ir(
declare void @consume(i8)
define void @g(ptr %p) {
entry:
  %v = load i8, ptr %p, align 1
  call void @consume(i8 %v)
  ret void
}
define i8 @f(i8 %x) {
entry:
  %p = alloca i8, align 1
  store i8 %x, ptr %p, align 1
  %v = load i8, ptr %p, align 1, !range !0
  ret i8 7
}
!0 = !{i8 0, i8 2}
)ir";
		const std::string tgt_unrelated_invented = R"ir(
declare void @consume(i8)
define void @g(ptr %p) {
entry:
  %v = load i8, ptr %p, align 1, !range !0
  call void @consume(i8 %v)
  ret void
}
define i8 @f(i8 %x) {
entry:
  %p = alloca i8, align 1
  store i8 %x, ptr %p, align 1
  %v = load i8, ptr %p, align 1, !range !0
  ret i8 7
}
!0 = !{i8 0, i8 2}
)ir";
		TranslationValidationOptions default_opts;
		EXPECT_FALSE(
			ValidateLLVMTranslation(src_unrelated, tgt_unrelated_invented, default_opts).ok
		);
	}
}  // namespace
