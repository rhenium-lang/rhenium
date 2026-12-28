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

		// 3. `require_formal = true` rejects functions that only get StructuralOnly audit.
		{
			const std::string mem_ir = R"ir(
define i8 @read_ptr(ptr %p) {
entry:
  %v = load i8, ptr %p
  ret i8 %v
}
)ir";
			TranslationValidationOptions relaxed;
			EXPECT_TRUE(ValidateLLVMTranslation(mem_ir, mem_ir, relaxed).ok);

			TranslationValidationOptions strict;
			strict.require_formal = true;
			EXPECT_FALSE(ValidateLLVMTranslation(mem_ir, mem_ir, strict).ok);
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
}  // namespace
