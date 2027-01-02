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
define i32 @sum_to(i32 noundef %n) {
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
define i32 @sum_to(i32 noundef %n) local_unnamed_addr {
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

	TEST(RheniumTranslationValidator, Wave2NoAliasDereferenceablePreserveMostAndBzhiValidation)
	{
		TranslationValidationOptions strict;
		strict.require_formal = true;

		// 1. BMI2 `llvm.x86.bmi.bzhi.32` formal SMT equivalence against shift-mask lowering,
		//    including LLVM 21 `undef` multi-use poison soundness!
		{
			const std::string src_noundef = R"ir(
declare i32 @llvm.x86.bmi.bzhi.32(i32, i32)
define i32 @mask32(i32 noundef %x, i32 noundef %idx) {
entry:
  %r = call i32 @llvm.x86.bmi.bzhi.32(i32 %x, i32 %idx)
  ret i32 %r
}
)ir";
			const std::string tgt_noundef_ok = R"ir(
define i32 @mask32(i32 noundef %x, i32 noundef %idx) {
entry:
  %low8 = and i32 %idx, 255
  %ge = icmp uge i32 %low8, 32
  %sh = shl i32 1, %low8
  %m = add i32 %sh, -1
  %masked = and i32 %x, %m
  %r = select i1 %ge, i32 %x, i32 %masked
  ret i32 %r
}
)ir";
			const std::string src_undef = R"ir(
declare i32 @llvm.x86.bmi.bzhi.32(i32, i32)
define i32 @mask32(i32 %x, i32 %idx) {
entry:
  %r = call i32 @llvm.x86.bmi.bzhi.32(i32 %x, i32 %idx)
  ret i32 %r
}
)ir";
			// Unclamped, unfrozen shift on potentially-`undef` `%idx`: unsound when `%x = 0`
			// because `icmp` may observe 0 while `shl` observes 32 (poison)!
			const std::string tgt_undef_unclamped = R"ir(
define i32 @mask32(i32 %x, i32 %idx) {
entry:
  %low8 = and i32 %idx, 255
  %ge = icmp uge i32 %low8, 32
  %sh = shl i32 1, %low8
  %m = add i32 %sh, -1
  %masked = and i32 %x, %m
  %r = select i1 %ge, i32 %x, i32 %masked
  ret i32 %r
}
)ir";
			// Clamped shift amount (`& 31`) on unfrozen non-`noundef` `%idx` STILL duplicates
			// `%low8` across `icmp` and `and 31`, which is unsound for `undef`-dependent indices
			// such as `(%u & 1) + 31` (`icmp` observes 31 while `& 31` observes `32 & 31 == 0`)!
			// Therefore clamped lowering MUST require `noundef` or `freeze`!
			const std::string src_undef_dep = R"ir(
declare i32 @llvm.x86.bmi.bzhi.32(i32, i32)
define i32 @mask32_dep(i32 %u) {
entry:
  %bit = and i32 %u, 1
  %idx = add i32 %bit, 31
  %r = call i32 @llvm.x86.bmi.bzhi.32(i32 1, i32 %idx)
  ret i32 %r
}
)ir";
			const std::string tgt_undef_dep_clamped = R"ir(
define i32 @mask32_dep(i32 %u) {
entry:
  %bit = and i32 %u, 1
  %idx = add i32 %bit, 31
  %low8 = and i32 %idx, 255
  %ge = icmp uge i32 %low8, 32
  %shamt = and i32 %low8, 31
  %sh = shl i32 1, %shamt
  %m = add i32 %sh, -1
  %masked = and i32 1, %m
  %r = select i1 %ge, i32 1, i32 %masked
  ret i32 %r
}
)ir";
			// Identity BZHI (`bzhi(%idx, 32)`) MUST preserve `undef` taint into downstream shift!
			const std::string tgt_undef_via_bzhi = R"ir(
declare i32 @llvm.x86.bmi.bzhi.32(i32, i32)
define i32 @mask32(i32 %x, i32 %idx) {
entry:
  %n = call i32 @llvm.x86.bmi.bzhi.32(i32 %idx, i32 32)
  %low8 = and i32 %n, 255
  %ge = icmp uge i32 %low8, 32
  %sh = shl i32 1, %low8
  %m = add i32 %sh, -1
  %masked = and i32 %x, %m
  %r = select i1 %ge, i32 %x, i32 %masked
  ret i32 %r
}
)ir";
			// Source definedness MUST NOT be weakened on an `undef`-dependent in-range shift,
			// while target introducing `xor %u, %u` shift-poison MUST be rejected!
			const std::string src_inrange_shift = R"ir(
define i32 @sh_safe(i32 %u) {
entry:
  %bit = and i32 %u, 1
  %amt = add i32 %bit, 1
  %r = shl i32 1, %amt
  ret i32 %r
}
)ir";
			const std::string tgt_xor_shift_poison = R"ir(
define i32 @sh_safe(i32 %u) {
entry:
  %bit = and i32 %u, 1
  %amt = add i32 %bit, 1
  %noise = xor i32 %u, %u
  %bad = or i32 %amt, %noise
  %r = shl i32 1, %bad
  ret i32 %r
}
)ir";
			// Freezing `%x` and `%idx` before branching/shifting preserves refinement on `undef`.
			const std::string tgt_undef_frozen = R"ir(
define i32 @mask32(i32 %x, i32 %idx) {
entry:
  %x.fr = freeze i32 %x
  %idx.fr = freeze i32 %idx
  %low8 = and i32 %idx.fr, 255
  %ge = icmp uge i32 %low8, 32
  %sh = shl i32 1, %low8
  %m = add i32 %sh, -1
  %masked = and i32 %x.fr, %m
  %r = select i1 %ge, i32 %x.fr, i32 %masked
  ret i32 %r
}
)ir";
			const std::string tgt_bad = R"ir(
define i32 @mask32(i32 noundef %x, i32 noundef %idx) {
entry:
  %low5 = and i32 %idx, 31
  %sh = shl i32 1, %low5
  %m = add i32 %sh, -1
  %r = and i32 %x, %m
  ret i32 %r
}
)ir";
			const auto ok_res = ValidateLLVMTranslation(src_noundef, tgt_noundef_ok, strict);
			EXPECT_TRUE(ok_res.ok)
				<< (ok_res.diagnostics.empty() ? "" : ok_res.diagnostics[0].detail);
			const auto frozen_res = ValidateLLVMTranslation(src_undef, tgt_undef_frozen, strict);
			EXPECT_TRUE(frozen_res.ok)
				<< (frozen_res.diagnostics.empty() ? "" : frozen_res.diagnostics[0].detail);
			EXPECT_FALSE(ValidateLLVMTranslation(src_undef, tgt_undef_unclamped, strict).ok);
			EXPECT_FALSE(
				ValidateLLVMTranslation(src_undef_dep, tgt_undef_dep_clamped, strict).ok
			);
			EXPECT_FALSE(ValidateLLVMTranslation(src_undef, tgt_undef_via_bzhi, strict).ok);
			EXPECT_FALSE(
				ValidateLLVMTranslation(src_inrange_shift, tgt_xor_shift_poison, strict).ok
			);
			EXPECT_FALSE(ValidateLLVMTranslation(src_noundef, tgt_bad, strict).ok);
		}

		// 2. B3: Source `noalias` permits dead-reload elimination across disjoint store,
		//    whereas WITHOUT source `noalias` the same transform MUST be rejected!
		{
			const std::string src_noalias = R"ir(
define i8 @hoist_ok(ptr noalias %a, ptr noalias %b) {
entry:
  %v0 = load i8, ptr %a, align 1
  store i8 7, ptr %b, align 1
  %v1 = load i8, ptr %a, align 1
  %s = add i8 %v0, %v1
  ret i8 %s
}
)ir";
			const std::string src_aliasing = R"ir(
define i8 @hoist_ok(ptr %a, ptr %b) {
entry:
  %v0 = load i8, ptr %a, align 1
  store i8 7, ptr %b, align 1
  %v1 = load i8, ptr %a, align 1
  %s = add i8 %v0, %v1
  ret i8 %s
}
)ir";
			const std::string tgt_hoisted = R"ir(
define i8 @hoist_ok(ptr noalias %a, ptr noalias %b) {
entry:
  %v0 = load i8, ptr %a, align 1
  store i8 7, ptr %b, align 1
  %s = shl i8 %v0, 1
  ret i8 %s
}
)ir";
			const std::string tgt_hoisted_no_attr = R"ir(
define i8 @hoist_ok(ptr %a, ptr %b) {
entry:
  %v0 = load i8, ptr %a, align 1
  store i8 7, ptr %b, align 1
  %s = shl i8 %v0, 1
  ret i8 %s
}
)ir";
			const auto ok_res = ValidateLLVMTranslation(src_noalias, tgt_hoisted, strict);
			EXPECT_TRUE(ok_res.ok)
				<< (ok_res.diagnostics.empty() ? "" : ok_res.diagnostics[0].detail);
			// Without source `noalias`, hoisting across store is unsound and MUST fail!
			EXPECT_FALSE(ValidateLLVMTranslation(src_aliasing, tgt_hoisted_no_attr, strict).ok);
			// Attribute-only `noalias` invention on exported function (identical body) MUST fail!
			EXPECT_FALSE(ValidateLLVMTranslation(src_aliasing, src_noalias).ok);
			// Target-side `noalias` + pointer provenance negative test: storing through `%q`
			// when `%p == %q` violates both target `noalias` and per-origin provenance!
			const std::string src_target_na = R"ir(
define void @f_na(ptr noalias noundef %p, ptr noundef %q) {
entry:
  store i8 1, ptr %p, align 1
  ret void
}
)ir";
			const std::string tgt_target_na_ub = R"ir(
define void @f_na(ptr noalias noundef %p, ptr noundef %q) {
entry:
  store i8 0, ptr %p, align 1
  %eq = icmp eq ptr %p, %q
  br i1 %eq, label %same, label %diff
same:
  store i8 1, ptr %q, align 1
  br label %done
diff:
  store i8 1, ptr %p, align 1
  br label %done
done:
  ret void
}
)ir";
			// Pointer provenance soundness: numerical equality (`%p == %q`) MUST NOT transfer
			// writable permission from `%p` to `%q` (one-past-the-end adjacent pointer UB!).
			const std::string src_prov = R"ir(
define void @f_prov(ptr noundef %p, ptr noundef %q) {
entry:
  store i8 1, ptr %p, align 1
  ret void
}
)ir";
			const std::string tgt_prov_bad = R"ir(
define void @f_prov(ptr noundef %p, ptr noundef %q) {
entry:
  store i8 0, ptr %p, align 1
  %eq = icmp eq ptr %p, %q
  br i1 %eq, label %same, label %diff
same:
  store i8 1, ptr %q, align 1
  br label %done
diff:
  store i8 1, ptr %p, align 1
  br label %done
done:
  ret void
}
)ir";
			// Positive control with preserved provenances: source `noalias` allows swapping
			// stores through `%p` and `%q` (even while dropping `noalias`), whereas without
			// source `noalias` swapping the two stores MUST be rejected.
			const std::string src_na_swap = R"ir(
define void @f_swap(ptr noalias noundef %p, ptr noalias noundef %q) {
entry:
  store i8 1, ptr %p, align 1
  store i8 2, ptr %q, align 1
  ret void
}
)ir";
			const std::string src_plain_swap = R"ir(
define void @f_swap(ptr noundef %p, ptr noundef %q) {
entry:
  store i8 1, ptr %p, align 1
  store i8 2, ptr %q, align 1
  ret void
}
)ir";
			const std::string tgt_swapped = R"ir(
define void @f_swap(ptr noundef %p, ptr noundef %q) {
entry:
  store i8 2, ptr %q, align 1
  store i8 1, ptr %p, align 1
  ret void
}
)ir";
			// Distinct stack allocation provenance: one-past pointer `%past = gep %a, 1`
			// numerically equal to adjacent stack `%b` MUST NOT authorize storing through `%past`!
			const std::string src_stk_prov = R"ir(
define i32 @f_stk() {
entry:
  %a = alloca i8, align 1
  %b = alloca i8, align 1
  store i8 1, ptr %b, align 1
  ret i32 0
}
)ir";
			const std::string tgt_stk_prov_bad = R"ir(
define i32 @f_stk() {
entry:
  %a = alloca i8, align 1
  %b = alloca i8, align 1
  %past = getelementptr i8, ptr %a, i64 1
  %eq = icmp eq ptr %past, %b
  br i1 %eq, label %same, label %diff
same:
  store i8 1, ptr %past, align 1
  ret i32 0
diff:
  store i8 1, ptr %b, align 1
  ret i32 0
}
)ir";
			EXPECT_FALSE(ValidateLLVMTranslation(src_prov, tgt_prov_bad, strict).ok);
			EXPECT_FALSE(ValidateLLVMTranslation(src_stk_prov, tgt_stk_prov_bad, strict).ok);
			EXPECT_TRUE(ValidateLLVMTranslation(src_na_swap, tgt_swapped, strict).ok);
			EXPECT_FALSE(ValidateLLVMTranslation(src_plain_swap, tgt_swapped, strict).ok);
			EXPECT_FALSE(ValidateLLVMTranslation(src_target_na, tgt_target_na_ub, strict).ok);
		}

		// 3. Exported `dereferenceable` / `dereferenceable_or_null` / `range` / `align` /
		//    `null_pointer_is_valid` strengthening MUST be rejected, AND mismatched calling
		//    conventions MUST be rejected (while `cc 14` / `preserve_mostcc` normalize)!
		{
			const std::string src_exp = R"ir(
define i32 @exp_fn(ptr dereferenceable(4) align 4 %p) {
entry:
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
)ir";
			const std::string tgt_stronger_deref = R"ir(
define i32 @exp_fn(ptr dereferenceable(8) align 4 %p) {
entry:
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
)ir";
			const std::string tgt_stronger_align = R"ir(
define i32 @exp_fn(ptr dereferenceable(4) align 8 %p) {
entry:
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
)ir";
			const std::string src_null_valid = R"ir(
define i32 @exp_nv(ptr dereferenceable(1) %p) null_pointer_is_valid {
entry:
  ret i32 0
}
)ir";
			const std::string tgt_drop_null_valid = R"ir(
define i32 @exp_nv(ptr dereferenceable(1) %p) {
entry:
  ret i32 0
}
)ir";
			const std::string src_null_deref = R"ir(
define i32 @exp_nd(ptr dereferenceable_or_null(4) %p, i32 noundef range(i32 0, 100) %x) {
entry:
  ret i32 %x
}
)ir";
			const std::string tgt_stronger_null_deref = R"ir(
define i32 @exp_nd(ptr dereferenceable_or_null(16) %p, i32 noundef range(i32 0, 100) %x) {
entry:
  ret i32 %x
}
)ir";
			const std::string tgt_stronger_range = R"ir(
define i32 @exp_nd(ptr dereferenceable_or_null(4) %p, i32 noundef range(i32 0, 10) %x) {
entry:
  ret i32 %x
}
)ir";
			const std::string src_null_valid_zero = R"ir(
define i32 @exp_nv0() null_pointer_is_valid {
entry:
  ret i32 0
}
)ir";
			const std::string src_null_valid_multiline = R"ir(
define i32 @exp_nv0()
    null_pointer_is_valid {
entry:
  ret i32 0
}
)ir";
			const std::string src_null_valid_multiline_grp = R"ir(
define i32 @exp_nv0()
    #0 {
entry:
  ret i32 0
}
attributes #0 = { null_pointer_is_valid }
)ir";
			const std::string tgt_drop_null_valid_zero = R"ir(
define i32 @exp_nv0() {
entry:
  ret i32 0
}
)ir";
			const std::string src_deref_ro = R"ir(
define void @exp_wr(ptr dereferenceable(1) %p) {
entry:
  ret void
}
)ir";
			const std::string tgt_deref_writable = R"ir(
define void @exp_wr(ptr writable dereferenceable(1) %p) {
entry:
  ret void
}
)ir";
			// Existing `writable` parameter on both sides with body change MUST fail closed
			// (inconclusive under `strict`) rather than issuing an unsupported formal proof.
			const std::string src_writable_body = R"ir(
define i32 @exp_wr_body(ptr writable dereferenceable(4) %p) {
entry:
  %a = load i32, ptr %p, align 4
  %r = add i32 %a, 0
  ret i32 %r
}
)ir";
			const std::string tgt_writable_body = R"ir(
define i32 @exp_wr_body(ptr writable dereferenceable(4) %p) {
entry:
  %a = load i32, ptr %p, align 4
  ret i32 %a
}
)ir";
			// Valid weakening positive controls:
			//  - widening `range(i32 0, 10)` -> `range(i32 0, 100)`
			//  - widening wrapping `range(i8 -5, 5)` -> `range(i8 -10, 10)`
			//  - normalizing `nonnull dereferenceable_or_null(4)` -> `nonnull dereferenceable(4)`
			const std::string src_weaken_attrs = R"ir(
define i32 @exp_wk(ptr noundef nonnull dereferenceable_or_null(4) %p, i32 noundef range(i32 0, 10) %x, i8 noundef range(i8 -5, 5) %y) {
entry:
  ret i32 %x
}
)ir";
			const std::string tgt_weaken_attrs = R"ir(
define i32 @exp_wk(ptr noundef nonnull dereferenceable(4) %p, i32 noundef range(i32 0, 100) %x, i8 noundef range(i8 -10, 10) %y) {
entry:
  ret i32 %x
}
)ir";
			const std::string tgt_tighten_wrap_range = R"ir(
define i32 @exp_wk(ptr noundef nonnull dereferenceable(4) %p, i32 noundef range(i32 0, 100) %x, i8 noundef range(i8 -3, 5) %y) {
entry:
  ret i32 %x
}
)ir";
			const std::string src_ro_memcpy = R"ir(
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define void @ro_copy(ptr noundef %dst, ptr noundef %src) {
entry:
  call void @llvm.memcpy.p0.p0.i64(ptr %dst, ptr %src, i64 1, i1 false)
  ret void
}
)ir";
			const std::string tgt_ro_writeback = R"ir(
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define void @ro_copy(ptr noundef %dst, ptr noundef %src) {
entry:
  call void @llvm.memcpy.p0.p0.i64(ptr %dst, ptr %src, i64 1, i1 false)
  call void @llvm.memcpy.p0.p0.i64(ptr %src, ptr %dst, i64 1, i1 false)
  ret void
}
)ir";
			EXPECT_FALSE(ValidateLLVMTranslation(src_exp, tgt_stronger_deref).ok);
			EXPECT_FALSE(ValidateLLVMTranslation(src_exp, tgt_stronger_align).ok);
			EXPECT_FALSE(ValidateLLVMTranslation(src_null_valid, tgt_drop_null_valid).ok);
			EXPECT_FALSE(ValidateLLVMTranslation(src_null_valid_zero, tgt_drop_null_valid_zero).ok);
			EXPECT_FALSE(
				ValidateLLVMTranslation(src_null_valid_multiline, tgt_drop_null_valid_zero).ok
			);
			EXPECT_FALSE(
				ValidateLLVMTranslation(src_null_valid_multiline_grp, tgt_drop_null_valid_zero).ok
			);
			EXPECT_FALSE(ValidateLLVMTranslation(src_deref_ro, tgt_deref_writable).ok);
			EXPECT_FALSE(
				ValidateLLVMTranslation(src_writable_body, tgt_writable_body, strict).ok
			);
			EXPECT_TRUE(ValidateLLVMTranslation(src_weaken_attrs, tgt_weaken_attrs).ok);
			EXPECT_FALSE(ValidateLLVMTranslation(src_weaken_attrs, tgt_tighten_wrap_range).ok);
			EXPECT_FALSE(ValidateLLVMTranslation(src_ro_memcpy, tgt_ro_writeback, strict).ok);
			EXPECT_FALSE(ValidateLLVMTranslation(src_null_deref, tgt_stronger_null_deref).ok);
			EXPECT_FALSE(ValidateLLVMTranslation(src_null_deref, tgt_stronger_range).ok);

			const std::string cc_ok = R"ir(
define internal preserve_mostcc i32 @cold_h(i32 %x) {
entry:
  ret i32 %x
}
define i32 @caller(i32 %x) {
entry:
  %r = call preserve_mostcc i32 @cold_h(i32 %x)
  ret i32 %r
}
)ir";
			const std::string cc_num_ok = R"ir(
define internal preserve_mostcc i32 @cold_h(i32 %x) {
entry:
  ret i32 %x
}
define i32 @caller(i32 %x) {
entry:
  %r = call cc 14 i32 @cold_h(i32 %x)
  ret i32 %r
}
)ir";
			const std::string cc_mismatch = R"ir(
define internal preserve_mostcc i32 @cold_h(i32 %x) {
entry:
  ret i32 %x
}
define i32 @caller(i32 %x) {
entry:
  %r = call i32 @cold_h(i32 %x)
  ret i32 %r
}
)ir";
			EXPECT_TRUE(ValidateLLVMTranslation(cc_ok, cc_ok).ok);
			EXPECT_TRUE(ValidateLLVMTranslation(cc_ok, cc_num_ok).ok);
			EXPECT_FALSE(ValidateLLVMTranslation(cc_ok, cc_mismatch).ok);

			// Calling convention normalization: omitted default vs explicit `ccc` / `cc 0`,
			// and `preserve_nonecc` vs `cc 21`.
			const std::string cc_default_src = "define i32 @cc_def(i32 noundef %x) {\nentry:\n  ret i32 %x\n}\n";
			const std::string cc_ccc_tgt     = "define ccc i32 @cc_def(i32 noundef %x) {\nentry:\n  ret i32 %x\n}\n";
			const std::string cc_0_tgt       = "define cc 0 i32 @cc_def(i32 noundef %x) {\nentry:\n  ret i32 %x\n}\n";
			const std::string cc_pnone_src   = "define preserve_nonecc i32 @cc_pn(i32 noundef %x) {\nentry:\n  ret i32 %x\n}\n";
			const std::string cc_21_tgt      = "define cc 21 i32 @cc_pn(i32 noundef %x) {\nentry:\n  ret i32 %x\n}\n";
			EXPECT_EQ(ValidateLLVMTranslation(cc_default_src, cc_ccc_tgt, strict).formally_verified, 1u);
			EXPECT_EQ(ValidateLLVMTranslation(cc_default_src, cc_0_tgt, strict).formally_verified, 1u);
			EXPECT_EQ(ValidateLLVMTranslation(cc_pnone_src, cc_21_tgt, strict).formally_verified, 1u);

			// Multiline header with aggregate return type `{ i32, i32 }` MUST still join
			// continuation lines to pick up `null_pointer_is_valid`.
			const std::string agg_ret_nv = R"ir(
define { i32, i32 } @pair()
    null_pointer_is_valid {
entry:
  ret { i32, i32 } zeroinitializer
}
)ir";
			const std::string agg_ret_drop = R"ir(
define { i32, i32 } @pair() {
entry:
  ret { i32, i32 } zeroinitializer
}
)ir";
			EXPECT_FALSE(ValidateLLVMTranslation(agg_ret_nv, agg_ret_drop).ok);
		}
	}

	TEST(RheniumTranslationValidator, Wave2UndefFreezePhiBranchMemoryAndProvenanceHardening)
	{
		TranslationValidationOptions strict;
		strict.require_formal       = true;
		strict.require_exact_formal = true;

		// 1. LLVM 21 partial-`undef`, independent `freeze`, parallel `phi`, pointer-derived
		//    `undef`, `br`/`switch` on `undef`, `undef` memory, pointer-store provenance, and
		//    formal timeout fallback suppression regressions.
		{
			// (a) Partial-`undef` argument (`%x = and i8 undef, 1`): `shl 0, %x` -> `xor %x, %x`
			//     MUST be rejected (no unrestricted all-ones poison witness!).
			const std::string src_partial_undef = R"ir(
define i8 @p_undef(i8 %x) {
entry:
  %r = shl i8 0, %x
  ret i8 %r
}
)ir";
			const std::string tgt_partial_undef_xor = R"ir(
define i8 @p_undef(i8 %x) {
entry:
  %r = xor i8 %x, %x
  ret i8 %r
}
)ir";
			EXPECT_FALSE(ValidateLLVMTranslation(src_partial_undef, tgt_partial_undef_xor, strict).ok);

			// (b) Two independent `freeze` instructions -> `xor` MUST be rejected, whereas
			//     ONE `freeze` used twice -> `xor` MUST be formally proved!
			const std::string src_and0 = R"ir(
define i8 @fr_test(i8 %x) {
entry:
  %r = and i8 %x, 0
  ret i8 %r
}
)ir";
			const std::string tgt_two_freezes = R"ir(
define i8 @fr_test(i8 %x) {
entry:
  %a = freeze i8 %x
  %b = freeze i8 %x
  %r = xor i8 %a, %b
  ret i8 %r
}
)ir";
			const std::string tgt_one_freeze = R"ir(
define i8 @fr_test(i8 %x) {
entry:
  %a = freeze i8 %x
  %r = xor i8 %a, %a
  ret i8 %r
}
)ir";
			EXPECT_FALSE(ValidateLLVMTranslation(src_and0, tgt_two_freezes, strict).ok);
			const auto one_fr_res = ValidateLLVMTranslation(src_and0, tgt_one_freeze, strict);
			EXPECT_TRUE(one_fr_res.ok)
				<< (one_fr_res.diagnostics.empty() ? "" : one_fr_res.diagnostics[0].detail);
			EXPECT_EQ(one_fr_res.formally_verified, 1u);

			// (c) Parallel PHIs on the same incoming edge consuming the same `undef` param
			//     MUST NOT share a leaf cursor and MUST be rejected!
			const std::string src_par_phi = R"ir(
define i8 @par_phi(i1 noundef %c, i8 %x) {
entry:
  %r = and i8 %x, 0
  ret i8 %r
}
)ir";
			const std::string tgt_par_phi = R"ir(
define i8 @par_phi(i1 noundef %c, i8 %x) {
entry:
  br i1 %c, label %left, label %right
left:
  br label %join
right:
  br label %join
join:
  %a = phi i8 [ %x, %left ], [ 0, %right ]
  %b = phi i8 [ %x, %left ], [ 0, %right ]
  %r = xor i8 %a, %b
  ret i8 %r
}
)ir";
			EXPECT_FALSE(ValidateLLVMTranslation(src_par_phi, tgt_par_phi, strict).ok);

			// (d) Two pointer comparisons reconverging via integer `xor` MUST be rejected!
			const std::string src_ptr_cmp = R"ir(
define i1 @ptr_reconv(ptr %p) {
entry:
  %c = icmp eq ptr %p, null
  %r = and i1 %c, false
  ret i1 %r
}
)ir";
			const std::string tgt_ptr_cmp_xor = R"ir(
define i1 @ptr_reconv(ptr %p) {
entry:
  %a = icmp eq ptr %p, null
  %b = icmp eq ptr %p, null
  %r = xor i1 %a, %b
  ret i1 %r
}
)ir";
			EXPECT_FALSE(ValidateLLVMTranslation(src_ptr_cmp, tgt_ptr_cmp_xor, strict).ok);

			// (e) Newly introduced branch on `undef` (`br (and %x, false)` -> `br %x`) MUST be rejected!
			const std::string src_br_false = R"ir(
define i8 @br_undef(i1 %x) {
entry:
  %c = and i1 %x, false
  br i1 %c, label %a, label %b
a:
  ret i8 0
b:
  ret i8 0
}
)ir";
			const std::string tgt_br_undef = R"ir(
define i8 @br_undef(i1 %x) {
entry:
  br i1 %x, label %a, label %b
a:
  ret i8 0
b:
  ret i8 0
}
)ir";
			EXPECT_FALSE(ValidateLLVMTranslation(src_br_false, tgt_br_undef, strict).ok);

			// (f) Loaded byte memory may contain `undef` (distinct from `poison` and concrete):
			//     `and %v, 0` -> `xor %v, %v` MUST be rejected, and uninitialized stack alloca
			//     `and %v, 0` -> `ret 42` MUST be rejected!
			const std::string src_load_and0 = R"ir(
define i8 @load_undef(ptr noundef %p) {
entry:
  %v = load i8, ptr %p, align 1
  %r = and i8 %v, 0
  ret i8 %r
}
)ir";
			const std::string tgt_load_xor = R"ir(
define i8 @load_undef(ptr noundef %p) {
entry:
  %v = load i8, ptr %p, align 1
  %r = xor i8 %v, %v
  ret i8 %r
}
)ir";
			const std::string src_stk_and0 = R"ir(
define i8 @stk_uninit() {
entry:
  %p = alloca i8, align 1
  %q = getelementptr i8, ptr %p, i64 0
  %v = load i8, ptr %q, align 1
  %r = and i8 %v, 0
  ret i8 %r
}
)ir";
			const std::string tgt_stk_42 = R"ir(
define i8 @stk_uninit() {
entry:
  ret i8 42
}
)ir";
			EXPECT_FALSE(ValidateLLVMTranslation(src_load_and0, tgt_load_xor, strict).ok);
			EXPECT_FALSE(ValidateLLVMTranslation(src_stk_and0, tgt_stk_42, strict).ok);

			// (g) Caller-visible `store ptr` provenance substitution MUST NOT be formally certified!
			const std::string src_store_ptr = R"ir(
define void @store_prov(ptr noundef %out, ptr noundef %p, ptr noundef %q) {
entry:
  store ptr %p, ptr %out, align 8
  ret void
}
)ir";
			const std::string tgt_store_ptr_sub = R"ir(
define void @store_prov(ptr noundef %out, ptr noundef %p, ptr noundef %q) {
entry:
  %eq = icmp eq ptr %p, %q
  %v = select i1 %eq, ptr %q, ptr %p
  store ptr %v, ptr %out, align 8
  ret void
}
)ir";
			const auto sp_res = ValidateLLVMTranslation(src_store_ptr, tgt_store_ptr_sub, strict);
			EXPECT_FALSE(sp_res.ok);
			EXPECT_EQ(sp_res.formally_verified, 0u);

			// (h) Formal timeout before Pass 2 with unresolved `undef` dependence MUST NOT
			//     fall through to concrete differential acceptance!
			{
				TranslationValidationOptions timeout_default;
				timeout_default.smt_rlimit = 1;
				const auto td_res =
					ValidateLLVMTranslation(src_partial_undef, tgt_partial_undef_xor, timeout_default);
				EXPECT_EQ(td_res.differentially_verified, 0u);
				EXPECT_EQ(td_res.formally_verified, 0u);

				TranslationValidationOptions timeout_req_formal;
				timeout_req_formal.require_formal = true;
				timeout_req_formal.smt_rlimit     = 1;
				EXPECT_FALSE(
					ValidateLLVMTranslation(
						src_partial_undef, tgt_partial_undef_xor, timeout_req_formal
					)
						.ok
				);
			}

			// (i) Source `noundef range(i8 0, 10)` enables comparison folding `x < 10 -> true`!
			const std::string src_param_rng = R"ir(
define i1 @rng_fold(i8 noundef range(i8 0, 10) %x) {
entry:
  %r = icmp ult i8 %x, 10
  ret i1 %r
}
)ir";
			const std::string tgt_param_rng = R"ir(
define i1 @rng_fold(i8 noundef range(i8 0, 10) %x) {
entry:
  ret i1 true
}
)ir";
			const auto rng_res = ValidateLLVMTranslation(src_param_rng, tgt_param_rng, strict);
			EXPECT_TRUE(rng_res.ok)
				<< (rng_res.diagnostics.empty() ? "" : rng_res.diagnostics[0].detail);
			EXPECT_EQ(rng_res.formally_verified, 1u);

			// (j) Source `dereferenceable(1)` enables safe speculative byte load (NOT store)!
			const std::string src_deref_spec = R"ir(
define i8 @deref_spec(ptr noundef dereferenceable(1) %p) {
entry:
  ret i8 0
}
)ir";
			const std::string tgt_deref_spec_load = R"ir(
define i8 @deref_spec(ptr noundef dereferenceable(1) %p) {
entry:
  %v = load i8, ptr %p, align 1
  ret i8 0
}
)ir";
			const std::string tgt_deref_spec_store = R"ir(
define i8 @deref_spec(ptr noundef dereferenceable(1) %p) {
entry:
  store i8 0, ptr %p, align 1
  ret i8 0
}
)ir";
			const auto dspec_res =
				ValidateLLVMTranslation(src_deref_spec, tgt_deref_spec_load, strict);
			EXPECT_TRUE(dspec_res.ok)
				<< (dspec_res.diagnostics.empty() ? "" : dspec_res.diagnostics[0].detail);
			EXPECT_EQ(dspec_res.formally_verified, 1u);
			EXPECT_FALSE(
				ValidateLLVMTranslation(src_deref_spec, tgt_deref_spec_store, strict).ok
			);

			// (k) Absent alignment normalized to `align 1` MUST be accepted (NOT strengthening)!
			const std::string src_align0 = R"ir(
define i8 @al1_ok(ptr noundef %p) {
entry:
  ret i8 0
}
)ir";
			const std::string tgt_align1 = R"ir(
define i8 @al1_ok(ptr noundef align 1 %p) {
entry:
  ret i8 0
}
)ir";
			const auto al1_res = ValidateLLVMTranslation(src_align0, tgt_align1, strict);
			EXPECT_TRUE(al1_res.ok)
				<< (al1_res.diagnostics.empty() ? "" : al1_res.diagnostics[0].detail);
			EXPECT_EQ(al1_res.formally_verified, 1u);
		}
	}

	TEST(RheniumTranslationValidator, Wave2BranchOverlapMemoryTaintPromotedOriginAndLargeDeref)
	{
		TranslationValidationOptions strict;
		strict.require_formal       = true;
		strict.require_exact_formal = true;

		// 1. Target branch whose condition expression has internal `undef` overlap
		//    (`%c = xor i1 %x, %x; br i1 %c`) MUST be rejected even when both arms return 0!
		{
			const std::string src = R"ir(
define i8 @br_xor_ov(i1 %x) {
entry:
  %c = and i1 %x, false
  br i1 %c, label %a, label %b
a:
  ret i8 0
b:
  ret i8 0
}
)ir";
			const std::string tgt_bad = R"ir(
define i8 @br_xor_ov(i1 %x) {
entry:
  %c = xor i1 %x, %x
  br i1 %c, label %a, label %b
a:
  ret i8 0
b:
  ret i8 0
}
)ir";
			EXPECT_FALSE(ValidateLLVMTranslation(src, tgt_bad, strict).ok);
		}

		// 2. Caller-visible memory store->load MUST preserve stored parameter `undef` taint!
		{
			const std::string src = R"ir(
define i8 @mem_param_taint(ptr noundef %p, i8 %x) {
entry:
  store i8 %x, ptr %p, align 1
  %r = and i8 %x, 0
  ret i8 %r
}
)ir";
			const std::string tgt_bad = R"ir(
define i8 @mem_param_taint(ptr noundef %p, i8 %x) {
entry:
  store i8 %x, ptr %p, align 1
  %v = load i8, ptr %p, align 1
  %r = xor i8 %v, %x
  ret i8 %r
}
)ir";
			EXPECT_FALSE(ValidateLLVMTranslation(src, tgt_bad, strict).ok);
		}

		// 3. Promoted pointer slot merging distinct formal origins across CFG edges MUST
		//    clear `ptr_origin` to mixed (-1) rather than inheriting edge 0's origin!
		{
			const std::string src = R"ir(
define void @promo_ptr_merge(i1 noundef %c, ptr noundef %p, ptr noundef %q) {
entry:
  store i8 1, ptr %p, align 1
  ret void
}
)ir";
			const std::string tgt_bad = R"ir(
define void @promo_ptr_merge(i1 noundef %c, ptr noundef %p, ptr noundef %q) {
entry:
  %slot = alloca ptr, align 8
  %eq = icmp eq ptr %p, %q
  br i1 %eq, label %use_q, label %use_p
use_p:
  store ptr %p, ptr %slot, align 8
  br label %join
use_q:
  store ptr %q, ptr %slot, align 8
  br label %join
join:
  %ptr = load ptr, ptr %slot, align 8
  store i8 1, ptr %ptr, align 1
  ret void
}
)ir";
			EXPECT_FALSE(ValidateLLVMTranslation(src, tgt_bad, strict).ok);
		}

		// 4. Syntactic reflexivity MUST refuse module metadata (`!align !0`) whose
		//    definition differs between source and target modules!
		{
			const std::string src_md = R"ir(
define i8 @md_align(ptr noundef %p) {
entry:
  %v = load ptr, ptr %p, align 8, !align !0
  ret i8 0
}
!0 = !{i64 1}
)ir";
			const std::string tgt_md = R"ir(
define i8 @md_align(ptr noundef %p) {
entry:
  %v = load ptr, ptr %p, align 8, !align !0
  ret i8 0
}
!0 = !{i64 8}
)ir";
			const auto md_res = ValidateLLVMTranslation(src_md, tgt_md, strict);
			EXPECT_FALSE(md_res.ok);
			EXPECT_EQ(md_res.formally_verified, 0u);
		}

		// 5. Single `freeze` of a loaded byte used twice MUST NOT spuriously overlap itself!
		{
			const std::string src = R"ir(
define i8 @freeze_mem_once(ptr noundef %p) {
entry:
  %v = load i8, ptr %p, align 1
  %r = and i8 %v, 0
  ret i8 %r
}
)ir";
			const std::string tgt_ok = R"ir(
define i8 @freeze_mem_once(ptr noundef %p) {
entry:
  %v = load i8, ptr %p, align 1
  %f = freeze i8 %v
  %r = xor i8 %f, %f
  ret i8 %r
}
)ir";
			const auto fr_mem_res = ValidateLLVMTranslation(src, tgt_ok, strict);
			EXPECT_TRUE(fr_mem_res.ok)
				<< (fr_mem_res.diagnostics.empty() ? "" : fr_mem_res.diagnostics[0].detail);
			EXPECT_EQ(fr_mem_res.formally_verified, 1u);
		}

		// 6. Constant target `switch` selector (`and %x, 0` and `(and %x, 0) | 7`) MUST be
		//    formally proved, while a non-constant `switch` on `undef` MUST be rejected!
		{
			const std::string src_sw = R"ir(
define i8 @sw_const(i8 %x) {
entry:
  %z = and i8 %x, 0
  %eq = icmp eq i8 %z, 0
  br i1 %eq, label %ok, label %bad
ok:
  ret i8 0
bad:
  ret i8 1
}
)ir";
			const std::string tgt_sw_zero = R"ir(
define i8 @sw_const(i8 %x) {
entry:
  %v = and i8 %x, 0
  switch i8 %v, label %d [
    i8 0, label %z
  ]
z:
  ret i8 0
d:
  ret i8 1
}
)ir";
			const std::string tgt_sw_seven = R"ir(
define i8 @sw_const(i8 %x) {
entry:
  %z0 = and i8 %x, 0
  %v = or i8 %z0, 7
  switch i8 %v, label %d [
    i8 1, label %one
  ]
one:
  ret i8 1
d:
  ret i8 0
}
)ir";
			const std::string tgt_sw_bad = R"ir(
define i8 @sw_const(i8 %x) {
entry:
  switch i8 %x, label %d [
    i8 0, label %d
  ]
d:
  ret i8 0
}
)ir";
			const auto sw0_res = ValidateLLVMTranslation(src_sw, tgt_sw_zero, strict);
			EXPECT_TRUE(sw0_res.ok)
				<< (sw0_res.diagnostics.empty() ? "" : sw0_res.diagnostics[0].detail);
			EXPECT_EQ(sw0_res.formally_verified, 1u);
			const auto sw7_res = ValidateLLVMTranslation(src_sw, tgt_sw_seven, strict);
			EXPECT_TRUE(sw7_res.ok)
				<< (sw7_res.diagnostics.empty() ? "" : sw7_res.diagnostics[0].detail);
			EXPECT_EQ(sw7_res.formally_verified, 1u);
			EXPECT_FALSE(ValidateLLVMTranslation(src_sw, tgt_sw_bad, strict).ok);
		}

		// 7. Large `dereferenceable(65)` MUST symbolically prove a speculative byte load at
		//    offset 64 (no 64-byte truncation!) while rejecting an out-of-range load at offset 65!
		{
			const std::string src_d65 = R"ir(
define i8 @deref65(ptr noundef dereferenceable(65) %p) {
entry:
  ret i8 0
}
)ir";
			const std::string tgt_d65_off64 = R"ir(
define i8 @deref65(ptr noundef dereferenceable(65) %p) {
entry:
  %q = getelementptr inbounds i8, ptr %p, i64 64
  %v = load i8, ptr %q, align 1
  ret i8 0
}
)ir";
			const std::string tgt_d65_off65 = R"ir(
define i8 @deref65(ptr noundef dereferenceable(65) %p) {
entry:
  %q = getelementptr inbounds i8, ptr %p, i64 65
  %v = load i8, ptr %q, align 1
  ret i8 0
}
)ir";
			const auto d64_res = ValidateLLVMTranslation(src_d65, tgt_d65_off64, strict);
			EXPECT_TRUE(d64_res.ok)
				<< (d64_res.diagnostics.empty() ? "" : d64_res.diagnostics[0].detail);
			EXPECT_EQ(d64_res.formally_verified, 1u);
			EXPECT_FALSE(ValidateLLVMTranslation(src_d65, tgt_d65_off65, strict).ok);
		}

		// 8. Source returning an uninitialized stack byte refined to a constant MUST NOT
		//    emit a spurious counterexample under default validation!
		{
			const std::string src_uninit_ret = R"ir(
define i8 @ret_uninit() {
entry:
  %p = alloca i8, align 1
  %q = getelementptr i8, ptr %p, i64 0
  %v = load i8, ptr %q, align 1
  ret i8 %v
}
)ir";
			const std::string tgt_ret0 = R"ir(
define i8 @ret_uninit() {
entry:
  ret i8 0
}
)ir";
			const auto uret_res = ValidateLLVMTranslation(src_uninit_ret, tgt_ret0);
			EXPECT_TRUE(uret_res.ok)
				<< (uret_res.diagnostics.empty() ? "" : uret_res.diagnostics[0].detail);
			EXPECT_EQ(uret_res.formally_verified, 0u);
		}
	}

	TEST(RheniumTranslationValidator, Wave2PromotedStoreUndefMultiUseRejected)
	{
		TranslationValidationOptions strict;
		strict.require_formal       = true;
		strict.require_exact_formal = true;

		const std::string src = R"ir(
define i8 @promo_undef(i8 %x) {
entry:
  %r = and i8 %x, 0
  ret i8 %r
}
)ir";
		const std::string tgt_two_slots = R"ir(
define i8 @promo_undef(i8 %x) {
entry:
  %a = alloca i8, align 1
  %b = alloca i8, align 1
  %v = and i8 %x, 1
  store i8 %v, ptr %a, align 1
  store i8 %v, ptr %b, align 1
  %u = load i8, ptr %a, align 1
  %w = load i8, ptr %b, align 1
  %r = xor i8 %u, %w
  ret i8 %r
}
)ir";
		const std::string tgt_one_slot_two_loads = R"ir(
define i8 @promo_undef(i8 %x) {
entry:
  %a = alloca i8, align 1
  %v = and i8 %x, 1
  store i8 %v, ptr %a, align 1
  %u = load i8, ptr %a, align 1
  %w = load i8, ptr %a, align 1
  %r = xor i8 %u, %w
  ret i8 %r
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src, tgt_two_slots, strict).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src, tgt_one_slot_two_loads, strict).ok);
	}

	TEST(RheniumTranslationValidator, Wave2ByteMemoryLoadAddressDataOverlapRejected)
	{
		TranslationValidationOptions strict;
		strict.require_formal       = true;
		strict.require_exact_formal = true;

		const std::string src = R"ir(
define i8 @addr_data_ov(ptr noundef dereferenceable(2) %p, i1 %x) {
entry:
  %z = zext i1 %x to i8
  store i8 %z, ptr %p, align 1
  %p1 = getelementptr i8, ptr %p, i64 1
  store i8 0, ptr %p1, align 1
  %c = and i1 %x, false
  br i1 %c, label %a, label %b
a:
  ret i8 0
b:
  ret i8 0
}
)ir";
		const std::string tgt_bad = R"ir(
define i8 @addr_data_ov(ptr noundef dereferenceable(2) %p, i1 %x) {
entry:
  %z = zext i1 %x to i8
  store i8 %z, ptr %p, align 1
  %p1 = getelementptr i8, ptr %p, i64 1
  store i8 0, ptr %p1, align 1
  %idx = zext i1 %x to i64
  %q = getelementptr i8, ptr %p, i64 %idx
  %v = load i8, ptr %q, align 1
  ret i8 %v
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src, tgt_bad, strict).ok);
	}

	TEST(RheniumTranslationValidator, Wave2NullPointerIsValidAccessValidity)
	{
		TranslationValidationOptions strict;
		strict.require_formal       = true;
		strict.require_exact_formal = true;

		const std::string src = R"ir(
define i1 @nv_load_null(ptr noundef %p) null_pointer_is_valid {
entry:
  %v = load i8, ptr %p, align 1
  %c = icmp eq ptr %p, null
  ret i1 %c
}
)ir";
		const std::string tgt_bad = R"ir(
define i1 @nv_load_null(ptr noundef %p) null_pointer_is_valid {
entry:
  %v = load i8, ptr %p, align 1
  ret i1 false
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src, tgt_bad, strict).ok);
	}

	TEST(RheniumTranslationValidator, Wave2ReflexivityRejectsNamedTypeInByvalAttr)
	{
		TranslationValidationOptions strict;
		strict.require_formal       = true;
		strict.require_exact_formal = true;

		const std::string src = R"ir(
%T = type { i8 }
define void @byval_t(ptr byval(%T) %p) {
entry:
  ret void
}
)ir";
		const std::string tgt = R"ir(
%T = type { i64, i64 }
define void @byval_t(ptr byval(%T) %p) {
entry:
  ret void
}
)ir";
		const auto res = ValidateLLVMTranslation(src, tgt, strict);
		EXPECT_FALSE(res.ok);
		EXPECT_EQ(res.formally_verified, 0u);
	}

	TEST(RheniumTranslationValidator, Wave2InitializedStackReadPreservesCounterexample)
	{
		const std::string src = R"ir(
define i8 @stk_init_ok() {
entry:
  %p = alloca i8, align 1
  %q = getelementptr i8, ptr %p, i64 0
  store i8 7, ptr %q, align 1
  %v = load i8, ptr %q, align 1
  ret i8 %v
}
)ir";
		const std::string tgt_bad = R"ir(
define i8 @stk_init_ok() {
entry:
  ret i8 8
}
)ir";
		// Default mode (not just `strict`) MUST catch the genuine mismatch 7 != 8!
		const auto res = ValidateLLVMTranslation(src, tgt_bad);
		EXPECT_FALSE(res.ok);
	}

	TEST(RheniumTranslationValidator, Wave2LocalStackDisjointFromDereferenceableInterval)
	{
		TranslationValidationOptions strict;
		strict.require_formal       = true;
		strict.require_exact_formal = true;

		const std::string src = R"ir(
define void @stk_disj_deref(ptr noundef dereferenceable(8) %p) {
entry:
  store i8 1, ptr %p, align 1
  ret void
}
)ir";
		const std::string tgt = R"ir(
define void @stk_disj_deref(ptr noundef dereferenceable(8) %p) {
entry:
  %tmp = alloca i8, align 1
  %q = getelementptr i8, ptr %tmp, i64 0
  store i8 9, ptr %q, align 1
  store i8 1, ptr %p, align 1
  ret void
}
)ir";
		const auto res = ValidateLLVMTranslation(src, tgt, strict);
		EXPECT_TRUE(res.ok)
			<< (res.diagnostics.empty() ? "" : res.diagnostics[0].detail);
		EXPECT_EQ(res.formally_verified, 1u);
	}

	TEST(RheniumTranslationValidator, Wave2RequireFormalAndFixedPointBudgetSuppression)
	{
		// 1. `require_formal = true` (even without `undef` hazards!) MUST reject a cyclic
		//    function rather than falling back to Layer 3 concrete differential execution.
		{
			const std::string loop_src = R"ir(
define i32 @noundef_loop(i32 noundef %n) {
entry:
  br label %hdr
hdr:
  %i = phi i32 [ 0, %entry ], [ %next, %hdr ]
  %next = add i32 %i, 1
  %done = icmp uge i32 %i, %n
  br i1 %done, label %exit, label %hdr
exit:
  ret i32 %i
}
)ir";
			const std::string loop_tgt = R"ir(
define i32 @noundef_loop(i32 noundef %n) {
entry:
  ret i32 %n
}
)ir";
			TranslationValidationOptions req_formal;
			req_formal.require_formal = true;
			const auto rf_res = ValidateLLVMTranslation(loop_src, loop_tgt, req_formal);
			EXPECT_FALSE(rf_res.ok);
			EXPECT_EQ(rf_res.differentially_verified, 0u);
		}

		// 2. Reverse-ordered >260-step SINGLE-USE dependency chain exceeding the fixed-point
		//    iteration budget in `TargetHasPotentialUndefHazard` MUST fail closed (no Layer 3
		//    fallback under formal timeout) solely due to budget exhaustion, while a short
		//    reverse-ordered single-use chain converges cleanly and proves formally.
		{
			std::ostringstream ssrc;
			std::ostringstream stgt;
			ssrc << "define i8 @deep_rev_single(i8 %x) {\nentry:\n  %r = add i8 %x, 0\n  ret i8 %r\n}\n";
			stgt << "define i8 @deep_rev_single(i8 %x) {\nentry:\n  br label %b0\n";
			stgt << "b260:\n  %r = add i8 %v259, 0\n  ret i8 %r\n";
			for (int k = 259; k >= 1; --k)
				stgt << "b" << k << ":\n  %v" << k << " = add i8 %v" << (k - 1)
				     << ", 0\n  br label %b" << (k + 1) << "\n";
			stgt << "b0:\n  %v0 = add i8 %x, 0\n  br label %b1\n}\n";
			TranslationValidationOptions timeout_opts;
			timeout_opts.smt_rlimit = 1;
			const auto res = ValidateLLVMTranslation(ssrc.str(), stgt.str(), timeout_opts);
			EXPECT_EQ(res.differentially_verified, 0u);
			EXPECT_EQ(res.formally_verified, 0u);

			// In-budget reverse-ordered single-use chain (70 blocks: exceeds Layer 2's 64-block
			// formal limit, converges well within the 256-iteration hazard budget, and accepts
			// via Layer 3 concrete differential fallback under the same timeout options!).
			std::ostringstream mid_tgt;
			mid_tgt << "define i8 @deep_rev_single(i8 %x) {\nentry:\n  br label %b0\n";
			mid_tgt << "b70:\n  %r = add i8 %v69, 0\n  ret i8 %r\n";
			for (int k = 69; k >= 1; --k)
				mid_tgt << "b" << k << ":\n  %v" << k << " = add i8 %v" << (k - 1)
				        << ", 0\n  br label %b" << (k + 1) << "\n";
			mid_tgt << "b0:\n  %v0 = add i8 %x, 0\n  br label %b1\n}\n";
			const auto mid_res = ValidateLLVMTranslation(ssrc.str(), mid_tgt.str(), timeout_opts);
			EXPECT_TRUE(mid_res.ok)
				<< (mid_res.diagnostics.empty() ? "" : mid_res.diagnostics[0].detail);
			EXPECT_EQ(mid_res.differentially_verified, 1u);

			// Short reverse-ordered single-use chain (10 blocks): also proves formally under strict.
			std::ostringstream short_tgt;
			short_tgt << "define i8 @deep_rev_single(i8 %x) {\nentry:\n  br label %b0\n";
			short_tgt << "b10:\n  %r = add i8 %v9, 0\n  ret i8 %r\n";
			for (int k = 9; k >= 1; --k)
				short_tgt << "b" << k << ":\n  %v" << k << " = add i8 %v" << (k - 1)
				          << ", 0\n  br label %b" << (k + 1) << "\n";
			short_tgt << "b0:\n  %v0 = add i8 %x, 0\n  br label %b1\n}\n";
			TranslationValidationOptions strict;
			strict.require_formal       = true;
			strict.require_exact_formal = true;
			const auto short_res = ValidateLLVMTranslation(ssrc.str(), short_tgt.str(), strict);
			EXPECT_TRUE(short_res.ok)
				<< (short_res.diagnostics.empty() ? "" : short_res.diagnostics[0].detail);
			EXPECT_EQ(short_res.formally_verified, 1u);

			// Literal `undef` operand in target suppresses Layer 3 fallback directly.
			const std::string src_lit_u = "define i8 @lit_u(i8 noundef %x) {\nentry:\n  ret i8 0\n}\n";
			const std::string tgt_lit_u =
				"define i8 @lit_u(i8 noundef %x) {\nentry:\n  %r = and i8 undef, 0\n  ret i8 %r\n}\n";
			const auto lit_u_res = ValidateLLVMTranslation(src_lit_u, tgt_lit_u);
			EXPECT_EQ(lit_u_res.differentially_verified, 0u);
			EXPECT_EQ(lit_u_res.formally_verified, 0u);
		}
	}

	TEST(RheniumTranslationValidator, Wave2PromotedSlotMergeUndefRejected)
	{
		TranslationValidationOptions strict;
		strict.require_formal       = true;
		strict.require_exact_formal = true;

		const std::string src = R"ir(
define i8 @promo_merge_undef(i1 noundef %c, i8 %x) {
entry:
  %r = and i8 %x, 0
  ret i8 %r
}
)ir";
		const std::string tgt_bad = R"ir(
define i8 @promo_merge_undef(i1 noundef %c, i8 %x) {
entry:
  %a = alloca i8, align 1
  %b = alloca i8, align 1
  br i1 %c, label %left, label %right
left:
  store i8 %x, ptr %a, align 1
  store i8 %x, ptr %b, align 1
  br label %join
right:
  store i8 0, ptr %a, align 1
  store i8 0, ptr %b, align 1
  br label %join
join:
  %u = load i8, ptr %a, align 1
  %v = load i8, ptr %b, align 1
  %r = xor i8 %u, %v
  ret i8 %r
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src, tgt_bad, strict).ok);

		// Promoted-slot merge competing with explicit PHI leaf consumption on the same edge:
		// PHI consumes `u0`, promoted-slot merge must materialize `u1` (`u0 ^ u1 != 0`).
		const std::string tgt_phi_vs_promo = R"ir(
define i8 @promo_merge_undef(i1 noundef %c, i8 %x) {
entry:
  %a = alloca i8, align 1
  br i1 %c, label %left, label %right
left:
  store i8 %x, ptr %a, align 1
  %w = load i8, ptr %a, align 1
  br label %join
right:
  store i8 0, ptr %a, align 1
  br label %join
join:
  %p = phi i8 [ %w, %left ], [ 0, %right ]
  %u = load i8, ptr %a, align 1
  %r = xor i8 %p, %u
  ret i8 %r
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src, tgt_phi_vs_promo, strict).ok);

		// Promoted loads carrying `!range`: folds cleanly on `noundef` param, and rejects
		// two `!range` loads of a deferred raw `undef` param (`xor %u, %v`).
		const std::string src_range_ok = R"ir(
define i1 @promo_rng(i8 noundef %x) {
entry:
  %a = alloca i8, align 1
  store i8 %x, ptr %a, align 1
  %v = load i8, ptr %a, align 1, !range !0
  %r = icmp ult i8 %v, 10
  ret i1 %r
}
!0 = !{i8 0, i8 10}
)ir";
		const std::string tgt_range_ok = R"ir(
define i1 @promo_rng(i8 noundef %x) {
entry:
  %a = alloca i8, align 1
  store i8 %x, ptr %a, align 1
  %v = load i8, ptr %a, align 1, !range !0
  ret i1 true
}
!0 = !{i8 0, i8 10}
)ir";
		const auto rng_ok_res = ValidateLLVMTranslation(src_range_ok, tgt_range_ok, strict);
		EXPECT_TRUE(rng_ok_res.ok)
			<< (rng_ok_res.diagnostics.empty() ? "" : rng_ok_res.diagnostics[0].detail);
		EXPECT_EQ(rng_ok_res.formally_verified, 1u);

		const std::string src_range_undef = R"ir(
define i8 @promo_rng_u(i8 %x) {
entry:
  %a = alloca i8, align 1
  store i8 %x, ptr %a, align 1
  %v = load i8, ptr %a, align 1, !range !0
  %r = and i8 %v, 0
  ret i8 %r
}
!0 = !{i8 0, i8 10}
)ir";
		const std::string tgt_range_undef_bad = R"ir(
define i8 @promo_rng_u(i8 %x) {
entry:
  %a = alloca i8, align 1
  store i8 %x, ptr %a, align 1
  %u = load i8, ptr %a, align 1, !range !0
  %v = load i8, ptr %a, align 1, !range !0
  %r = xor i8 %u, %v
  ret i8 %r
}
!0 = !{i8 0, i8 10}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_range_undef, tgt_range_undef_bad, strict).ok);
	}

	TEST(RheniumTranslationValidator, Wave2PromotedLoadCounterPathSensitiveRejected)
	{
		TranslationValidationOptions strict;
		strict.require_formal       = true;
		strict.require_exact_formal = true;

		const std::string src = R"ir(
define i8 @promo_path_loads(i1 noundef %c, i8 %x) {
entry:
  %r = and i8 %x, 0
  ret i8 %r
}
)ir";
		const std::string tgt_bad = R"ir(
define i8 @promo_path_loads(i1 noundef %c, i8 %x) {
entry:
  %p = alloca i8, align 1
  %v = and i8 %x, 1
  store i8 %v, ptr %p, align 1
  %a = load i8, ptr %p, align 1
  br i1 %c, label %clear, label %join
clear:
  store i8 0, ptr %p, align 1
  br label %join
join:
  %b = load i8, ptr %p, align 1
  %d = xor i8 %a, %b
  %r = select i1 %c, i8 0, i8 %d
  ret i8 %r
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src, tgt_bad, strict).ok);
	}

	TEST(RheniumTranslationValidator, Wave2ByteMemoryStoreAddressUndefOverlapRejected)
	{
		TranslationValidationOptions strict;
		strict.require_formal       = true;
		strict.require_exact_formal = true;

		const std::string src = R"ir(
define i8 @addr_store_ov(i1 %x) {
entry:
  %c = and i1 %x, false
  br i1 %c, label %a, label %b
a:
  ret i8 1
b:
  ret i8 1
}
)ir";
		const std::string tgt_store_bad = R"ir(
define i8 @addr_store_ov(i1 %x) {
entry:
  %p = alloca i16, align 1
  store i16 0, ptr %p, align 1
  %i = zext i1 %x to i64
  %q = getelementptr i8, ptr %p, i64 %i
  store i8 1, ptr %q, align 1
  %j = zext i1 %x to i64
  %s = getelementptr i8, ptr %p, i64 %j
  %v = load i8, ptr %s, align 1
  ret i8 %v
}
)ir";
		const std::string tgt_memset_bad = R"ir(
define i8 @addr_store_ov(i1 %x) {
entry:
  %p = alloca i16, align 1
  store i16 0, ptr %p, align 1
  %i = zext i1 %x to i64
  %q = getelementptr i8, ptr %p, i64 %i
  call void @llvm.memset.p0.i64(ptr %q, i8 1, i64 1, i1 false)
  %j = zext i1 %x to i64
  %s = getelementptr i8, ptr %p, i64 %j
  %v = load i8, ptr %s, align 1
  ret i8 %v
}
)ir";
		const std::string tgt_memcpy_bad = R"ir(
define i8 @addr_store_ov(i1 %x) {
entry:
  %p = alloca i16, align 1
  %d = alloca i8, align 1
  store i16 0, ptr %p, align 1
  %i = zext i1 %x to i64
  %q = getelementptr i8, ptr %p, i64 %i
  store i8 1, ptr %q, align 1
  %j = zext i1 %x to i64
  %s = getelementptr i8, ptr %p, i64 %j
  %dq = getelementptr i8, ptr %d, i64 0
  call void @llvm.memcpy.p0.p0.i64(ptr %dq, ptr %s, i64 1, i1 false)
  %v = load i8, ptr %dq, align 1
  ret i8 %v
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src, tgt_store_bad, strict).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src, tgt_memset_bad, strict).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src, tgt_memcpy_bad, strict).ok);
	}

	TEST(RheniumTranslationValidator, Wave2DeadUninitStackReadPreservesCounterexample)
	{
		// Dead uninitialized stack read MUST NOT suppress a genuine return-value counterexample.
		const std::string src_dead = R"ir(
define i8 @dead_uninit() {
entry:
  %p = alloca i8, align 1
  %q = getelementptr i8, ptr %p, i64 0
  %unused = load i8, ptr %q, align 1
  ret i8 7
}
)ir";
		const std::string tgt_bad = R"ir(
define i8 @dead_uninit() {
entry:
  ret i8 8
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_dead, tgt_bad).ok);

		// Conditional uninitialized read: mismatch on defined arm (`%c = false`: 7 != 8)
		// MUST still report counterexample, while valid refinement on uninit arm (`7 == 7`)
		// MUST downgrade cleanly without a false counterexample.
		const std::string src_sel = R"ir(
define i8 @sel_uninit(i1 noundef %c) {
entry:
  %p = alloca i8, align 1
  %q = getelementptr i8, ptr %p, i64 0
  %u = load i8, ptr %q, align 1
  %r = select i1 %c, i8 %u, i8 7
  ret i8 %r
}
)ir";
		const std::string tgt_sel_bad = R"ir(
define i8 @sel_uninit(i1 noundef %c) {
entry:
  %r = select i1 %c, i8 0, i8 8
  ret i8 %r
}
)ir";
		const std::string tgt_sel_ok = R"ir(
define i8 @sel_uninit(i1 noundef %c) {
entry:
  %r = select i1 %c, i8 0, i8 7
  ret i8 %r
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_sel, tgt_sel_bad).ok);
		const auto sel_ok_res = ValidateLLVMTranslation(src_sel, tgt_sel_ok);
		EXPECT_TRUE(sel_ok_res.ok)
			<< (sel_ok_res.diagnostics.empty() ? "" : sel_ok_res.diagnostics[0].detail);
		EXPECT_EQ(sel_ok_res.formally_verified, 0u);

		// Uninitialized byte flowing through a promoted alloca store + reload:
		// valid refinement (`ret 0`) downgrades cleanly without spurious counterexample,
		// while a dead promoted round-trip with wrong return (`7 != 8`) still rejects.
		const std::string src_promo_uninit = R"ir(
define i8 @promo_uninit() {
entry:
  %p = alloca i8, align 1
  %slot = alloca i8, align 1
  %q = getelementptr i8, ptr %p, i64 0
  %u = load i8, ptr %q, align 1
  store i8 %u, ptr %slot, align 1
  %r = load i8, ptr %slot, align 1
  ret i8 %r
}
)ir";
		const std::string tgt_promo_ret0 = R"ir(
define i8 @promo_uninit() {
entry:
  ret i8 0
}
)ir";
		const auto pu_ok = ValidateLLVMTranslation(src_promo_uninit, tgt_promo_ret0);
		EXPECT_TRUE(pu_ok.ok)
			<< (pu_ok.diagnostics.empty() ? "" : pu_ok.diagnostics[0].detail);
		EXPECT_EQ(pu_ok.formally_verified, 0u);

		const std::string src_promo_dead = R"ir(
define i8 @promo_dead_uninit() {
entry:
  %p = alloca i8, align 1
  %slot = alloca i8, align 1
  %q = getelementptr i8, ptr %p, i64 0
  %u = load i8, ptr %q, align 1
  store i8 %u, ptr %slot, align 1
  %unused = load i8, ptr %slot, align 1
  ret i8 7
}
)ir";
		const std::string tgt_promo_dead_bad = R"ir(
define i8 @promo_dead_uninit() {
entry:
  ret i8 8
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_promo_dead, tgt_promo_dead_bad).ok);

		// Overwritten external store of an uninitialized stack byte MUST NOT suppress
		// genuine return-value or final-memory counterexamples; an un-overwritten
		// uninitialized external store still downgrades valid refinement to Unknown while
		// catching a genuine return mismatch.
		const std::string src_ext_overwrite = R"ir(
define i8 @ext_overwrite(ptr noundef %out) {
entry:
  %p = alloca i8, align 1
  %q = getelementptr i8, ptr %p, i64 0
  %u = load i8, ptr %q, align 1
  store i8 %u, ptr %out, align 1
  store i8 0, ptr %out, align 1
  ret i8 7
}
)ir";
		const std::string tgt_ext_bad_ret = R"ir(
define i8 @ext_overwrite(ptr noundef %out) {
entry:
  store i8 0, ptr %out, align 1
  ret i8 8
}
)ir";
		const std::string tgt_ext_bad_mem = R"ir(
define i8 @ext_overwrite(ptr noundef %out) {
entry:
  store i8 1, ptr %out, align 1
  ret i8 7
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_ext_overwrite, tgt_ext_bad_ret).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src_ext_overwrite, tgt_ext_bad_mem).ok);

		const std::string src_ext_uninit = R"ir(
define i8 @ext_uninit(ptr noundef %out) {
entry:
  %p = alloca i8, align 1
  %q = getelementptr i8, ptr %p, i64 0
  %u = load i8, ptr %q, align 1
  store i8 %u, ptr %out, align 1
  ret i8 7
}
)ir";
		const std::string tgt_ext_uninit_ok = R"ir(
define i8 @ext_uninit(ptr noundef %out) {
entry:
  store i8 0, ptr %out, align 1
  ret i8 7
}
)ir";
		const std::string tgt_ext_uninit_bad_ret = R"ir(
define i8 @ext_uninit(ptr noundef %out) {
entry:
  store i8 0, ptr %out, align 1
  ret i8 8
}
)ir";
		const auto eu_ok = ValidateLLVMTranslation(src_ext_uninit, tgt_ext_uninit_ok);
		EXPECT_TRUE(eu_ok.ok)
			<< (eu_ok.diagnostics.empty() ? "" : eu_ok.diagnostics[0].detail);
		EXPECT_EQ(eu_ok.formally_verified, 0u);
		EXPECT_FALSE(ValidateLLVMTranslation(src_ext_uninit, tgt_ext_uninit_bad_ret).ok);
	}

	TEST(RheniumTranslationValidator, Wave2LargeAcyclicCfgBudgetSuppressesDifferentialFallback)
	{
		std::ostringstream ssrc;
		std::ostringstream stgt;
		ssrc << "define i8 @big_acyclic(i8 %x) {\nentry:\n  %r = and i8 %x, 0\n  ret i8 %r\n}\n";
		stgt << "define i8 @big_acyclic(i8 %x) {\nentry:\n  br label %b0\n";
		for (int k = 0; k < 4096; ++k)
			stgt << "b" << k << ":\n  br label %b" << (k + 1) << "\n";
		stgt << "b4096:\n  %r = xor i8 %x, %x\n  ret i8 %r\n}\n";
		const auto res = ValidateLLVMTranslation(ssrc.str(), stgt.str());
		EXPECT_EQ(res.differentially_verified, 0u);
		EXPECT_EQ(res.formally_verified, 0u);

		// Cyclic source paired with an acyclic target having an `undef` hazard MUST still
		// suppress Layer 3 concrete differential acceptance!
		const std::string cyc_src = R"ir(
define i8 @cyc_src_acyc_tgt(i8 %x) {
entry:
  br label %hdr
hdr:
  %i = phi i8 [ 0, %entry ], [ %next, %hdr ]
  %next = add i8 %i, 1
  %done = icmp eq i8 %i, 3
  br i1 %done, label %exit, label %hdr
exit:
  ret i8 0
}
)ir";
		const std::string acyc_tgt_bad = R"ir(
define i8 @cyc_src_acyc_tgt(i8 %x) {
entry:
  %r = xor i8 %x, %x
  ret i8 %r
}
)ir";
		const auto mix_res = ValidateLLVMTranslation(cyc_src, acyc_tgt_bad);
		EXPECT_EQ(mix_res.differentially_verified, 0u);
		EXPECT_EQ(mix_res.formally_verified, 0u);
	}

	TEST(RheniumTranslationValidator, Wave2LiteralNullAccessWithNullPointerIsValid)
	{
		TranslationValidationOptions strict;
		strict.require_formal       = true;
		strict.require_exact_formal = true;

		const std::string src_load = R"ir(
define i8 @null_load() null_pointer_is_valid {
entry:
  %v = load i8, ptr null, align 1
  %r = add i8 %v, 0
  ret i8 %r
}
)ir";
		const std::string tgt_load = R"ir(
define i8 @null_load() null_pointer_is_valid {
entry:
  %v = load i8, ptr null, align 1
  ret i8 %v
}
)ir";
		const auto load_res = ValidateLLVMTranslation(src_load, tgt_load, strict);
		EXPECT_TRUE(load_res.ok)
			<< (load_res.diagnostics.empty() ? "" : load_res.diagnostics[0].detail);
		EXPECT_EQ(load_res.formally_verified, 1u);

		const std::string src_store = R"ir(
define void @null_store() null_pointer_is_valid {
entry:
  store i8 1, ptr null, align 1
  ret void
}
)ir";
		const std::string tgt_store_bad = R"ir(
define void @null_store() null_pointer_is_valid {
entry:
  store i8 2, ptr null, align 1
  ret void
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_store, tgt_store_bad, strict).ok);

		// Nonzero `gep inbounds` from `null` under `null_pointer_is_valid` MUST decline
		// formal verification (allocation extent at address 0 is unknown), while plain
		// non-`inbounds` GEP from `null` proves cleanly.
		const std::string src_gep = R"ir(
define i1 @null_gep() null_pointer_is_valid {
entry:
  ret i1 false
}
)ir";
		const std::string tgt_gep_inbounds = R"ir(
define i1 @null_gep() null_pointer_is_valid {
entry:
  %q = getelementptr inbounds i8, ptr null, i64 2
  %r = icmp eq ptr %q, null
  ret i1 %r
}
)ir";
		const std::string tgt_gep_plain = R"ir(
define i1 @null_gep() null_pointer_is_valid {
entry:
  %q = getelementptr i8, ptr null, i64 2
  %r = icmp eq ptr %q, null
  ret i1 %r
}
)ir";
		const auto ib_res = ValidateLLVMTranslation(src_gep, tgt_gep_inbounds, strict);
		EXPECT_FALSE(ib_res.ok);
		EXPECT_EQ(ib_res.formally_verified, 0u);
		const auto plain_res = ValidateLLVMTranslation(src_gep, tgt_gep_plain, strict);
		EXPECT_TRUE(plain_res.ok)
			<< (plain_res.diagnostics.empty() ? "" : plain_res.diagnostics[0].detail);
		EXPECT_EQ(plain_res.formally_verified, 1u);
	}

	TEST(RheniumTranslationValidator, Wave2ReturnNoundefAndLoadNoundefMetadata)
	{
		TranslationValidationOptions strict;
		strict.require_formal       = true;
		strict.require_exact_formal = true;

		// 1. Adding `noundef` on return when source can return poison (`add nsw` at INT_MAX)
		//    turns poison return into immediate UB and MUST be rejected in both formal and default modes.
		const std::string src_poison_ret = R"ir(
define i32 @add_nsw_ret(i32 noundef %x) {
entry:
  %r = add nsw i32 %x, 1
  ret i32 %r
}
)ir";
		const std::string tgt_noundef_ret = R"ir(
define noundef i32 @add_nsw_ret(i32 noundef %x) {
entry:
  %r = add nsw i32 %x, 1
  ret i32 %r
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_poison_ret, tgt_noundef_ret, strict).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src_poison_ret, tgt_noundef_ret).ok);

		// Valid return `noundef` on always-defined `noundef` parameter proves formally.
		const std::string src_def_ret = R"ir(
define i32 @id_ret(i32 noundef %x) {
entry:
  ret i32 %x
}
)ir";
		const std::string tgt_def_ret = R"ir(
define noundef i32 @id_ret(i32 noundef %x) {
entry:
  ret i32 %x
}
)ir";
		const auto def_res = ValidateLLVMTranslation(src_def_ret, tgt_def_ret, strict);
		EXPECT_TRUE(def_res.ok)
			<< (def_res.diagnostics.empty() ? "" : def_res.diagnostics[0].detail);
		EXPECT_EQ(def_res.formally_verified, 1u);

		// Adding `ret noundef` on a non-`noundef` parameter turns `undef` return into UB:
		// rejected under formal mode and suppressed from Layer 3 concrete differential.
		const std::string src_undef_ret = R"ir(
define i32 @u_ret(i32 %x) {
entry:
  ret i32 %x
}
)ir";
		const std::string tgt_undef_ret = R"ir(
define noundef i32 @u_ret(i32 %x) {
entry:
  ret i32 %x
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_undef_ret, tgt_undef_ret, strict).ok);
		const auto uret_def = ValidateLLVMTranslation(src_undef_ret, tgt_undef_ret);
		EXPECT_EQ(uret_def.formally_verified, 0u);
		EXPECT_EQ(uret_def.differentially_verified, 0u);

		// Cyclic interpreter path: returning poison with added `ret noundef` is immediate UB!
		const std::string src_loop_poison = R"ir(
define i32 @loop_ret(i32 noundef %x) {
entry:
  br label %hdr
hdr:
  %i = phi i32 [ 0, %entry ], [ %next, %hdr ]
  %next = add i32 %i, 1
  %done = icmp eq i32 %i, 1
  br i1 %done, label %exit, label %hdr
exit:
  %r = add nsw i32 %x, 1
  ret i32 %r
}
)ir";
		const std::string tgt_loop_noundef = R"ir(
define noundef i32 @loop_ret(i32 noundef %x) {
entry:
  br label %hdr
hdr:
  %i = phi i32 [ 0, %entry ], [ %next, %hdr ]
  %next = add i32 %i, 1
  %done = icmp eq i32 %i, 1
  br i1 %done, label %exit, label %hdr
exit:
  %r = add nsw i32 %x, 1
  ret i32 %r
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_loop_poison, tgt_loop_noundef).ok);

		// Target load adding `!noundef` metadata without matching source proof is declined.
		const std::string src_load_plain = R"ir(
define i8 @load_nd(ptr noundef %p) {
entry:
  %v = load i8, ptr %p, align 1
  ret i8 %v
}
)ir";
		const std::string tgt_load_noundef = R"ir(
define i8 @load_nd(ptr noundef %p) {
entry:
  %v = load i8, ptr %p, align 1, !noundef !0
  ret i8 %v
}
!0 = !{}
)ir";
		const auto lnd_res = ValidateLLVMTranslation(src_load_plain, tgt_load_noundef, strict);
		EXPECT_FALSE(lnd_res.ok);
		EXPECT_EQ(lnd_res.formally_verified, 0u);
	}

	TEST(RheniumTranslationValidator, Wave2GepInboundsObjectBoundsRefinement)
	{
		TranslationValidationOptions strict;
		strict.require_formal       = true;
		strict.require_exact_formal = true;

		// 1. Optimizer-added `inbounds` on an unsized nonnull pointer MUST be rejected
		//    (a 1-byte object makes offset 4 poison in target while defined in source).
		const std::string src_gep_nuw = R"ir(
define i1 @gep_ib(ptr noundef nonnull %p) {
entry:
  %q = getelementptr nuw i8, ptr %p, i64 4
  %c = icmp eq ptr %q, null
  ret i1 %c
}
)ir";
		const std::string tgt_gep_ib = R"ir(
define i1 @gep_ib(ptr noundef nonnull %p) {
entry:
  %q = getelementptr inbounds nuw i8, ptr %p, i64 4
  %c = icmp eq ptr %q, null
  ret i1 %c
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_gep_nuw, tgt_gep_ib, strict).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src_gep_nuw, tgt_gep_ib).ok);

		// 2. With `dereferenceable(4)` (one-past-end offset 4 is within extent), adding
		//    `inbounds` proves formally; with `dereferenceable(3)`, offset 4 is rejected!
		const std::string src_d4 = R"ir(
define i1 @gep_ib_d4(ptr noundef dereferenceable(4) %p) {
entry:
  %q = getelementptr nuw i8, ptr %p, i64 4
  %c = icmp eq ptr %q, null
  ret i1 %c
}
)ir";
		const std::string tgt_d4 = R"ir(
define i1 @gep_ib_d4(ptr noundef dereferenceable(4) %p) {
entry:
  %q = getelementptr inbounds nuw i8, ptr %p, i64 4
  %c = icmp eq ptr %q, null
  ret i1 %c
}
)ir";
		const auto d4_res = ValidateLLVMTranslation(src_d4, tgt_d4, strict);
		EXPECT_TRUE(d4_res.ok)
			<< (d4_res.diagnostics.empty() ? "" : d4_res.diagnostics[0].detail);
		EXPECT_EQ(d4_res.formally_verified, 1u);

		const std::string src_d3 = R"ir(
define i1 @gep_ib_d3(ptr noundef dereferenceable(3) %p) {
entry:
  %q = getelementptr nuw i8, ptr %p, i64 4
  %c = icmp eq ptr %q, null
  ret i1 %c
}
)ir";
		const std::string tgt_d3 = R"ir(
define i1 @gep_ib_d3(ptr noundef dereferenceable(3) %p) {
entry:
  %q = getelementptr inbounds nuw i8, ptr %p, i64 4
  %c = icmp eq ptr %q, null
  ret i1 %c
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_d3, tgt_d3, strict).ok);

		// 3. Dead `gep inbounds` in source does NOT justify live `gep inbounds` in target,
		//    while an observed source `gep inbounds` proves formally.
		const std::string src_dead_ib = R"ir(
define i1 @gep_dead_ib(ptr noundef nonnull %p) {
entry:
  %dead = getelementptr inbounds i8, ptr %p, i64 4
  ret i1 false
}
)ir";
		const std::string tgt_live_ib = R"ir(
define i1 @gep_dead_ib(ptr noundef nonnull %p) {
entry:
  %q = getelementptr inbounds i8, ptr %p, i64 4
  %c = icmp eq ptr %q, null
  ret i1 %c
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_dead_ib, tgt_live_ib, strict).ok);

		const std::string src_obs_ib = R"ir(
define i1 @gep_obs_ib(ptr noundef nonnull %p) {
entry:
  %q = getelementptr inbounds i8, ptr %p, i64 4
  %c = icmp eq ptr %q, null
  ret i1 %c
}
)ir";
		const std::string tgt_obs_ib = R"ir(
define i1 @gep_obs_ib(ptr noundef nonnull %p) {
entry:
  %q1 = getelementptr inbounds i8, ptr %p, i64 2
  %q2 = getelementptr inbounds i8, ptr %q1, i64 2
  %c = icmp eq ptr %q2, null
  ret i1 %c
}
)ir";
		const auto obs_res = ValidateLLVMTranslation(src_obs_ib, tgt_obs_ib, strict);
		EXPECT_TRUE(obs_res.ok)
			<< (obs_res.diagnostics.empty() ? "" : obs_res.diagnostics[0].detail);
		EXPECT_EQ(obs_res.formally_verified, 1u);

		// 4. Local 4-byte stack slot: one-past-end offset 4 proves; offset 5 rejects!
		const std::string src_stk_ib = R"ir(
define i1 @stk_ib() {
entry:
  %a = alloca i32, align 4
  %q = getelementptr i8, ptr %a, i64 4
  %c = icmp eq ptr %q, null
  ret i1 %c
}
)ir";
		const std::string tgt_stk_ib4 = R"ir(
define i1 @stk_ib() {
entry:
  %a = alloca i32, align 4
  %q = getelementptr inbounds i8, ptr %a, i64 4
  %c = icmp eq ptr %q, null
  ret i1 %c
}
)ir";
		const std::string tgt_stk_ib5 = R"ir(
define i1 @stk_ib() {
entry:
  %a = alloca i32, align 4
  %q = getelementptr inbounds i8, ptr %a, i64 5
  %c = icmp eq ptr %q, null
  ret i1 %c
}
)ir";
		const auto stk4_res = ValidateLLVMTranslation(src_stk_ib, tgt_stk_ib4, strict);
		EXPECT_TRUE(stk4_res.ok)
			<< (stk4_res.diagnostics.empty() ? "" : stk4_res.diagnostics[0].detail);
		EXPECT_EQ(stk4_res.formally_verified, 1u);
		EXPECT_FALSE(ValidateLLVMTranslation(src_stk_ib, tgt_stk_ib5, strict).ok);
	}

	TEST(RheniumTranslationValidator, Wave2OutOfBoundsOriginDynamicZeroIndexAndNuswNuw)
	{
		TranslationValidationOptions strict;
		strict.require_formal       = true;
		strict.require_exact_formal = true;

		// 1. Out-of-bounds external pointer origin: `%p` may point 1 byte before a 2-byte
		//    allocation, so `%q = gep nuw %p, 1; %r = gep inbounds %q, 1` is defined while
		//    adding `inbounds` to `%q` makes the target poison!
		const std::string src_oob_origin = R"ir(
define i1 @oob_origin(ptr noundef nonnull %p) {
entry:
  %q = getelementptr nuw i8, ptr %p, i64 1
  %r = getelementptr inbounds i8, ptr %q, i64 1
  %c = icmp eq ptr %r, %q
  ret i1 %c
}
)ir";
		const std::string tgt_oob_origin_bad = R"ir(
define i1 @oob_origin(ptr noundef nonnull %p) {
entry:
  %q = getelementptr inbounds nuw i8, ptr %p, i64 1
  %r = getelementptr inbounds i8, ptr %q, i64 1
  %c = icmp eq ptr %r, %q
  ret i1 %c
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_oob_origin, tgt_oob_origin_bad, strict).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src_oob_origin, tgt_oob_origin_bad).ok);

		// 2. Dynamic zero-index GEP `inbounds` exception: when `%i == 0`, LLVM permits
		//    `gep inbounds %oob, %i` and `%q == %b` is defined `true`.
		const std::string src_dyn_zero = R"ir(
define i1 @dyn_zero_ib(i64 noundef %i) {
entry:
  %a = alloca i32, align 4
  %b = getelementptr i8, ptr %a, i64 5
  %q = getelementptr inbounds i8, ptr %b, i64 %i
  %c = icmp eq ptr %q, %b
  ret i1 %c
}
)ir";
		const std::string tgt_dyn_zero_false = R"ir(
define i1 @dyn_zero_ib(i64 noundef %i) {
entry:
  ret i1 false
}
)ir";
		const std::string tgt_dyn_zero_true = R"ir(
define i1 @dyn_zero_ib(i64 noundef %i) {
entry:
  ret i1 true
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_dyn_zero, tgt_dyn_zero_false, strict).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src_dyn_zero, tgt_dyn_zero_false).ok);
		const auto dz_true_res = ValidateLLVMTranslation(src_dyn_zero, tgt_dyn_zero_true, strict);
		EXPECT_TRUE(dz_true_res.ok)
			<< (dz_true_res.diagnostics.empty() ? "" : dz_true_res.diagnostics[0].detail);
		EXPECT_EQ(dz_true_res.formally_verified, 1u);

		// 3. `gep nusw nuw`: `nusw` MUST be enforced independently of `nuw`
		//    (`%p = 1, %i = 2^63` is defined under `nuw`, poison under `nusw nuw`).
		const std::string src_gep_nuw = R"ir(
define i1 @gep_nusw_nuw(ptr noundef %p, i64 noundef %i) {
entry:
  %q = getelementptr nuw i8, ptr %p, i64 %i
  %c = icmp eq ptr %q, null
  ret i1 %c
}
)ir";
		const std::string tgt_gep_nusw_nuw = R"ir(
define i1 @gep_nusw_nuw(ptr noundef %p, i64 noundef %i) {
entry:
  %q = getelementptr nusw nuw i8, ptr %p, i64 %i
  %c = icmp eq ptr %q, null
  ret i1 %c
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_gep_nuw, tgt_gep_nusw_nuw, strict).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src_gep_nuw, tgt_gep_nusw_nuw).ok);

		// 4. Distant out-of-bounds pointer recovery (> INT64_MAX displacement from `%p`):
		//    `%p` can be `base - INT64_MAX`, so `%q = gep %p, INT64_MAX` recovers `base` and
		//    `%r = gep inbounds %q, 1` is defined (`%r != %q` -> `false`); replacing with `true`
		//    MUST be rejected in BOTH strict and default modes!
		const std::string src_recover = R"ir(
define i1 @recover_oob(ptr noundef %p) {
entry:
  %q = getelementptr i8, ptr %p, i64 9223372036854775807
  %r = getelementptr inbounds i8, ptr %q, i64 1
  %c = icmp eq ptr %r, %q
  ret i1 %c
}
)ir";
		const std::string tgt_recover_bad = R"ir(
define i1 @recover_oob(ptr noundef %p) {
entry:
  ret i1 true
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_recover, tgt_recover_bad, strict).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src_recover, tgt_recover_bad).ok);

		// 5. Narrow negative GEP index under `nuw`: LLVM sign-extends indices before checking
		//    unsigned no-wrap, so `gep nuw i8, ptr 1, i8 -2` -> `0xffffffffffffffff` is defined
		//    (NOT poison), and `sext i32 -> i64` + `gep nuw` -> `gep nuw i32` proves formally!
		const std::string src_narrow_const = R"ir(
define i1 @narrow_nuw_const(ptr noundef %p) {
entry:
  %q = getelementptr nuw i8, ptr %p, i8 -2
  %c = icmp ne ptr %q, %p
  ret i1 %c
}
)ir";
		const std::string tgt_narrow_const_bad = R"ir(
define i1 @narrow_nuw_const(ptr noundef %p) {
entry:
  ret i1 false
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_narrow_const, tgt_narrow_const_bad, strict).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src_narrow_const, tgt_narrow_const_bad).ok);

		const std::string src_narrow_var = R"ir(
define i1 @narrow_nuw_var(ptr noundef %p, i32 noundef %i) {
entry:
  %q = getelementptr nuw i8, ptr %p, i32 %i
  %c = icmp eq ptr %q, null
  ret i1 %c
}
)ir";
		const std::string tgt_narrow_var_bad = R"ir(
define i1 @narrow_nuw_var(ptr noundef %p, i32 noundef %i) {
entry:
  %q = getelementptr nuw i8, ptr %p, i32 %i
  %c = icmp eq ptr %q, null
  %n = icmp slt i32 %i, 0
  %r = or i1 %n, %c
  ret i1 %r
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_narrow_var, tgt_narrow_var_bad, strict).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src_narrow_var, tgt_narrow_var_bad).ok);

		const std::string src_sext_nuw = R"ir(
define i1 @narrow_nuw_ok(ptr noundef %p, i32 noundef %i) {
entry:
  %e = sext i32 %i to i64
  %q = getelementptr nuw i8, ptr %p, i64 %e
  %c = icmp eq ptr %q, null
  ret i1 %c
}
)ir";
		const std::string tgt_sext_nuw = R"ir(
define i1 @narrow_nuw_ok(ptr noundef %p, i32 noundef %i) {
entry:
  %q = getelementptr nuw i8, ptr %p, i32 %i
  %c = icmp eq ptr %q, null
  ret i1 %c
}
)ir";
		const auto sext_nuw_res = ValidateLLVMTranslation(src_sext_nuw, tgt_sext_nuw, strict);
		EXPECT_TRUE(sext_nuw_res.ok)
			<< (sext_nuw_res.diagnostics.empty() ? "" : sext_nuw_res.diagnostics[0].detail);
		EXPECT_EQ(sext_nuw_res.formally_verified, 1u);

		// 6. Multi-index `nusw` cumulative offset signed-overflow check:
		//    `2^61 * 2 + 2^62 * 1 = 2^62 + 2^62 = 2^63` overflows signed total offset,
		//    making `nusw nuw` always poison while `nuw` is defined at `%p = null`!
		const std::string src_multi_nuw = R"ir(
define i1 @multi_nusw_sum(ptr noundef %p) {
entry:
  %q = getelementptr nuw [2 x i8], ptr %p, i64 2305843009213693952, i64 4611686018427387904
  %c = icmp eq ptr %q, null
  ret i1 %c
}
)ir";
		const std::string tgt_multi_nusw_bad = R"ir(
define i1 @multi_nusw_sum(ptr noundef %p) {
entry:
  %q = getelementptr nusw nuw [2 x i8], ptr %p, i64 2305843009213693952, i64 4611686018427387904
  %c = icmp eq ptr %q, null
  ret i1 %c
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_multi_nuw, tgt_multi_nusw_bad, strict).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src_multi_nuw, tgt_multi_nusw_bad).ok);

		const std::string src_multi_var = R"ir(
define i1 @multi_nusw_var(ptr noundef %p, i64 noundef %i, i64 noundef %j) {
entry:
  %q = getelementptr nuw [2 x i8], ptr %p, i64 %i, i64 %j
  %c = icmp eq ptr %q, null
  ret i1 %c
}
)ir";
		const std::string tgt_multi_var_bad = R"ir(
define i1 @multi_nusw_var(ptr noundef %p, i64 noundef %i, i64 noundef %j) {
entry:
  %q = getelementptr nusw nuw [2 x i8], ptr %p, i64 %i, i64 %j
  %c = icmp eq ptr %q, null
  ret i1 %c
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_multi_var, tgt_multi_var_bad, strict).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src_multi_var, tgt_multi_var_bad).ok);
	}

	TEST(RheniumTranslationValidator, Wave2ExistingRetNoundefAndTargetFreezeUndef)
	{
		TranslationValidationOptions strict;
		strict.require_formal       = true;
		strict.require_exact_formal = true;

		// 1. Existing `ret noundef` on BOTH source and target MUST NOT bypass the undef guard:
		//    `select %x, (freeze poison), (freeze poison)` returns a defined arbitrary bit on
		//    `%x = undef`, whereas `ret %x` incurs immediate UB.
		const std::string src_nd_freeze = R"ir(
define noundef i1 @ret_nd_existing(i1 %x) {
entry:
  %f = freeze i1 poison
  %r = select i1 %x, i1 %f, i1 %f
  ret i1 %r
}
)ir";
		// Conservative completeness check: `select %x, true, false -> ret %x` is an identity
		// under LLVM semantics, but with a non-`noundef` param and `ret noundef` the validator
		// conservatively declines to prove or run concrete fallback rather than risking UB.
		const std::string src_nd_select = R"ir(
define noundef i1 @ret_nd_existing(i1 %x) {
entry:
  %r = select i1 %x, i1 true, i1 false
  ret i1 %r
}
)ir";
		const std::string tgt_nd_raw = R"ir(
define noundef i1 @ret_nd_existing(i1 %x) {
entry:
  ret i1 %x
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_nd_freeze, tgt_nd_raw, strict).ok);
		const auto fz_def = ValidateLLVMTranslation(src_nd_freeze, tgt_nd_raw);
		EXPECT_EQ(fz_def.formally_verified, 0u);
		EXPECT_EQ(fz_def.differentially_verified, 0u);

		EXPECT_FALSE(ValidateLLVMTranslation(src_nd_select, tgt_nd_raw, strict).ok);
		const auto sel_def = ValidateLLVMTranslation(src_nd_select, tgt_nd_raw);
		EXPECT_EQ(sel_def.formally_verified, 0u);
		EXPECT_EQ(sel_def.differentially_verified, 0u);

		// 2. Direct negative regression for target `freeze undef` in BOTH strict & default modes.
		const std::string src_zero = R"ir(
define i8 @tgt_freeze_undef(i8 noundef %x) {
entry:
  ret i8 0
}
)ir";
		const std::string tgt_freeze_u = R"ir(
define i8 @tgt_freeze_undef(i8 noundef %x) {
entry:
  %r = freeze i8 undef
  ret i8 %r
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_zero, tgt_freeze_u, strict).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src_zero, tgt_freeze_u).ok);
	}

	TEST(RheniumTranslationValidator, Wave2IntrinsicAttrsMemoryAttrsAndFailClosedMetadata)
	{
		TranslationValidationOptions strict;
		strict.require_formal       = true;
		strict.require_exact_formal = true;

		// 1. Intrinsic call `range(...)` attribute: wrong range rejected in BOTH formal & cyclic
		//    interpreter, while sound range `[0, 33)` on `ctpop.i32` proves formally!
		const std::string src_ctpop = R"ir(
declare i32 @llvm.ctpop.i32(i32)
define i32 @ctpop_rng(i32 noundef %x) {
entry:
  %r = call i32 @llvm.ctpop.i32(i32 %x)
  ret i32 %r
}
)ir";
		const std::string tgt_ctpop_bad_rng = R"ir(
declare i32 @llvm.ctpop.i32(i32)
define i32 @ctpop_rng(i32 noundef %x) {
entry:
  %r = call range(i32 0, 2) i32 @llvm.ctpop.i32(i32 %x)
  ret i32 %r
}
)ir";
		const std::string tgt_ctpop_ok_rng = R"ir(
declare i32 @llvm.ctpop.i32(i32)
define i32 @ctpop_rng(i32 noundef %x) {
entry:
  %r = call range(i32 0, 33) i32 @llvm.ctpop.i32(i32 %x)
  ret i32 %r
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_ctpop, tgt_ctpop_bad_rng, strict).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src_ctpop, tgt_ctpop_bad_rng).ok);
		const auto ok_rng_res = ValidateLLVMTranslation(src_ctpop, tgt_ctpop_ok_rng, strict);
		EXPECT_TRUE(ok_rng_res.ok)
			<< (ok_rng_res.diagnostics.empty() ? "" : ok_rng_res.diagnostics[0].detail);
		EXPECT_EQ(ok_rng_res.formally_verified, 1u);

		// Cyclic interpreter path catches invalid intrinsic call `range(...)` too!
		const std::string src_ctpop_loop = R"ir(
declare i32 @llvm.ctpop.i32(i32)
define i32 @ctpop_loop(i32 noundef %x) {
entry:
  br label %hdr
hdr:
  %i = phi i32 [ 0, %entry ], [ %next, %hdr ]
  %next = add i32 %i, 1
  %done = icmp eq i32 %i, 1
  br i1 %done, label %exit, label %hdr
exit:
  %r = call i32 @llvm.ctpop.i32(i32 %x)
  ret i32 %r
}
)ir";
		const std::string tgt_ctpop_loop_bad = R"ir(
declare i32 @llvm.ctpop.i32(i32)
define i32 @ctpop_loop(i32 noundef %x) {
entry:
  br label %hdr
hdr:
  %i = phi i32 [ 0, %entry ], [ %next, %hdr ]
  %next = add i32 %i, 1
  %done = icmp eq i32 %i, 1
  br i1 %done, label %exit, label %hdr
exit:
  %r = call range(i32 0, 2) i32 @llvm.ctpop.i32(i32 %x)
  ret i32 %r
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_ctpop_loop, tgt_ctpop_loop_bad).ok);

		// 2. Intrinsic call `noundef` on poison return (`cttz(0, true)`) is immediate UB!
		const std::string src_cttz = R"ir(
declare i32 @llvm.cttz.i32(i32, i1)
define i32 @cttz_nd(i32 noundef %x) {
entry:
  %r = call i32 @llvm.cttz.i32(i32 %x, i1 true)
  ret i32 %r
}
)ir";
		const std::string tgt_cttz_nd = R"ir(
declare i32 @llvm.cttz.i32(i32, i1)
define i32 @cttz_nd(i32 noundef %x) {
entry:
  %r = call noundef i32 @llvm.cttz.i32(i32 %x, i1 true)
  ret i32 %r
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_cttz, tgt_cttz_nd, strict).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src_cttz, tgt_cttz_nd).ok);

		// 3. Unmodeled call `!range` metadata and load `!invariant.load` / `!alias.scope` fail closed.
		const std::string tgt_ctpop_md = R"ir(
declare i32 @llvm.ctpop.i32(i32)
define i32 @ctpop_rng(i32 noundef %x) {
entry:
  %r = call i32 @llvm.ctpop.i32(i32 %x), !range !0
  ret i32 %r
}
!0 = !{i32 0, i32 2}
)ir";
		const auto md_call_res = ValidateLLVMTranslation(src_ctpop, tgt_ctpop_md, strict);
		EXPECT_FALSE(md_call_res.ok);
		EXPECT_EQ(md_call_res.formally_verified, 0u);
		const auto md_call_def = ValidateLLVMTranslation(src_ctpop, tgt_ctpop_md);
		EXPECT_EQ(md_call_def.formally_verified, 0u);
		EXPECT_EQ(md_call_def.differentially_verified, 0u);

		const std::string src_load_md = R"ir(
define i8 @load_md_test(ptr noundef %p) {
entry:
  %v = load i8, ptr %p, align 1
  ret i8 %v
}
)ir";
		const std::string tgt_load_inv = R"ir(
define i8 @load_md_test(ptr noundef %p) {
entry:
  %v = load i8, ptr %p, align 1, !invariant.load !0
  ret i8 %v
}
!0 = !{}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_load_md, tgt_load_inv, strict).ok);

		// 4. `icmp samesign`: invalid addition rejected; valid addition when signs match proves!
		const std::string src_cmp = R"ir(
define i1 @cmp_ss(i8 noundef %a, i8 noundef %b) {
entry:
  %c = icmp ult i8 %a, %b
  ret i1 %c
}
)ir";
		const std::string tgt_cmp_bad = R"ir(
define i1 @cmp_ss(i8 noundef %a, i8 noundef %b) {
entry:
  %c = icmp samesign ult i8 %a, %b
  ret i1 %c
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_cmp, tgt_cmp_bad, strict).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src_cmp, tgt_cmp_bad).ok);

		const std::string src_cmp_ok = R"ir(
define i1 @cmp_ss_ok(i8 noundef %a, i8 noundef %b) {
entry:
  %am = and i8 %a, 127
  %bm = and i8 %b, 127
  %c = icmp ult i8 %am, %bm
  ret i1 %c
}
)ir";
		const std::string tgt_cmp_ok = R"ir(
define i1 @cmp_ss_ok(i8 noundef %a, i8 noundef %b) {
entry:
  %am = and i8 %a, 127
  %bm = and i8 %b, 127
  %c = icmp samesign slt i8 %am, %bm
  ret i1 %c
}
)ir";
		const auto ss_ok_res = ValidateLLVMTranslation(src_cmp_ok, tgt_cmp_ok, strict);
		EXPECT_TRUE(ss_ok_res.ok)
			<< (ss_ok_res.diagnostics.empty() ? "" : ss_ok_res.diagnostics[0].detail);
		EXPECT_EQ(ss_ok_res.formally_verified, 1u);

		// 5. Parameter `readonly`/`writeonly`/`readnone` and function `memory(...)` enforcement.
		const std::string src_store = R"ir(
define void @mem_attr_st(ptr noundef %p) {
entry:
  store i8 1, ptr %p, align 1
  ret void
}
)ir";
		const std::string tgt_store_ro = R"ir(
define void @mem_attr_st(ptr noundef readonly %p) {
entry:
  store i8 1, ptr %p, align 1
  ret void
}
)ir";
		const std::string tgt_store_memnone = R"ir(
define void @mem_attr_st(ptr noundef %p) #0 {
entry:
  store i8 1, ptr %p, align 1
  ret void
}
attributes #0 = { memory(none) }
)ir";
		const std::string tgt_store_memread = R"ir(
define void @mem_attr_st(ptr noundef %p) #0 {
entry:
  store i8 1, ptr %p, align 1
  ret void
}
attributes #0 = { memory(read) }
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_store, tgt_store_ro, strict).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src_store, tgt_store_ro).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src_store, tgt_store_memnone, strict).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src_store, tgt_store_memnone).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src_store, tgt_store_memread, strict).ok);

		const std::string src_load = R"ir(
define i8 @mem_attr_ld(ptr noundef %p) {
entry:
  %v = load i8, ptr %p, align 1
  ret i8 %v
}
)ir";
		const std::string tgt_load_wo = R"ir(
define i8 @mem_attr_ld(ptr noundef writeonly %p) {
entry:
  %v = load i8, ptr %p, align 1
  ret i8 %v
}
)ir";
		const std::string tgt_load_rn = R"ir(
define i8 @mem_attr_ld(ptr noundef readnone %p) {
entry:
  %v = load i8, ptr %p, align 1
  ret i8 %v
}
)ir";
		const std::string tgt_load_argread = R"ir(
define i8 @mem_attr_ld(ptr noundef readonly %p) #0 {
entry:
  %v = load i8, ptr %p, align 1
  ret i8 %v
}
attributes #0 = { memory(argmem: read) }
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_load, tgt_load_wo, strict).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src_load, tgt_load_rn, strict).ok);
		const auto argread_res = ValidateLLVMTranslation(src_load, tgt_load_argread, strict);
		EXPECT_TRUE(argread_res.ok)
			<< (argread_res.diagnostics.empty() ? "" : argread_res.diagnostics[0].detail);
		EXPECT_EQ(argread_res.formally_verified, 1u);

		// Local stack alloca stores are NOT externally visible: `memory(none)` proves formally!
		const std::string src_stk_memnone = R"ir(
define i8 @stk_memnone(i8 noundef %x) {
entry:
  %a = alloca i8, align 1
  %q = getelementptr i8, ptr %a, i64 0
  store i8 %x, ptr %q, align 1
  %v = load i8, ptr %q, align 1
  ret i8 %v
}
)ir";
		const std::string tgt_stk_memnone = R"ir(
define i8 @stk_memnone(i8 noundef %x) #0 {
entry:
  %a = alloca i8, align 1
  %q = getelementptr i8, ptr %a, i64 0
  store i8 %x, ptr %q, align 1
  %v = load i8, ptr %q, align 1
  ret i8 %v
}
attributes #0 = { memory(none) }
)ir";
		const auto stk_mn_res = ValidateLLVMTranslation(src_stk_memnone, tgt_stk_memnone, strict);
		EXPECT_TRUE(stk_mn_res.ok)
			<< (stk_mn_res.diagnostics.empty() ? "" : stk_mn_res.diagnostics[0].detail);
		EXPECT_EQ(stk_mn_res.formally_verified, 1u);

		// 6. Intrinsic argument `range(...)` and argument `noundef` (including non-first arg
		//    position!) in both formal SMT and cyclic interpreter paths.
		const std::string src_umin = R"ir(
declare i32 @llvm.umin.i32(i32, i32)
define i32 @umin_arg_attrs(i32 noundef %a, i32 noundef %b) {
entry:
  %p = add nsw i32 %b, 1
  %r = call i32 @llvm.umin.i32(i32 %a, i32 %p)
  ret i32 %r
}
)ir";
		const std::string tgt_umin_arg_rng = R"ir(
declare i32 @llvm.umin.i32(i32, i32)
define i32 @umin_arg_attrs(i32 noundef %a, i32 noundef %b) {
entry:
  %p = add nsw i32 %b, 1
  %r = call i32 @llvm.umin.i32(i32 range(i32 0, 10) %a, i32 %p)
  ret i32 %r
}
)ir";
		const std::string tgt_umin_arg2_nd = R"ir(
declare i32 @llvm.umin.i32(i32, i32)
define i32 @umin_arg_attrs(i32 noundef %a, i32 noundef %b) {
entry:
  %p = add nsw i32 %b, 1
  %r = call i32 @llvm.umin.i32(i32 %a, i32 noundef %p)
  ret i32 %r
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_umin, tgt_umin_arg_rng, strict).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src_umin, tgt_umin_arg_rng).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src_umin, tgt_umin_arg2_nd, strict).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src_umin, tgt_umin_arg2_nd).ok);

		const std::string src_umin_loop = R"ir(
declare i32 @llvm.umin.i32(i32, i32)
define i32 @umin_loop_arg(i32 noundef %a, i32 noundef %b) {
entry:
  br label %hdr
hdr:
  %i = phi i32 [ 0, %entry ], [ %next, %hdr ]
  %next = add i32 %i, 1
  %done = icmp eq i32 %i, 1
  br i1 %done, label %exit, label %hdr
exit:
  %p = add nsw i32 %b, 1
  %r = call i32 @llvm.umin.i32(i32 %a, i32 %p)
  ret i32 %r
}
)ir";
		const std::string tgt_umin_loop_arg_rng = R"ir(
declare i32 @llvm.umin.i32(i32, i32)
define i32 @umin_loop_arg(i32 noundef %a, i32 noundef %b) {
entry:
  br label %hdr
hdr:
  %i = phi i32 [ 0, %entry ], [ %next, %hdr ]
  %next = add i32 %i, 1
  %done = icmp eq i32 %i, 1
  br i1 %done, label %exit, label %hdr
exit:
  %p = add nsw i32 %b, 1
  %r = call i32 @llvm.umin.i32(i32 range(i32 0, 10) %a, i32 %p)
  ret i32 %r
}
)ir";
		const std::string tgt_umin_loop_arg2_nd = R"ir(
declare i32 @llvm.umin.i32(i32, i32)
define i32 @umin_loop_arg(i32 noundef %a, i32 noundef %b) {
entry:
  br label %hdr
hdr:
  %i = phi i32 [ 0, %entry ], [ %next, %hdr ]
  %next = add i32 %i, 1
  %done = icmp eq i32 %i, 1
  br i1 %done, label %exit, label %hdr
exit:
  %p = add nsw i32 %b, 1
  %r = call i32 @llvm.umin.i32(i32 %a, i32 noundef %p)
  ret i32 %r
}
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_umin_loop, tgt_umin_loop_arg_rng).ok);
		EXPECT_FALSE(ValidateLLVMTranslation(src_umin_loop, tgt_umin_loop_arg2_nd).ok);

		// 7. `!alias.scope` on target load declines formal certification.
		const std::string tgt_load_alias_scope = R"ir(
define i8 @load_md_test(ptr noundef %p) {
entry:
  %v = load i8, ptr %p, align 1, !alias.scope !0
  ret i8 %v
}
!0 = !{!1}
!1 = distinct !{!1}
)ir";
		const auto as_res = ValidateLLVMTranslation(src_load_md, tgt_load_alias_scope, strict);
		EXPECT_FALSE(as_res.ok);
		EXPECT_EQ(as_res.formally_verified, 0u);
		const auto as_def = ValidateLLVMTranslation(src_load_md, tgt_load_alias_scope);
		EXPECT_EQ(as_def.formally_verified, 0u);
		EXPECT_EQ(as_def.differentially_verified, 0u);

		// 8. Global load in source cleanly declines Layer 3 concrete differential execution
		//    (instead of failing with 0 non-UB inputs!).
		const std::string src_global_load = R"ir(
@G = internal constant i64 65025, align 8
define i1 @glob_ld(i64 noundef %x) {
entry:
  %g = load i64, ptr @G, align 8
  %c = icmp ugt i64 %x, %g
  ret i1 %c
}
)ir";
		const std::string tgt_global_folded = R"ir(
define i1 @glob_ld(i64 noundef %x) {
entry:
  %c = icmp samesign ugt i64 %x, 65025
  ret i1 %c
}
)ir";
		const auto gld_def = ValidateLLVMTranslation(src_global_load, tgt_global_folded);
		EXPECT_TRUE(gld_def.ok);
		EXPECT_EQ(gld_def.formally_verified, 0u);
		EXPECT_EQ(gld_def.differentially_verified, 0u);
		EXPECT_EQ(gld_def.structurally_verified, 1u);

		// 9. Inline assembly barrier call-site trailing attributes (both direct `noreturn` and
		//    grouped `#0 = { noreturn }`) MUST fail closed!
		const std::string src_barrier = R"ir(
define i32 @barrier_tail(i32 noundef %x) {
entry:
  %r = call i32 asm sideeffect "", "=r,0"(i32 %x)
  ret i32 %r
}
)ir";
		const std::string tgt_barrier_nr = R"ir(
define i32 @barrier_tail(i32 noundef %x) {
entry:
  %r = call i32 asm sideeffect "", "=r,0"(i32 %x) noreturn
  ret i32 %r
}
)ir";
		const std::string tgt_barrier_grp = R"ir(
define i32 @barrier_tail(i32 noundef %x) {
entry:
  %r = call i32 asm sideeffect "", "=r,0"(i32 %x) #0
  ret i32 %r
}
attributes #0 = { noreturn }
)ir";
		EXPECT_FALSE(ValidateLLVMTranslation(src_barrier, tgt_barrier_nr, strict).ok);
		const auto bnr_def = ValidateLLVMTranslation(src_barrier, tgt_barrier_nr);
		EXPECT_EQ(bnr_def.formally_verified, 0u);
		EXPECT_EQ(bnr_def.differentially_verified, 0u);

		EXPECT_FALSE(ValidateLLVMTranslation(src_barrier, tgt_barrier_grp, strict).ok);
		const auto bgrp_def = ValidateLLVMTranslation(src_barrier, tgt_barrier_grp);
		EXPECT_EQ(bgrp_def.formally_verified, 0u);
		EXPECT_EQ(bgrp_def.differentially_verified, 0u);
	}
}  // namespace
