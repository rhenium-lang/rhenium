# Type checking and proof analysis

Rhenium has two cooperating semantic passes with separate diagnostics and
separate responsibilities.

## Type checker

The type checker resolves declarations and answers structural questions:

- what declaration does a name denote?
- what exact signedness and width does an expression have?
- is an expression an lvalue, and may it be mutated?
- do call arguments have the declared shapes and qualifiers?
- do all reachable function paths return the declared type?
- is an array, slice, pointer, enum, or bit projection used legally?

It never widens `u8` to `u32`, equates `bool` with `u1`, or treats an enum as its
underlying integer. An ideal unsuffixed literal may acquire a contextual type
only when its value fits.

Semantic facts are recorded in `SemanticModel`, including a `Type`, constant
interval, and lvalue/mutability flags for each expression. Function, global,
and enum tables are built before bodies are checked, so recursion and forward
calls have stable symbols.

## Prover

The prover consumes the typed AST. Its abstract state currently tracks:

- inclusive unsigned intervals for scalar paths;
- exact constants from literals and enum cases;
- declared unsigned-width domains, so `u6` proves an index into `T[64]`;
- `index < slice.len` relations;
- minimum known lengths;
- facts introduced by contracts and control-flow conditions;
- basic arithmetic interval propagation.

It creates obligations for indexing, division/remainder, shifts, and contract
calls. Diagnostics say “proof” rather than “type” so users know whether to
change a declaration or establish a fact. Explicit integer conversions have
the declared target-width bit semantics; a narrow type can then carry a useful
range fact into later indexing proofs.

Single-return, call-free helper functions have a checked proof summary. This
lets contracts use arithmetic helpers such as `encoded_len(source.len)` without
executing them at runtime; the helper's own `requires` clauses must also be
proved before its summary is used.

```text
type error: integer operator requires operands of the same exact type
proof error: cannot establish that this index is in bounds
proof error: cannot establish that divisor is nonzero
contract error: cannot establish contract for call to `encode`
```

## Contracts

Each `requires` expression is checked as bool. It is assumed at function entry
and substituted at call sites:

```rhenium
u8 first(const u8[] input)
requires input.len > 0
{
    return input[0usize];
}
```

The proof discharges the index without generating code inside `first`.
Call-site failure is a diagnostic, not an implicit conditional branch.

## Branches

An `if` refines its true and false paths. At a join, intervals are conservatively
widened to cover both live paths and relations survive only when both paths
establish them. When one arm terminates, facts from the remaining arm flow
directly onward:

```rhenium
if (position >= input.len) {
    return ParseError.end_of_input;
}
return input[position];
```

The prover has no special fact-introduction statement. Runtime facts arise from
the same branches that govern execution.

## Loops

Range-`for` knows the element type. Canonical counter loops receive interval
refinement from their condition. An `invariant` supplies an additional
induction fact:

```rhenium
while (remaining != 0usize)
invariant destination_pos <= destination.len
{
    // ...
}
```

The loop condition is already assumed on the body edge and should not be
restated as an invariant. The prover first checks an explicit invariant at loop
entry. It then forgets values assigned by the loop, assumes the invariant and
loop condition for an arbitrary iteration, and proves the invariant again on
the back edge. It is not emitted as an assertion.

A loop condition is negated only on its normal condition-false exit. When a
`while` contains a `break` for that loop, the current prover conservatively
forgets the post-loop condition fact before merging exits. A `break` therefore
cannot make an unsafe index appear proved merely because the loop header used
the opposite comparison. Breaks belonging to nested loops do not affect the
outer loop's normal exit.

## Goto and labels

Labels are function-local control-flow joins. The type checker rejects unknown
or duplicate targets, labels inside structured scopes, and forward jumps that
would bypass a local initialization. LLVM lowering uses one predeclared basic
block per label, so forward and backward jumps share the same control-flow
representation.

The current AST prover treats every label referenced by a `goto` as an
alternate-entry join. It restores immutable parameter domains and function
entry contracts, but discards local and mutable path facts. That intentionally
trades precision for soundness until the verification IR supplies SSA values
and fixed-point joins for arbitrary label predecessors. In particular, a
backward `goto` cannot carry a stale local index proof into the next pass
through a label.

## Strictness

The language requires every safe-language obligation to be proved. There is no
relaxed emission mode: unresolved obligations are compiler errors and
`Compiler::Compile` stops before LLVM. `LLVMCodeGenerator` separately requires
`type_checked`, `proof_checked`, and `proof_complete`, preventing an embedding
from bypassing the frontend gate. Neither the command-line driver nor the
embedding API exposes a relaxed proof mode.

An editor may present an incomplete obligation as a provisional diagnostic
while a file is being typed. That affects presentation only; it never grants
permission to emit IR or an object.

## No general borrow checker

Aliasing is not inferred. `noalias` is a programmer promise, and Rhenium does
not impose affine types, lifetime parameters, or Rust-style mutation rules on
ordinary slices. The current safe subset admits slice parameters and
array-to-slice call views. It rejects local slice bindings, slice/array results,
raw address-of, dereference, and pointer indexing because their escape,
provenance, and lifetime obligations are not modeled. These operations cannot
reach LLVM through the compiler path.

## Current limitations

The first prover is intentionally small and auditable. It does not yet solve
nonlinear symbolic arithmetic, arbitrary signed intervals, disjunction-heavy
loop invariants, or general interprocedural alias facts. Failure to solve is a
compile error, never permission to insert a hidden runtime check or unchecked
LLVM memory operation.
