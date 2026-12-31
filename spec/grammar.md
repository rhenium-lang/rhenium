# Rhenium grammar

This is the canonical braced grammar. `?`, `*`, and `+` have their usual EBNF
meaning; quoted words are literal tokens. `IDENT`, `INTEGER`, `FLOAT`,
`STRING`, `BYTE_STRING`, and `BYTE_CHAR` are lexer tokens.

```ebnf
module          ::= module-decl? import-decl* declaration* EOF ;
module-decl     ::= "module" qualified-name ";" ;
import-decl     ::= "import" qualified-name ("as" IDENT)? ";" ;
qualified-name ::= IDENT ("." IDENT)* ;

declaration     ::= function-decl | enum-decl | struct-decl | union-decl
                  | type-alias-decl | global-decl ;

global-decl     ::= "pub"? "const" type IDENT "=" expression ";" ;

type-alias-decl ::= "pub"? "must_use"? "type" IDENT "=" type
                    ("where" (range | expression))? ";" ;

struct-decl     ::= "pub"? "extern" "struct" IDENT ";"
                  | "pub"? "must_use"? "consume"? "struct" IDENT "{"
                    (struct-field | struct-invariant)*
                    "}" ";"? ;
struct-field    ::= "const"? type IDENT ";" ;
struct-invariant ::= "invariant" expression ";" ;

union-decl      ::= "pub"? "must_use"? "union" IDENT "{" union-variant* "}" ";"? ;
union-variant   ::= "const"? type IDENT ";" ;

enum-decl       ::= "pub"? "must_use"? "enum" IDENT (":" type)? "{"
                    enum-case (("," | ";") enum-case)* ("," | ";")?
                    "}" ";"? ;
enum-case       ::= IDENT ("=" expression)? ;

function-decl   ::= function-modifier* (type IDENT | "lemma" IDENT) parameters
                    function-clause*
                    (block | ";") ;
function-modifier ::= "pub" | export-modifier | "must_use" | "inline"
                    | "extern" | "unsafe" | "spec"
                    | "target_feature" "(" STRING ")" ;
export-modifier ::= "export" ("c" ("++")?)? ;
parameters      ::= "(" (parameter ("," parameter)* ","?)? ")" ;
parameter       ::= parameter-qualifier* type IDENT ;
parameter-qualifier ::= "noalias" | "out" | "consume" ;
function-clause ::= "requires" expression ";"?
                  | "ensures" expression ";"?
                  | "modifies" (IDENT ("," IDENT)*)? ";"?
                  | "reads" (IDENT ("," IDENT)*)? ";"?
                  | "decreases" expression ";"?
                  | "stack_limit" INTEGER ";"? ;

type            ::= ("const" | "secret")* qualified-type-name type-suffix* ;
qualified-type-name ::= IDENT ("." IDENT)? ;
type-suffix     ::= "*" | "[" constant-extent? "]" ;
constant-extent ::= INTEGER | constant-expression ;
local-type      ::= type
                  | ("const" | "secret")* qualified-type-name type-suffix* "[" expression "]" ;

block           ::= "{" statement* "}" ;
statement       ::= block
                  | variable-decl
                  | assignment-stmt
                  | expression-stmt
                  | if-stmt
                  | while-stmt
                  | for-stmt
                  | match-stmt
                  | return-stmt
                  | "break" ";"
                  | "continue" ";"
                  | goto-stmt
                  | wrapping-stmt
                  | unsafe-stmt
                  | defer-stmt
                  | assert-stmt
                  | label-stmt ;

assert-stmt     ::= "assert" expression ";" ;

variable-decl   ::= local-type IDENT ("=" expression ";" | "else" block ";"? | ";") ;
assignment-stmt ::= expression assignment-op expression ";"
                  | expression ("++" | "--") ";" ;
assignment-op   ::= "=" | "+=" | "-=" | "*=" | "/=" | "%="
                  | "&=" | "|=" | "^=" | "<<=" | ">>=" ;
expression-stmt ::= expression ";" ;

if-stmt         ::= "if" "("? expression ")"? block
                    ("else" (if-stmt | block))? ;
while-stmt      ::= "while" "("? expression ")"?
                    loop-clause* block ;
for-stmt        ::= range-for-stmt | c-for-stmt ;
range-for-stmt  ::= "for" "("? type IDENT "in" expression ")"? block ;
c-for-stmt      ::= "for" "(" c-for-init? ";" expression? ";"
                    c-for-iteration? ")"
                    loop-clause* block ;
loop-clause     ::= "invariant" expression
                  | "decreases" expression ;
c-for-init      ::= local-type IDENT ("=" expression)?
                  | assignment-clause
                  | expression ;
c-for-iteration ::= assignment-clause | expression ;
assignment-clause ::= expression assignment-op expression
                    | expression ("++" | "--") ;
match-stmt      ::= "match" "("? expression ")"? "{" match-arm+ "}" ;
match-arm       ::= (expression | range | "_") "=>" block ;
return-stmt     ::= "return" expression? ";" ;
goto-stmt       ::= "goto" IDENT ";" ;
wrapping-stmt   ::= "wrapping" block ;
unsafe-stmt     ::= "unsafe" block ;
defer-stmt      ::= "defer" (block | statement) ;
label-stmt      ::= IDENT ":" ;

expression      ::= conditional ;
conditional     ::= logical-or ("?" expression ":" conditional)? ;
logical-or      ::= logical-and ("||" logical-and)* ;
logical-and     ::= equality ("&&" equality)* ;
equality        ::= relational (("==" | "!=") relational)* ;
relational      ::= bit-or (("<" | "<=" | ">" | ">=") bit-or)* ;
bit-or          ::= bit-xor ("|" bit-xor)* ;
bit-xor         ::= bit-and ("^" bit-and)* ;
bit-and         ::= shift ("&" shift)* ;
shift           ::= additive (("<<" | ">>") additive)* ;
additive        ::= multiplicative (("+" | "-") multiplicative)* ;
multiplicative  ::= unary (("*" | "/" | "%") unary)* ;
unary           ::= ("+" | "-" | "!" | "~" | "&" | "*") unary
                  | postfix ;
postfix         ::= primary (call | index | member)* ;
call            ::= "(" (expression ("," expression)* ","?)? ")" ;
index           ::= "[" (expression | range) "]" ;
range           ::= expression (".." | "..=") expression ;
member          ::= "." IDENT ;
primary         ::= INTEGER | FLOAT | STRING | BYTE_STRING | BYTE_CHAR
                  | "true" | "false" | "null" | IDENT | "." IDENT
                  | ("sizeof" | "alignof") "(" type ")"
                  | "old" "(" expression ")"
                  | "forall" "(" type IDENT "in" range ")" expression
                  | compound-literal
                  | "(" expression ")" | lut-expression ;

compound-literal ::= (qualified-type-name ("[" INTEGER "]")*)? "{"
                     (compound-item ("," compound-item)* ","?)?
                     "}" ;
compound-item    ::= ("." IDENT "=")? expression ;

lut-expression  ::= "lut" "(" "default" "=" expression ")" "{"
                    lut-entry* "}" ;
lut-entry       ::= (expression | range) "=>" (expression | range) ";" ;
```

`INTEGER` includes an optional exact-width suffix such as `u8`, `i24`,
`usize`, or `isize`. A suffixed token has that exact type. An unsuffixed token
is an ideal integer constant whose concrete type is selected recursively from
its semantic context; the parser does not insert a C-style default integer
type. If no unique context exists, or the exact value does not fit the selected
type, semantic analysis rejects the expression. Contextual literal fitting
never converts or promotes a concrete runtime integer operand.

`FLOAT` is a decimal significand containing a decimal point or a decimal
exponent, followed optionally by `float16`, `float32`, `float64`, or
`float128`. Examples are `1.0`, `.5float32`, `1e6`, and
`6.022_140_76e23float64`. A leading digit is optional only when the decimal
point is present. Hexadecimal and binary floating-point literals are not part
of the grammar. The lexer keeps `1..=2` as an integer, `..=`, and another
integer rather than consuming the range punctuation as a decimal point.

Type suffixes apply from left to right. Consequently `u8*[64]` is an array of
64 pointers, `u8[64]*` is a pointer to one 64-byte array, and `u8[4][64]` is an
array of 64 arrays of four bytes. The declared name never participates in the
type grammar.

Prefix memory types, name-before-type declarations, `fn`, and result arrows are
not part of the grammar. There is one declaration spelling, independent of the
declared name.

Bare `export` and `export c` select C linkage. `export c++` selects the
GCC/Clang Itanium C++ ABI and maps dotted module components to namespaces.

The expression form of the final local `[...]` suffix denotes a runtime-sized
automatic array when its extent is not a compile-time constant integer
expression. It is available only on a mutable local declaration, may occur once,
and must be the outermost suffix. The extent is parsed into the ordinary
expression AST; semantic analysis requires it to be call-free and unsigned.
Function parameters, results, globals, and reusable types accept compile-time
constant integer extents (literals or `const` integer expressions) or `[]`
slices.

Local declarations omit `var`: `T name = init;` declares a mutable local and
`const T name = init;` declares an immutable local (for pointer and slice
types, `const T*` and `const T[]` mark the pointee or elements read-only while
keeping the local binding itself rebindable, matching C). Pure expression
statements without side effects (such as `a * b;`) are rejected by semantic
analysis, keeping `T* p;` unambiguous in a context-free streaming parser.

Postfix `++` and `--` are statement-only forms (including C-style `for`
iteration clauses) and are not expressions, avoiding evaluation-order hazards.
Bitwise `&`, `^`, and `|` bind tighter than relational and equality
comparisons so `flags & mask == 0` parses as `(flags & mask) == 0`.

Sub-slicing uses half-open ranges `seq[start..end]` on arrays, runtime arrays,
and slices, preserving element `const`-ness and proving `start <= end <= seq.len`.
Local slices, `out T[]` parameters, slice returns, and slices inside `struct`
and `union` values are statically checked by lexical lifetime/escape analysis
so no view can outlive its backing array.

`defer` registers a statement or block to execute in LIFO order on every exit
from the enclosing lexical scope (fallthrough, `return` after evaluating the
return expression, `break`, `continue`, and outward/backward `goto`), and is
fully proof-checked on every exit edge. `consume struct` declares a linear
resource handle that cannot be leaked, discarded, or double-consumed; passing
it to a `consume` parameter (directly or via `defer`), returning it, or moving
it into a tagged `union` transfers ownership statically at compile time.

`import a.b;` (default alias `b`) and `import a.b as alias;` bind public (`pub`)
declarations from compiled `.rhi` module interfaces under `alias.Symbol` /
`alias.Type`. Module declarations are private by default; `pub` exposes
declarations into `.rhi` and requires all referenced types in public signatures
to be `pub`.

Function specifications accept `requires`, `ensures` (with contextual `result`
and `old(...)` pre-state references), `modifies` / `reads` frame clauses,
`decreases` termination measures, and static call-graph `stack_limit N` byte
budgets. Pure ghost `spec` functions, `lemma` declarations, bounded
`forall (T v in lo..hi)` / `lo..=hi` quantifiers, and inline `assert`
checkpoints are verified at compile time and erased completely before LLVM
emission.

`type Name = T;` declares a type alias, and `type Name = T where pred;`
declares a refinement (subset) type checked on initialization, assignment,
argument passing, and return, and assumed automatically on parameters and
reads. Predicates bind `self` (and `len` for slice/array types), or use a
concise range shorthand such as `where 1..=12`. `must_use` on a function,
`type`, `struct`, `union`, or `enum` rejects silent expression-statement
discards unless explicitly acknowledged with `_ = expr;`.

Built-in floating-point predicates and rounding functions (`finite(x)`,
`trunc(x)`, `floor(x)`, `ceil(x)`, `round(x)`) feed the prover's IEEE-754
finiteness and range domain; float-to-integer conversion requires an explicit
rounding call (`u8(round(x))`, `i32(trunc(x))`) proved finite and in bounds.

`unsafe { ... }` quarantines raw pointer dereference (`*p`), pointer indexing
(`p[i]`), address-of (`&x`), `raw_ptr(seq)`, and calls to `extern unsafe` C
functions while still preserving `const` pointee immutability and ordinary
checked arithmetic. `extern struct Name;` declares an opaque foreign record
usable only through pointers (`Name*` / `const Name*`), and `null` is the
typed null-pointer literal.

A runtime-sized array declaration may attach an explicit allocation-failure
handler `T[n] buf else { ... };` whose block must exit the enclosing scope
(`return`, `break`, `continue`, or `goto`). Both the OOM handler and the
success path are verified by the prover, and code generation emits no `abort()`
call for fallible declarations.

`target_feature("feat1,feat2")` annotates executable functions with required
x86-64 (`ssse3`, `sse4.1`, `sse4.2`, `popcnt`, `pclmul`, `aes`, `avx`, `fma`,
`avx2`, `bmi1`, `bmi2`, `adx`, `sha`, `avx512f`, `avx512dq`, `avx512bw`,
`avx512vl`) or AArch64 (`neon`, `aes`, `pmull`, `sha2`, `crc`, `dotprod`,
`sve`) ISA extensions. Calling a `target_feature(...)` function requires the
feature to be proved active via an enclosing `cpu_has("...")` check or the
caller's own `target_feature(...)` closure.

`secret` qualifies integer, boolean, enum, SIMD integer-vector, mask, struct,
union, array, slice, and pointer element types as constant-time tainted data.
`secret` values widen implicitly from public values (`T -> secret T`) and
forbid implicit conversion back to public without explicit `declassify(expr)`,
as well as secret-dependent control flow, memory/lane indexing, `/` and `%`,
and secret shift or rotate counts. Builtin SIMD vector types (`{u8,i8}x{8,16,32,64}`,
`{u16,i16}x{4,8,16,32}`, `{u32,i32,f32}x{2,4,8,16}`, `{u64,i64,f64}x{2,4,8}`)
and masks (`mask2`..`mask64`) are predeclared type names.
