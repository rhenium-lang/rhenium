# Rhenium grammar

This is the canonical braced grammar. `?`, `*`, and `+` have their usual EBNF
meaning; quoted words are literal tokens. `IDENT`, `INTEGER`, `FLOAT`,
`STRING`, `BYTE_STRING`, and `BYTE_CHAR` are lexer tokens.

```ebnf
module          ::= module-decl? import-decl* declaration* EOF ;
module-decl     ::= "module" qualified-name ";" ;
import-decl     ::= "import" qualified-name ("as" IDENT)? ";" ;
qualified-name ::= IDENT ("." IDENT)* ;

declaration     ::= function-decl | enum-decl | struct-decl | union-decl | global-decl ;

global-decl     ::= "pub"? "const" type IDENT "=" expression ";" ;

struct-decl     ::= "pub"? "consume"? "struct" IDENT "{"
                    (struct-field | struct-invariant)*
                    "}" ";"? ;
struct-field    ::= "const"? type IDENT ";" ;
struct-invariant ::= "invariant" expression ";" ;

union-decl      ::= "pub"? "union" IDENT "{" union-variant* "}" ";"? ;
union-variant   ::= "const"? type IDENT ";" ;

enum-decl       ::= "pub"? "enum" IDENT (":" type)? "{"
                    enum-case (("," | ";") enum-case)* ("," | ";")?
                    "}" ";"? ;
enum-case       ::= IDENT ("=" expression)? ;

function-decl   ::= function-modifier* (type IDENT | "lemma" IDENT) parameters
                    function-clause*
                    (block | ";") ;
function-modifier ::= "pub" | export-modifier | "inline" | "extern" | "spec" ;
export-modifier ::= "export" ("c" ("++")?)? ;
parameters      ::= "(" (parameter ("," parameter)* ","?)? ")" ;
parameter       ::= parameter-qualifier* type IDENT ;
parameter-qualifier ::= "noalias" | "out" | "consume" ;
function-clause ::= "requires" expression ";"?
                  | "ensures" expression ";"?
                  | "modifies" (IDENT ("," IDENT)*)? ";"?
                  | "reads" (IDENT ("," IDENT)*)? ";"?
                  | "decreases" expression ";"? ;

type            ::= "const"? qualified-type-name type-suffix* ;
qualified-type-name ::= IDENT ("." IDENT)? ;
type-suffix     ::= "*" | "[" INTEGER? "]" ;
local-type      ::= type
                  | "const"? qualified-type-name type-suffix* "[" expression "]" ;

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
                  | defer-stmt
                  | assert-stmt
                  | label-stmt ;

assert-stmt     ::= "assert" expression ";" ;

variable-decl   ::= local-type IDENT ("=" expression)? ";" ;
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
                  | "true" | "false" | IDENT | "." IDENT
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
automatic array when it is not a single integer literal. It is available only
on a mutable local declaration, may occur once, and must be the outermost
suffix. The extent is parsed into the ordinary expression AST; semantic
analysis requires it to be call-free and unsigned. Function parameters,
results, globals, and reusable types therefore continue to use only literal
fixed extents or `[]` slices.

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
and `old(...)` pre-state references), `modifies` / `reads` frame clauses, and
`decreases` termination measures. Pure ghost `spec` functions, `lemma`
declarations, bounded `forall (T v in lo..hi)` / `lo..=hi` quantifiers, and
inline `assert` checkpoints are verified at compile time and erased completely
before LLVM emission.
