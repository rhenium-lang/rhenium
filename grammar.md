# Rhenium grammar

This is the canonical braced grammar. `?`, `*`, and `+` have their usual EBNF
meaning; quoted words are literal tokens. `IDENT`, `INTEGER`, `STRING`,
`BYTE_STRING`, and `BYTE_CHAR` are lexer tokens.

```ebnf
module          ::= module-decl? declaration* EOF ;
module-decl     ::= "module" qualified-name ";" ;
qualified-name ::= IDENT ("." IDENT)* ;

declaration     ::= function-decl | enum-decl | global-decl ;

global-decl     ::= "const" type IDENT "=" expression ";" ;

enum-decl       ::= "enum" IDENT (":" type)? "{"
                    enum-case (("," | ";") enum-case)* ("," | ";")?
                    "}" ";"? ;
enum-case       ::= IDENT ("=" expression)? ;

function-decl   ::= function-modifier* type IDENT parameters
                    requires-clause*
                    (block | ";") ;
function-modifier ::= "export" | "inline" | "extern" ;
parameters      ::= "(" (parameter ("," parameter)* ","?)? ")" ;
parameter       ::= parameter-qualifier* type IDENT ;
parameter-qualifier ::= "noalias" | "out" ;
requires-clause ::= "requires" expression ";"? ;

type            ::= "const"? IDENT type-suffix* ;
type-suffix     ::= "*" | "[" INTEGER? "]" ;

block           ::= "{" statement* "}" ;
statement       ::= block
                  | variable-decl
                  | assignment-stmt
                  | expression-stmt
                  | if-stmt
                  | while-stmt
                  | for-stmt
                  | guard-stmt
                  | return-stmt
                  | "break" ";"
                  | "continue" ";" ;

variable-decl   ::= ("const" | "var") type IDENT ("=" expression)? ";" ;
assignment-stmt ::= expression assignment-op expression ";" ;
assignment-op   ::= "=" | "+=" | "-=" | "*=" | "/=" | "%="
                  | "&=" | "|=" | "^=" | "<<=" | ">>=" ;
expression-stmt ::= expression ";" ;

if-stmt         ::= "if" "("? expression ")"? block
                    ("else" (if-stmt | block))? ;
while-stmt      ::= "while" "("? expression ")"?
                    ("invariant" expression)? block ;
for-stmt        ::= "for" "("? type IDENT "in" expression ")"? block ;
guard-stmt      ::= "guard" "("? expression ")"? "else" block ;
return-stmt     ::= "return" expression? ";" ;

expression      ::= conditional ;
conditional     ::= logical-or ("?" expression ":" conditional)? ;
logical-or      ::= logical-and ("||" logical-and)* ;
logical-and     ::= bit-or ("&&" bit-or)* ;
bit-or          ::= bit-xor ("|" bit-xor)* ;
bit-xor         ::= bit-and ("^" bit-and)* ;
bit-and         ::= equality ("&" equality)* ;
equality        ::= relational (("==" | "!=") relational)* ;
relational      ::= shift (("<" | "<=" | ">" | ">=") shift)* ;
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
primary         ::= INTEGER | STRING | BYTE_STRING | BYTE_CHAR
                  | "true" | "false" | IDENT | "." IDENT
                  | "(" expression ")" ;
```

Type suffixes apply from left to right. Consequently `u8*[64]` is an array of
64 pointers, `u8[64]*` is a pointer to one 64-byte array, and `u8[4][64]` is an
array of 64 arrays of four bytes. The declared name never participates in the
type grammar.

The transition parser additionally accepts the inherited prefix types and
Stone-order declarations such as `fn name(value: u8) -> u8`. Those forms are
not canonical and may be removed after the copied tools and source corpus
migrate.

The following specified productions are reserved for the next frontend phase:

```ebnf
lut-expression  ::= "lut" "(" "default" "=" expression ")" "{"
                    lut-entry* "}" ;
lut-entry       ::= (expression | range) "=>" (expression | range) ";" ;

match-stmt      ::= "match" "(" expression ")" "{" match-arm+ "}" ;
match-arm       ::= (expression | range | "_") "=>" block ;

struct-decl     ::= "struct" IDENT "{" field-decl* "}" ";"? ;
field-decl      ::= type IDENT ";" ;
```
