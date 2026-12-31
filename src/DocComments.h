#pragma once

#include "AST.h"
#include "Token.h"

#include <cstdint>
#include <string>
#include <string_view>

namespace Rhenium
{
	enum class DocKind : std::uint8_t
	{
		Module,
		Item,
	};

	// Allocation-free trivia scan finding either file-leading `//!` module docs
	// (allowing preceding non-doc header comments such as SPDX / license headers
	// and blank lines before the first token) or immediately-attached `///` item
	// docs in `token.leading_trivia`.
	// `source` must be the exact buffer from which `token` was lexed.
	DocRange FindLeadingDocumentation(
		const Token&     token,
		DocKind          kind,
		std::string_view source
	) noexcept;

	// Strip indentation, `///` / `//!` markers, and at most one following ASCII space per line,
	// normalizing CRLF/CR to LF while preserving interior/trailing Markdown whitespace.
	std::string NormalizeDocumentation(std::string_view source, DocRange range);

	// Canonical compiler AST renderers shared across LSP hover and `--emit-doc-ir`.
	std::string RenderDocType(const TypeSyntax& type);
	std::string RenderDocExpr(const Expr& expr);
	std::string RenderDocFunction(const FunctionDecl& fn, bool include_contracts = true);

	// Emit compiler-authoritative `RHNDOC1` API documentation IR for `module`
	// (including `pub` and `export c`/`c++` declarations, members, contracts, and docstrings).
	std::string EmitModuleDocIR(const Module& module, std::string_view source);
}  // namespace Rhenium
