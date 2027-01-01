#pragma once

#include <array>
#include <cstdint>
#include <iosfwd>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace Rhenium
{
	struct SourcePosition
	{
		std::uint32_t offset = 0;
		std::uint32_t line   = 1;
		std::uint32_t column = 1;
	};

	struct SourceSpan
	{
		SourcePosition begin;
		SourcePosition end;

		static SourceSpan Join(const SourceSpan& first, const SourceSpan& last)
		{
			return SourceSpan{first.begin, last.end};
		}
	};

	enum class DiagnosticSeverity
	{
		Note,
		Warning,
		Error,
	};

	enum class DiagnosticPhase
	{
		Lexer,
		Parser,
		TypeChecker,
		Prover,
		CodeGenerator,
		Driver,
	};

	struct Diagnostic
	{
		DiagnosticSeverity                               severity = DiagnosticSeverity::Error;
		DiagnosticPhase                                  phase    = DiagnosticPhase::Parser;
		SourceSpan                                       span;
		std::string                                      message;
		std::string                                      detail;
		std::string                                      obligation;
		std::vector<std::pair<std::string, std::string>> counterexample;
		std::string                                      suggestion;
		std::string                                      file;

		Diagnostic() = default;

		Diagnostic(
			DiagnosticSeverity                               sev,
			DiagnosticPhase                                  ph,
			SourceSpan                                       sp,
			std::string                                      msg,
			std::string                                      det  = {},
			std::string                                      obl  = {},
			std::vector<std::pair<std::string, std::string>> cex  = {},
			std::string                                      sugg = {}
		)
			: severity(sev)
			, phase(ph)
			, span(sp)
			, message(std::move(msg))
			, detail(std::move(det))
			, obligation(std::move(obl))
			, counterexample(std::move(cex))
			, suggestion(std::move(sugg))
		{}
	};

	inline const char* DiagnosticSeverityName(DiagnosticSeverity severity)
	{
		switch (severity)
		{
			case DiagnosticSeverity::Note: return "note";
			case DiagnosticSeverity::Warning: return "warning";
			case DiagnosticSeverity::Error: return "error";
		}
		return "error";
	}

	inline const char* DiagnosticPhaseName(DiagnosticPhase phase)
	{
		switch (phase)
		{
			case DiagnosticPhase::Lexer: return "lexer";
			case DiagnosticPhase::Parser: return "parser";
			case DiagnosticPhase::TypeChecker: return "type";
			case DiagnosticPhase::Prover: return "proof";
			case DiagnosticPhase::CodeGenerator: return "codegen";
			case DiagnosticPhase::Driver: return "driver";
		}
		return "compiler";
	}

	inline bool HasErrors(const std::vector<Diagnostic>& diagnostics)
	{
		for (const Diagnostic& diagnostic: diagnostics)
		{
			if (diagnostic.severity == DiagnosticSeverity::Error)
			{
				return true;
			}
		}
		return false;
	}

	std::optional<std::string> ReadSource(std::istream& input);
	std::optional<std::string> ReadSourceFile(const std::string& path);

	std::string FormatDiagnostic(const Diagnostic& diagnostic, const std::string& file_name);

	std::string FormatDiagnostic(
		const Diagnostic&  diagnostic,
		const std::string& file_name,
		std::string_view   source,
		bool               use_color = false
	);

	// Emits a single machine-readable JSON document containing all diagnostics,
	// source spans, obligation kinds, concrete counterexamples, and suggestions.
	std::string FormatDiagnosticsJson(
		const std::vector<Diagnostic>& diagnostics,
		const std::string&             file_name,
		std::string_view               source = {}
	);

	// Appends a valid RFC 8259 JSON string literal with UTF-8 validation (replacing
	// invalid byte sequences with `\u00XX` escapes) to `out`.
	void AppendJsonString(std::ostream& out, std::string_view text);

	// Appends a valid RFC 8259 JSON array of serialized diagnostics (`[...]`) to `out`
	// using classic-locale numeric formatting and UTF-8 string escaping.
	void AppendDiagnosticsJsonArray(
		std::ostream&                  out,
		const std::vector<Diagnostic>& diagnostics,
		const std::string&             file_name
	);

	// Self-contained FIPS 180-4 SHA-256 helpers (zero external dependencies) used
	// for integrity digests and content-addressed hashes across `.rhcert`, ProofCache,
	// and VerificationIR hashing.
	std::array<std::uint8_t, 32> Sha256(const std::uint8_t* data, std::size_t size);
	std::uint64_t                Sha256U64(const std::uint8_t* data, std::size_t size);
	std::string                  Sha256Hex(const std::array<std::uint8_t, 32>& digest);
}  // namespace Rhenium
