#pragma once

#include <cstdint>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace Rhenium::Native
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
		DiagnosticSeverity severity = DiagnosticSeverity::Error;
		DiagnosticPhase    phase    = DiagnosticPhase::Parser;
		SourceSpan         span;
		std::string        message;
		std::string        detail;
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

	inline std::string FormatDiagnostic(const Diagnostic& diagnostic, const std::string& file_name)
	{
		std::ostringstream output;
		output << file_name << ':' << diagnostic.span.begin.line << ':'
			   << diagnostic.span.begin.column << ": "
			   << DiagnosticSeverityName(diagnostic.severity) << '['
			   << DiagnosticPhaseName(diagnostic.phase) << "]: " << diagnostic.message;
		if (!diagnostic.detail.empty())
		{
			output << "\n  " << diagnostic.detail;
		}
		return output.str();
	}
}  // namespace Rhenium::Native
