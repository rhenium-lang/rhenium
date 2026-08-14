#pragma once

#include <string_view>

namespace Rhenium
{
	enum class HostedIOFunction
	{
		None,
		WriteStdout,
		WriteStderr,
		Print,
		EPrint,
	};

	enum class SpecificationFunction
	{
		None,
		BinomialFits,
	};

	struct SpecificationDescriptor
	{
		SpecificationFunction function;
		std::string_view       name;
		std::string_view       signature;
		std::string_view       documentation;
	};

	inline constexpr SpecificationDescriptor kSpecificationFunctions[] = {
		{
			SpecificationFunction::BinomialFits,
			"binomial_fits",
			"bool binomial_fits(uN row, uN column, uN limit)",
			"Compile-time predicate that the mathematical binomial coefficient is at most limit.",
		},
	};

	struct HostedIODescriptor
	{
		HostedIOFunction function;
		std::string_view name;
		std::string_view signature;
		std::string_view documentation;
		bool             writes_to_stderr;
		bool             appends_newline;
	};

	// clang-format off: keep each declaration readable as a six-field record.
	inline constexpr HostedIODescriptor kHostedIOFunctions[] = {
		{
			HostedIOFunction::WriteStdout,
			"write_stdout",
			"isize write_stdout(const u8[] bytes)",
			"Write bytes to standard output.",
			false,
			false,
		},
		{
			HostedIOFunction::WriteStderr,
			"write_stderr",
			"isize write_stderr(const u8[] bytes)",
			"Write bytes to standard error.",
			true,
			false,
		},
		{
			HostedIOFunction::Print,
			"print",
			"void print(const u8[] bytes)",
			"Write bytes and a newline to standard output.",
			false,
			true,
		},
		{
			HostedIOFunction::EPrint,
			"eprint",
			"void eprint(const u8[] bytes)",
			"Write bytes and a newline to standard error.",
			true,
			true,
		},
	};
	// clang-format on

	inline const HostedIODescriptor* FindHostedIOFunction(std::string_view name)
	{
		for (const HostedIODescriptor& descriptor: kHostedIOFunctions)
			if (descriptor.name == name)
				return &descriptor;
		return nullptr;
	}

	inline const HostedIODescriptor* DescribeHostedIOFunction(HostedIOFunction function)
	{
		for (const HostedIODescriptor& descriptor: kHostedIOFunctions)
			if (descriptor.function == function)
				return &descriptor;
		return nullptr;
	}

	inline HostedIOFunction ClassifyHostedIOFunction(std::string_view name)
	{
		const HostedIODescriptor* descriptor = FindHostedIOFunction(name);
		return descriptor ? descriptor->function : HostedIOFunction::None;
	}

	inline bool IsHostedIOFunction(std::string_view name)
	{
		return ClassifyHostedIOFunction(name) != HostedIOFunction::None;
	}

	inline SpecificationFunction ClassifySpecificationFunction(std::string_view name)
	{
		for (const SpecificationDescriptor& descriptor: kSpecificationFunctions)
			if (descriptor.name == name)
				return descriptor.function;
		return SpecificationFunction::None;
	}

	inline const SpecificationDescriptor* FindSpecificationFunction(std::string_view name)
	{
		for (const SpecificationDescriptor& descriptor: kSpecificationFunctions)
			if (descriptor.name == name)
				return &descriptor;
		return nullptr;
	}

	inline bool IsSpecificationFunction(std::string_view name)
	{
		return ClassifySpecificationFunction(name) != SpecificationFunction::None;
	}

	inline bool IsHostedIOReservedName(std::string_view name)
	{
		return IsHostedIOFunction(name) || name == "write";
	}

	inline bool IsRuntimeReservedName(std::string_view name)
	{
		return IsHostedIOReservedName(name) || IsSpecificationFunction(name)
		    || name == "calloc" || name == "free"
		    || name == "abort";
	}

	inline bool HostedIOWritesToStderr(HostedIOFunction function)
	{
		const HostedIODescriptor* descriptor = DescribeHostedIOFunction(function);
		return descriptor && descriptor->writes_to_stderr;
	}

	inline bool HostedIOAppendsNewline(HostedIOFunction function)
	{
		const HostedIODescriptor* descriptor = DescribeHostedIOFunction(function);
		return descriptor && descriptor->appends_newline;
	}
}  // namespace Rhenium
