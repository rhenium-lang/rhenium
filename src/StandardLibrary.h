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

	struct HostedIODescriptor
	{
		HostedIOFunction function;
		std::string_view name;
		std::string_view signature;
		std::string_view documentation;
		bool             writes_to_stderr;
		bool             appends_newline;
	};

	// clang-format off: generated from spec/builtins.def by tools/gen_builtins.cpp.
	inline constexpr HostedIODescriptor kHostedIOFunctions[] = {
#define RHN_HOSTED_IO(id, name, signature, summary, writes_stderr, appends_newline) \
		{                                                                            \
			HostedIOFunction::id,                                                    \
			name,                                                                    \
			signature,                                                               \
			summary,                                                                 \
			writes_stderr,                                                           \
			appends_newline,                                                         \
		},
#include "BuiltinsCatalog.inc"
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

	inline bool IsHostedIOReservedName(std::string_view name)
	{
		return IsHostedIOFunction(name) || name == "write";
	}

	inline bool IsRuntimeReservedName(std::string_view name)
	{
		if (IsHostedIOFunction(name))
			return true;
#define RHN_RESERVED(id, rname) \
		if (name == rname)      \
			return true;
#include "BuiltinsCatalog.inc"
		return false;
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
