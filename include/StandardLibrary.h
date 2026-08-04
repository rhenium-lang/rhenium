#pragma once

#include <string_view>

namespace Rhenium::Native
{
	enum class HostedIOFunction
	{
		None,
		WriteStdout,
		WriteStderr,
		Print,
		EPrint,
	};

	inline HostedIOFunction ClassifyHostedIOFunction(std::string_view name)
	{
		if (name == "write_stdout")
			return HostedIOFunction::WriteStdout;
		if (name == "write_stderr")
			return HostedIOFunction::WriteStderr;
		if (name == "print")
			return HostedIOFunction::Print;
		if (name == "eprint")
			return HostedIOFunction::EPrint;
		return HostedIOFunction::None;
	}

	inline bool IsHostedIOFunction(std::string_view name)
	{
		return ClassifyHostedIOFunction(name) != HostedIOFunction::None;
	}

	inline bool IsHostedIOReservedName(std::string_view name)
	{
		return IsHostedIOFunction(name) || name == "write";
	}

	inline bool HostedIOWritesToStderr(HostedIOFunction function)
	{
		return function == HostedIOFunction::WriteStderr || function == HostedIOFunction::EPrint;
	}

	inline bool HostedIOAppendsNewline(HostedIOFunction function)
	{
		return function == HostedIOFunction::Print || function == HostedIOFunction::EPrint;
	}
}  // namespace Rhenium::Native
