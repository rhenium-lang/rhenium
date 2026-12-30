#pragma once

#include <cstddef>
#include <iosfwd>
#include <memory>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace Rhenium
{
	struct LspOptions
	{
		std::vector<std::string>               module_paths;
		std::unordered_map<std::string, bool>  cfg_flags;
		std::size_t                            max_threads = 0;
	};

	struct LspProofStats
	{
		std::size_t functions_cached   = 0;
		std::size_t functions_reproved = 0;
		std::size_t jobs_completed     = 0;
		std::size_t jobs_cancelled     = 0;
	};

	class LspSession
	{
	public:
		explicit LspSession(bool async_proving = false, LspOptions options = {});
		~LspSession();

		LspSession(const LspSession&)            = delete;
		LspSession& operator=(const LspSession&) = delete;
		LspSession(LspSession&&) noexcept;
		LspSession& operator=(LspSession&&) noexcept;

		// Process one JSON-RPC payload. The returned JSON array contains every
		// response and notification emitted synchronously for that payload.
		std::string HandleMessage(std::string_view message_json);

		// When async_proving is enabled, wait for queued/in-flight background
		// proof jobs to complete and drain any asynchronously published messages.
		void          WaitForIdle();
		std::string   DrainAsyncMessages();
		LspProofStats ProofStats() const;

	private:
		struct Impl;
		std::unique_ptr<Impl> m_impl;
	};

	int         RunLspServer(
		std::istream& input,
		std::ostream& output,
		LspOptions    options = {}
	);
	int         RunLspServer(LspOptions options = {});
	std::string LspPathToUri(const std::string& path);
}  // namespace Rhenium
