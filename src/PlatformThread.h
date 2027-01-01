#pragma once

#include <cstddef>
#include <exception>
#include <memory>
#include <system_error>
#include <type_traits>
#include <utility>

#if defined(__EMSCRIPTEN__) && !defined(__EMSCRIPTEN_PTHREADS__)
#define RHENIUM_SINGLE_THREADED_WASM 1
#elif defined(__unix__) || defined(__APPLE__)
#include <climits>
#include <pthread.h>
#include <unistd.h>
#elif defined(_WIN32)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#ifndef NOGDI
#define NOGDI
#endif
#include <cerrno>
#include <climits>
#include <process.h>
#include <windows.h>
#else
#include <thread>
#endif

namespace Rhenium
{
	// Worker threads run verification, proof checking, and the self-hosted SMT solver.
	// macOS defaults pthread worker stacks to 512 KiB (vs. 8 MiB on Linux), which is too
	// small for recursive LIA solver frames and triggers SIGBUS ("Bus error: 10") on the
	// thread stack guard page. Reserve a generous 16 MiB stack on POSIX platforms.
	inline constexpr std::size_t kWorkerThreadStackBytes = 16u * 1024u * 1024u;

	class SizedThread
	{
	public:
		SizedThread() noexcept = default;

		template <
			typename Fn,
			typename = std::enable_if_t<!std::is_same_v<std::decay_t<Fn>, SizedThread>>>
		explicit SizedThread(Fn&& fn, std::size_t stack_bytes = kWorkerThreadStackBytes)
		{
#if defined(RHENIUM_SINGLE_THREADED_WASM)
			(void)fn;
			(void)stack_bytes;
			throw std::system_error(
				std::make_error_code(std::errc::operation_not_supported),
				"SizedThread unavailable in single-threaded WebAssembly"
			);
#elif defined(__unix__) || defined(__APPLE__)
			using DecayFn = std::decay_t<Fn>;
			struct Payload
			{
				DecayFn fn;
			};
			struct Runner
			{
				static void* Run(void* raw) noexcept
				{
					std::unique_ptr<Payload> payload(static_cast<Payload*>(raw));
					try
					{
						payload->fn();
					}
					catch (...)
					{
						std::terminate();
					}
					return nullptr;
				}
			};

			std::size_t effective_stack = stack_bytes;
#ifdef PTHREAD_STACK_MIN
			const std::size_t min_stack = static_cast<std::size_t>(PTHREAD_STACK_MIN);
			if (effective_stack < min_stack)
				effective_stack = min_stack;
#endif
			const long raw_page = sysconf(_SC_PAGESIZE);
			if (raw_page > 0)
			{
				const std::size_t page = static_cast<std::size_t>(raw_page);
				const std::size_t rem  = effective_stack % page;
				if (rem != 0 && effective_stack <= static_cast<std::size_t>(-1) - (page - rem))
					effective_stack += page - rem;
			}

			auto payload = std::make_unique<Payload>(Payload{std::forward<Fn>(fn)});

			pthread_attr_t attr{};
			int            rc = pthread_attr_init(&attr);
			if (rc == 0)
			{
				if (pthread_attr_setstacksize(&attr, effective_stack) != 0
				    && effective_stack > 8u * 1024u * 1024u)
					(void)pthread_attr_setstacksize(&attr, 8u * 1024u * 1024u);
				rc = pthread_create(&m_handle, &attr, &Runner::Run, payload.get());
				(void)pthread_attr_destroy(&attr);
			}
			if (rc != 0)
				rc = pthread_create(&m_handle, nullptr, &Runner::Run, payload.get());
			if (rc != 0)
				throw std::system_error(rc, std::generic_category(), "pthread_create");

			payload.release();
			m_joinable = true;
#elif defined(_WIN32)
			using DecayFn = std::decay_t<Fn>;
			struct Payload
			{
				DecayFn fn;
			};
			struct Runner
			{
				static unsigned __stdcall Run(void* raw) noexcept
				{
					std::unique_ptr<Payload> payload(static_cast<Payload*>(raw));
					try
					{
						payload->fn();
					}
					catch (...)
					{
						std::terminate();
					}
					return 0u;
				}
			};

			std::size_t effective_stack = stack_bytes;
			if (effective_stack < 65536u)
				effective_stack = 65536u;
			if (effective_stack > static_cast<std::size_t>(UINT_MAX))
				effective_stack = static_cast<std::size_t>(UINT_MAX);

			auto payload = std::make_unique<Payload>(Payload{std::forward<Fn>(fn)});
			uintptr_t raw_handle = _beginthreadex(
				nullptr,
				static_cast<unsigned>(effective_stack),
				&Runner::Run,
				payload.get(),
				STACK_SIZE_PARAM_IS_A_RESERVATION,
				nullptr
			);
			if (raw_handle == 0u)
			{
				raw_handle = _beginthreadex(
					nullptr,
					static_cast<unsigned>(effective_stack),
					&Runner::Run,
					payload.get(),
					0u,
					nullptr
				);
			}
			if (raw_handle == 0u)
				throw std::system_error(errno, std::generic_category(), "_beginthreadex");

			payload.release();
			m_handle = reinterpret_cast<HANDLE>(raw_handle);
#else
			(void)stack_bytes;
			m_thread = std::thread(std::forward<Fn>(fn));
#endif
		}

		~SizedThread()
		{
			if (joinable())
				std::terminate();
		}

		SizedThread(const SizedThread&)            = delete;
		SizedThread& operator=(const SizedThread&) = delete;

		SizedThread(SizedThread&& other) noexcept
		{
#if defined(RHENIUM_SINGLE_THREADED_WASM)
			(void)other;
#elif defined(__unix__) || defined(__APPLE__)
			m_handle         = other.m_handle;
			m_joinable       = other.m_joinable;
			other.m_joinable = false;
#elif defined(_WIN32)
			m_handle       = other.m_handle;
			other.m_handle = nullptr;
#else
			m_thread = std::move(other.m_thread);
#endif
		}

		SizedThread& operator=(SizedThread&& other) noexcept
		{
			if (this == &other)
				return *this;
			if (joinable())
				std::terminate();
#if defined(RHENIUM_SINGLE_THREADED_WASM)
			(void)other;
#elif defined(__unix__) || defined(__APPLE__)
			m_handle         = other.m_handle;
			m_joinable       = other.m_joinable;
			other.m_joinable = false;
#elif defined(_WIN32)
			m_handle       = other.m_handle;
			other.m_handle = nullptr;
#else
			m_thread = std::move(other.m_thread);
#endif
			return *this;
		}

		bool joinable() const noexcept
		{
#if defined(RHENIUM_SINGLE_THREADED_WASM)
			return false;
#elif defined(__unix__) || defined(__APPLE__)
			return m_joinable;
#elif defined(_WIN32)
			return m_handle != nullptr;
#else
			return m_thread.joinable();
#endif
		}

		void join()
		{
#if defined(RHENIUM_SINGLE_THREADED_WASM)
			throw std::system_error(
				std::make_error_code(std::errc::invalid_argument),
				"SizedThread::join"
			);
#elif defined(__unix__) || defined(__APPLE__)
			if (!m_joinable)
				throw std::system_error(
					std::make_error_code(std::errc::invalid_argument),
					"SizedThread::join"
				);
			const int rc = pthread_join(m_handle, nullptr);
			m_joinable   = false;
			if (rc != 0)
				throw std::system_error(rc, std::generic_category(), "pthread_join");
#elif defined(_WIN32)
			if (m_handle == nullptr)
				throw std::system_error(
					std::make_error_code(std::errc::invalid_argument),
					"SizedThread::join"
				);
			if (GetThreadId(m_handle) == GetCurrentThreadId())
				throw std::system_error(
					std::make_error_code(std::errc::resource_deadlock_would_occur),
					"SizedThread::join"
				);
			HANDLE h     = m_handle;
			m_handle     = nullptr;
			const DWORD rc = WaitForSingleObject(h, INFINITE);
			const DWORD err = rc == WAIT_OBJECT_0 ? 0u : GetLastError();
			CloseHandle(h);
			if (rc != WAIT_OBJECT_0)
				throw std::system_error(
					static_cast<int>(err), std::system_category(), "WaitForSingleObject"
				);
#else
			m_thread.join();
#endif
		}

	private:
#if defined(RHENIUM_SINGLE_THREADED_WASM)
#elif defined(__unix__) || defined(__APPLE__)
		pthread_t m_handle{};
		bool      m_joinable = false;
#elif defined(_WIN32)
		HANDLE m_handle = nullptr;
#else
		std::thread m_thread;
#endif
	};
}  // namespace Rhenium
