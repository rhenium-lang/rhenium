#include "Json.h"
#include "LSP.h"
#include "LspSourceText.h"
#include "Parser.h"
#include <benchmark/benchmark.h>
#include <algorithm>
#include <cstdlib>
#include <new>
#include <string>
#include <string_view>

#ifdef RHENIUM_HEAP_PROBE
#include <unordered_map>
namespace
{
// Separate heap-probe builds only: timings from these runs are not comparable.
// Track requested live bytes from linked C/C++ allocations, including AST arena
// capacity. Tracker bookkeeping and allocator/DSO internals are excluded.
struct HeapProbe
{
	std::unordered_map<void*, size_t> live;
	size_t bytes = 0, peak = 0, requests = 0, requested_bytes = 0;
	bool busy = false;
	void Remember(void* pointer, size_t size)
	{
		if (!pointer || busy) return;
		busy = true;
		live.emplace(pointer, size);
		bytes += size; ++requests; requested_bytes += size;
		peak = std::max(peak, bytes);
		busy = false;
	}
	void Forget(void* pointer)
	{
		if (!pointer || busy) return;
		busy = true;
		const auto found = live.find(pointer);
		if (found != live.end()) { bytes -= found->second; live.erase(found); }
		busy = false;
	}
};
thread_local HeapProbe* active_heap = nullptr;
}
extern "C" void* __real_malloc(size_t);
extern "C" void* __real_calloc(size_t, size_t);
extern "C" void* __real_realloc(void*, size_t);
extern "C" void __real_free(void*);
extern "C" void* __wrap_malloc(size_t size)
{
	void* result = __real_malloc(size);
	if (active_heap) active_heap->Remember(result, size);
	return result;
}
extern "C" void* __wrap_calloc(size_t count, size_t size)
{
	void* result = __real_calloc(count, size);
	if (active_heap && result) active_heap->Remember(result, count * size);
	return result;
}
extern "C" void* __wrap_realloc(void* previous, size_t size)
{
	// Forget before realloc so no freed pointer is inspected. Restore accounting
	// if allocation fails and leaves the original allocation alive.
	size_t old_size = 0;
	if (active_heap && !active_heap->busy)
	{
		const auto found = active_heap->live.find(previous);
		if (found != active_heap->live.end()) old_size = found->second;
		active_heap->Forget(previous);
	}
	void* result = __real_realloc(previous, size);
	if (active_heap)
	{
		if (result) active_heap->Remember(result, size);
		else if (size && old_size) active_heap->Remember(previous, old_size);
	}
	return result;
}
extern "C" void __wrap_free(void* pointer)
{
	if (active_heap) active_heap->Forget(pointer);
	__real_free(pointer);
}
__attribute__((noinline)) void* operator new(size_t size) { if (void* p = std::malloc(size ? size : 1)) return p; throw std::bad_alloc(); }
__attribute__((noinline)) void* operator new[](size_t size) { return ::operator new(size); }
__attribute__((noinline)) void operator delete(void* p) noexcept { std::free(p); }
__attribute__((noinline)) void operator delete[](void* p) noexcept { std::free(p); }
__attribute__((noinline)) void operator delete(void* p, size_t) noexcept { std::free(p); }
__attribute__((noinline)) void operator delete[](void* p, size_t) noexcept { std::free(p); }
#endif


namespace
{
using json = Rhenium::JsonValue;
const std::string initialize = R"({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}})";

void Session(benchmark::State& state, bool incomplete, bool opening)
{
	std::string source = "// Unicode source: 😀é\r\n";
	for (int i = 0; i < state.range(0); ++i)
		source += "const i32 global" + std::to_string(i) + " = 1;\n";
	source += "void entry(i32 parameter) {\n";
	source += incomplete ? "parameter + ;\n}" : "parameter;\n}";
	const std::string uri = "file:///tmp/rhenium-editor-bench.rhn";
	const std::string open = json({{"jsonrpc", "2.0"}, {"method", "textDocument/didOpen"},
		{"params", {{"textDocument", {{"uri", uri}, {"languageId", "rhenium"},
		{"version", 1}, {"text", source}}}}}}).Dump();
	const std::string query = json({{"jsonrpc", "2.0"}, {"id", 2}, {"method", "textDocument/completion"},
		{"params", {{"textDocument", {{"uri", uri}}},
		{"position", {{"line", state.range(0) + 2}, {"character", incomplete ? 12 : 4}}}}}}).Dump();
	const std::string& operation = opening ? open : query;
	Rhenium::LspSession session;
	session.HandleMessage(initialize);
	session.HandleMessage(open);
	const auto warm = json::Parse(session.HandleMessage(query));
	if (!warm.IsArray() || warm.Empty() || !warm[0].Contains("result"))
		{ state.SkipWithError("completion setup failed"); return; }
	state.counters["completion_items"] = static_cast<double>(warm[0]["result"]["items"].Size());
	state.counters["source_bytes"] = static_cast<double>(source.size());
	for (auto _ : state)
	{
		auto output = session.HandleMessage(operation);
		benchmark::DoNotOptimize(output);
	}
#ifdef RHENIUM_HEAP_PROBE
	HeapProbe heap;
	active_heap = &heap;
	size_t retained, after, peak, calls, bytes;
	{
		Rhenium::LspSession measured;
		measured.HandleMessage(initialize);
		measured.HandleMessage(open);
		measured.HandleMessage(operation);
		retained = heap.bytes;
		heap.peak = retained;
		const size_t before_calls = heap.requests, before_bytes = heap.requested_bytes;
		measured.HandleMessage(operation);
		after = heap.bytes;
		peak = heap.peak;
		calls = heap.requests - before_calls;
		bytes = heap.requested_bytes - before_bytes;
	}
	active_heap = nullptr;
	state.counters["retained_before_bytes"] = retained;
	state.counters["retained_after_bytes"] = after;
	state.counters["request_peak_extra_bytes"] = peak - retained;
	state.counters["allocation_requests"] = calls;
	state.counters["requested_bytes"] = bytes;
	state.counters["live_after_session_bytes"] = heap.bytes;
#endif
}
BENCHMARK_CAPTURE(Session, CompleteValid, false, false)->Arg(1)->Arg(32)->Arg(512);
BENCHMARK_CAPTURE(Session, CompleteIncomplete, true, false)->Arg(1)->Arg(32)->Arg(512)->Arg(2048);
BENCHMARK_CAPTURE(Session, OpenValid, false, true)->Arg(1)->Arg(32)->Arg(512);
BENCHMARK_CAPTURE(Session, OpenIncomplete, true, true)->Arg(1)->Arg(32)->Arg(512);

void Mapping(benchmark::State& state, bool unicode)
{
	std::string source;
	for (int i = 0; i < state.range(0); ++i) source += unicode ? "Aé中😀Z" : "abcdef";
	source += "\r\nend";
	const auto lines = Rhenium::LspSource::ComputeLineStarts(source);
	const size_t offset = source.size() - 5;
	const int units = static_cast<int>(state.range(0)) * 6;
	auto operation = [&] {
		auto position = Rhenium::LspSource::PositionFromOffset(source, lines, offset);
		auto converted = Rhenium::LspSource::OffsetFromPosition(source, lines, 0, units);
		benchmark::DoNotOptimize(position);
		benchmark::DoNotOptimize(converted);
	};
	for (auto _ : state) operation();
#ifdef RHENIUM_HEAP_PROBE
	HeapProbe heap; active_heap = &heap; operation(); active_heap = nullptr;
	state.counters["allocation_requests"] = heap.requests;
	state.counters["requested_bytes"] = heap.requested_bytes;
	state.counters["live_after_operation_bytes"] = heap.bytes;
#endif
}
BENCHMARK_CAPTURE(Mapping, Ascii, false)->Arg(1)->Arg(256);
BENCHMARK_CAPTURE(Mapping, Unicode, true)->Arg(1)->Arg(256);

void ParseRanges(benchmark::State& state)
{
	std::string source = "void entry(u8[] values) {\n";
	for (int i = 0; i < state.range(0); ++i) source += "values[0..1];\n";
	source += "}";
	if (Rhenium::HasErrors(Rhenium::Parser(source).ParseModule().diagnostics))
		{ state.SkipWithError("range fixture syntax error"); return; }
	auto operation = [&] {
		auto parsed = Rhenium::Parser(source).ParseModule();
		benchmark::DoNotOptimize(parsed.module);
	};
	for (auto _ : state) operation();
#ifdef RHENIUM_HEAP_PROBE
	HeapProbe heap; active_heap = &heap; operation(); active_heap = nullptr;
	state.counters["allocation_requests"] = heap.requests;
	state.counters["requested_bytes"] = heap.requested_bytes;
	state.counters["live_after_operation_bytes"] = heap.bytes;
#endif
}
BENCHMARK(ParseRanges)->Arg(1)->Arg(128);
}
