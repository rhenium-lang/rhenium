#include "LSP.h"

#include "ModuleInterface.h"
#include "Parser.h"

#include <gtest/gtest.h>
#include "Json.h"

#include <unistd.h>

#include <algorithm>
#include <cctype>
#include <chrono>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

using json = Rhenium::JsonValue;

namespace
{
	std::vector<json> Send(Rhenium::LspSession& session, const json& message)
	{
		json result = json::Parse(session.HandleMessage(message.Dump()));
		EXPECT_TRUE(result.IsArray());
		std::vector<json> messages;
		for (const json& item: result.AsArray())
			messages.push_back(item);
		return messages;
	}

	const json* Response(const std::vector<json>& messages, int id)
	{
		for (const json& message: messages)
			if (message.IsObject() && message.Contains("id") && message.At("id").IsInt64()
			    && message.At("id").AsInt64() == id)
				return &message;
		return nullptr;
	}

	const json* Notification(const std::vector<json>& messages, std::string_view method)
	{
		for (const json& message: messages)
			if (message.IsObject() && message.Value("method", "") == method)
				return &message;
		return nullptr;
	}

	json Position(std::string_view source, std::string_view needle, std::size_t within = 0)
	{
		const std::size_t found = source.find(needle);
		if (found == std::string_view::npos)
			throw std::runtime_error("test needle not found");
		const std::size_t target = found + within;
		int               line   = 0;
		int               column = 0;
		for (std::size_t index = 0; index < target;)
		{
			const unsigned char first = static_cast<unsigned char>(source[index]);
			if (first == '\n')
			{
				++line;
				column = 0;
				++index;
				continue;
			}
			if (first < 0x80)
			{
				++column;
				++index;
			}
			else if ((first & 0xf0) == 0xf0)
			{
				column += 2;
				index  += 4;
			}
			else if ((first & 0xe0) == 0xe0)
			{
				++column;
				index += 3;
			}
			else
			{
				++column;
				index += 2;
			}
		}
		return {
			{     "line",   line},
			{"character", column}
		};
	}

	json Initialize(Rhenium::LspSession& session, int id = 1)
	{
		const auto messages = Send(
			session,
			{
				{"jsonrpc",          "2.0"},
				{     "id",             id},
				{ "method",   "initialize"},
				{ "params", json::Object()}
        }
		);
		const json* response = Response(messages, id);
		if (response == nullptr)
			throw std::runtime_error("initialize response missing");
		return *response;
	}

	std::vector<json> Open(
		Rhenium::LspSession& session,
		const std::string&    uri,
		const std::string&    source
	)
	{
		return Send(
			session,
			{
				{"jsonrpc",									  "2.0"                           },
				{ "method",												"textDocument/didOpen"},
				{ "params",
		         {{"textDocument",
                 {{"uri", uri}, {"languageId", "rhenium"}, {"version", 1}, {"text", source}}}}  }
        }
		);
	}

	std::string Frame(const json& message, std::string_view header = "Content-Length")
	{
		const std::string payload = message.Dump();
		return std::string(header) + ": " + std::to_string(payload.size()) + "\r\n\r\n" + payload;
	}

	std::vector<json> ParseFrames(std::string_view wire)
	{
		std::vector<json> result;
		std::size_t       cursor = 0;
		while (cursor < wire.size())
		{
			const std::size_t header_end = wire.find("\r\n\r\n", cursor);
			if (header_end == std::string_view::npos)
				break;
			const std::string header(wire.substr(cursor, header_end - cursor));
			const std::size_t colon = header.find(':');
			if (colon == std::string::npos)
				break;
			const std::size_t length =
				static_cast<std::size_t>(std::stoull(header.substr(colon + 1)));
			cursor = header_end + 4;
			if (cursor + length > wire.size())
				break;
			result.push_back(json::Parse(wire.substr(cursor, length)));
			cursor += length;
		}
		return result;
	}

	TEST(RheniumLsp, AdvertisesExactlyTheImplementedLanguageSurface)
	{
		Rhenium::LspSession session;
		const json           response     = Initialize(session);
		const json&          capabilities = response["result"]["capabilities"];
		EXPECT_EQ(capabilities["positionEncoding"], "utf-16");
		EXPECT_EQ(capabilities["textDocumentSync"]["change"], 1);
		EXPECT_TRUE(capabilities["documentFormattingProvider"].AsBool());
		EXPECT_TRUE(capabilities["documentSymbolProvider"].AsBool());
		EXPECT_TRUE(capabilities["hoverProvider"].AsBool());
		EXPECT_TRUE(capabilities["definitionProvider"].AsBool());
		EXPECT_TRUE(capabilities["referencesProvider"].AsBool());
		EXPECT_TRUE(capabilities["renameProvider"]["prepareProvider"].AsBool());
		EXPECT_TRUE(capabilities.Contains("completionProvider"));
		EXPECT_FALSE(capabilities.Contains("codeActionProvider"));
		EXPECT_EQ(response["result"]["serverInfo"]["name"], "rhenium-lsp");
	}

	TEST(RheniumLsp, PublishesTypeDiagnosticsWithUtf16Ranges)
	{
		Rhenium::LspSession session;
		Initialize(session);
		const std::string source =
			"/* 😀 */ u16 bad(u8 narrow, u16 wide) { return narrow + wide; }\n";
		const std::string uri          = Rhenium::LspPathToUri("/tmp/rhenium lsp/type error.rhn");
		const auto        messages     = Open(session, uri, source);
		const json*       notification = Notification(messages, "textDocument/publishDiagnostics");
		ASSERT_NE(notification, nullptr);
		const json& diagnostics = (*notification)["params"]["diagnostics"];
		ASSERT_FALSE(diagnostics.Empty());
		EXPECT_EQ(diagnostics.Front()["source"], "rhenium");
		EXPECT_EQ(diagnostics.Front()["code"], "type");
		EXPECT_NE(
			diagnostics.Front()["message"].Get<std::string>().find("same exact type"),
			std::string::npos
		);
		EXPECT_EQ(diagnostics.Front()["range"]["start"], Position(source, "narrow + wide"));
		EXPECT_EQ((*notification)["params"]["version"], 1);
	}

	TEST(RheniumLsp, EndOfFileDiagnosticsKeepTheirEmptyInBoundsRange)
	{
		for (const std::string source: {
				 "i32 main() {", "i32 main() {\r\n", "i32 main() { return /* 😀 */",
			 })
		{
			SCOPED_TRACE(source);
			Rhenium::LspSession session;
			Initialize(session);
			const auto messages = Open(session, Rhenium::LspPathToUri("/tmp/eof-range.rhn"), source);
			const json* notification = Notification(messages, "textDocument/publishDiagnostics");
			ASSERT_NE(notification, nullptr);
			const json end = Position(source, "", source.size());
			bool found = false;
			for (const auto& diagnostic: (*notification)["params"]["diagnostics"].AsArray())
				if (diagnostic["range"]["start"] == end)
				{
					found = true;
					EXPECT_EQ(diagnostic["range"]["end"], end);
				}
			EXPECT_TRUE(found);
		}
	}

	TEST(RheniumLsp, PublishesProofDiagnosticsWithExactRangesAndExplanations)
	{
		Rhenium::LspSession session;
		Initialize(session);
		const std::string source       = R"rhn(/* 😀 */ u8 increment(u8 value) {
    return value + 1u8;
}
)rhn";
		const std::string uri          = Rhenium::LspPathToUri("/tmp/rhenium lsp/proof error.rhn");
		const auto        messages     = Open(session, uri, source);
		const json*       notification = Notification(messages, "textDocument/publishDiagnostics");
		ASSERT_NE(notification, nullptr);
		const json& diagnostics = (*notification)["params"]["diagnostics"];
		ASSERT_EQ(diagnostics.Size(), 1u);
		const json& diagnostic = diagnostics.Front();
		EXPECT_EQ(diagnostic["severity"], 1);
		EXPECT_EQ(diagnostic["source"], "rhenium");
		EXPECT_EQ(diagnostic["code"], "proof");
		const std::string message = diagnostic["message"].Get<std::string>();
		EXPECT_NE(message.find("cannot establish that `+` does not overflow"), std::string::npos);
		EXPECT_NE(message.find("requires"), std::string::npos);
		EXPECT_NE(message.find("wrapping"), std::string::npos);
		EXPECT_EQ(diagnostic["range"]["start"], Position(source, "value + 1u8"));
		EXPECT_EQ(
			diagnostic["range"]["end"],
			Position(source, "value + 1u8", std::string_view("value + 1u8").size())
		);
		EXPECT_EQ((*notification)["params"]["version"], 1);
	}

	TEST(RheniumLsp, PublishesCForIterationProofErrorsWhileEditing)
	{
		Rhenium::LspSession session;
		Initialize(session);
		const std::string source       = R"rhn(void unchecked_loop() {
    for (u8 index = 0u8; true; index += 1u8) {
        continue;
    }
}
)rhn";
		const std::string uri          = Rhenium::LspPathToUri("/tmp/c-for-proof-error.rhn");
		const auto        messages     = Open(session, uri, source);
		const json*       notification = Notification(messages, "textDocument/publishDiagnostics");
		ASSERT_NE(notification, nullptr);
		const json& diagnostics = (*notification)["params"]["diagnostics"];
		ASSERT_EQ(diagnostics.Size(), 1u);
		EXPECT_EQ(diagnostics.Front()["code"], "proof");
		EXPECT_NE(
			diagnostics.Front()["message"].Get<std::string>().find(
				"cannot establish that `+=` does not overflow"
			),
			std::string::npos
		);
		EXPECT_EQ(diagnostics.Front()["range"]["start"], Position(source, "index += 1u8"));
	}

	TEST(RheniumLsp, PublishesAnImpossibleConditionAtTheExactBooleanTerm)
	{
		Rhenium::LspSession session;
		Initialize(session);
		const std::string source       = R"rhn(u32 classify(u32 n, u32 k) {
    if (k < 0 || k > n) {
        return 0u32;
    }
    return 1u32;
}
)rhn";
		const std::string uri          = Rhenium::LspPathToUri("/tmp/impossible-condition.rhn");
		const auto        messages     = Open(session, uri, source);
		const json*       notification = Notification(messages, "textDocument/publishDiagnostics");
		ASSERT_NE(notification, nullptr);
		const json& diagnostics = (*notification)["params"]["diagnostics"];
		ASSERT_EQ(diagnostics.Size(), 1u);
		const json& diagnostic = diagnostics.Front();
		EXPECT_EQ(diagnostic["severity"], 1);
		EXPECT_EQ(diagnostic["code"], "proof");
		EXPECT_NE(
			diagnostic["message"].Get<std::string>().find("provably always false"),
			std::string::npos
		);
		EXPECT_NE(
			diagnostic["message"].Get<std::string>().find("0..4294967295"),
			std::string::npos
		);
		EXPECT_EQ(diagnostic["range"]["start"], Position(source, "k < 0"));
		EXPECT_EQ(
			diagnostic["range"]["end"],
			Position(source, "k < 0", std::string_view("k < 0").size())
		);
		EXPECT_EQ((*notification)["params"]["version"], 1);
	}

	TEST(RheniumLsp, PublishesContextualIntegerErrorsAtTheIdealExpressions)
	{
		Rhenium::LspSession session;
		Initialize(session);
		const std::string source   = R"rhn(u8 too_large() { return 256; }
void ambiguous() { 1 + 2; }
)rhn";
		const std::string uri      = Rhenium::LspPathToUri("/tmp/contextual-integer-errors.rhn");
		const auto        messages = Open(session, uri, source);
		const json*       notification = Notification(messages, "textDocument/publishDiagnostics");
		ASSERT_NE(notification, nullptr);
		const json& diagnostics = (*notification)["params"]["diagnostics"];
		ASSERT_EQ(diagnostics.Size(), 2u);

		const json* fitting   = nullptr;
		const json* ambiguous = nullptr;
		for (const json& diagnostic: diagnostics.AsArray())
		{
			const std::string message = diagnostic["message"].Get<std::string>();
			if (message.find("does not fit u8") != std::string::npos)
				fitting = &diagnostic;
			if (message.find("cannot infer a concrete type") != std::string::npos)
				ambiguous = &diagnostic;
		}
		ASSERT_NE(fitting, nullptr);
		ASSERT_NE(ambiguous, nullptr);
		EXPECT_EQ((*fitting)["code"], "type");
		EXPECT_EQ((*fitting)["range"]["start"], Position(source, "256"));
		EXPECT_EQ((*ambiguous)["code"], "type");
		EXPECT_EQ((*ambiguous)["range"]["start"], Position(source, "1 + 2"));
	}

	TEST(RheniumLsp, PublishesAContractContradictionAtTheExactRelation)
	{
		Rhenium::LspSession session;
		Initialize(session);
		const std::string source       = R"rhn(u32 difference(u32 n, u32 k)
requires k <= n
{
    if (k > n) {
        return 0u32;
    }
    return n - k;
}
)rhn";
		const std::string uri          = Rhenium::LspPathToUri("/tmp/contract-contradiction.rhn");
		const auto        messages     = Open(session, uri, source);
		const json*       notification = Notification(messages, "textDocument/publishDiagnostics");
		ASSERT_NE(notification, nullptr);
		const json& diagnostics = (*notification)["params"]["diagnostics"];
		ASSERT_EQ(diagnostics.Size(), 1u);
		const json& diagnostic = diagnostics.Front();
		EXPECT_EQ(diagnostic["severity"], 1);
		EXPECT_EQ(diagnostic["code"], "proof");
		const std::string message = diagnostic["message"].Get<std::string>();
		EXPECT_NE(message.find("provably always false"), std::string::npos);
		EXPECT_NE(message.find("less than or equal"), std::string::npos);
		EXPECT_EQ(diagnostic["range"]["start"], Position(source, "k > n"));
		EXPECT_EQ(
			diagnostic["range"]["end"],
			Position(source, "k > n", std::string_view("k > n").size())
		);
		EXPECT_EQ((*notification)["params"]["version"], 1);
	}

	TEST(RheniumLsp, PublishesARedundantRequiresClauseAtItsExactExpression)
	{
		Rhenium::LspSession session;
		Initialize(session);
		const std::string source       = R"rhn(void constrained(u32 n, u32 k)
requires k <= n
requires n < u32.max
requires k < u32.max
{
}
)rhn";
		const std::string uri          = Rhenium::LspPathToUri("/tmp/redundant-requires.rhn");
		const auto        messages     = Open(session, uri, source);
		const json*       notification = Notification(messages, "textDocument/publishDiagnostics");
		ASSERT_NE(notification, nullptr);
		const json& diagnostics = (*notification)["params"]["diagnostics"];
		ASSERT_EQ(diagnostics.Size(), 1u);
		const json& diagnostic = diagnostics.Front();
		EXPECT_EQ(diagnostic["severity"], 1);
		EXPECT_EQ(diagnostic["code"], "proof");
		const std::string message = diagnostic["message"].Get<std::string>();
		EXPECT_NE(message.find("redundant `requires` clause"), std::string::npos);
		EXPECT_NE(message.find("preceding `requires` clauses"), std::string::npos);
		EXPECT_EQ(diagnostic["range"]["start"], Position(source, "k < u32.max"));
		EXPECT_EQ(
			diagnostic["range"]["end"],
			Position(source, "k < u32.max", std::string_view("k < u32.max").size())
		);
		EXPECT_EQ((*notification)["params"]["version"], 1);
	}

	TEST(RheniumLsp, ChangeRechecksAndCloseClearsDiagnostics)
	{
		Rhenium::LspSession session;
		Initialize(session);
		const std::string uri = Rhenium::LspPathToUri("/tmp/change.rhn");
		Open(session, uri, "i32 main() { return missing; }\n");
		const std::string valid    = "i32 main() { return 0i32; }\n";
		auto              messages = Send(
            session,
            {
                {"jsonrpc",                         "2.0"                           },
                { "method",                                 "textDocument/didChange"},
                { "params",
                 {{"textDocument", {{"uri", uri}, {"version", 2}}},
                 {"contentChanges", json::Array({{{"text", valid}}})}}              }
        }
        );
		const json* diagnostics = Notification(messages, "textDocument/publishDiagnostics");
		ASSERT_NE(diagnostics, nullptr);
		EXPECT_TRUE((*diagnostics)["params"]["diagnostics"].Empty());

		messages = Send(
			session,
			{
				{"jsonrpc",							  "2.0"},
				{ "method",            "textDocument/didClose"},
				{ "params", {{"textDocument", {{"uri", uri}}}}}
        }
		);
		diagnostics = Notification(messages, "textDocument/publishDiagnostics");
		ASSERT_NE(diagnostics, nullptr);
		EXPECT_TRUE((*diagnostics)["params"]["diagnostics"].Empty());
	}

	TEST(RheniumLsp, ChangeImmediatelyPublishesAndClearsProofDiagnosticsAtItsVersion)
	{
		Rhenium::LspSession session;
		Initialize(session);
		const std::string uri = Rhenium::LspPathToUri("/tmp/live-proof.rhn");
		Open(session, uri, "u8 increment(u8 value) { return value; }\n");

		const std::string unsafe   = "u8 increment(u8 value) { return value + 1u8; }\n";
		auto              messages = Send(
            session,
            {
                {"jsonrpc",                          "2.0"                           },
                { "method",                                  "textDocument/didChange"},
                { "params",
                 {{"textDocument", {{"uri", uri}, {"version", 2}}},
                 {"contentChanges", json::Array({{{"text", unsafe}}})}}              }
        }
        );
		const json* notification = Notification(messages, "textDocument/publishDiagnostics");
		ASSERT_NE(notification, nullptr);
		EXPECT_EQ((*notification)["params"]["version"], 2);
		const json& proof_diagnostics = (*notification)["params"]["diagnostics"];
		ASSERT_EQ(proof_diagnostics.Size(), 1u);
		EXPECT_EQ(proof_diagnostics.Front()["code"], "proof");
		EXPECT_EQ(proof_diagnostics.Front()["range"]["start"], Position(unsafe, "value + 1u8"));

		const std::string safe = "u8 increment(u8 value) { return value; }\n";
		messages               = Send(
            session,
            {
                {"jsonrpc",                         "2.0"                           },
                { "method",                                 "textDocument/didChange"},
                { "params",
                 {{"textDocument", {{"uri", uri}, {"version", 3}}},
                 {"contentChanges", json::Array({{{"text", safe}}})}}               }
        }
        );
		notification = Notification(messages, "textDocument/publishDiagnostics");
		ASSERT_NE(notification, nullptr);
		EXPECT_EQ((*notification)["params"]["version"], 3);
		EXPECT_TRUE((*notification)["params"]["diagnostics"].Empty());
	}

	TEST(RheniumLsp, FormatsSyntacticallyValidCodeEvenWhenTypesAreInvalid)
	{
		Rhenium::LspSession session;
		Initialize(session);
		const std::string uri    = Rhenium::LspPathToUri("/tmp/format.rhn");
		const std::string source = "u16 bad(u8 a,u16 b){return a+b;}";
		Open(session, uri, source);
		const auto messages = Send(
			session,
			{
				{"jsonrpc",             "2.0"                           },
				{     "id",											2},
				{ "method",                    "textDocument/formatting"},
				{ "params",
		         {{"textDocument", {{"uri", uri}}},
                 {"options", {{"tabSize", 4}, {"insertSpaces", true}}}} }
        }
		);
		const json* response = Response(messages, 2);
		ASSERT_NE(response, nullptr);
		ASSERT_EQ((*response)["result"].Size(), 1u);
		EXPECT_NE(
			(*response)["result"][0]["newText"].Get<std::string>().find("return a + b;"),
			std::string::npos
		);

		const std::string invalid = "i32 main( {";
		Open(session, uri, invalid);
		const auto invalid_messages = Send(
			session,
			{
				{"jsonrpc",														   "2.0"},
				{     "id",															   3},
				{ "method",									   "textDocument/formatting"},
				{ "params", {{"textDocument", {{"uri", uri}}}, {"options", json::Object()}}}
        }
		);
		ASSERT_NE(Response(invalid_messages, 3), nullptr);
		EXPECT_TRUE((*Response(invalid_messages, 3))["result"].Empty());
	}

	TEST(RheniumLsp, ReportsTopLevelSymbolsAndEnumChildrenWithExactSelections)
	{
		Rhenium::LspSession session;
		Initialize(session);
		const std::string source = R"rhn(module symbols;
enum State: u8 { idle, busy }
const u8[2] tag = b"TN";
i32 main() { return 0i32; }
)rhn";
		const std::string uri    = Rhenium::LspPathToUri("/tmp/symbols.rhn");
		Open(session, uri, source);
		const auto messages = Send(
			session,
			{
				{"jsonrpc",							  "2.0"},
				{     "id",								  4},
				{ "method",      "textDocument/documentSymbol"},
				{ "params", {{"textDocument", {{"uri", uri}}}}}
        }
		);
		const json* response = Response(messages, 4);
		ASSERT_NE(response, nullptr);
		const json& symbols = (*response)["result"];
		ASSERT_EQ(symbols.Size(), 3u);
		auto state = std::find_if(
			symbols.AsArray().begin(),
			symbols.AsArray().end(),
			[](const json& symbol) { return symbol.Value("name", "") == "State"; }
		);
		ASSERT_NE(state, symbols.AsArray().end());
		EXPECT_EQ((*state)["selectionRange"]["start"], Position(source, "State"));
		ASSERT_EQ((*state)["children"].Size(), 2u);
		EXPECT_EQ((*state)["children"][1]["name"], "busy");
	}

	TEST(RheniumLsp, HoverCoversDeclarationsReferencesAndHostedBuiltins)
	{
		Rhenium::LspSession session;
		Initialize(session);
		const std::string source = R"rhn(i32 twice(i32 value) { return value + value; }
export c++ float32 identity(float32 value) { return value; }
i32 main() { print(b"ok"); return twice(2i32); }
spec u32 double_spec(u32 x) requires x <= 100 { return x + x; }
u32 coefficient(u32 n) requires n <= 100 requires double_spec(n) <= 200 { return 0; }
)rhn";
		const std::string uri    = Rhenium::LspPathToUri("/tmp/hover.rhn");
		Open(session, uri, source);
		auto hover = [&](int id, std::string_view needle, std::size_t within = 0)
		{
			return Send(
				session,
				{
					{"jsonrpc",  "2.0"                               },
					{     "id",									id},
					{ "method",                  "textDocument/hover"},
					{ "params",
			         {{"textDocument", {{"uri", uri}}},
                     {"position", Position(source, needle, within)}} }
            }
			);
		};
		auto        messages = hover(5, "twice(2", 1);
		const json* response = Response(messages, 5);
		ASSERT_NE(response, nullptr);
		EXPECT_NE(
			(*response)["result"]["contents"]["value"].Get<std::string>().find(
				"i32 twice(i32 value)"
			),
			std::string::npos
		);

		messages = hover(6, "print", 1);
		response = Response(messages, 6);
		ASSERT_NE(response, nullptr);
		EXPECT_NE(
			(*response)["result"]["contents"]["value"].Get<std::string>().find("standard output"),
			std::string::npos
		);

		messages = hover(7, "float32", 1);
		response = Response(messages, 7);
		ASSERT_NE(response, nullptr);
		EXPECT_NE(
			(*response)["result"]["contents"]["value"].Get<std::string>().find("IEEE 754 binary32"),
			std::string::npos
		);

		messages = hover(8, "identity", 1);
		response = Response(messages, 8);
		ASSERT_NE(response, nullptr);
		EXPECT_NE(
			(*response)["result"]["contents"]["value"].Get<std::string>().find(
				"export c++ float32 identity(float32 value)"
			),
			std::string::npos
		);

		messages = hover(9, "double_spec(n)", 1);
		response = Response(messages, 9);
		ASSERT_NE(response, nullptr);
		EXPECT_NE(
			(*response)["result"]["contents"]["value"].Get<std::string>().find(
				"spec u32 double_spec(u32 x)"
			),
			std::string::npos
		);
	}

	TEST(RheniumLsp, RuntimeArrayExtentsParticipateInHoverDefinitionAndReferences)
	{
		Rhenium::LspSession session;
		Initialize(session);
		const std::string source      = R"rhn(u8 first(usize count)
requires count > 0usize
{
    u8[count] values;
    values[0usize] = 9u8;
    return values[0usize];
}
)rhn";
		const std::string uri         = Rhenium::LspPathToUri("/tmp/runtime-array.rhn");
		auto              opened      = Open(session, uri, source);
		const json*       diagnostics = Notification(opened, "textDocument/publishDiagnostics");
		ASSERT_NE(diagnostics, nullptr);
		EXPECT_TRUE((*diagnostics)["params"]["diagnostics"].Empty());

		auto messages = Send(
			session,
			{
				{"jsonrpc",									  "2.0"                           },
				{     "id",																	31},
				{ "method",												  "textDocument/hover"},
				{ "params",
		         {{"textDocument", {{"uri", uri}}}, {"position", Position(source, "values;", 1)}}}
        }
		);
		const json* response = Response(messages, 31);
		ASSERT_NE(response, nullptr);
		EXPECT_NE(
			(*response)["result"]["contents"]["value"].Get<std::string>().find(
				"u8[count] values"
			),
			std::string::npos
		);

		messages = Send(
			session,
			{
				{"jsonrpc",									  "2.0"                           },
				{     "id",																	32},
				{ "method",											 "textDocument/definition"},
				{ "params",
		         {{"textDocument", {{"uri", uri}}}, {"position", Position(source, "[count]", 2)}}}
        }
		);
		response = Response(messages, 32);
		ASSERT_NE(response, nullptr);
		ASSERT_EQ((*response)["result"].Size(), 1u);
		EXPECT_EQ((*response)["result"][0]["range"]["start"], Position(source, "count)"));

		messages = Send(
			session,
			{
				{"jsonrpc",   "2.0"                           },
				{     "id",								 33},
				{ "method",          "textDocument/references"},
				{ "params",
		         {{"textDocument", {{"uri", uri}}},
                 {"position", Position(source, "[count]", 2)},
                 {"context", {{"includeDeclaration", true}}}} }
        }
		);
		response = Response(messages, 33);
		ASSERT_NE(response, nullptr);
		EXPECT_EQ((*response)["result"].Size(), 3u);
	}

	TEST(RheniumLsp, DefinitionReferencesAndRenameShareOneResolvedIdentity)
	{
		Rhenium::LspSession session;
		Initialize(session);
		const std::string source = R"rhn(i32 sum(i32 value) {
    i32 total = value;
    total += value;
    return total;
}
)rhn";
		const std::string uri    = Rhenium::LspPathToUri("/tmp/identity.rhn");
		Open(session, uri, source);
		const json cursor = Position(source, "total +=", 1);

		auto messages = Send(
			session,
			{
				{"jsonrpc",													"2.0"},
				{     "id",														7},
				{ "method",								"textDocument/definition"},
				{ "params", {{"textDocument", {{"uri", uri}}}, {"position", cursor}}}
        }
		);
		const json* response = Response(messages, 7);
		ASSERT_NE(response, nullptr);
		ASSERT_EQ((*response)["result"].Size(), 1u);
		EXPECT_EQ((*response)["result"][0]["range"]["start"], Position(source, "total ="));

		messages = Send(
			session,
			{
				{"jsonrpc",   "2.0"                           },
				{     "id",								  8},
				{ "method",          "textDocument/references"},
				{ "params",
		         {{"textDocument", {{"uri", uri}}},
                 {"position", cursor},
                 {"context", {{"includeDeclaration", true}}}} }
        }
		);
		response = Response(messages, 8);
		ASSERT_NE(response, nullptr);
		EXPECT_EQ((*response)["result"].Size(), 3u);

		messages = Send(
			session,
			{
				{"jsonrpc",									 "2.0"                           },
				{     "id",																	9},
				{ "method",												"textDocument/rename"},
				{ "params",
		         {{"textDocument", {{"uri", uri}}}, {"position", cursor}, {"newName", "result"}}}
        }
		);
		response = Response(messages, 9);
		ASSERT_NE(response, nullptr);
		EXPECT_EQ((*response)["result"]["changes"][uri].Size(), 3u);
		for (const json& edit: (*response)["result"]["changes"][uri].AsArray())
			EXPECT_EQ(edit["newText"], "result");

		messages = Send(
			session,
			{
				{"jsonrpc",										"2.0"                           },
				{     "id",																	  10},
				{ "method",												   "textDocument/rename"},
				{ "params",
		         {{"textDocument", {{"uri", uri}}}, {"position", cursor}, {"newName", "not-valid"}}}
        }
		);
		EXPECT_TRUE((*Response(messages, 10))["result"].IsNull());
	}

	TEST(RheniumLsp, ResolvesCForInitializerAcrossConditionIterationAndBody)
	{
		Rhenium::LspSession session;
		Initialize(session);
		const std::string source      = R"rhn(void scan(const u8[] input) {
    for (usize index = 0usize; index < input.len; index += 1usize) {
        if (input[index] == 0u8) { continue; }
    }
}
)rhn";
		const std::string uri         = Rhenium::LspPathToUri("/tmp/c-for-identity.rhn");
		const auto        opened      = Open(session, uri, source);
		const json*       diagnostics = Notification(opened, "textDocument/publishDiagnostics");
		ASSERT_NE(diagnostics, nullptr);
		EXPECT_TRUE((*diagnostics)["params"]["diagnostics"].Empty());

		auto messages = Send(
			session,
			{
				{"jsonrpc",								   "2.0"                           },
				{     "id",																 41},
				{ "method",										  "textDocument/definition"},
				{ "params",
		         {{"textDocument", {{"uri", uri}}}, {"position", Position(source, "index <")}}}
        }
		);
		const json* response = Response(messages, 41);
		ASSERT_NE(response, nullptr);
		ASSERT_EQ((*response)["result"].Size(), 1u);
		EXPECT_EQ((*response)["result"][0]["range"]["start"], Position(source, "index ="));

		messages = Send(
			session,
			{
				{"jsonrpc",   "2.0"                           },
				{     "id",								 42},
				{ "method",          "textDocument/references"},
				{ "params",
		         {{"textDocument", {{"uri", uri}}},
                 {"position", Position(source, "index <")},
                 {"context", {{"includeDeclaration", true}}}} }
        }
		);
		response = Response(messages, 42);
		ASSERT_NE(response, nullptr);
		EXPECT_EQ((*response)["result"].Size(), 4u);
	}

	TEST(RheniumLsp, ResolvesGotoTargetsToFunctionLocalLabels)
	{
		Rhenium::LspSession session;
		Initialize(session);
		const std::string source = R"rhn(i32 main() {
    goto finish;
finish:
    return 0i32;
}
)rhn";
		const std::string uri    = Rhenium::LspPathToUri("/tmp/goto-definition.rhn");
		Open(session, uri, source);
		const auto messages = Send(
			session,
			{
				{"jsonrpc",        "2.0"                           },
				{     "id",									  20},
				{ "method",               "textDocument/definition"},
				{ "params",
		         {{"textDocument", {{"uri", uri}}},
                 {"position", Position(source, "goto finish", 6)}} }
        }
		);
		const json* response = Response(messages, 20);
		ASSERT_NE(response, nullptr);
		ASSERT_EQ((*response)["result"].Size(), 1u);
		EXPECT_EQ((*response)["result"][0]["range"]["start"], Position(source, "\nfinish:", 1));
	}

	TEST(RheniumLsp, ResolvesEnumTypesAndShorthandCases)
	{
		Rhenium::LspSession session;
		Initialize(session);
		const std::string source = R"rhn(enum State: u8 { idle, busy }
State choose(bool active) {
    return active ? .busy : .idle;
}
)rhn";
		const std::string uri    = Rhenium::LspPathToUri("/tmp/enum.rhn");
		Open(session, uri, source);
		for (const auto& query: std::vector<std::pair<std::string, std::string>>{
				 {"State choose", "State"},
				 {       ".busy",  "busy"}
        })
		{
			const auto messages = Send(
				session,
				{
					{"jsonrpc",                               "2.0"                               },
					{     "id",																 11},
					{ "method",										  "textDocument/definition"},
					{ "params",
			         {{"textDocument", {{"uri", uri}}},
                     {"position", Position(source, query.first, query.first == ".busy" ? 2 : 1)}} }
            }
			);
			const json* response = Response(messages, 11);
			ASSERT_NE(response, nullptr);
			ASSERT_EQ((*response)["result"].Size(), 1u);
			EXPECT_EQ((*response)["result"][0]["range"]["start"], Position(source, query.second));
		}
	}

	TEST(RheniumLsp, CompletionHonorsLexicalScopeAndDeclarationOrder)
	{
		Rhenium::LspSession session;
		Initialize(session);
		const std::string source = R"rhn(const u8 global_value = 1u8;
i32 first(i32 parameter) {
    i32 before = parameter;
    wrapping {
        before += 1i32;
    }
    i32 after = 2i32;
    return before;
}
i32 sibling() { i32 hidden = 0i32; return hidden; }
)rhn";
		const std::string uri    = Rhenium::LspPathToUri("/tmp/completion.rhn");
		Open(session, uri, source);
		const auto messages = Send(
			session,
			{
				{"jsonrpc",										"2.0"                           },
				{     "id",																	  12},
				{ "method",											   "textDocument/completion"},
				{ "params",
		         {{"textDocument", {{"uri", uri}}}, {"position", Position(source, "before +=", 1)}}}
        }
		);
		const json* response = Response(messages, 12);
		ASSERT_NE(response, nullptr);
		const json& items = (*response)["result"]["items"];
		auto        has   = [&](std::string_view name)
		{
			return std::any_of(
				items.AsArray().begin(),
				items.AsArray().end(),
				[&](const json& item) { return item.Value("label", "") == name; }
			);
		};
		EXPECT_TRUE(has("before"));
		EXPECT_TRUE(has("parameter"));
		EXPECT_TRUE(has("global_value"));
		EXPECT_TRUE(has("print"));
		EXPECT_TRUE(has("spec"));
		EXPECT_TRUE(has("lemma"));
		EXPECT_TRUE(has("forall"));
		EXPECT_TRUE(has("float32"));
		EXPECT_TRUE(has("float64"));
		EXPECT_TRUE(has("requires"));
		EXPECT_TRUE(has("wrapping"));
		EXPECT_FALSE(has("after"));
		EXPECT_FALSE(has("hidden"));
	}

	json CompletionItems(Rhenium::LspSession& session, const std::string& uri, const json& position)
	{
		const auto messages = Send(session, {
			{"jsonrpc", "2.0"}, {"id", 91}, {"method", "textDocument/completion"},
			{"params", {{"textDocument", {{"uri", uri}}}, {"position", position}}},
		});
		EXPECT_EQ(messages.size(), 1u) << "completion must not publish recovered diagnostics";
		const json* response = Response(messages, 91);
		if (!response) throw std::runtime_error("completion response missing");
		return response->At("result").At("items");
	}

	bool HasCompletion(const json& items, std::string_view name)
	{
		return std::any_of(items.AsArray().begin(), items.AsArray().end(), [&](const json& item) {
			return item.Value("label", "") == name;
		});
	}

	json RemoveCompletionMarker(std::string& source)
	{
		const json position = Position(source, "@");
		source.erase(source.find('@'), 1);
		return position;
	}

	TEST(RheniumLsp, IncompleteEditsRecoverParametersLocalsAndModuleNames)
	{
		const std::string tails[] = {
			"return parameter + @; }", "before.@", "entry(@", "values[0..@]", "@   \n",
			"wrapping { i32 nested = before; @   \n",
			"for (u8 loop_index in values) { @   \n",
			"for (i32 loop_index = 0; true; loop_index += 1) { @   \n",
			"/* // inside a closed comment */ @ \n", "// done\n@ \n",
		};
		for (const auto& tail : tails)
		{
			SCOPED_TRACE(tail);
			Rhenium::LspSession session;
			Initialize(session);
			const std::string uri = "file:///tmp/recovery.rhn";
			std::string source = "// 😀é\r\nconst i32 module_value = 1;\r\ni32 entry(i32 parameter) { "
				"i32 before = parameter; " + tail;
			const json position = RemoveCompletionMarker(source);
			const auto opened = Open(session, uri, source);
			const json* diagnostics = Notification(opened, "textDocument/publishDiagnostics");
			ASSERT_NE(diagnostics, nullptr);
			ASSERT_FALSE(diagnostics->At("params").At("diagnostics").Empty());
			const json items = CompletionItems(session, uri, position);
			for (const char* name : {"module_value", "entry", "parameter", "before", "print"})
				EXPECT_TRUE(HasCompletion(items, name)) << name;
			if (tail.compare(0, 8, "wrapping") == 0) { EXPECT_TRUE(HasCompletion(items, "nested")); }
			if (tail.compare(0, 3, "for") == 0) { EXPECT_TRUE(HasCompletion(items, "loop_index")); }
			EXPECT_FALSE(HasCompletion(items, "<error>"));
		}
	}

	TEST(RheniumLsp, RecoveredCompletionPreservesScopesAndDeclarationOrder)
	{
		Rhenium::LspSession session;
		Initialize(session);
		const std::string uri = "file:///tmp/recovery-scope.rhn";
		std::string source = "i32 sibling() { i32 hidden = 1; return hidden; }\n"
			"i32 entry(i32 parameter) { wrapping { i32 gone = 1; } "
			"i32 before = parameter; return parameter + @; i32 after = 2; }";
		const json position = RemoveCompletionMarker(source);
		Open(session, uri, source);
		const json items = CompletionItems(session, uri, position);
		EXPECT_TRUE(HasCompletion(items, "before"));
		EXPECT_TRUE(HasCompletion(items, "parameter"));
		EXPECT_TRUE(HasCompletion(items, "sibling"));
		for (const char* name : {"hidden", "gone", "after", "<error>"})
			EXPECT_FALSE(HasCompletion(items, name)) << name;
	}

	TEST(RheniumLsp, RecoveredCompletionDoesNotRepairAuthoritativeAnalysis)
	{
		Rhenium::LspSession session;
		Initialize(session);
		const std::string uri = "file:///tmp/recovery-diagnostics.rhn";
		std::string source = "i32 entry(i32 parameter) { return parameter + @; }";
		const json position = RemoveCompletionMarker(source);
		const auto before = Open(session, uri, source);
		const json* published = Notification(before, "textDocument/publishDiagnostics");
		ASSERT_NE(published, nullptr);
		ASSERT_FALSE(published->At("params").At("diagnostics").Empty());
		const json expected = published->At("params");
		const json items = CompletionItems(session, uri, position);
		EXPECT_TRUE(HasCompletion(items, "parameter"));
		EXPECT_EQ(items, CompletionItems(session, uri, position));
		const auto formatted = Send(session, {{"jsonrpc", "2.0"}, {"id", 92},
			{"method", "textDocument/formatting"}, {"params", {{"textDocument", {{"uri", uri}}}}}});
		ASSERT_NE(Response(formatted, 92), nullptr);
		EXPECT_TRUE(Response(formatted, 92)->At("result").Empty());
		const auto navigation = Send(session, {{"jsonrpc", "2.0"}, {"id", 93},
			{"method", "textDocument/definition"}, {"params", {{"textDocument", {{"uri", uri}}},
			{"position", Position(source, "parameter", 2)}}}});
		ASSERT_NE(Response(navigation, 93), nullptr);
		EXPECT_EQ(Response(navigation, 93)->At("result"), json::Array());
		const auto after = Open(session, uri, source);
		ASSERT_NE(Notification(after, "textDocument/publishDiagnostics"), nullptr);
		EXPECT_EQ(Notification(after, "textDocument/publishDiagnostics")->At("params"), expected);
	}

	TEST(RheniumLsp, PartialTypeAndExpressionNodesDoNotBecomeCompletionDeclarations)
	{
		const std::string cases[] = {
			"void entry(usize count) { u8[count(;)] values; @ }",
			"void entry(usize count, i32) { i32 ; @ }",
			"void entry(usize count) { u8[count(,)] values; @ }",
		};
		for (std::string source : cases)
		{
			SCOPED_TRACE(source);
			Rhenium::LspSession session;
			Initialize(session);
			const std::string uri = "file:///tmp/recovery-partial.rhn";
			const json position = RemoveCompletionMarker(source);
			Open(session, uri, source);
			const json items = CompletionItems(session, uri, position);
			EXPECT_TRUE(HasCompletion(items, "entry"));
			EXPECT_TRUE(HasCompletion(items, "count"));
			EXPECT_FALSE(HasCompletion(items, "<error>"));
		}
	}

	TEST(RheniumLsp, RecoveryDoesNotExposeUserNamesInsideCommentsOrLiterals)
	{
		const std::string tails[] = {"// @", "/* @", "\"@", "b\"@", "b'@", "/* // */ // @"};
		for (const auto& tail : tails)
		{
			SCOPED_TRACE(tail);
			Rhenium::LspSession session;
			Initialize(session);
			const std::string uri = "file:///tmp/recovery-trivia.rhn";
			std::string source = "void entry(i32 parameter) { " + tail;
			const json position = RemoveCompletionMarker(source);
			Open(session, uri, source);
			const json items = CompletionItems(session, uri, position);
			EXPECT_FALSE(HasCompletion(items, "entry"));
			EXPECT_FALSE(HasCompletion(items, "parameter"));
			EXPECT_TRUE(HasCompletion(items, "print"));
		}
	}

	TEST(RheniumLsp, RecoveryBoundsFlatAstDepthSourceAndWorkWithoutDisablingLaterEdits)
	{
		const std::string uri = "file:///tmp/recovery-limits.rhn";
		std::vector<std::string> cases;
		cases.push_back("/*" + std::string(1024 * 1024, ' ') + "*/ void entry(i32 parameter) { @");
		std::string flat = "void entry(i32 parameter) { i32 chain = parameter";
		for (int i = 0; i < 128; ++i) flat += " + parameter";
		cases.push_back(flat + "; @");
		cases.push_back("void entry(i32 parameter) { " + std::string(80, '(') + "@");
		std::string wide;
		for (int i = 0; i < 5000; ++i) wide += "const i32 global" + std::to_string(i) + " = 1;\n";
		cases.push_back(wide + "void entry(i32 parameter) { @");
		cases.push_back("void entry(i32 parameter) { return parameter + @; }\n" + wide);
		for (std::string source : cases)
		{
			Rhenium::LspSession session;
			Initialize(session);
			const json position = RemoveCompletionMarker(source);
			Open(session, uri, source);
			const json items = CompletionItems(session, uri, position);
			EXPECT_FALSE(HasCompletion(items, "entry"));
			EXPECT_FALSE(HasCompletion(items, "parameter"));
			EXPECT_TRUE(HasCompletion(items, "print"));
			std::string edited = "void repaired(i32 new_parameter) { @";
			const json edited_position = RemoveCompletionMarker(edited);
			Send(session, {{"jsonrpc", "2.0"}, {"method", "textDocument/didChange"},
				{"params", {{"textDocument", {{"uri", uri}, {"version", 2}}},
				{"contentChanges", json::Array({{{"text", edited}}})}}}});
			const json recovered = CompletionItems(session, uri, edited_position);
			EXPECT_TRUE(HasCompletion(recovered, "new_parameter"));
			EXPECT_FALSE(HasCompletion(recovered, "parameter"));
			Send(session, {{"jsonrpc", "2.0"}, {"method", "textDocument/didClose"},
				{"params", {{"textDocument", {{"uri", uri}}}}}});
			EXPECT_FALSE(HasCompletion(CompletionItems(session, uri, edited_position), "new_parameter"));
			Open(session, uri, edited);
			EXPECT_TRUE(HasCompletion(CompletionItems(session, uri, edited_position), "new_parameter"));
		}
	}

	TEST(RheniumLsp, CompletionPrefersTheNearestVisibleDeclaration)
	{
		for (bool incomplete : {false, true})
		{
			Rhenium::LspSession session;
			Initialize(session);
			const std::string uri = "file:///tmp/completion-shadow.rhn";
			std::string source = "const i32 shared = 1; void entry(u8 shared) { "
				"wrapping { bool shared = true; @";
			source += incomplete ? "shared + ; } }" : "shared; } }";
			const json position = RemoveCompletionMarker(source);
			Open(session, uri, source);
			const json items = CompletionItems(session, uri, position);
			const auto found = std::find_if(items.AsArray().begin(), items.AsArray().end(), [](const json& item) {
				return item.Value("label", "") == "shared";
			});
			ASSERT_NE(found, items.AsArray().end());
			EXPECT_EQ(found->Value("detail", ""), "bool shared");
		}
	}

	TEST(RheniumLsp, CapsNoisyDiagnostics)
	{
		Rhenium::LspSession session;
		Initialize(session);
		std::string source(400, '@');
		const auto  messages     = Open(session, Rhenium::LspPathToUri("/tmp/noisy.rhn"), source);
		const json* notification = Notification(messages, "textDocument/publishDiagnostics");
		ASSERT_NE(notification, nullptr);
		const json& diagnostics = (*notification)["params"]["diagnostics"];
		ASSERT_EQ(diagnostics.Size(), 256u);
		EXPECT_EQ(diagnostics.Back()["code"], "limit");
	}

	TEST(RheniumLsp, JsonRpcErrorsAreStructuredAndNotificationsStaySilent)
	{
		Rhenium::LspSession session;
		json                 malformed = json::Parse(session.HandleMessage("{"));
		ASSERT_EQ(malformed.Size(), 1u);
		EXPECT_EQ(malformed[0]["error"]["code"], -32700);

		Initialize(session);
		auto messages = Send(
			session,
			{
				{"jsonrpc",                     "2.0"},
				{     "id",						13},
				{ "method", "rhenium/notImplemented"}
        }
		);
		ASSERT_NE(Response(messages, 13), nullptr);
		EXPECT_EQ((*Response(messages, 13))["error"]["code"], -32601);

		messages = Send(
			session,
			{
				{"jsonrpc",                     "2.0"},
				{ "method", "rhenium/notImplemented"}
        }
		);
		EXPECT_TRUE(messages.empty());
	}

	TEST(RheniumLsp, StdioTransportAcceptsCaseInsensitiveHeadersAndCleanShutdown)
	{
		const json initialize = {
			{"jsonrpc",          "2.0"},
			{     "id",             20},
			{ "method",   "initialize"},
			{ "params", json::Object()}
		};
		const json shutdown = {
			{"jsonrpc",      "2.0"},
			{     "id",         21},
			{ "method", "shutdown"}
		};
		const json exit = {
			{"jsonrpc",  "2.0"},
			{ "method", "exit"}
		};
		std::istringstream input(
			Frame(initialize, "content-length") + Frame(shutdown) + Frame(exit)
		);
		std::ostringstream output;
		EXPECT_EQ(Rhenium::RunLspServer(input, output), 0);
		const std::vector<json> messages = ParseFrames(output.str());
		ASSERT_EQ(messages.size(), 2u);
		EXPECT_NE(Response(messages, 20), nullptr);
		EXPECT_NE(Response(messages, 21), nullptr);
	}

	TEST(RheniumLsp, FileUrisRoundTripReservedCharacters)
	{
		const std::string uri = Rhenium::LspPathToUri("/tmp/rhenium lsp/a#b%.rhn");
		EXPECT_NE(uri.find("%20"), std::string::npos);
		EXPECT_NE(uri.find("%23"), std::string::npos);
		EXPECT_NE(uri.find("%25"), std::string::npos);
	}

	TEST(RheniumLsp, IndexesStructsFieldsHoverAndDefinitions)
	{
		Rhenium::LspSession session;
		Initialize(session);
		const std::string uri    = "file:///tmp/structs.rhn";
		const std::string source = R"rhn(struct Point {
    const i32 x;
    i32 y;
}

i32 get_x(Point p) {
    Point q = { .x = p.x, .y = p.y };
    return q.x;
}
)rhn";
		Open(session, uri, source);

		const auto symbols_msg = Send(
			session,
			{
				{"jsonrpc",                        "2.0"},
				{     "id",                           50},
				{ "method", "textDocument/documentSymbol"},
				{ "params", {{"textDocument", {{"uri", uri}}}}},
			}
		);
		const json* symbols = Response(symbols_msg, 50);
		ASSERT_NE(symbols, nullptr);
		ASSERT_GE((*symbols)["result"].Size(), 2u);
		EXPECT_EQ((*symbols)["result"][0]["name"], "Point");
		EXPECT_EQ((*symbols)["result"][0]["kind"], 23);
		ASSERT_EQ((*symbols)["result"][0]["children"].Size(), 2u);
		EXPECT_EQ((*symbols)["result"][0]["children"][0]["name"], "x");
		EXPECT_EQ((*symbols)["result"][0]["children"][0]["kind"], 8);

		// Hover on `Point` in `i32 get_x(Point p)` (line 5, col 10)
		const auto hover_msg = Send(
			session,
			{
				{"jsonrpc",              "2.0"},
				{     "id",                 51},
				{ "method", "textDocument/hover"},
				{ "params",
				  {{"textDocument", {{"uri", uri}}},
				   {"position", {{"line", 5}, {"character", 12}}}}},
			}
		);
		const json* hover = Response(hover_msg, 51);
		ASSERT_NE(hover, nullptr);
		EXPECT_NE(
			(*hover)["result"]["contents"]["value"].Get<std::string>().find("struct Point (size 8, align 4)"),
			std::string::npos
		);

		// Go-to-definition on `.x` in `return q.x;` (line 7, col 13)
		const auto def_msg = Send(
			session,
			{
				{"jsonrpc",                   "2.0"},
				{     "id",                      52},
				{ "method", "textDocument/definition"},
				{ "params",
				  {{"textDocument", {{"uri", uri}}},
				   {"position", {{"line", 7}, {"character", 13}}}}},
			}
		);
		const json* def = Response(def_msg, 52);
		ASSERT_NE(def, nullptr);
		ASSERT_EQ((*def)["result"].Size(), 1u);
		EXPECT_EQ((*def)["result"][0]["range"]["start"]["line"], 1);
	}

	TEST(RheniumLsp, IncrementalPerFunctionCacheReprovesOnlyEditedFunctionAndPreservesOpaqueContracts)
	{
		Rhenium::LspSession session;
		Initialize(session);
		const std::string uri = "file:///tmp/incremental_20.rhn";

		auto build_source = [](const std::string& fn7_body, const std::string& extra_prefix)
		{
			std::string src = extra_prefix;
			src += "u32 helper(u32 x) requires x <= 100 ensures result <= 200 { " + fn7_body
			     + " }\n";
			src += "u32 caller(u32 x) requires x <= 100 ensures result <= 200 { return helper(x); }\n";
			for (int i = 0; i < 18; ++i)
			{
				src += "u32 fn_" + std::to_string(i) + "(u32 a) requires a <= 1000 { return a + "
				     + std::to_string(i + 1) + "; }\n";
			}
			return src;
		};

		// Initial open proves all 20 functions.
		const auto open_msgs = Open(session, uri, build_source("return x + x;", ""));
		const json* open_diag = Notification(open_msgs, "textDocument/publishDiagnostics");
		ASSERT_NE(open_diag, nullptr);
		EXPECT_TRUE((*open_diag)["params"]["diagnostics"].Empty());
		const Rhenium::LspProofStats initial_stats = session.ProofStats();
		EXPECT_EQ(initial_stats.functions_reproved, 20u);
		EXPECT_EQ(initial_stats.functions_cached, 0u);

		// Edit ONLY `helper`'s body (keeping its `ensures` contract unchanged!) AND insert
		// comment lines above it so every byte offset/line number in the file shifts.
		const auto edit_start = std::chrono::steady_clock::now();
		const auto edit_msgs  = Send(
            session,
            {
                {"jsonrpc",                   "2.0"},
                { "method", "textDocument/didChange"},
                { "params",
                 {{"textDocument", {{"uri", uri}, {"version", 2}}},
                 {"contentChanges",
                 json::Array(
                     {{{"text",
                     build_source("return x * 2;", "// shifted lines\n// line 2\n// line 3\n")}}}
                 )}}},
            }
        );
		const auto edit_ms = std::chrono::duration_cast<std::chrono::milliseconds>(
								 std::chrono::steady_clock::now() - edit_start
		)
		                         .count();
		const json* edit_diag = Notification(edit_msgs, "textDocument/publishDiagnostics");
		ASSERT_NE(edit_diag, nullptr);
		EXPECT_TRUE((*edit_diag)["params"]["diagnostics"].Empty());
		const Rhenium::LspProofStats edit_stats = session.ProofStats();
		// Only `helper` re-proves; `caller` (opaque contract boundary!) and all 18 `fn_i` hit cache!
		EXPECT_EQ(edit_stats.functions_reproved, 1u);
		EXPECT_EQ(edit_stats.functions_cached, 19u);
		EXPECT_LT(edit_ms, 200);
	}

	TEST(RheniumLsp, AsyncBackgroundProvingReturnsFastPublishesCounterexamplesAndCancelsStaleEdits)
	{
		Rhenium::LspSession session(/*async_proving=*/true);
		Initialize(session);
		const std::string uri = "file:///tmp/async_proving.rhn";

		// 1. Open a file with a proof error: synchronous didOpen returns immediately with
		// empty syntax/type diagnostics, then background worker publishes proof diagnostic
		// with concrete verified counterexample in both `message` and `data`.
		const std::string bad_src =
			"u8 bad_read(const u8[] input, usize index) { return input[index]; }\n";
		const auto sync_open = Open(session, uri, bad_src);
		const json* sync_diag = Notification(sync_open, "textDocument/publishDiagnostics");
		ASSERT_NE(sync_diag, nullptr);
		EXPECT_EQ((*sync_diag)["params"]["version"], 1);
		EXPECT_TRUE((*sync_diag)["params"]["diagnostics"].Empty());

		session.WaitForIdle();
		const json async_open = json::Parse(session.DrainAsyncMessages());
		ASSERT_TRUE(async_open.IsArray());
		ASSERT_FALSE(async_open.Empty());
		const json& proof_notif = async_open.Back();
		EXPECT_EQ(proof_notif["method"], "textDocument/publishDiagnostics");
		EXPECT_EQ(proof_notif["params"]["version"], 1);
		ASSERT_EQ(proof_notif["params"]["diagnostics"].Size(), 1u);
		const json& d = proof_notif["params"]["diagnostics"][0];
		EXPECT_EQ(d["code"], "proof");
		EXPECT_NE(d["message"].Get<std::string>().find("counterexample:"), std::string::npos);
		ASSERT_TRUE(d.Contains("data"));
		EXPECT_EQ(d["data"]["obligation"], "index_in_bounds");
		EXPECT_EQ(d["data"]["counterexample"]["input.len"], "0");
		EXPECT_EQ(d["data"]["counterexample"]["index"], "0");

		// 2. Rapid burst of edits: final published async version must match the latest version
		// and clear the diagnostic when repaired.
		for (int v = 2; v <= 6; ++v)
		{
			const std::string src =
				(v < 6) ? ("u8 bad_read(const u8[] input, usize index) { return input[index]; } // v"
			               + std::to_string(v) + "\n")
			            : "u8 good_read(const u8[] input, usize index) requires index < input.len "
			              "{ return input[index]; }\n";
			Send(
				session,
				{
					{"jsonrpc",                   "2.0"},
					{ "method", "textDocument/didChange"},
					{ "params",
					  {{"textDocument", {{"uri", uri}, {"version", v}}},
					   {"contentChanges", json::Array({{{"text", src}}})}}},
				}
			);
		}
		session.WaitForIdle();
		const json async_burst = json::Parse(session.DrainAsyncMessages());
		ASSERT_TRUE(async_burst.IsArray());
		ASSERT_FALSE(async_burst.Empty());
		const json& final_notif = async_burst.Back();
		EXPECT_EQ(final_notif["params"]["version"], 6);
		EXPECT_TRUE(final_notif["params"]["diagnostics"].Empty());

		// 3. Clean shutdown stops background worker without hanging or leaking.
		const auto shut = Send(
			session,
			{
				{"jsonrpc",      "2.0"},
				{     "id",         99},
				{ "method", "shutdown"},
			}
		);
		ASSERT_NE(Response(shut, 99), nullptr);
	}

	TEST(RheniumLsp, MultiModuleImportsHoverContractsDotCompletionAndProgress)
	{
		namespace fs = std::filesystem;
		const fs::path tmp =
			fs::temp_directory_path() / ("rhenium_lsp_audit_" + std::to_string(::getpid()));
		const fs::path ifaces = tmp / "ifaces";
		fs::create_directories(ifaces);

		// Emit a `.rhi` module interface into `ifaces/math.rhi`.
		const std::string dep_src = R"rhn(
module math;
pub struct Pair { u32 lo; u32 hi; }
pub u32 clamp_hi(u32 x, u32 hi)
requires hi <= 1000
ensures result <= hi
{
    return x <= hi ? x : hi;
}
)rhn";
		{
			Rhenium::ParseResult parsed = Rhenium::Parser(dep_src).ParseModule();
			ASSERT_FALSE(Rhenium::HasErrors(parsed.diagnostics));
			const auto  emitted = Rhenium::SerializeModuleInterface(*parsed.module, {});
			std::string err;
			ASSERT_TRUE(
				Rhenium::WriteModuleInterfaceFile((ifaces / "math.rhi").string(), emitted.bytes, err)
			) << err;
		}

		const std::string consumer_path = (tmp / "app.rhn").string();
		const std::string consumer_uri  = Rhenium::LspPathToUri(consumer_path);
		const std::string consumer_src  = R"rhn(import math;

u32 run(math.Pair p, u32 v)
requires v <= 500
ensures result <= 500
{
    const u32 c = math.clamp_hi(v, 500);
    return c;
}
)rhn";

		Rhenium::LspSession session(true);
		// Initialize with `workDoneProgress` + `initializationOptions.modulePaths`.
		const auto init_resp = Send(
			session,
			{
				{"jsonrpc", "2.0"},
				{     "id",     1},
				{ "method", "initialize"},
				{ "params",
				 {{"capabilities", {{"window", {{"workDoneProgress", true}}}}},
				  {"initializationOptions", {{"modulePaths", json::Array({ifaces.string()})}}}}},
			}
		);
		ASSERT_NE(Response(init_resp, 1), nullptr);

		Send(
			session,
			{
				{"jsonrpc",                "2.0"},
				{ "method", "textDocument/didOpen"},
				{ "params",
				 {{"textDocument",
				   {{"uri", consumer_uri},
				    {"languageId", "rhenium"},
				    {"version", 1},
				    {"text", consumer_src}}}}},
			}
		);
		session.WaitForIdle();
		const json async_msgs = json::Parse(session.DrainAsyncMessages());
		bool       saw_begin  = false;
		bool       saw_end    = false;
		bool       saw_clean  = false;
		for (const auto& m: async_msgs.AsArray())
		{
			if (m.Value("method", "") == "$/progress")
			{
				const std::string kind = m["params"]["value"].Value("kind", "");
				if (kind == "begin")
					saw_begin = true;
				if (kind == "end")
					saw_end = true;
			}
			if (m.Value("method", "") == "textDocument/publishDiagnostics"
			    && m["params"]["diagnostics"].Empty())
				saw_clean = true;
		}
		EXPECT_TRUE(saw_begin);
		EXPECT_TRUE(saw_end);
		EXPECT_TRUE(saw_clean) << async_msgs.Dump();

		// Hover on `run` must display actual `requires v <= 500` and `ensures result <= 500`.
		const auto hover_msgs = Send(
			session,
			{
				{"jsonrpc",             "2.0"},
				{     "id",                 2},
				{ "method", "textDocument/hover"},
				{ "params",
				 {{"textDocument", {{"uri", consumer_uri}}},
				  {"position", Position(consumer_src, "run(")}}},
			}
		);
		ASSERT_NE(Response(hover_msgs, 2), nullptr);
		const std::string hover_text =
			(*Response(hover_msgs, 2))["result"]["contents"]["value"].Get<std::string>();
		EXPECT_NE(hover_text.find("requires v <= 500"), std::string::npos) << hover_text;
		EXPECT_NE(hover_text.find("ensures result <= 500"), std::string::npos) << hover_text;

		// Receiver-typed `.` completion on `math.` must list `clamp_hi` and `Pair`.
		const auto comp_msgs = Send(
			session,
			{
				{"jsonrpc",                  "2.0"},
				{     "id",                      3},
				{ "method", "textDocument/completion"},
				{ "params",
				 {{"textDocument", {{"uri", consumer_uri}}},
				  {"position", Position(consumer_src, "clamp_hi")}}},
			}
		);
		ASSERT_NE(Response(comp_msgs, 3), nullptr);
		const json& comp_items = (*Response(comp_msgs, 3))["result"]["items"];
		bool        saw_clamp  = false;
		bool        saw_pair   = false;
		for (const auto& item: comp_items.AsArray())
		{
			if (item["label"] == "clamp_hi")
				saw_clamp = true;
			if (item["label"] == "Pair")
				saw_pair = true;
		}
		EXPECT_TRUE(saw_clamp) << comp_items.Dump();
		EXPECT_TRUE(saw_pair) << comp_items.Dump();

		std::error_code ec;
		fs::remove_all(tmp, ec);
	}

	TEST(RheniumLsp, CrossFileSourceImportResolutionAndNavigationWithoutRhi)
	{
		namespace fs = std::filesystem;
		const fs::path tmp =
			fs::temp_directory_path() / ("rhenium_lsp_srcimp_" + std::to_string(::getpid()));
		std::error_code ec;
		fs::remove_all(tmp, ec);
		fs::create_directories(tmp);

		const fs::path    dep_path = tmp / "helper_mod.rhn";
		const std::string dep_src  = R"rhn(module demo.helper;

pub struct Box {
    u32 width;
}

u32 secret_private(u32 x) { return x; }

pub u32 double_bounded(u32 x)
requires x <= 100
ensures result <= 200
{
    return x + x;
}
)rhn";
		{
			std::ofstream out(dep_path, std::ios::binary);
			out << dep_src;
		}

		const fs::path    app_path = tmp / "app.rhn";
		const std::string app_uri  = Rhenium::LspPathToUri(app_path.string());
		const std::string dep_uri  = Rhenium::LspPathToUri(dep_path.string());
		const std::string app_src  = R"rhn(module demo.app;
import demo.helper;

u32 run(helper.Box b, u32 v)
requires v <= 50
ensures result <= 200
{
    const u32 w = b.width;
    const u32 d = helper.double_bounded(v);
    return w > 0 ? d : d;
}
)rhn";
		{
			std::ofstream out(app_path, std::ios::binary);
			out << app_src;
		}

		Rhenium::LspSession session(false);
		const auto          init = Send(
			session,
			{
				{"jsonrpc",      "2.0"},
				{     "id",          1},
				{ "method", "initialize"},
				{ "params", {{"rootUri", Rhenium::LspPathToUri(tmp.string())}}},
			}
		);
		ASSERT_NE(Response(init, 1), nullptr);

		const auto opened = Send(
			session,
			{
				{"jsonrpc",                "2.0"},
				{ "method", "textDocument/didOpen"},
				{ "params",
				 {{"textDocument",
				   {{"uri", app_uri},
				    {"languageId", "rhenium"},
				    {"version", 1},
				    {"text", app_src}}}}},
			}
		);
		ASSERT_FALSE(opened.empty());
		const json* pub_diag = nullptr;
		for (const auto& msg: opened)
			if (msg.Value("method", "") == "textDocument/publishDiagnostics")
				pub_diag = &msg;
		ASSERT_NE(pub_diag, nullptr);
		EXPECT_TRUE((*pub_diag)["params"]["diagnostics"].Empty()) << pub_diag->Dump();

		// 1. Definition on `helper.double_bounded` jumps to `helper_mod.rhn`.
		const auto def_fn = Send(
			session,
			{
				{"jsonrpc",                   "2.0"},
				{     "id",                       2},
				{ "method", "textDocument/definition"},
				{ "params",
				 {{"textDocument", {{"uri", app_uri}}},
				  {"position", Position(app_src, "double_bounded")}}},
			}
		);
		ASSERT_NE(Response(def_fn, 2), nullptr);
		const json& def_fn_res = (*Response(def_fn, 2))["result"];
		ASSERT_TRUE(def_fn_res.IsArray() && !def_fn_res.Empty()) << def_fn_res.Dump();
		EXPECT_EQ(def_fn_res[0]["uri"], dep_uri);
		EXPECT_EQ(def_fn_res[0]["range"]["start"]["line"], 8);

		// 2. Hover on `helper.double_bounded` displays full signature & contracts.
		const auto hover_fn = Send(
			session,
			{
				{"jsonrpc",              "2.0"},
				{     "id",                  3},
				{ "method", "textDocument/hover"},
				{ "params",
				 {{"textDocument", {{"uri", app_uri}}},
				  {"position", Position(app_src, "double_bounded")}}},
			}
		);
		ASSERT_NE(Response(hover_fn, 3), nullptr);
		const std::string hover_val =
			(*Response(hover_fn, 3))["result"]["contents"]["value"].Get<std::string>();
		EXPECT_NE(hover_val.find("requires x <= 100"), std::string::npos) << hover_val;
		EXPECT_NE(hover_val.find("ensures result <= 200"), std::string::npos) << hover_val;

		// 3. Definition on `import demo.helper;` jumps to `module demo.helper;` in `helper_mod.rhn`.
		const auto def_mod = Send(
			session,
			{
				{"jsonrpc",                   "2.0"},
				{     "id",                       4},
				{ "method", "textDocument/definition"},
				{ "params",
				 {{"textDocument", {{"uri", app_uri}}},
				  {"position", Position(app_src, "demo.helper")}}},
			}
		);
		ASSERT_NE(Response(def_mod, 4), nullptr);
		const json& def_mod_res = (*Response(def_mod, 4))["result"];
		ASSERT_TRUE(def_mod_res.IsArray() && !def_mod_res.Empty()) << def_mod_res.Dump();
		EXPECT_EQ(def_mod_res[0]["uri"], dep_uri);
		EXPECT_EQ(def_mod_res[0]["range"]["start"]["line"], 0);

		// 4. Definition on `b.width` jumps to `u32 width` in `helper_mod.rhn`.
		const auto def_field = Send(
			session,
			{
				{"jsonrpc",                   "2.0"},
				{     "id",                       5},
				{ "method", "textDocument/definition"},
				{ "params",
				 {{"textDocument", {{"uri", app_uri}}},
				  {"position", Position(app_src, "width;")}}},
			}
		);
		ASSERT_NE(Response(def_field, 5), nullptr);
		const json& def_field_res = (*Response(def_field, 5))["result"];
		ASSERT_TRUE(def_field_res.IsArray() && !def_field_res.Empty()) << def_field_res.Dump();
		EXPECT_EQ(def_field_res[0]["uri"], dep_uri);
		EXPECT_EQ(def_field_res[0]["range"]["start"]["line"], 3);

		// 5. Private non-`pub` functions in sibling `.rhn` must NOT be callable or exposed.
		const std::string bad_src =
			"module demo.app;\nimport demo.helper;\nu32 bad(u32 x) { return helper.secret_private(x); }\n";
		const auto bad_open = Send(
			session,
			{
				{"jsonrpc",                "2.0"},
				{ "method", "textDocument/didChange"},
				{ "params",
				 {{"textDocument", {{"uri", app_uri}, {"version", 2}}},
				  {"contentChanges", json::Array({{{"text", bad_src}}})}}},
			}
		);
		const json* bad_diag = nullptr;
		for (const auto& msg: bad_open)
			if (msg.Value("method", "") == "textDocument/publishDiagnostics")
				bad_diag = &msg;
		ASSERT_NE(bad_diag, nullptr);
		EXPECT_FALSE((*bad_diag)["params"]["diagnostics"].Empty());

		fs::remove_all(tmp, ec);
	}

	TEST(RheniumLsp, Pass11LifecycleCyclesImplicitRenameShorthandAndUtf8Diagnostics)
	{
		// 1. Requests before `initialize` return JSON-RPC -32002 Server not initialized.
		{
			Rhenium::LspSession uninit;
			const auto          resp = Send(
                uninit,
                {
                    {"jsonrpc",                         "2.0"},
                    {     "id",                            1},
                    { "method", "textDocument/documentSymbol"},
                    { "params", {{"textDocument", {{"uri", "file:///a.rhn"}}}}},
                }
            );
			ASSERT_NE(Response(resp, 1), nullptr);
			EXPECT_EQ((*Response(resp, 1))["error"]["code"].Get<int>(), -32002);
		}

		// 2. Workspace cycle detection, invalid-UTF-8 byte reporting, `result` rename refusal,
		//    `forall` bound-var rename, and enum shorthand non-collision.
		namespace fs = std::filesystem;
		const fs::path tmp =
			fs::temp_directory_path()
			/ ("rhenium_lsp_pass11_" + std::to_string(static_cast<long>(::getpid())));
		std::error_code ec;
		fs::remove_all(tmp, ec);
		fs::create_directories(tmp);

		const fs::path cyc_a = tmp / "a.rhn";
		const fs::path cyc_b = tmp / "b.rhn";
		{
			std::ofstream(cyc_a) << "module cyc.a;\nimport cyc.b;\npub u32 fa() { return 1; }\n";
			std::ofstream(cyc_b) << "module cyc.b;\nimport cyc.a;\npub u32 fb() { return 2; }\n";
		}

		Rhenium::LspSession session;
		Send(
			session,
			{
				{"jsonrpc",      "2.0"},
				{     "id",          1},
				{ "method", "initialize"},
				{ "params", {{"rootUri", "file://" + tmp.string()}}},
			}
		);
		Send(session, {{"jsonrpc", "2.0"}, {"method", "initialized"}, {"params", json::Object()}});

		const std::string cyc_uri = "file://" + cyc_a.string();
		const auto        cyc_out = Send(
            session,
            {
                {"jsonrpc",                "2.0"},
                { "method", "textDocument/didOpen"},
                { "params",
                 {{"textDocument",
                   {{"uri", cyc_uri},
                    {"languageId", "rhenium"},
                    {"version", 1},
                    {"text", "module cyc.a;\nimport cyc.b;\npub u32 fa() { return 1; }\n"}}}}},
            }
        );
		const json* cyc_diag = Notification(cyc_out, "textDocument/publishDiagnostics");
		ASSERT_NE(cyc_diag, nullptr);
		bool found_cycle = false;
		for (const auto& d: (*cyc_diag)["params"]["diagnostics"].AsArray())
			if (d.Value("message", "").find("circular module import") != std::string::npos)
				found_cycle = true;
		EXPECT_TRUE(found_cycle) << cyc_diag->Dump();

		// Rename refusal on implicit `result` and valid rename on `forall` bound variable `i`.
		const std::string ren_src =
			"u32 f(u8 x) requires forall (u8 i in 0..=2) i < x ensures result == 1 { return 1; }\n";
		const std::string ren_uri = "file://" + (tmp / "ren.rhn").string();
		Send(
			session,
			{
				{"jsonrpc",                "2.0"},
				{ "method", "textDocument/didOpen"},
				{ "params",
				 {{"textDocument",
				   {{"uri", ren_uri},
				    {"languageId", "rhenium"},
				    {"version", 1},
				    {"text", ren_src}}}}},
			}
		);
		const auto prep_result = Send(
			session,
			{
				{"jsonrpc",                        "2.0"},
				{     "id",                            2},
				{ "method", "textDocument/prepareRename"},
				{ "params",
				 {{"textDocument", {{"uri", ren_uri}}},
				  {"position", Position(ren_src, "result")}}},
			}
		);
		ASSERT_NE(Response(prep_result, 2), nullptr);
		EXPECT_TRUE((*Response(prep_result, 2))["result"].IsNull())
			<< Response(prep_result, 2)->Dump();

		const auto ren_i = Send(
			session,
			{
				{"jsonrpc",                 "2.0"},
				{     "id",                     3},
				{ "method", "textDocument/rename"},
				{ "params",
				 {{"textDocument", {{"uri", ren_uri}}},
				  {"position", Position(ren_src, "i < x")},
				  {"newName", "idx"}}},
			}
		);
		ASSERT_NE(Response(ren_i, 3), nullptr);
		ASSERT_TRUE((*Response(ren_i, 3))["result"]["changes"].Contains(ren_uri))
			<< Response(ren_i, 3)->Dump();
		EXPECT_EQ((*Response(ren_i, 3))["result"]["changes"][ren_uri].Size(), 2u);

		// Invalid raw byte diagnostic reports cleanly without crashing JSON serialization.
		const std::string bad_utf8_uri = "file://" + (tmp / "bad.rhn").string();
		const auto        bad_utf8     = Send(
            session,
            {
                {"jsonrpc",                "2.0"},
                { "method", "textDocument/didOpen"},
                { "params",
                 {{"textDocument",
                   {{"uri", bad_utf8_uri},
                    {"languageId", "rhenium"},
                    {"version", 1},
                    {"text", std::string("u32 f() { return 1; }\n\x00", 23)}}}}},
            }
        );
		const json* utf8_diag = Notification(bad_utf8, "textDocument/publishDiagnostics");
		ASSERT_NE(utf8_diag, nullptr);
		EXPECT_FALSE((*utf8_diag)["params"]["diagnostics"].Empty());

		fs::remove_all(tmp, ec);
	}

	TEST(RheniumLSP, Pass12CrossDocRenameImportsScopesAndHoverPrecedence)
	{
		namespace fs = std::filesystem;
		std::error_code ec;
		const fs::path  tmp =
			fs::temp_directory_path(ec) / ("rhenium_lsp_p12_" + std::to_string(getpid()));
		fs::remove_all(tmp, ec);
		fs::create_directories(tmp, ec);

		const fs::path file_a = tmp / "a.rhn";
		const fs::path file_b = tmp / "b.rhn";
		const std::string src_b = "module b;\npub i32 get() { return 1; }\n";
		const std::string src_a = "module a;\nimport b;\ni32 run() { return b.get(); }\n";
		{
			std::ofstream(file_b) << src_b;
			std::ofstream(file_a) << src_a;
		}

		Rhenium::LspSession session;
		Send(
			session,
			{
				{"jsonrpc",      "2.0"},
				{     "id",          1},
				{ "method", "initialize"},
				{ "params", {{"rootUri", "file://" + tmp.string()}}},
			}
		);
		Send(session, {{"jsonrpc", "2.0"}, {"method", "initialized"}, {"params", json::Object()}});

		const std::string uri_a = "file://" + file_a.string();
		const std::string uri_b = "file://" + file_b.string();
		Send(
			session,
			{{"jsonrpc", "2.0"},
			 {"method", "textDocument/didOpen"},
			 {"params",
			  {{"textDocument",
			    {{"uri", uri_b}, {"languageId", "rhenium"}, {"version", 1}, {"text", src_b}}}}}}
		);
		Send(
			session,
			{{"jsonrpc", "2.0"},
			 {"method", "textDocument/didOpen"},
			 {"params",
			  {{"textDocument",
			    {{"uri", uri_a}, {"languageId", "rhenium"}, {"version", 1}, {"text", src_a}}}}}}
		);

		// L12: Cross-open-document `references` and `rename` update both defining module and caller.
		const auto refs = Send(
			session,
			{{"jsonrpc", "2.0"},
			 {"id", 2},
			 {"method", "textDocument/references"},
			 {"params",
			  {{"textDocument", {{"uri", uri_b}}},
			   {"position", Position(src_b, "get")},
			   {"context", {{"includeDeclaration", true}}}}}}
		);
		ASSERT_NE(Response(refs, 2), nullptr);
		EXPECT_EQ((*Response(refs, 2))["result"].Size(), 2u) << Response(refs, 2)->Dump();

		const auto ren = Send(
			session,
			{{"jsonrpc", "2.0"},
			 {"id", 3},
			 {"method", "textDocument/rename"},
			 {"params",
			  {{"textDocument", {{"uri", uri_b}}},
			   {"position", Position(src_b, "get")},
			   {"newName", "fetch"}}}}
		);
		ASSERT_NE(Response(ren, 3), nullptr);
		ASSERT_TRUE((*Response(ren, 3))["result"]["changes"].Contains(uri_a))
			<< Response(ren, 3)->Dump();
		ASSERT_TRUE((*Response(ren, 3))["result"]["changes"].Contains(uri_b))
			<< Response(ren, 3)->Dump();

		// L13, L17, L18, L21, L31: Non-renamable refinement `self`, reserved/export rename refusal,
		// import-alias capture refusal, bitwise/comparison hover parens, and struct invariant capture.
		const std::string scopes_src =
			"module sc;\n"
			"import b;\n"
			"type Small = u8 where self < 10;\n"
			"const i32 limit = 10;\n"
			"struct Box { i32 x; invariant x < limit; }\n"
			"export c i32 api(i32 arg) requires (arg < 2) & (arg > 0) { return b.get() + arg; }\n";
		const std::string uri_sc = "file://" + (tmp / "sc.rhn").string();
		Send(
			session,
			{{"jsonrpc", "2.0"},
			 {"method", "textDocument/didOpen"},
			 {"params",
			  {{"textDocument",
			    {{"uri", uri_sc},
			     {"languageId", "rhenium"},
			     {"version", 1},
			     {"text", scopes_src}}}}}}
		);

		// L13: `self` in refinement cannot be prepared for rename.
		const auto prep_self = Send(
			session,
			{{"jsonrpc", "2.0"},
			 {"id", 4},
			 {"method", "textDocument/prepareRename"},
			 {"params",
			  {{"textDocument", {{"uri", uri_sc}}}, {"position", Position(scopes_src, "self")}}}}
		);
		EXPECT_TRUE((*Response(prep_self, 4))["result"].IsNull())
			<< Response(prep_self, 4)->Dump();

		// L17: Renaming `export c` function to C++ keyword `class` is refused.
		const auto ren_kw = Send(
			session,
			{{"jsonrpc", "2.0"},
			 {"id", 5},
			 {"method", "textDocument/rename"},
			 {"params",
			  {{"textDocument", {{"uri", uri_sc}}},
			   {"position", Position(scopes_src, "api")},
			   {"newName", "class"}}}}
		);
		EXPECT_TRUE((*Response(ren_kw, 5))["result"].IsNull()) << Response(ren_kw, 5)->Dump();

		// L18: Renaming param `arg` to `b` (capturing live import alias `b.get()`) is refused.
		const auto ren_imp = Send(
			session,
			{{"jsonrpc", "2.0"},
			 {"id", 6},
			 {"method", "textDocument/rename"},
			 {"params",
			  {{"textDocument", {{"uri", uri_sc}}},
			   {"position", Position(scopes_src, "arg)")},
			   {"newName", "b"}}}}
		);
		EXPECT_TRUE((*Response(ren_imp, 6))["result"].IsNull()) << Response(ren_imp, 6)->Dump();

		// L31: Renaming struct field `x` to global `limit` (capturing invariant) is refused.
		const auto ren_inv = Send(
			session,
			{{"jsonrpc", "2.0"},
			 {"id", 7},
			 {"method", "textDocument/rename"},
			 {"params",
			  {{"textDocument", {{"uri", uri_sc}}},
			   {"position", Position(scopes_src, "x;")},
			   {"newName", "limit"}}}}
		);
		EXPECT_TRUE((*Response(ren_inv, 7))["result"].IsNull()) << Response(ren_inv, 7)->Dump();

		// L21: Hover preserves parentheses around `(arg < 2) & (arg > 0)`.
		const auto hov = Send(
			session,
			{{"jsonrpc", "2.0"},
			 {"id", 8},
			 {"method", "textDocument/hover"},
			 {"params",
			  {{"textDocument", {{"uri", uri_sc}}}, {"position", Position(scopes_src, "api")}}}}
		);
		ASSERT_NE(Response(hov, 8), nullptr);
		const std::string hov_val = (*Response(hov, 8))["result"]["contents"]["value"].Get<std::string>();
		EXPECT_NE(hov_val.find("(arg < 2) & (arg > 0)"), std::string::npos) << hov_val;

		// L11: `file://localhost/...` URI resolves to the open document.
		const std::string uri_lh = "file://LOCALHOST" + file_b.string();
		const auto        hov_lh = Send(
            session,
            {{"jsonrpc", "2.0"},
             {"id", 9},
             {"method", "textDocument/hover"},
             {"params",
              {{"textDocument", {{"uri", uri_lh}}}, {"position", Position(src_b, "get")}}}}
        );
		ASSERT_NE(Response(hov_lh, 9), nullptr);
		EXPECT_FALSE((*Response(hov_lh, 9))["result"].IsNull()) << Response(hov_lh, 9)->Dump();

		fs::remove_all(tmp, ec);
	}

	TEST(RheniumLSP, VerifiedJsonHardeningRejectsInvalidIdsAndHandlesSurrogatesAndAmplification)
	{
		Rhenium::LspSession session;

		// 1. Reject null, composite, bool, and float JSON-RPC IDs with -32600 and null response id,
		// plus bad jsonrpc version and non-object initialize params.
		for (const std::string_view bad_req: {
				 std::string_view(R"({"jsonrpc":"2.0","id":null,"method":"initialize","params":{}})"),
				 std::string_view(R"({"jsonrpc":"2.0","id":[1],"method":"initialize","params":{}})"),
				 std::string_view(R"({"jsonrpc":"2.0","id":{"nested":1},"method":"initialize","params":{}})"),
				 std::string_view(R"({"jsonrpc":"2.0","id":true,"method":"initialize","params":{}})"),
				 std::string_view(R"({"jsonrpc":"2.0","id":1.5,"method":"initialize","params":{}})"),
				 std::string_view(R"({"jsonrpc":"1.0","id":4,"method":"initialize","params":{}})"),
				 std::string_view(R"({"id":5,"method":"initialize","params":{}})"),
			 })
		{
			const json resp = json::Parse(session.HandleMessage(bad_req));
			ASSERT_TRUE(resp.IsArray());
			ASSERT_EQ(resp.Size(), 1u);
			EXPECT_EQ(resp[0]["error"]["code"], -32600);
		}
		for (const std::string_view bad_param_req: {
				 std::string_view(R"({"jsonrpc":"2.0","id":2,"method":"initialize","params":false})"),
				 std::string_view(R"({"jsonrpc":"2.0","id":3,"method":"initialize","params":null})"),
			 })
		{
			const json bad_params = json::Parse(session.HandleMessage(bad_param_req));
			ASSERT_EQ(bad_params.Size(), 1u);
			EXPECT_EQ(bad_params[0]["error"]["code"], -32602);
		}

		// 2. Depth-64 composite ID is rejected before echoing (never overflows batch depth 65).
		std::string deep_id(63, '[');
		deep_id += "0";
		deep_id.append(63, ']');
		const std::string deep_req =
			R"({"jsonrpc":"2.0","id":)" + deep_id + R"(,"method":"initialize","params":{}})";
		{
			const json resp = json::Parse(session.HandleMessage(deep_req));
			ASSERT_TRUE(resp.IsArray());
			ASSERT_EQ(resp.Size(), 1u);
			EXPECT_TRUE(resp[0]["id"].IsNull());
			EXPECT_EQ(resp[0]["error"]["code"], -32600);
		}

		// 3. Atomic HandleInitialize: malformed `capabilities.window.workDoneProgress` must NOT
		// leave the server marked initialized.
		{
			const json bad_init = json::Parse(session.HandleMessage(
				R"({"jsonrpc":"2.0","id":10,"method":"initialize","params":{"capabilities":{"window":{"workDoneProgress":"not-a-bool"}}}})"
			));
			ASSERT_EQ(bad_init.Size(), 1u);
			EXPECT_EQ(bad_init[0]["error"]["code"], -32602);

			const json after_bad = json::Parse(session.HandleMessage(
				R"({"jsonrpc":"2.0","id":11,"method":"shutdown","params":{}})"
			));
			ASSERT_EQ(after_bad.Size(), 1u);
			EXPECT_EQ(after_bad[0]["error"]["code"], -32002);
		}

		// 4. Token-amplification defense: > 262_144 tokens rejected cleanly as -32700 without OOM.
		{
			std::string huge = "[";
			huge.reserve(600000);
			for (std::size_t i = 0; i < 270000; ++i)
			{
				if (i > 0)
					huge.push_back(',');
				huge.push_back('0');
			}
			huge.push_back(']');
			const json resp = json::Parse(session.HandleMessage(huge));
			ASSERT_EQ(resp.Size(), 1u);
			EXPECT_EQ(resp[0]["error"]["code"], -32700);
		}

		// 5. Raw UTF-8 emoji (`😀`) and JSON surrogate-pair escape (`\uD83D\uDE00`) produce
		// identical UTF-16 diagnostic ranges, duplicate `initialize` is rejected with -32600,
		// and out-of-range `didChange` version does not overwrite the open document.
		Initialize(session);
		{
			const json dup_init = json::Parse(session.HandleMessage(
				R"({"jsonrpc":"2.0","id":99,"method":"initialize","params":{}})"
			));
			ASSERT_EQ(dup_init.Size(), 1u);
			EXPECT_EQ(dup_init[0]["error"]["code"], -32600);
		}
		const std::string uri1 = "file:///tmp/rhenium_emoji_raw.rhn";
		const std::string uri2 = "file:///tmp/rhenium_emoji_esc.rhn";
		const std::string src_raw = "/* 😀 */ u16 bad(u8 a, u16 b) { return a + b; }\n";
		const auto m1 = Open(session, uri1, src_raw);
		const std::string esc_req =
			R"({"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"languageId":"rhenium","text":"/* \uD83D\uDE00 */ u16 bad(u8 a, u16 b) { return a + b; }\n","uri":")"
			+ uri2 + R"(","version":1}}})";
		const json m2_arr = json::Parse(session.HandleMessage(esc_req));
		ASSERT_TRUE(m2_arr.IsArray());
		ASSERT_FALSE(m2_arr.Empty());
		const json* n1 = Notification(m1, "textDocument/publishDiagnostics");
		ASSERT_NE(n1, nullptr);
		const json& d1 = (*n1)["params"]["diagnostics"].Front();
		const json& d2 = m2_arr[0]["params"]["diagnostics"].Front();
		EXPECT_EQ(d1["range"], d2["range"]);

		// Out-of-range uint64 version must be ignored without replacing document text.
		const std::string bad_ver_change =
			R"({"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":")"
			+ uri1 + R"(","version":18446744073709551615},"contentChanges":[{"text":"void ok() {}"}]}})";
		const json bad_ver_out = json::Parse(session.HandleMessage(bad_ver_change));
		EXPECT_TRUE(bad_ver_out.IsArray());
		EXPECT_TRUE(bad_ver_out.Empty());
	}

	TEST(RheniumLsp, RichSemanticHoverBuiltinLenAndColumnBudgetedSignatures)
	{
		Rhenium::LspSession session;
		Initialize(session);
		const std::string source = R"rhn(module demo.hover_rich;

const u32 MOD_ADLER = 65521;

struct Frame {
    u32 tag;
}

pub u32 read_be32(const u8[] pkt, usize off)
requires pkt.len >= 4
requires off <= pkt.len - 4
ensures result <= u32.max
{
    const u32 b0 = u32(pkt[off]);
    u8[8] fixed_buf;
    usize n = fixed_buf.len;
    wrapping {
        return b0 + u32(n & 0xff);
    }
}

pub void seal_packet(
    noalias const secret u8[] key,
    const u8[] nonce,
    const u8[] aad,
    const secret u8[] plaintext,
    noalias u8[] ciphertext,
    noalias u8[] tag
)
requires key.len == 32 && nonce.len == 12 && aad.len <= 67_108_864 && plaintext.len <= 67_108_864
requires ciphertext.len == plaintext.len && tag.len == 16
ensures ciphertext.len == plaintext.len || tag.len == 16
{
    for (usize i = 0; i < ciphertext.len; i++)
    invariant i <= ciphertext.len
    decreases ciphertext.len - i {
        ciphertext[i] = declassify(plaintext[i]);
    }
}

spec u32 pure_double(u32 x) requires x <= 100 { return x + x; }
lemma trivial_bound(u32 x) requires x <= 10 ensures x <= 20 {}
)rhn";
		const std::string uri = Rhenium::LspPathToUri("/tmp/rich-hover.rhn");
		Open(session, uri, source);

		auto hover_at = [&](int id, std::string_view needle, std::size_t within = 0) -> std::string
		{
			const auto msgs = Send(
				session,
				{
					{"jsonrpc",  "2.0"                               },
					{     "id",									id},
					{ "method",                  "textDocument/hover"},
					{ "params",
			         {{"textDocument", {{"uri", uri}}},
                     {"position", Position(source, needle, within)}} }
            }
			);
			const json* resp = Response(msgs, id);
			if (!resp || (*resp)["result"].IsNull())
				return {};
			return (*resp)["result"]["contents"]["value"].Get<std::string>();
		};

		// 1. Built-in `.len` hover on read-only slice, mutable slice, and fixed array `T[N]`.
		{
			const std::string h = hover_at(101, "pkt.len >= 4", 4);
			EXPECT_NE(h.find("(slice property) pkt.len: usize"), std::string::npos) << h;
			EXPECT_NE(h.find("read-only slice"), std::string::npos) << h;
			EXPECT_NE(h.find("statically proved `< len`"), std::string::npos) << h;
		}
		{
			const std::string h = hover_at(102, "ciphertext.len;", 11);
			EXPECT_NE(h.find("(slice property) ciphertext.len: usize"), std::string::npos) << h;
			EXPECT_NE(h.find("mutable non-aliasing slice"), std::string::npos) << h;
		}
		{
			const std::string h = hover_at(103, "fixed_buf.len;", 10);
			EXPECT_NE(h.find("(array property) fixed_buf.len: usize"), std::string::npos) << h;
			EXPECT_NE(h.find("Compile-time constant element count (`8`)"), std::string::npos) << h;
		}

		// 2. Rich semantic parameter hover: role, scope, type semantics, and enclosing contracts.
		{
			const std::string h = hover_at(104, "pkt[off]", 4);
			EXPECT_NE(h.find("(parameter) usize off"), std::string::npos) << h;
			EXPECT_NE(h.find("Parameter of `read_be32`"), std::string::npos) << h;
			EXPECT_NE(h.find("Unsigned 64-bit pointer-width integer"), std::string::npos) << h;
			EXPECT_NE(h.find("overflow is statically checked unless inside `wrapping`"), std::string::npos) << h;
			EXPECT_NE(h.find("Precondition: `off <= pkt.len - 4`"), std::string::npos) << h;
		}
		{
			const std::string h = hover_at(105, "noalias const secret u8[] key", 26);
			EXPECT_NE(h.find("(parameter) noalias const secret u8[] key"), std::string::npos) << h;
			EXPECT_NE(h.find("Parameter of `seal_packet`"), std::string::npos) << h;
			EXPECT_NE(h.find("Constant-time tainted (`secret`)"), std::string::npos) << h;
			EXPECT_NE(h.find("key.len == 32"), std::string::npos) << h;
		}

		// 3. Rich local, const local, module constant, and struct field hovers.
		{
			const std::string h = hover_at(106, "const u32 b0", 10);
			EXPECT_NE(h.find("(const local) const u32 b0"), std::string::npos) << h;
			EXPECT_NE(h.find("Immutable local variable in `read_be32`"), std::string::npos) << h;
			EXPECT_NE(h.find("Unsigned 32-bit integer"), std::string::npos) << h;
		}
		{
			const std::string h = hover_at(107, "MOD_ADLER = 65521", 1);
			EXPECT_NE(h.find("(constant) const u32 MOD_ADLER"), std::string::npos) << h;
			EXPECT_NE(h.find("Module constant."), std::string::npos) << h;
		}
		{
			const std::string h = hover_at(108, "u32 tag;", 4);
			EXPECT_NE(h.find("(field) u32 Frame.tag"), std::string::npos) << h;
			EXPECT_NE(h.find("Field of `struct Frame`"), std::string::npos) << h;
		}

		// 4. Builtin integer types & verification keywords (`secret`, `requires`, `ensures`,
		//    `invariant`, `decreases`, `wrapping`, `spec`, `lemma`).
		{
			const std::string h = hover_at(109, "usize off", 1);
			EXPECT_NE(h.find("Unsigned 64-bit pointer-width integer"), std::string::npos) << h;
		}
		for (const auto& [kw_id, needle, expected]: std::vector<std::tuple<int, std::string_view, std::string_view>>{
				 {110, "secret u8[] key", "Constant-time taint qualifier"},
				 {111, "requires pkt.len", "precondition"},
				 {112, "ensures result <=", "postcondition"},
				 {113, "invariant i <=", "Loop or struct invariant"},
				 {114, "decreases ciphertext.len", "Termination measure"},
				 {115, "wrapping {", "modular wraparound"},
				 {116, "spec u32 pure_double", "specification function"},
				 {117, "lemma trivial_bound", "Verified proof lemma"},
			 })
		{
			const std::string h = hover_at(kw_id, needle, 1);
			EXPECT_NE(h.find(expected), std::string::npos) << "keyword=" << needle << " hover=" << h;
		}

		// 5. Column-budgeted function signature formatting (<= 56 cols per signature line).
		{
			const std::string h = hover_at(118, "seal_packet(", 1);
			const std::size_t fence_start = h.find("```rhenium\n");
			ASSERT_NE(fence_start, std::string::npos) << h;
			const std::size_t body_start = fence_start + 11u;
			const std::size_t fence_end  = h.find("\n```", body_start);
			ASSERT_NE(fence_end, std::string::npos) << h;
			const std::string sig = h.substr(body_start, fence_end - body_start);
			EXPECT_NE(sig.find("pub void seal_packet(\n    noalias const secret u8[] key,"), std::string::npos) << sig;
			EXPECT_NE(sig.find("\n)\n    requires "), std::string::npos) << sig;
			std::size_t pos = 0;
			while (pos <= sig.size())
			{
				const std::size_t nl   = sig.find('\n', pos);
				const std::string line =
					nl == std::string::npos ? sig.substr(pos) : sig.substr(pos, nl - pos);
				EXPECT_LE(line.size(), 56u) << "Signature line exceeded 56 cols:\n" << sig;
				if (nl == std::string::npos)
					break;
				pos = nl + 1u;
			}
		}

		// Short function header (<= 56 cols) stays on 1 line with 4-space indented contracts.
		{
			const std::string h = hover_at(119, "read_be32(", 1);
			EXPECT_NE(
				h.find("pub u32 read_be32(const u8[] pkt, usize off)\n    requires pkt.len >= 4"),
				std::string::npos
			) << h;
		}
	}

	TEST(RheniumLSP, CooperativeCancellationAbortsInFlightProofQuickly)
	{
		// Build a multi-function module with several loops and cancel it mid-flight on
		// shutdown so `CancelAllPendingProofs` returns promptly instead of blocking.
		std::string heavy = "module cancel_test;\n";
		for (int k = 0; k < 24; ++k)
		{
			heavy += "pub u32 loop_" + std::to_string(k)
			       + "(const u8[] buf) requires buf.len <= 1024 {\n"
			         "    u32 acc = 0;\n"
			         "    usize i = 0;\n"
			         "    while (i < buf.len) invariant i <= buf.len && acc <= u32(i) * 255 "
			         "decreases buf.len - i {\n"
			         "        acc = acc + u32(buf[i]);\n"
			         "        i = i + 1;\n"
			         "    }\n"
			         "    return acc;\n"
			         "}\n";
		}
		std::string input;
		auto        push_msg = [&](const std::string& body)
		{
			input += "Content-Length: " + std::to_string(body.size()) + "\r\n\r\n" + body;
		};
		push_msg(R"({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}})");
		push_msg(R"({"jsonrpc":"2.0","method":"initialized","params":{}})");
		// Escape `heavy` as a JSON string.
		std::string escaped;
		for (char c: heavy)
		{
			if (c == '\n')
				escaped += "\\n";
			else if (c == '"')
				escaped += "\\\"";
			else if (c == '\\')
				escaped += "\\\\";
			else
				escaped.push_back(c);
		}
		push_msg(
			R"({"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///cancel_test.rhn","languageId":"rhenium","version":1,"text":")"
			+ escaped + R"("}}})"
		);
		push_msg(R"({"jsonrpc":"2.0","id":2,"method":"shutdown","params":{}})");
		push_msg(R"({"jsonrpc":"2.0","method":"exit","params":{}})");

		std::istringstream  in(input);
		std::ostringstream  out;
		Rhenium::LspOptions opts;
		opts.max_threads = 1;
		const int rc     = Rhenium::RunLspServer(in, out, opts);
		EXPECT_EQ(rc, 0);
		EXPECT_NE(out.str().find(R"("id":2)"), std::string::npos);
	}
}  // namespace
