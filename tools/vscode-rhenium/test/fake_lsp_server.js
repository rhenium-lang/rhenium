"use strict";

let buffer = Buffer.alloc(0);
let openedUri = "file:///tmp/main.rhn";
const openSet = new Set();
let initialized = false;
let shutdownReceived = false;
const delayInit = process.argv.includes("--delay-init");

process.stdin.on("data", (chunk) => {
  buffer = Buffer.concat([buffer, chunk]);
  while (true) {
    const headerEnd = buffer.indexOf("\r\n\r\n");
    if (headerEnd < 0) {
      return;
    }
    const headers = buffer.slice(0, headerEnd).toString("ascii");
    const match = headers.match(/content-length:\s*(\d+)/i);
    if (!match) {
      buffer = buffer.slice(headerEnd + 4);
      continue;
    }
    const length = Number(match[1]);
    const bodyStart = headerEnd + 4;
    const bodyEnd = bodyStart + length;
    if (buffer.length < bodyEnd) {
      return;
    }
    const body = buffer.slice(bodyStart, bodyEnd).toString("utf8");
    buffer = buffer.slice(bodyEnd);
    handle(JSON.parse(body));
  }
});

function handle(message) {
  if (message.method === "initialize") {
    const textDocument = message.params.capabilities.textDocument;
    if (
      textDocument.rename.prepareSupport !== true ||
      textDocument.documentSymbol.hierarchicalDocumentSymbolSupport !== true
    ) {
      process.stderr.write("missing Rhenium client capabilities\n");
      process.exit(2);
    }
    const sendInit = () =>
      respond(message.id, {
        capabilities: {
          hoverProvider: true,
          definitionProvider: true,
          referencesProvider: true,
          renameProvider: { prepareProvider: true },
          documentSymbolProvider: true,
          documentFormattingProvider: true,
          completionProvider: { resolveProvider: false, triggerCharacters: ["."] },
          textDocumentSync: { openClose: true, change: 1 },
        },
      });
    if (delayInit) {
      setTimeout(sendInit, 60);
    } else {
      sendInit();
    }
    return;
  }
  if (message.method === "initialized") {
    initialized = true;
    return;
  }
  if (message.method === "textDocument/didOpen") {
    if (!initialized) {
      process.stderr.write("didOpen received before initialized\n");
      process.exit(2);
    }
    if (message.params.textDocument.languageId !== "rhenium") {
      process.stderr.write("wrong language id\n");
      process.exit(2);
    }
    openedUri = message.params.textDocument.uri;
    openSet.add(openedUri);
    notify("textDocument/publishDiagnostics", {
      uri: openedUri,
      version: message.params.textDocument.version,
      diagnostics: [
        {
          range: { start: { line: 0, character: 0 }, end: { line: 0, character: 1 } },
          severity: 2,
          source: "rhenium",
          code: "type",
          message: "fake warning",
        },
      ],
    });
    return;
  }
  if (message.method === "textDocument/didChange") {
    if (!openSet.has(message.params.textDocument.uri)) {
      process.stderr.write("didChange received before didOpen\n");
      process.exit(4);
    }
    return;
  }
  if (message.method === "textDocument/didClose") {
    openSet.delete(message.params.textDocument.uri);
    return;
  }
  if (message.method === "shutdown") {
    shutdownReceived = true;
    respond(message.id, null);
    return;
  }
  if (message.method === "exit") {
    process.exit(shutdownReceived ? 0 : 3);
  }
  if (message.method === "textDocument/hover") {
    respond(message.id, {
      contents: { kind: "markdown", value: "fake hover\n\n```rhenium\ni32 main()\n```" },
      range: { start: { line: 0, character: 0 }, end: { line: 0, character: 4 } },
    });
    return;
  }
  if (message.method === "textDocument/completion") {
    respond(message.id, {
      isIncomplete: false,
      items: [
        {
          label: "requires",
          kind: 14,
          detail: "caller contract",
          documentation: { kind: "markdown", value: "A proof obligation." },
        },
        {
          label: "main",
          kind: 3,
          detail: "i32 main()",
        },
      ],
    });
    return;
  }
  if (message.method === "textDocument/definition") {
    respond(message.id, {
      uri: openedUri,
      range: { start: { line: 0, character: 0 }, end: { line: 0, character: 4 } },
    });
    return;
  }
  if (message.method === "textDocument/references") {
    respond(message.id, [
      {
        uri: openedUri,
        range: { start: { line: 0, character: 0 }, end: { line: 0, character: 4 } },
      },
    ]);
    return;
  }
  if (message.method === "textDocument/prepareRename") {
    respond(message.id, {
      range: { start: { line: 0, character: 4 }, end: { line: 0, character: 8 } },
      placeholder: "main",
    });
    return;
  }
  if (message.method === "textDocument/rename") {
    respond(message.id, {
      changes: {
        [openedUri]: [
          {
            range: { start: { line: 0, character: 0 }, end: { line: 0, character: 4 } },
            newText: message.params.newName,
          },
        ],
      },
    });
    return;
  }
  if (message.method === "textDocument/documentSymbol") {
    respond(message.id, [
      {
        name: "main",
        detail: "i32 main()",
        kind: 12,
        range: { start: { line: 0, character: 0 }, end: { line: 2, character: 1 } },
        selectionRange: { start: { line: 0, character: 4 }, end: { line: 0, character: 8 } },
        children: [
          {
            name: "answer",
            detail: "const i32",
            kind: 14,
            range: { start: { line: 1, character: 4 }, end: { line: 1, character: 29 } },
            selectionRange: { start: { line: 1, character: 14 }, end: { line: 1, character: 20 } },
          },
        ],
      },
    ]);
    return;
  }
  if (message.method === "textDocument/formatting") {
    const lineLength = message.params.options.rheniumLineLength;
    respond(message.id, [
      {
        range: { start: { line: 0, character: 0 }, end: { line: 1, character: 0 } },
        newText: lineLength === 100 ? "i32 main() {\n    return 0i32;\n}\n" : "wrong line length",
      },
    ]);
    return;
  }
  if (message.id !== undefined) {
    respond(message.id, null);
  }
}

function respond(id, result) {
  send({ jsonrpc: "2.0", id, result });
}

function notify(method, params) {
  send({ jsonrpc: "2.0", method, params });
}

function send(message) {
  const body = Buffer.from(JSON.stringify(message), "utf8");
  process.stdout.write("Content-Length: " + body.length + "\r\n\r\n");
  process.stdout.write(body);
}
