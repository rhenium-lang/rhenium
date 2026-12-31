"use strict";

const cp = require("child_process");
const fs = require("fs");
const path = require("path");
const vscode = loadVscode();

const CONFIG_SECTION = "rhenium";
const LANGUAGE_ID = "rhenium";
const OUTPUT_NAME = "Rhenium";
const INSTALLED_SERVER = "/usr/local/bin/rhenium-lsp";
const SELECTOR = [{ language: LANGUAGE_ID, scheme: "file" }];

let state;

function activate(context) {
  const output = vscode.window.createOutputChannel(OUTPUT_NAME);
  const diagnostics = vscode.languages.createDiagnosticCollection("rhenium");
  const client = new RheniumClient(output, diagnostics);
  state = { output, diagnostics, client };

  context.subscriptions.push(output, diagnostics, client);
  context.subscriptions.push(vscode.commands.registerCommand("rhenium.showOutput", () => output.show()));
  context.subscriptions.push(
    vscode.commands.registerCommand("rhenium.restartServer", () =>
      client.restart().catch((error) => log(output, `Restart failed: ${formatError(error)}`))
    )
  );
  context.subscriptions.push(
    vscode.commands.registerCommand("rhenium.associateCurrentFile", () =>
      associateCurrentFile().catch((error) => log(output, `Associate file failed: ${formatError(error)}`))
    )
  );
  context.subscriptions.push(
    vscode.workspace.onDidOpenTextDocument((document) =>
      client.didOpen(document).catch((error) => log(output, `didOpen failed: ${formatError(error)}`))
    ),
    vscode.workspace.onDidChangeTextDocument((event) =>
      client.didChange(event.document).catch((error) => log(output, `didChange failed: ${formatError(error)}`))
    ),
    vscode.workspace.onDidCloseTextDocument((document) =>
      client.didClose(document).catch((error) => log(output, `didClose failed: ${formatError(error)}`))
    ),
    vscode.workspace.onDidChangeConfiguration((event) => {
      if (event.affectsConfiguration(CONFIG_SECTION)) {
        client.restart().catch((error) => log(output, `Configuration restart failed: ${formatError(error)}`));
      }
    })
  );

  context.subscriptions.push(
    vscode.languages.registerCompletionItemProvider(SELECTOR, new CompletionProvider(client), "."),
    vscode.languages.registerHoverProvider(SELECTOR, new HoverProvider(client)),
    vscode.languages.registerDefinitionProvider(SELECTOR, new DefinitionProvider(client)),
    vscode.languages.registerReferenceProvider(SELECTOR, new ReferenceProvider(client)),
    vscode.languages.registerRenameProvider(SELECTOR, new RenameProvider(client)),
    vscode.languages.registerDocumentSymbolProvider(SELECTOR, new DocumentSymbolProvider(client)),
    vscode.languages.registerDocumentFormattingEditProvider(SELECTOR, new FormattingProvider(client))
  );

  log(output, "Activating");
  client.start().catch((error) => log(output, `Initial start failed: ${formatError(error)}`));
  for (const document of vscode.workspace.textDocuments) {
    client.didOpen(document).catch((error) => log(output, `Initial didOpen failed: ${formatError(error)}`));
  }
}

function deactivate() {
  if (state) {
    const client = state.client;
    state = undefined;
    return client.stop();
  }
  return undefined;
}

async function associateCurrentFile() {
  const editor = vscode.window.activeTextEditor;
  if (!editor || !editor.document) {
    return;
  }
  await vscode.languages.setTextDocumentLanguage(editor.document, LANGUAGE_ID);
}

class RheniumClient {
  constructor(output, diagnostics) {
    this.output = output;
    this.diagnostics = diagnostics;
    this.connection = undefined;
    this.startingConnection = undefined;
    this.startPromise = undefined;
    this.generation = 0;
    this.desiredDocuments = new Map();
    this.openDocuments = new Map();
  }

  dispose() {
    this.stop().catch(() => {});
  }

  async restart() {
    log(this.output, "Restart requested");
    await this.stop();
    await this.start();
    for (const document of vscode.workspace.textDocuments) {
      if (isRheniumDocument(document)) {
        await this.didOpen(document);
      }
    }
  }

  async start() {
    if (this.connection && this.connection.isRunning()) {
      return this.connection;
    }
    if (this.startPromise) {
      return this.startPromise;
    }
    const generation = this.generation;
    const promise = this.startInner(generation).finally(() => {
      if (this.startPromise === promise) {
        this.startPromise = undefined;
      }
    });
    this.startPromise = promise;
    return promise;
  }

  async startInner(generation) {
    const folder = firstWorkspaceFolder();
    const root = folder ? folder.uri.fsPath : process.cwd();
    const server = resolveServer(root);
    log(this.output, `Starting ${server.command} ${server.args.join(" ")}`.trim());

    const child = cp.spawn(server.command, server.args, {
      cwd: root,
      stdio: ["pipe", "pipe", "pipe"],
      env: process.env,
    });
    const connection = new JsonRpcConnection(child, this.output);
    this.startingConnection = connection;
    connection.onNotification = (method, params) => {
      if (this.connection === connection) {
        this.handleNotification(method, params);
      }
    };
    connection.onExit = (code, signal) => {
      if (this.startingConnection === connection) {
        this.startingConnection = undefined;
      }
      if (this.connection === connection) {
        this.connection = undefined;
        this.openDocuments.clear();
      }
      log(this.output, `Rhenium language server exited code=${code === null ? "null" : code} signal=${signal || "none"}`);
    };

    const initializeParams = {
      processId: process.pid,
      rootUri: folder ? folder.uri.toString() : null,
      workspaceFolders: folder ? [{ uri: folder.uri.toString(), name: folder.name }] : null,
      capabilities: {
        textDocument: {
          synchronization: { didSave: false },
          completion: { completionItem: { snippetSupport: false } },
          hover: { contentFormat: ["markdown", "plaintext"] },
          definition: {},
          references: {},
          rename: { prepareSupport: true },
          documentSymbol: { hierarchicalDocumentSymbolSupport: true },
          formatting: {},
          publishDiagnostics: {},
        },
      },
    };
    try {
      await connection.request("initialize", initializeParams, 30000);
      if (this.generation !== generation || !connection.isRunning()) {
        connection.kill();
        throw new Error("Rhenium language server startup was cancelled");
      }
      connection.notify("initialized", {});
      this.startingConnection = undefined;
      this.connection = connection;
      log(this.output, "Rhenium language server initialized");
      return connection;
    } catch (error) {
      if (this.startingConnection === connection) {
        this.startingConnection = undefined;
      }
      if (this.connection === connection) {
        this.connection = undefined;
      }
      connection.kill();
      throw error;
    }
  }

  stop() {
    this.generation += 1;
    const connection = this.connection;
    const starting = this.startingConnection;
    this.connection = undefined;
    this.startingConnection = undefined;
    this.startPromise = undefined;
    this.openDocuments.clear();
    if (starting && starting !== connection) {
      starting.kill();
    }
    if (!connection || !connection.isRunning()) {
      return Promise.resolve();
    }
    return new Promise((resolve) => {
      let settled = false;
      const finish = () => {
        if (!settled) {
          settled = true;
          clearTimeout(killTimer);
          resolve();
        }
      };
      const killTimer = setTimeout(() => {
        connection.kill();
        finish();
      }, 1500);
      if (typeof killTimer.unref === "function") {
        killTimer.unref();
      }
      connection.child.once("exit", finish);
      connection
        .request("shutdown", null, 1000)
        .catch((error) => {
          log(this.output, `Shutdown request failed: ${formatError(error)}`);
        })
        .finally(() => {
          try {
            if (connection.isRunning()) {
              connection.notify("exit", {});
            } else {
              finish();
            }
          } catch (error) {
            log(this.output, `Exit notification failed: ${formatError(error)}`);
            finish();
          }
        });
    });
  }

  syncDocument(connection, uri) {
    if (this.connection !== connection) {
      return;
    }
    const latest = this.desiredDocuments.get(uri);
    if (!latest) {
      return;
    }
    const syncedVersion = this.openDocuments.get(uri);
    if (syncedVersion === latest.version) {
      return;
    }
    this.openDocuments.set(uri, latest.version);
    if (syncedVersion === undefined) {
      connection.notify("textDocument/didOpen", {
        textDocument: {
          uri,
          languageId: LANGUAGE_ID,
          version: latest.version,
          text: latest.getText(),
        },
      });
    } else {
      connection.notify("textDocument/didChange", {
        textDocument: { uri, version: latest.version },
        contentChanges: [{ text: latest.getText() }],
      });
    }
  }

  async didOpen(document) {
    if (!isRheniumDocument(document)) {
      return;
    }
    const uri = document.uri.toString();
    this.desiredDocuments.set(uri, document);
    const connection = await this.start();
    this.syncDocument(connection, uri);
  }

  async didChange(document) {
    if (!isRheniumDocument(document)) {
      return;
    }
    const uri = document.uri.toString();
    this.desiredDocuments.set(uri, document);
    const connection = await this.start();
    this.syncDocument(connection, uri);
  }

  async didClose(document) {
    if (!isRheniumDocument(document)) {
      return;
    }
    const uri = document.uri.toString();
    this.desiredDocuments.delete(uri);
    const wasSynced = this.openDocuments.delete(uri);
    this.clearDiagnostics(uri);
    const connection = this.connection;
    if (wasSynced && connection && connection.isRunning()) {
      connection.notify("textDocument/didClose", {
        textDocument: { uri },
      });
    }
  }

  async ensureDocument(document) {
    if (!isRheniumDocument(document)) {
      return;
    }
    const uri = document.uri.toString();
    this.desiredDocuments.set(uri, document);
    const connection = await this.start();
    this.syncDocument(connection, uri);
  }

  async request(method, params, token) {
    if (token && token.isCancellationRequested) {
      throw new vscode.CancellationError();
    }
    const connection = await this.start();
    const result = await connection.request(method, params, 30000);
    if (token && token.isCancellationRequested) {
      throw new vscode.CancellationError();
    }
    return result;
  }

  handleNotification(method, params) {
    if (method !== "textDocument/publishDiagnostics") {
      return;
    }
    const uri = params && params.uri;
    if (!uri) {
      return;
    }
    const currentVersion = this.openDocuments.get(uri);
    if (
      currentVersion !== undefined &&
      Number.isInteger(params.version) &&
      params.version < currentVersion
    ) {
      log(this.output, `Ignoring stale diagnostics for ${uri}: ${params.version} < ${currentVersion}`);
      return;
    }
    const parsedUri = vscode.Uri.parse(uri);
    const diagnostics = Array.isArray(params.diagnostics)
      ? params.diagnostics.map((diagnostic) => toVsDiagnostic(diagnostic))
      : [];
    this.diagnostics.set(parsedUri, diagnostics);
  }

  clearDiagnostics(uri) {
    this.diagnostics.delete(vscode.Uri.parse(uri));
  }
}

class CompletionProvider {
  constructor(client) {
    this.client = client;
  }

  async provideCompletionItems(document, position, token) {
    await this.client.ensureDocument(document);
    const result = await this.client.request(
      "textDocument/completion",
      { textDocument: { uri: document.uri.toString() }, position: toLspPosition(position) },
      token
    );
    const items = Array.isArray(result) ? result : result && Array.isArray(result.items) ? result.items : [];
    return new vscode.CompletionList(items.map(toCompletionItem), result && result.isIncomplete === true);
  }
}

class HoverProvider {
  constructor(client) {
    this.client = client;
  }

  async provideHover(document, position, token) {
    await this.client.ensureDocument(document);
    const result = await this.client.request(
      "textDocument/hover",
      { textDocument: { uri: document.uri.toString() }, position: toLspPosition(position) },
      token
    );
    if (!result || result === null || !result.contents) {
      return undefined;
    }
    return new vscode.Hover(toMarkdownStrings(result.contents), result.range ? toRange(result.range) : undefined);
  }
}

class DefinitionProvider {
  constructor(client) {
    this.client = client;
  }

  async provideDefinition(document, position, token) {
    await this.client.ensureDocument(document);
    const result = await this.client.request(
      "textDocument/definition",
      { textDocument: { uri: document.uri.toString() }, position: toLspPosition(position) },
      token
    );
    return toLocations(result);
  }
}

class ReferenceProvider {
  constructor(client) {
    this.client = client;
  }

  async provideReferences(document, position, context, token) {
    await this.client.ensureDocument(document);
    const result = await this.client.request(
      "textDocument/references",
      {
        textDocument: { uri: document.uri.toString() },
        position: toLspPosition(position),
        context: { includeDeclaration: context ? context.includeDeclaration : true },
      },
      token
    );
    return toLocations(result);
  }
}

class RenameProvider {
  constructor(client) {
    this.client = client;
  }

  async prepareRename(document, position, token) {
    await this.client.ensureDocument(document);
    const result = await this.client.request(
      "textDocument/prepareRename",
      { textDocument: { uri: document.uri.toString() }, position: toLspPosition(position) },
      token
    );
    if (!result) {
      return undefined;
    }
    if (result.range) {
      return toRange(result.range);
    }
    if (result.start && result.end) {
      return toRange(result);
    }
    return undefined;
  }

  async provideRenameEdits(document, position, newName, token) {
    await this.client.ensureDocument(document);
    const result = await this.client.request(
      "textDocument/rename",
      {
        textDocument: { uri: document.uri.toString() },
        position: toLspPosition(position),
        newName,
      },
      token
    );
    return toWorkspaceEdit(result);
  }
}

class DocumentSymbolProvider {
  constructor(client) {
    this.client = client;
  }

  async provideDocumentSymbols(document, token) {
    await this.client.ensureDocument(document);
    const result = await this.client.request(
      "textDocument/documentSymbol",
      { textDocument: { uri: document.uri.toString() } },
      token
    );
    return toDocumentSymbols(result);
  }
}

class FormattingProvider {
  constructor(client) {
    this.client = client;
  }

  async provideDocumentFormattingEdits(document, options, token) {
    await this.client.ensureDocument(document);
    const config = vscode.workspace.getConfiguration(CONFIG_SECTION);
    const lineLength = Math.min(400, Math.max(40, Number(config.get("format.lineLength", 120)) || 120));
    const result = await this.client.request(
      "textDocument/formatting",
      {
        textDocument: { uri: document.uri.toString() },
        options: {
          tabSize: options.tabSize,
          insertSpaces: options.insertSpaces,
          rheniumLineLength: lineLength,
        },
      },
      token
    );
    return Array.isArray(result) ? result.map(toTextEdit) : [];
  }
}

class JsonRpcConnection {
  constructor(child, output) {
    this.child = child;
    this.output = output;
    this.pending = new Map();
    this.nextId = 1;
    this.buffer = Buffer.alloc(0);
    this.onNotification = undefined;
    this.onExit = undefined;
    this.running = true;

    child.stdin.on("error", () => {});
    child.stdout.on("data", (chunk) => this.onData(chunk));
    child.stderr.on("data", (chunk) => {
      const text = chunk.toString("utf8").trimEnd();
      if (text) {
        log(this.output, `[server] ${text}`);
      }
    });
    child.on("error", (error) => {
      this.running = false;
      this.rejectAll(error);
      log(this.output, `Server process error: ${formatError(error)}`);
    });
    child.on("exit", (code, signal) => {
      this.running = false;
      this.rejectAll(new Error(`server exited code=${code} signal=${signal}`));
      if (this.onExit) {
        this.onExit(code, signal);
      }
    });
  }

  isRunning() {
    return this.running && !this.child.killed;
  }

  kill() {
    if (!this.child.killed) {
      this.child.kill();
    }
  }

  request(method, params, timeoutMs) {
    const id = this.nextId++;
    const promise = new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        this.pending.delete(id);
        reject(new Error(`${method} timed out after ${timeoutMs}ms`));
      }, timeoutMs);
      this.pending.set(id, { resolve, reject, timer, method });
    });
    this.send({ jsonrpc: "2.0", id, method, params });
    return promise;
  }

  notify(method, params) {
    this.send({ jsonrpc: "2.0", method, params });
  }

  send(message) {
    trace(this.output, "client", message);
    const body = Buffer.from(JSON.stringify(message), "utf8");
    const header = Buffer.from(`Content-Length: ${body.length}\r\n\r\n`, "ascii");
    this.child.stdin.write(Buffer.concat([header, body]));
  }

  onData(chunk) {
    this.buffer = Buffer.concat([this.buffer, chunk]);
    while (true) {
      const headerEnd = this.buffer.indexOf("\r\n\r\n");
      if (headerEnd < 0) {
        return;
      }
      const header = this.buffer.slice(0, headerEnd).toString("ascii");
      const length = parseContentLength(header);
      if (length === undefined) {
        this.buffer = this.buffer.slice(headerEnd + 4);
        continue;
      }
      const bodyStart = headerEnd + 4;
      const bodyEnd = bodyStart + length;
      if (this.buffer.length < bodyEnd) {
        return;
      }
      const body = this.buffer.slice(bodyStart, bodyEnd).toString("utf8");
      this.buffer = this.buffer.slice(bodyEnd);
      let message;
      try {
        message = JSON.parse(body);
      } catch (error) {
        log(this.output, `Failed to parse server JSON: ${formatError(error)}`);
        continue;
      }
      this.handleMessage(message);
    }
  }

  handleMessage(message) {
    trace(this.output, "server", message);
    if (Object.prototype.hasOwnProperty.call(message, "id") && !message.method) {
      const pending = this.pending.get(message.id);
      if (!pending) {
        return;
      }
      clearTimeout(pending.timer);
      this.pending.delete(message.id);
      if (message.error) {
        pending.reject(new Error(`${pending.method} failed: ${JSON.stringify(message.error)}`));
      } else {
        pending.resolve(message.result);
      }
      return;
    }
    if (message.method && this.onNotification) {
      this.onNotification(message.method, message.params);
    }
  }

  rejectAll(error) {
    for (const pending of this.pending.values()) {
      clearTimeout(pending.timer);
      pending.reject(error);
    }
    this.pending.clear();
  }
}

function findExecutableOnPath(command, envPath = process.env.PATH) {
  if (!envPath) {
    return undefined;
  }
  const dirs = String(envPath).split(path.delimiter).filter(Boolean);
  const extensions =
    process.platform === "win32"
      ? String(process.env.PATHEXT || ".EXE;.CMD;.BAT;.COM")
          .split(";")
          .filter(Boolean)
      : [""];
  for (const dir of dirs) {
    for (const ext of extensions) {
      const candidate = path.join(dir, `${command}${ext}`);
      try {
        const stat = fs.statSync(candidate);
        if (!stat.isFile()) {
          continue;
        }
        if (process.platform !== "win32") {
          fs.accessSync(candidate, fs.constants.X_OK);
        }
        return candidate;
      } catch {
        // Continue searching PATH entries.
      }
    }
  }
  return undefined;
}

function resolveServer(root, envPath = process.env.PATH) {
  const config = vscode.workspace.getConfiguration(CONFIG_SECTION);
  const explicit = expandWorkspace(config.get("serverPath", ""), root);
  const configuredArgs = config.get("serverArgs", []);
  const args = Array.isArray(configuredArgs) ? configuredArgs.map(String) : [];
  if (explicit) {
    return { command: explicit, args };
  }
  const onPath = findExecutableOnPath("rhenium-lsp", envPath);
  if (onPath) {
    return { command: onPath, args };
  }
  if (fs.existsSync(INSTALLED_SERVER)) {
    return { command: INSTALLED_SERVER, args };
  }
  return { command: "rhenium-lsp", args };
}

function parseContentLength(header) {
  for (const line of header.split(/\r?\n/)) {
    const index = line.indexOf(":");
    if (index < 0) {
      continue;
    }
    if (line.slice(0, index).trim().toLowerCase() === "content-length") {
      const value = Number.parseInt(line.slice(index + 1).trim(), 10);
      return Number.isFinite(value) ? value : undefined;
    }
  }
  return undefined;
}

function toCompletionItem(item) {
  const completion = new vscode.CompletionItem(item.label || "", toCompletionKind(item.kind));
  if (item.detail) {
    completion.detail = item.detail;
  }
  if (item.documentation) {
    completion.documentation = toMarkdownStrings(item.documentation)[0];
  }
  if (item.insertText) {
    completion.insertText = item.insertText;
  }
  if (item.sortText) {
    completion.sortText = item.sortText;
  }
  if (item.filterText) {
    completion.filterText = item.filterText;
  }
  return completion;
}

function toCompletionKind(kind) {
  const map = {
    1: vscode.CompletionItemKind.Text,
    2: vscode.CompletionItemKind.Method,
    3: vscode.CompletionItemKind.Function,
    4: vscode.CompletionItemKind.Constructor,
    5: vscode.CompletionItemKind.Field,
    6: vscode.CompletionItemKind.Variable,
    7: vscode.CompletionItemKind.Class,
    8: vscode.CompletionItemKind.Interface,
    9: vscode.CompletionItemKind.Module,
    10: vscode.CompletionItemKind.Property,
    11: vscode.CompletionItemKind.Unit,
    12: vscode.CompletionItemKind.Value,
    13: vscode.CompletionItemKind.Enum,
    14: vscode.CompletionItemKind.Keyword,
    15: vscode.CompletionItemKind.Snippet,
    16: vscode.CompletionItemKind.Color,
    17: vscode.CompletionItemKind.File,
    18: vscode.CompletionItemKind.Reference,
    19: vscode.CompletionItemKind.Folder,
    20: vscode.CompletionItemKind.EnumMember,
    21: vscode.CompletionItemKind.Constant,
    22: vscode.CompletionItemKind.Struct,
    23: vscode.CompletionItemKind.Event,
    24: vscode.CompletionItemKind.Operator,
    25: vscode.CompletionItemKind.TypeParameter,
  };
  return map[kind] || vscode.CompletionItemKind.Text;
}

function toMarkdownStrings(contents) {
  if (Array.isArray(contents)) {
    return contents.flatMap(toMarkdownStrings);
  }
  if (typeof contents === "string") {
    return [new vscode.MarkdownString(contents)];
  }
  if (contents && typeof contents === "object") {
    if (contents.kind === "markdown" || contents.kind === "plaintext") {
      return [new vscode.MarkdownString(contents.value || "")];
    }
    if (contents.language && contents.value) {
      const md = new vscode.MarkdownString();
      md.appendCodeblock(contents.value, contents.language);
      return [md];
    }
    if (contents.value) {
      return [new vscode.MarkdownString(String(contents.value))];
    }
  }
  return [];
}

function toLocations(result) {
  if (!result) {
    return [];
  }
  const values = Array.isArray(result) ? result : [result];
  return values
    .filter((location) => location && location.uri && location.range)
    .map((location) => new vscode.Location(vscode.Uri.parse(location.uri), toRange(location.range)));
}

function toTextEdit(edit) {
  return new vscode.TextEdit(toRange(edit.range), edit.newText || "");
}

function toWorkspaceEdit(edit) {
  const out = new vscode.WorkspaceEdit();
  if (!edit || !edit.changes) {
    return out;
  }
  for (const [uriText, edits] of Object.entries(edit.changes)) {
    const uri = vscode.Uri.parse(uriText);
    for (const textEdit of Array.isArray(edits) ? edits : []) {
      out.replace(uri, toRange(textEdit.range), textEdit.newText || "");
    }
  }
  return out;
}

function toDocumentSymbols(result) {
  if (!Array.isArray(result)) {
    return [];
  }
  return result
    .filter((item) => item && item.name && item.range)
    .map((item) => {
      const symbol = new vscode.DocumentSymbol(
        item.name,
        item.detail || "",
        toSymbolKind(item.kind),
        toRange(item.range),
        toRange(item.selectionRange || item.range)
      );
      symbol.children = toDocumentSymbols(item.children);
      return symbol;
    });
}

function toSymbolKind(kind) {
  const map = {
    1: vscode.SymbolKind.File,
    2: vscode.SymbolKind.Module,
    3: vscode.SymbolKind.Namespace,
    4: vscode.SymbolKind.Package,
    5: vscode.SymbolKind.Class,
    6: vscode.SymbolKind.Method,
    7: vscode.SymbolKind.Property,
    8: vscode.SymbolKind.Field,
    9: vscode.SymbolKind.Constructor,
    10: vscode.SymbolKind.Enum,
    11: vscode.SymbolKind.Interface,
    12: vscode.SymbolKind.Function,
    13: vscode.SymbolKind.Variable,
    14: vscode.SymbolKind.Constant,
    15: vscode.SymbolKind.String,
    16: vscode.SymbolKind.Number,
    17: vscode.SymbolKind.Boolean,
    18: vscode.SymbolKind.Array,
    19: vscode.SymbolKind.Object,
    20: vscode.SymbolKind.Key,
    21: vscode.SymbolKind.Null,
    22: vscode.SymbolKind.EnumMember,
    23: vscode.SymbolKind.Struct,
    24: vscode.SymbolKind.Event,
    25: vscode.SymbolKind.Operator,
    26: vscode.SymbolKind.TypeParameter,
  };
  return map[kind] === undefined ? vscode.SymbolKind.Variable : map[kind];
}

function toVsDiagnostic(diagnostic) {
  const range = diagnostic.range ? toRange(diagnostic.range) : new vscode.Range(0, 0, 0, 1);
  const out = new vscode.Diagnostic(range, diagnostic.message || "", toDiagnosticSeverity(diagnostic.severity));
  out.source = diagnostic.source || "rhenium";
  if (diagnostic.code !== undefined) {
    out.code = diagnostic.code;
  }
  return out;
}

function toDiagnosticSeverity(severity) {
  switch (severity) {
    case 1:
      return vscode.DiagnosticSeverity.Error;
    case 2:
      return vscode.DiagnosticSeverity.Warning;
    case 3:
      return vscode.DiagnosticSeverity.Information;
    case 4:
      return vscode.DiagnosticSeverity.Hint;
    default:
      return vscode.DiagnosticSeverity.Error;
  }
}

function toRange(range) {
  return new vscode.Range(
    range.start.line,
    range.start.character,
    range.end.line,
    range.end.character
  );
}

function toLspPosition(position) {
  return { line: position.line, character: position.character };
}

function isRheniumDocument(document) {
  return document && document.languageId === LANGUAGE_ID && document.uri && document.uri.scheme === "file";
}

function firstWorkspaceFolder() {
  const folders = vscode.workspace.workspaceFolders || [];
  return folders.length > 0 ? folders[0] : undefined;
}

function expandWorkspace(value, root) {
  if (!value) {
    return "";
  }
  return String(value).replace(/\$\{workspaceFolder\}/g, root);
}

function trace(output, direction, message) {
  const config = vscode.workspace.getConfiguration(CONFIG_SECTION);
  if (config.get("trace", "off") === "messages") {
    log(output, `${direction}: ${JSON.stringify(message)}`);
  }
}

function log(output, message) {
  output.appendLine(`[${new Date().toISOString()}] ${message}`);
}

function formatError(error) {
  if (!error) {
    return "unknown error";
  }
  if (error.stack) {
    return error.stack;
  }
  if (error.message) {
    return error.message;
  }
  return String(error);
}

function loadVscode() {
  if (process.env.RHENIUM_VSCODE_STUB) {
    return require(process.env.RHENIUM_VSCODE_STUB);
  }
  return require("vscode");
}

module.exports = {
  activate,
  deactivate,
  _test: {
    RheniumClient,
    CompletionProvider,
    HoverProvider,
    DefinitionProvider,
    ReferenceProvider,
    RenameProvider,
    DocumentSymbolProvider,
    FormattingProvider,
    JsonRpcConnection,
    resolveServer,
  },
};
