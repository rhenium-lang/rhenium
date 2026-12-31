"use strict";

const assert = require("assert");
const fs = require("fs");
const os = require("os");
const path = require("path");

process.env.RHENIUM_VSCODE_STUB = path.join(__dirname, "vscode_stub.js");

const vscode = require("./vscode_stub.js");
const extension = require("../extension.js");
const internals = extension._test;

function output() {
  return { appendLine() {}, show() {}, dispose() {} };
}

class Diagnostics {
  constructor() {
    this.entries = new Map();
  }
  set(uri, diagnostics) {
    this.entries.set(uri.toString(), diagnostics);
  }
  delete(uri) {
    this.entries.delete(uri.toString());
  }
  dispose() {}
}

function document(uri, text) {
  return {
    uri: vscode.Uri.parse(uri),
    languageId: "rhenium",
    version: 1,
    getText: () => text,
  };
}

async function waitFor(predicate) {
  for (let i = 0; i < 50; ++i) {
    if (predicate()) {
      return;
    }
    await new Promise((resolve) => setTimeout(resolve, 20));
  }
  assert.fail("condition was not reached");
}

function compileRules(grammar, list) {
  const out = [];
  for (const entry of list || []) {
    if (entry.include && entry.include.startsWith("#")) {
      const repoEntry = grammar.repository[entry.include.slice(1)];
      assert(repoEntry, `missing repository rule ${entry.include}`);
      out.push(...compileRules(grammar, repoEntry.patterns));
    } else if (entry.match) {
      out.push({
        kind: "match",
        name: entry.name || "",
        regex: new RegExp(entry.match, "g"),
        captures: entry.captures || null,
      });
    } else if (entry.begin) {
      out.push({
        kind: "beginEnd",
        name: entry.name || "",
        begin: new RegExp(entry.begin, "g"),
        end: entry.end ? new RegExp(entry.end, "g") : null,
        patterns: entry.patterns ? compileRules(grammar, entry.patterns) : [],
      });
    }
  }
  return out;
}

function tokenizeWithRules(grammar, line, rules, baseOffset = 0) {
  const tokens = [];
  let pos = 0;
  while (pos < line.length) {
    let best = null;
    for (const rule of rules) {
      const re = rule.kind === "beginEnd" ? rule.begin : rule.regex;
      re.lastIndex = pos;
      const match = re.exec(line);
      if (!match || match[0].length === 0) {
        continue;
      }
      if (!best || match.index < best.match.index) {
        best = { rule, match };
        if (match.index === pos) {
          break;
        }
      }
    }
    if (!best) {
      break;
    }
    const { rule, match } = best;
    if (rule.kind === "beginEnd") {
      let cur = match.index + match[0].length;
      if (rule.patterns.length === 0) {
        let afterEnd = line.length;
        if (rule.end) {
          rule.end.lastIndex = cur;
          const endMatch = rule.end.exec(line);
          if (endMatch) {
            afterEnd = endMatch.index + endMatch[0].length;
          }
        }
        tokens.push({ text: line.slice(match.index, afterEnd), scope: rule.name });
        pos = Math.max(afterEnd, match.index + 1);
        continue;
      }
      while (cur < line.length) {
        let endMatch = null;
        if (rule.end) {
          rule.end.lastIndex = cur;
          endMatch = rule.end.exec(line);
        }
        let innerBest = null;
        for (const sub of rule.patterns) {
          const sre = sub.kind === "beginEnd" ? sub.begin : sub.regex;
          sre.lastIndex = cur;
          const sm = sre.exec(line);
          if (!sm || sm[0].length === 0) {
            continue;
          }
          if (!innerBest || sm.index < innerBest.match.index) {
            innerBest = { rule: sub, match: sm };
          }
        }
        if (endMatch && (!innerBest || endMatch.index <= innerBest.match.index)) {
          cur = endMatch.index + endMatch[0].length;
          break;
        }
        if (!innerBest) {
          cur = line.length;
          break;
        }
        tokens.push({ text: innerBest.match[0], scope: innerBest.rule.name });
        cur = innerBest.match.index + innerBest.match[0].length;
      }
      pos = Math.max(cur, match.index + 1);
      continue;
    }
    if (rule.captures) {
      const keys = Object.keys(rule.captures)
        .map(Number)
        .filter((k) => Number.isInteger(k) && k > 0 && match[k] !== undefined)
        .sort((a, b) => a - b);
      for (const k of keys) {
        const cap = rule.captures[String(k)];
        if (cap.patterns) {
          const subRules = compileRules(grammar, cap.patterns);
          tokens.push(...tokenizeWithRules(grammar, match[k], subRules, baseOffset));
        } else if (cap.name) {
          tokens.push({ text: match[k], scope: cap.name });
        }
      }
    } else {
      tokens.push({ text: match[0], scope: rule.name });
    }
    pos = match.index + match[0].length;
  }
  return tokens;
}

function tokenizeLine(grammar, line) {
  return tokenizeWithRules(grammar, line, compileRules(grammar, grammar.patterns));
}

function assertTokenScope(grammar, line, text, expectedScope) {
  const tokens = tokenizeLine(grammar, line);
  const found = tokens.find((t) => t.text === text);
  assert(
    found,
    `expected token "${text}" in "${line}", got ${JSON.stringify(tokens)}`
  );
  assert.strictEqual(
    found.scope,
    expectedScope,
    `token "${text}" in "${line}" had scope "${found.scope}", expected "${expectedScope}"`
  );
}

async function main() {
  const extRoot = path.join(__dirname, "..");
  const manifest = JSON.parse(fs.readFileSync(path.join(extRoot, "package.json"), "utf8"));
  const grammar = JSON.parse(
    fs.readFileSync(path.join(extRoot, "syntaxes", "rhenium.tmLanguage.json"), "utf8")
  );
  const languageConfiguration = JSON.parse(
    fs.readFileSync(path.join(extRoot, "syntaxes", "rhenium.configuration.json"), "utf8")
  );

  // Manifest checks
  assert.strictEqual(manifest.contributes.languages[0].id, "rhenium");
  assert.deepStrictEqual(manifest.contributes.languages[0].extensions, [".rhn"]);
  assert.strictEqual(manifest.publisher, "rhenium-lang");
  assert.strictEqual(manifest.license, "Apache-2.0 OR MIT");
  assert.strictEqual(manifest.icon, "media/icon.png");
  assert.strictEqual(manifest.qna, "https://github.com/rhenium-lang/rhenium/issues");
  assert(
    !Array.isArray(manifest.activationEvents) ||
      !manifest.activationEvents.includes("onLanguage:rhenium"),
    "activationEvents must not include redundant onLanguage:rhenium"
  );
  assert.strictEqual(
    manifest.contributes.configuration.properties["rhenium.serverPath"].default,
    ""
  );
  assert.strictEqual(
    manifest.contributes.configuration.properties["rhenium.format.lineLength"].default,
    120
  );
  assert(fs.existsSync(path.join(extRoot, "LICENSE")), "LICENSE must exist");
  assert(fs.existsSync(path.join(extRoot, "CHANGELOG.md")), "CHANGELOG.md must exist");
  assert(fs.existsSync(path.join(extRoot, manifest.icon)), "manifest icon asset must exist");

  // Grammar metadata and regex checks
  assert.strictEqual(grammar.scopeName, "source.rhenium");
  assert.deepStrictEqual(grammar.fileTypes, ["rhn"]);
  const serializedGrammar = JSON.stringify(grammar);
  assert(serializedGrammar.includes("requires"));
  assert(serializedGrammar.includes("goto"));
  assert(serializedGrammar.includes("wrapping"));
  assert(serializedGrammar.includes("constant.numeric.float.rhenium"));
  assert(serializedGrammar.includes("float(?:16|32|64|128)"));
  assert(serializedGrammar.includes("entity.name.label.rhenium"));
  assert(serializedGrammar.includes("storage.modifier.linkage.rhenium"));
  assert(!serializedGrammar.includes("guard"));
  assert.strictEqual(languageConfiguration.comments.lineComment, "//");
  assert.deepStrictEqual(languageConfiguration.comments.blockComment, ["/*", "*/"]);

  // Comments and string escapes (matching src/Literals.cpp exactly)
  assertTokenScope(grammar, "/// doc comment", "/// doc comment", "comment.line.documentation.rhenium");
  assertTokenScope(grammar, "//! module doc", "//! module doc", "comment.line.documentation.rhenium");
  for (const esc of ["\\0", "\\n", "\\r", "\\t", "\\\\", "\\'", '\\"', "\\x41"]) {
    assertTokenScope(grammar, `"${esc}"`, esc, "constant.character.escape.rhenium");
  }
  for (const badEsc of ["\\a", "\\b", "\\f", "\\v"]) {
    assertTokenScope(grammar, `"${badEsc}"`, badEsc, "invalid.illegal.escape.rhenium");
  }

  // Contract, verification, ownership, and safety keywords
  for (const kw of [
    "requires",
    "ensures",
    "decreases",
    "invariant",
    "reads",
    "modifies",
    "spec",
    "lemma",
    "forall",
    "old",
    "assert",
  ]) {
    assertTokenScope(grammar, `${kw} x`, kw, "keyword.other.contract.rhenium");
  }
  assertTokenScope(grammar, "stack_limit 4096", "stack_limit", "keyword.other.contract.rhenium");
  assert.strictEqual(
    tokenizeLine(grammar, "u32 stack_limit = 0;").some(
      (t) => t.text === "stack_limit" && t.scope.startsWith("keyword")
    ),
    false
  );
  assertTokenScope(grammar, "import zlib.checksum as crc;", "as", "keyword.other.as.rhenium");
  assertTokenScope(grammar, "import zlib.checksum as crc;", "crc", "entity.name.namespace.rhenium");
  assertTokenScope(grammar, "ensures result >= 0", "result", "variable.language.result.rhenium");
  assertTokenScope(grammar, "obj.result", "result", "variable.other.member.rhenium");
  assertTokenScope(grammar, "secret u32x8 v;", "secret", "storage.modifier.secret.rhenium");
  for (const mod of ["consume", "noalias", "out", "must_use", "target_feature", "export", "pub"]) {
    assertTokenScope(grammar, `${mod} x`, mod, "storage.modifier.rhenium");
  }
  for (const ctrl of ["defer", "wrapping", "unsafe", "match", "if", "else", "return"]) {
    assertTokenScope(grammar, `${ctrl} x`, ctrl, "keyword.control.rhenium");
  }
  assertTokenScope(grammar, "pub type Count = usize where 0 ..= 10;", "where", "keyword.other.rhenium");
  assertTokenScope(grammar, "declassify(secret_tag)", "declassify", "support.function.builtin.rhenium");
  assertTokenScope(grammar, 'cfg("fast_encode")', "cfg", "support.function.builtin.rhenium");
  assertTokenScope(grammar, "export c u32 add(u32 a)", "export c", "storage.modifier.linkage.rhenium");
  assertTokenScope(grammar, "export c++ u64 add(u32 a)", "export c++", "storage.modifier.linkage.rhenium");
  assertTokenScope(grammar, "export const u32 k = 1;", "export", "storage.modifier.rhenium");

  // Fixed-width integer and floating-point types
  for (const ty of [
    "u1",
    "u8",
    "u16",
    "u32",
    "u64",
    "i2",
    "i8",
    "i32",
    "i64",
    "usize",
    "isize",
    "float16",
    "float32",
    "float64",
    "float128",
  ]) {
    assertTokenScope(grammar, `${ty} x;`, ty, "storage.type.builtin.rhenium");
  }
  // i1 is not a valid Rhenium signed type and should not match storage.type.builtin.rhenium
  assert.strictEqual(
    tokenizeLine(grammar, "i1 + 1").some((t) => t.text === "i1" && t.scope.startsWith("storage.type")),
    false
  );

  // SIMD vector and mask types
  for (const simd of [
    "u8x8",
    "u8x16",
    "u8x32",
    "u8x64",
    "i8x16",
    "i16x8",
    "u16x8",
    "u32x4",
    "u32x8",
    "u32x16",
    "i32x4",
    "i32x8",
    "u64x2",
    "u64x4",
    "f32x4",
    "f32x8",
    "f64x2",
    "f64x4",
    "mask2",
    "mask4",
    "mask8",
    "mask16",
    "mask32",
    "mask64",
  ]) {
    assertTokenScope(grammar, `${simd} vec;`, simd, "storage.type.simd.rhenium");
  }

  // Precedence checks: expressions, ranges, and keywords must not mis-scope
  assertTokenScope(grammar, "else if (ok) {", "else", "keyword.control.rhenium");
  assertTokenScope(grammar, "else if (ok) {", "if", "keyword.control.rhenium");
  assertTokenScope(grammar, "return helper(x);", "return", "keyword.control.rhenium");
  assert.strictEqual(
    tokenizeLine(grammar, "return a * f(x);").some(
      (t) => t.scope === "storage.type.function.return.rhenium" || t.scope === "entity.name.function.rhenium"
    ),
    false,
    "return a * f(x); must not match function definition"
  );
  assert.strictEqual(
    tokenizeLine(grammar, "items[lo..hi]").some(
      (t) => t.text === "hi" && t.scope === "variable.other.member.rhenium"
    ),
    false,
    "range endpoint hi in items[lo..hi] must not match member access"
  );
  assertTokenScope(grammar, "requires valid(x)", "requires", "keyword.other.contract.rhenium");
  assertTokenScope(
    grammar,
    'inline target_feature("avx2") secret u32x8 vrotl32_8(secret u32x8 v)',
    "target_feature",
    "storage.modifier.rhenium"
  );
  assertTokenScope(
    grammar,
    'inline target_feature("avx2") secret u32x8 vrotl32_8(secret u32x8 v)',
    "vrotl32_8",
    "entity.name.function.rhenium"
  );
  assertTokenScope(grammar, "lemma sat_add_comm(u64 a, u64 b)", "lemma", "keyword.other.contract.rhenium");
  assertTokenScope(grammar, "lemma sat_add_comm(u64 a, u64 b)", "sat_add_comm", "entity.name.function.rhenium");
  assertTokenScope(grammar, "const u8[] get_bytes(usize n)", "const", "storage.modifier.rhenium");
  assertTokenScope(grammar, "const u8[] get_bytes(usize n)", "get_bytes", "entity.name.function.rhenium");
  assertTokenScope(grammar, "a == b", "==", "keyword.operator.comparison.rhenium");
  assertTokenScope(grammar, "0 => 1", "=>", "keyword.operator.range.rhenium");
  assertTokenScope(grammar, "x << 2", "<<", "keyword.operator.bitwise.rhenium");

  // Server resolution checks: explicit workspaceFolder expansion, PATH precedence over /usr/local/bin
  assert.deepStrictEqual(Object.keys(internals).sort(), [
    "CompletionProvider",
    "DefinitionProvider",
    "DocumentSymbolProvider",
    "FormattingProvider",
    "HoverProvider",
    "JsonRpcConnection",
    "ReferenceProvider",
    "RenameProvider",
    "RheniumClient",
    "resolveServer",
  ]);
  vscode.__setConfiguration({
    serverPath: "${workspaceFolder}/bin/rhenium-lsp",
    serverArgs: ["-I", "ifaces"],
  });
  assert.deepStrictEqual(internals.resolveServer("/work/proj"), {
    command: "/work/proj/bin/rhenium-lsp",
    args: ["-I", "ifaces"],
  });

  const tmpBinDir = fs.mkdtempSync(path.join(os.tmpdir(), "rhenium-vscode-path-"));
  const fakeOnPath = path.join(tmpBinDir, "rhenium-lsp");
  try {
    fs.writeFileSync(fakeOnPath, "#!/bin/sh\nexit 0\n", { mode: 0o755 });
    vscode.__setConfiguration({ serverPath: "", serverArgs: [] });
    assert.deepStrictEqual(internals.resolveServer("/work/proj", tmpBinDir), {
      command: fakeOnPath,
      args: [],
    });
  } finally {
    fs.rmSync(tmpBinDir, { recursive: true, force: true });
  }

  vscode.__setConfiguration({ serverPath: "", serverArgs: [] });
  const fallback = internals.resolveServer("/work/proj", "");
  assert(
    fallback.command === "rhenium-lsp" || fallback.command === "/usr/local/bin/rhenium-lsp",
    `unexpected fallback server command: ${fallback.command}`
  );
  assert.deepStrictEqual(fallback.args, []);

  // Missing server binary rejects cleanly without crashing or caching a broken connection
  vscode.__setConfiguration({
    serverPath: "/nonexistent/rhenium-lsp-binary",
    serverArgs: [],
  });
  const missingClient = new internals.RheniumClient(output(), new Diagnostics());
  await assert.rejects(() => missingClient.start());
  assert.strictEqual(missingClient.connection, undefined);
  missingClient.dispose();

  const fakeServer = path.join(__dirname, "fake_lsp_server.js");
  vscode.__setConfiguration({
    serverPath: process.execPath,
    serverArgs: [fakeServer, "--delay-init"],
    trace: "off",
    "format.lineLength": 100,
  });
  vscode.__setWorkspaceFolders([
    { uri: vscode.Uri.parse("file:///tmp"), name: "tmp" },
  ]);

  const diagnostics = new Diagnostics();
  const client = new internals.RheniumClient(output(), diagnostics);
  const doc = document("file:///tmp/main.rhn", "i32 main(){return 0i32;}\n");
  vscode.__setTextDocuments([doc]);

  try {
    // Reproduce activate() ordering: start() and didOpen() invoked concurrently while initialize is in-flight.
    // fake_lsp_server.js exits with code 2 if didOpen arrives before initialized.
    await Promise.all([client.start(), client.didOpen(doc)]);
    await waitFor(() => diagnostics.entries.get(doc.uri.toString()));
    assert.strictEqual(diagnostics.entries.get(doc.uri.toString())[0].message, "fake warning");
    assert.strictEqual(diagnostics.entries.get(doc.uri.toString())[0].code, "type");
    assert.strictEqual(
      diagnostics.entries.get(doc.uri.toString())[0].severity,
      vscode.DiagnosticSeverity.Warning
    );

    client.handleNotification("textDocument/publishDiagnostics", {
      uri: doc.uri.toString(),
      version: 0,
      diagnostics: [
        {
          range: { start: { line: 0, character: 0 }, end: { line: 0, character: 1 } },
          severity: 1,
          source: "rhenium",
          code: "proof",
          message: "stale proof error",
        },
      ],
    });
    assert.strictEqual(diagnostics.entries.get(doc.uri.toString())[0].message, "fake warning");

    const completions = await new internals.CompletionProvider(client).provideCompletionItems(
      doc,
      new vscode.Position(0, 5)
    );
    assert.strictEqual(completions.items.length, 2);
    assert.strictEqual(completions.items[0].label, "requires");
    assert.strictEqual(completions.items[0].kind, vscode.CompletionItemKind.Keyword);
    assert.strictEqual(completions.items[0].documentation.value, "A proof obligation.");
    assert.strictEqual(completions.items[1].kind, vscode.CompletionItemKind.Function);

    const hover = await new internals.HoverProvider(client).provideHover(doc, new vscode.Position(0, 1));
    assert(hover.contents[0].value.includes("fake hover"));

    const defs = await new internals.DefinitionProvider(client).provideDefinition(doc, new vscode.Position(0, 1));
    assert.strictEqual(defs.length, 1);
    assert.strictEqual(defs[0].uri.toString(), doc.uri.toString());

    const refs = await new internals.ReferenceProvider(client).provideReferences(
      doc,
      new vscode.Position(0, 1),
      { includeDeclaration: true }
    );
    assert.strictEqual(refs.length, 1);

    const renameRange = await new internals.RenameProvider(client).prepareRename(
      doc,
      new vscode.Position(0, 5)
    );
    assert.strictEqual(renameRange.start.character, 4);
    assert.strictEqual(renameRange.end.character, 8);

    const edits = await new internals.RenameProvider(client).provideRenameEdits(
      doc,
      new vscode.Position(0, 1),
      "Renamed"
    );
    assert.strictEqual(edits.changes[doc.uri.toString()][0].newText, "Renamed");

    const symbols = await new internals.DocumentSymbolProvider(client).provideDocumentSymbols(doc);
    assert.strictEqual(symbols.length, 1);
    assert.strictEqual(symbols[0].name, "main");
    assert.strictEqual(symbols[0].kind, vscode.SymbolKind.Function);
    assert.strictEqual(symbols[0].children[0].name, "answer");
    assert.strictEqual(symbols[0].children[0].kind, vscode.SymbolKind.Constant);

    const formatting = await new internals.FormattingProvider(client).provideDocumentFormattingEdits(
      doc,
      { tabSize: 2, insertSpaces: true }
    );
    assert.strictEqual(formatting[0].newText, "i32 main() {\n    return 0i32;\n}\n");

    // Verify restart isolates the new connection's openDocuments from the old server's delayed exit
    await client.restart();
    await new Promise((resolve) => setTimeout(resolve, 100));
    assert.strictEqual(client.openDocuments.get(doc.uri.toString()), doc.version);

    // Verify didChange after a server stop/crash sends didOpen to the fresh server first
    // (fake_lsp_server.js exits with code 4 if didChange arrives before didOpen)
    await client.stop();
    diagnostics.entries.delete(doc.uri.toString());
    const docV2 = { ...doc, version: 2, getText: () => "i32 main(){return 1i32;}\n" };
    await client.didChange(docV2);
    await waitFor(() => diagnostics.entries.get(doc.uri.toString()));
    assert.strictEqual(client.openDocuments.get(doc.uri.toString()), 2);

    // Verify closing a document during initialization does NOT restore it in openDocuments
    await client.stop();
    const closingDoc = document("file:///tmp/closing.rhn", "i32 f(){return 0i32;}\n");
    const openPromise = client.didOpen(closingDoc);
    await client.didClose(closingDoc);
    await openPromise;
    assert.strictEqual(client.openDocuments.has(closingDoc.uri.toString()), false);

    await client.didClose(docV2);
    assert.strictEqual(diagnostics.entries.has(doc.uri.toString()), false);
  } finally {
    await client.stop();
  }
}

main().catch((error) => {
  console.error(error && error.stack ? error.stack : error);
  process.exit(1);
});
