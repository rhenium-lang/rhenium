"use strict";

let configuration = {};
let workspaceFolders = [];
let textDocuments = [];

class CancellationError extends Error {}

class Uri {
  constructor(value) {
    this.value = value;
    this.scheme = value.startsWith("file:") ? "file" : "";
    this.fsPath = this.scheme === "file" ? decodeURIComponent(value.replace(/^file:\/\//, "")) : value;
  }

  toString() {
    return this.value;
  }

  static parse(value) {
    return new Uri(value);
  }
}

class Position {
  constructor(line, character) {
    this.line = line;
    this.character = character;
  }
}

class Range {
  constructor(startLine, startCharacter, endLine, endCharacter) {
    if (startLine instanceof Position) {
      this.start = startLine;
      this.end = startCharacter;
      return;
    }
    this.start = new Position(startLine, startCharacter);
    this.end = new Position(endLine, endCharacter);
  }
}

class Location {
  constructor(uri, range) {
    this.uri = uri;
    this.range = range;
  }
}

class MarkdownString {
  constructor(value = "") {
    this.value = value;
  }

  appendCodeblock(value, language) {
    this.value += "```" + language + "\n" + value + "\n```";
  }
}

class Hover {
  constructor(contents, range) {
    this.contents = Array.isArray(contents) ? contents : [contents];
    this.range = range;
  }
}

class CompletionItem {
  constructor(label, kind) {
    this.label = label;
    this.kind = kind;
  }
}

class CompletionList {
  constructor(items, isIncomplete) {
    this.items = items;
    this.isIncomplete = isIncomplete;
  }
}

class Diagnostic {
  constructor(range, message, severity) {
    this.range = range;
    this.message = message;
    this.severity = severity;
  }
}

class TextEdit {
  constructor(range, newText) {
    this.range = range;
    this.newText = newText;
  }
}

class WorkspaceEdit {
  constructor() {
    this.changes = {};
  }

  replace(uri, range, newText) {
    const key = uri.toString();
    if (!this.changes[key]) {
      this.changes[key] = [];
    }
    this.changes[key].push({ range, newText });
  }
}

class DocumentSymbol {
  constructor(name, detail, kind, range, selectionRange) {
    this.name = name;
    this.detail = detail;
    this.kind = kind;
    this.range = range;
    this.selectionRange = selectionRange;
    this.children = [];
  }
}

function noopDisposable() {
  return { dispose() {} };
}

module.exports = {
  CancellationError,
  Uri,
  Position,
  Range,
  Location,
  MarkdownString,
  Hover,
  CompletionItem,
  CompletionList,
  Diagnostic,
  TextEdit,
  WorkspaceEdit,
  DocumentSymbol,
  DiagnosticSeverity: { Error: 0, Warning: 1, Information: 2, Hint: 3 },
  CompletionItemKind: {
    Text: 0,
    Method: 1,
    Function: 2,
    Constructor: 3,
    Field: 4,
    Variable: 5,
    Class: 6,
    Interface: 7,
    Module: 8,
    Property: 9,
    Unit: 10,
    Value: 11,
    Enum: 12,
    Keyword: 13,
    Snippet: 14,
    Color: 15,
    File: 16,
    Reference: 17,
    Folder: 18,
    EnumMember: 19,
    Constant: 20,
    Struct: 21,
    Event: 22,
    Operator: 23,
    TypeParameter: 24,
  },
  SymbolKind: {
    File: 0,
    Module: 1,
    Namespace: 2,
    Package: 3,
    Class: 4,
    Method: 5,
    Property: 6,
    Field: 7,
    Constructor: 8,
    Enum: 9,
    Interface: 10,
    Function: 11,
    Variable: 12,
    Constant: 13,
    String: 14,
    Number: 15,
    Boolean: 16,
    Array: 17,
    Object: 18,
    Key: 19,
    Null: 20,
    EnumMember: 21,
    Struct: 22,
    Event: 23,
    Operator: 24,
    TypeParameter: 25,
  },
  workspace: {
    get workspaceFolders() {
      return workspaceFolders;
    },
    get textDocuments() {
      return textDocuments;
    },
    getConfiguration() {
      return {
        get(key, fallback) {
          return Object.prototype.hasOwnProperty.call(configuration, key) ? configuration[key] : fallback;
        },
      };
    },
    onDidOpenTextDocument: noopDisposable,
    onDidChangeTextDocument: noopDisposable,
    onDidCloseTextDocument: noopDisposable,
    onDidChangeConfiguration: noopDisposable,
  },
  window: {
    activeTextEditor: undefined,
    createOutputChannel() {
      return { appendLine() {}, show() {}, dispose() {} };
    },
  },
  commands: {
    registerCommand: noopDisposable,
    executeCommand: async () => undefined,
  },
  languages: {
    createDiagnosticCollection() {
      return { set() {}, delete() {}, dispose() {} };
    },
    registerCompletionItemProvider: noopDisposable,
    registerHoverProvider: noopDisposable,
    registerDefinitionProvider: noopDisposable,
    registerReferenceProvider: noopDisposable,
    registerRenameProvider: noopDisposable,
    registerDocumentSymbolProvider: noopDisposable,
    registerDocumentFormattingEditProvider: noopDisposable,
    setTextDocumentLanguage: async (document, languageId) => {
      document.languageId = languageId;
      return document;
    },
  },
  __setConfiguration(next) {
    configuration = { ...next };
  },
  __setWorkspaceFolders(next) {
    workspaceFolders = next;
  },
  __setTextDocuments(next) {
    textDocuments = next;
  },
};
