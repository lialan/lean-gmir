//===- TextDocuments.cpp - Read MIR mappings with source coordinates ------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "TextMIR.h"
#include "llvm/ADT/SmallString.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringMap.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/Support/Regex.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Support/Unicode.h"
#include "llvm/Support/YAMLParser.h"

namespace mir {
namespace {
// Keep the original spelling and positions even for a partial diff. LLVM
// decodes quoted scalars and booleans. Only accept single-line scalar forms
// whose extent is unambiguous without parsing the whole file.
struct ScalarReader {
  Regex Property{"^(!!(bool|str)|&[[:alnum:]_.-]+)[ \t]+"};
  Regex Quoted{
      R"yaml(^('([^']|'')*'|"([^"\\]|\\.)*")([[:blank:]]+(#.*)?)?$)yaml"};
  Regex Comment{"[ \t]+#"};
  std::string Error;

  bool fail(StringRef Reason) {
    Error = Reason.str();
    return false;
  }

  bool properties(StringRef &Raw, StringRef &Anchor, StringRef &Tag) {
    SmallVector<StringRef> Match;
    while (Property.match(Raw, &Match)) {
      if (Match[1].starts_with("&")) {
        if (!Anchor.empty())
          return fail("duplicate YAML anchor");
        Anchor = Match[1].drop_front();
      } else {
        if (!Tag.empty())
          return fail("duplicate YAML tag");
        Tag = Match[1];
      }
      Raw = Raw.drop_front(Match[0].size());
    }
    return true;
  }

  bool checkEscapes(StringRef Raw) {
    while (Raw.contains('\\')) {
      Raw = Raw.split('\\').second;
      if (Raw.empty())
        return fail("unsupported YAML escape");
      char Kind = Raw.front();
      Raw = Raw.drop_front();
      if (StringRef("\"\\/ ").contains(Kind))
        continue;
      unsigned Width = Kind == 'x' ? 2 : Kind == 'u' ? 4 : Kind == 'U' ? 8 : 0;
      unsigned Code;
      if (!Width || Raw.size() < Width ||
          Raw.take_front(Width).getAsInteger(16, Code))
        return fail("unsupported YAML escape");
      if (Code > 0x10FFFF)
        return fail("invalid YAML code point");
      if (Code >= 0xD800 && Code <= 0xDFFF)
        return fail("invalid YAML scalar");
      Raw = Raw.drop_front(Width);
    }
    return true;
  }

  bool read(StringRef Raw, std::string &Value) {
    StringRef Anchor, Tag;
    if (!properties(Raw, Anchor, Tag))
      return false;
    SmallVector<StringRef> Match;
    if (Raw.starts_with("'") || Raw.starts_with("\"")) {
      if (!Quoted.match(Raw, &Match))
        return fail("ambiguous YAML scalar");
      Raw = Match[1];
      if (Raw.starts_with("\"") && !checkEscapes(Raw))
        return false;
      SourceMgr Sources;
      Sources.setDiagHandler([](const SMDiagnostic &, void *) {});
      yaml::Stream Stream(Raw, Sources);
      auto Doc = Stream.begin();
      if (Doc == Stream.end())
        return fail("invalid YAML scalar");
      auto *Scalar = dyn_cast_or_null<yaml::ScalarNode>(Doc->getRoot());
      if (!Scalar || Stream.failed())
        return fail("invalid YAML scalar");
      SmallString<64> Buffer;
      Value = Scalar->getValue(Buffer).str();
      if (Stream.failed())
        return fail("invalid YAML scalar");
    } else {
      if (Comment.match(Raw, &Match))
        Raw = Raw.take_front(Match[0].begin() - Raw.begin());
      Raw = Raw.rtrim();
      if (Raw.empty() || StringRef("#!*&|>{[").contains(Raw.front()))
        return fail("ambiguous YAML scalar");
      Value = Raw.str();
    }
    if (Value.empty() || sys::unicode::columnWidthUTF8(Value) < 0)
      return fail("invalid YAML scalar");
    return true;
  }
};

struct Document {
  unsigned Begin = 0;
  std::string Name, Pending, Explicit;
  O Flags;
  A Body;
  StringMap<bool> Booleans;
  StringSet<> Anchors;
  std::optional<size_t> Column, Indent;
  bool HasBody = false, InBody = false, Scalar = false;
};
} // namespace

O parseMIRScalar(StringRef Text) {
  ScalarReader Reader;
  std::string Value;
  if (!Reader.read(Text, Value))
    return O{{"error", Reader.Error}};
  return O{{"value", std::move(Value)}};
}

O parseMIRDocuments(ArrayRef<StringRef> Lines) {
  Regex Marker(
      R"(^(---|\.\.\.)([[:blank:]]+(\|([+-]?[1-9]?|[1-9][+-])))?([[:blank:]]+(#.*)?)?$)");
  Regex Mapping(
      R"yaml(^(((!!(bool|str)|&[[:alnum:]_.-]+)[[:blank:]]+)*([[:alnum:]_.-]+|'([^']|'')*'|"([^"\\]|\\.)*"))[[:blank:]]*:([[:blank:]]*)(.*)$)yaml");
  Regex AnchorPattern(R"((^|[[:blank:],{[])&([[:alnum:]_.-]+)([[:blank:]]|$))");
  Regex Alias(R"(^\*([[:alnum:]_.-]+)([[:blank:]]+(#.*)?)?$)");
  Regex Literal(R"(^\|([+-]?[1-9]?|[1-9][+-])$)");
  ScalarReader Reader;
  StringSet<> Seen;
  Document Doc;
  bool Active = true, Embedded = false;
  A Documents;
  for (unsigned I = 0; I <= Lines.size(); ++I) {
    StringRef Line = I < Lines.size() ? Lines[I] : StringRef();
    if (!I)
      Line.consume_front("\xEF\xBB\xBF");
    SmallVector<StringRef> Match;
    if (I == Lines.size() || Line.starts_with("---") ||
        Line.starts_with("...")) {
      if (I < Lines.size() && (!Marker.match(Line, &Match) ||
                               (Match[1] == "..." && !Match[3].empty())))
        return O{{"error", "invalid MIR document marker"}};
      if (!Doc.Pending.empty() || !Doc.Explicit.empty())
        return O{{"error", "incomplete MIR property"}};
      if (Doc.HasBody && Doc.Name.empty())
        return O{{"error", "missing MachineFunction name"}};
      if (!Doc.Name.empty())
        Documents.push_back(
            O{{"begin", Doc.Begin},
              {"end", I},
              {"name", std::move(Doc.Name)},
              {"flags", std::move(Doc.Flags)},
              {"body", Doc.HasBody ? V(std::move(Doc.Body)) : V(nullptr)}});
      if (I == Lines.size())
        break;
      Embedded = !Match[3].empty();
      Active = Match[1] == "---" && !Embedded;
      Doc = Document();
      Doc.Begin = I + 1;
      continue;
    }
    if (!Active) {
      if (Embedded ? (Line.starts_with("name:") || Line.starts_with("body:"))
                   : (!Line.trim().empty() && !Line.ltrim().starts_with("#")))
        return O{{"error", "missing MIR document marker"}};
      continue;
    }
    StringRef Content = Line.ltrim(" ");
    size_t Spaces = Line.size() - Content.size();
    if (Content.trim().empty())
      continue;
    if (Doc.InBody && Spaces > *Doc.Column) {
      if (!Doc.Indent)
        Doc.Indent = Spaces;
      if (Spaces < *Doc.Indent)
        return O{{"error", "invalid MIR body indentation"}};
      Doc.Body.push_back(I);
      continue;
    }
    if (Content.starts_with("#"))
      continue;
    // Nested metadata may shadow a boolean alias within the document.
    StringRef Rest = Content.split('#').first;
    while (AnchorPattern.match(Rest, &Match)) {
      if (!Doc.Anchors.insert(Match[2]).second)
        return O{{"error", "duplicate MIR anchor"}};
      Rest = Rest.drop_front(Match[2].end() - Rest.begin());
    }
    if (!Doc.Column)
      Doc.Column = Spaces;
    if (Spaces < *Doc.Column || Content.starts_with("\t"))
      return O{{"error", "invalid MIR mapping indentation"}};
    std::string Key;
    StringRef Raw;
    if (!Doc.Pending.empty()) {
      if (Spaces <= *Doc.Column)
        return O{{"error", "missing MIR property value"}};
      Key.swap(Doc.Pending);
      Raw = Content;
    } else if (Spaces > *Doc.Column) {
      if (Doc.Scalar)
        return O{{"error", "unexpected continuation of MIR scalar"}};
      continue;
    } else {
      Doc.Scalar = false;
      bool Separated = true;
      if (!Doc.Explicit.empty()) {
        if (!Content.consume_front(":") ||
            (!Content.empty() && !Content.starts_with(" ") &&
             !Content.starts_with("\t")))
          return O{{"error", "missing explicit MIR value"}};
        Key.swap(Doc.Explicit);
        Raw = Content.ltrim();
      } else if (Content.starts_with("? ") || Content.starts_with("?\t")) {
        if (!Reader.read(Content.drop_front(2).ltrim(), Doc.Explicit))
          return O{{"error", Reader.Error}};
        Doc.InBody = false;
        continue;
      } else {
        bool Mapped = Mapping.match(Content, &Match);
        if (Doc.InBody && (!Mapped || Content.starts_with("bb.")))
          return O{{"error", "invalid MIR body indentation"}};
        if (!Mapped)
          continue;
        if (!Reader.read(Match[1], Key))
          return O{{"error", Reader.Error}};
        Separated = !Match[8].empty();
        Raw = Match[9];
      }
      Doc.InBody = false;
      if (Key != "name" && Key != "body" && Key != "isSSA" &&
          Key != "failedISel" && Key != "selected" && Key != "legalized" &&
          Key != "regBankSelected")
        continue;
      if (!Raw.empty() && !Separated)
        return O{{"error", "missing MIR mapping separator"}};
      if (Raw.empty() || Raw.starts_with("#")) {
        Doc.Pending = std::move(Key);
        continue;
      }
    }
    Doc.Scalar = Key != "body";
    StringRef Anchor, Tag;
    if (!Reader.properties(Raw, Anchor, Tag))
      return O{{"error", Reader.Error}};
    if (Key == "name") {
      std::string Name;
      if (!Reader.read(Raw, Name))
        return O{{"error", Reader.Error}};
      if (!Doc.Name.empty() || !Seen.insert(Name).second)
        return O{{"error", "duplicate MachineFunction"}};
      Doc.Name = std::move(Name);
    } else if (Key == "body") {
      if (!Tag.empty() && Tag != "!!str")
        return O{{"error", "invalid MIR body tag"}};
      StringRef Header = Raw.split('#').first.rtrim();
      if (Doc.HasBody || !Literal.match(Header))
        return O{{"error", "expected a single literal MIR body"}};
      for (char C : Header)
        if (isDigit(C))
          Doc.Indent = *Doc.Column + C - '0';
      Doc.HasBody = Doc.InBody = true;
    } else {
      std::optional<bool> Value;
      if (Alias.match(Raw, &Match)) {
        auto It = Doc.Booleans.find(Match[1]);
        if (!Anchor.empty() || It == Doc.Booleans.end())
          return O{{"error", "unknown MIR boolean alias"}};
        Value = It->second;
      } else {
        std::string Token;
        if (!Reader.read(Raw, Token))
          return O{{"error", Reader.Error}};
        Value = yaml::parseBool(Token);
      }
      if (Doc.Flags.get(Key) || !Value)
        return O{{"error", "invalid MIR flag " + Key}};
      Doc.Flags[Key] = *Value ? "true" : "false";
      if (!Anchor.empty())
        Doc.Booleans[Anchor] = *Value;
    }
  }
  return O{{"documents", std::move(Documents)}};
}
} // namespace mir
