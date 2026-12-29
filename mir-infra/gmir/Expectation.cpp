//===- Expectation.cpp - Concrete MIR FileCheck endpoints -----------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "Driver.h"
#include "llvm/ADT/StringExtras.h"

namespace mir {
// Only materialize literal instructions with fresh register captures. LLVM
// parses both bodies and FileCheck validates the resulting printer output.
static std::string expandRegisters(StringRef Text,
                                   std::map<std::string, unsigned> &Registers) {
  std::string Result;
  require(!Text.contains("{{") && !Text.contains("}}") && !Text.contains(';'),
          "nonliteral FileCheck instruction");
  while (Text.contains("[[")) {
    auto [Prefix, Rest] = Text.split("[[");
    require(Rest.contains("]]"), "incomplete FileCheck variable");
    Result += Prefix;
    auto [Pattern, Tail] = Rest.split("]]");
    auto [Name, Regex] = Pattern.split(':');
    require(
        !Name.empty() &&
            llvm::all_of(Name, [](char C) { return isAlnum(C) || C == '_'; }),
        "unsupported FileCheck variable");
    if (Pattern.contains(':'))
      require(Regex == "%[0-9]+" &&
                  Registers.emplace(Name.str(), Registers.size()).second,
              "expected a fresh virtual register capture");
    auto It = Registers.find(Name.str());
    require(It != Registers.end(), "undefined FileCheck register");
    Result += "%" + std::to_string(It->second);
    Text = Tail;
  }
  Result += Text;
  return Result;
}

static A expectedBody(StringRef Name, const A &Lines, const Strings &Prefixes) {
  A Body;
  std::map<std::string, unsigned> Registers;
  std::string Live;
  bool Label = false, Anchor = false, Instructions = false;
  bool WholeBody = false;
  for (const V &Value : Lines) {
    StringRef Line = Value.getAsString()->trim();
    if (Line.empty())
      continue;
    if (!Line.consume_front(";")) {
      if (Body.empty()) {
        require(Line.starts_with("body:") && Line.drop_front(5).trim() == "|",
                "expected literal MIR body");
        Body.push_back(Value);
      } else if (WholeBody) {
        // All blocks come from the checks, including the entry header.
        continue;
      } else if (Body.size() == 1) {
        auto Block = Line;
        unsigned Number;
        require(Block.consume_front("bb.") && Block.consume_back(":") &&
                    !Block.consumeInteger(10, Number) &&
                    (Block.empty() ||
                     (Block.consume_front(".") && !Block.empty() &&
                      llvm::all_of(Block,
                                   [](char C) {
                                     return isAlnum(C) ||
                                            StringRef("_-.").contains(C);
                                   }))),
                "expected single entry block");
        Body.push_back(Value);
      } else if (Line.starts_with("liveins:")) {
        require(!Label && Live.empty(), "unexpected live-ins");
        Live = Line.str();
      } else {
        require(!Line.starts_with("bb.") && !Line.starts_with("successors:"),
                "expected a single block without successors");
      }
      continue;
    }
    Line = Line.ltrim();
    // FileCheck commits to the longest prefix before reading the suffix.
    StringRef Prefix;
    for (const auto &Candidate : Prefixes)
      if (Candidate.size() > Prefix.size() && Line.starts_with(Candidate))
        Prefix = Candidate;
    if (Prefix.empty())
      continue;
    Line = Line.drop_front(Prefix.size());
    if (!Line.empty() && (isAlnum(Line.front()) || Line.front() == '_'))
      continue;
    // A different RUN may use CHECK-CSSC alongside CHECK. FileCheck
    // ignores a prefix unless the remainder is a directive suffix.
    // Keep unsupported directives on the rejection path below.
    if (Line.starts_with("-")) {
      StringRef Suffix =
          Line.take_until([](char C) { return C == ':' || C == '{'; });
      if (Suffix != "-LABEL" && Suffix != "-NEXT" && Suffix != "-NOT" &&
          Suffix != "-DAG" && Suffix != "-SAME" && Suffix != "-EMPTY" &&
          !Suffix.starts_with("-COUNT-"))
        continue;
    }
    if (Line.consume_front("-LABEL:")) {
      require(!Label && (Body.size() == 1 || Body.size() == 2) &&
                  Line.trim() == ("name: " + Name).str(),
              "mismatched function label");
      WholeBody = Body.size() == 1;
      Label = true;
      continue;
    }
    if (Line.consume_front(":")) {
      require(Label && !Anchor && (Live.empty() || Line.trim() == Live),
              "expected an exact live-in anchor");
      if (WholeBody)
        require(Line.trim().starts_with("bb."), "expected a block anchor");
      Anchor = true;
      if (!Live.empty()) {
        Body.push_back("    " + Live + "\n");
        continue;
      }
      // With no live-ins the first literal instruction is the anchor.
      require(Line.trim() != "{{  $}}", "expected a first instruction");
    } else {
      require(Anchor && Line.consume_front("-NEXT:"),
              "expected contiguous CHECK-NEXT instructions");
    }
    Line = Line.trim();
    if (Line == "{{  $}}")
      continue;
    if (WholeBody && Line.starts_with("bb.")) {
      require(Line.ends_with(":") && !Line.contains(';'),
              "expected a literal block header");
      Body.push_back("  " + Line.str() + "\n");
      continue;
    }
    if (WholeBody &&
        (Line.starts_with("successors:") || Line.starts_with("liveins:"))) {
      Body.push_back("    " + expandRegisters(Line, Registers) + "\n");
      continue;
    }
    require(!Line.empty() && !Line.starts_with("bb.") &&
                !Line.starts_with("successors:") &&
                !Line.starts_with("liveins:"),
            "unexpected block directive");
    Body.push_back("    " + expandRegisters(Line, Registers) + "\n");
    Instructions = true;
  }
  require(Instructions, "missing complete MIR expectation");
  return Body;
}

// Parse only literal options. Rebuild both argv lists without a shell.
// PR discovery records unsupported siblings before dispatching valid tests.
StringRef parseExpectation(StringRef Run, Strings &Args, Strings &Prefixes,
                           bool *Selects) {
  auto [Left, Right] = Run.split('|');
  SmallVector<StringRef> Tokens;
  Right.trim().split(Tokens, ' ', -1, false);
  if (Tokens.empty() || Tokens.front() != "FileCheck")
    return "unsupported FileCheck pipeline";
  bool CheckFile = false;
  for (unsigned I = 1; I < Tokens.size(); ++I) {
    StringRef Token = Tokens[I];
    if (Token == "%s" && !CheckFile) {
      CheckFile = true;
      continue;
    }
    if (!Token.consume_front("-"))
      return "unsupported FileCheck pipeline";
    Token.consume_front("-");
    auto [Key, Value] = Token.split('=');
    if (Key != "check-prefix" && Key != "check-prefixes")
      return "unsupported FileCheck pipeline";
    if (!Token.contains('=') && I + 1 < Tokens.size())
      Value = Tokens[++I];
    SmallVector<StringRef> Names;
    Value.split(Names, ',');
    for (StringRef Name : Names) {
      if (Name.empty() || Name.starts_with("-") || Name == "RUN" ||
          Name == "COM" || llvm::is_contained(Prefixes, Name) ||
          !llvm::all_of(
              Name, [](char C) { return isAlnum(C) || C == '-' || C == '_'; }))
        return "invalid or duplicate FileCheck prefix";
      Prefixes.push_back(Name.str());
    }
  }
  if (!CheckFile)
    return "unsupported FileCheck pipeline";
  if (Prefixes.empty())
    Prefixes.push_back("CHECK");

  Tokens.clear();
  Left.trim().split(Tokens, ' ', -1, false);
  if (Tokens.empty() || Tokens.front() != "llc")
    return "missing llc";
  std::string Pipeline, Target;
  Strings Selectors;
  bool Source = false;
  for (unsigned I = 1; I < Tokens.size(); ++I) {
    StringRef Token = Tokens[I];
    if (Token == "-o") {
      if (++I == Tokens.size() || Tokens[I] != "-")
        return "expected stdout";
      continue;
    }
    if (Token == "%s") {
      if (Source)
        return "multiple inputs";
      Source = true;
      continue;
    }
    // Verification and debug instrumentation belong to the named pass
    // pipeline. Only the target configuration affects endpoint import.
    if (Token == "-verify-each" || Token == "-verify-machineinstrs" ||
        Token == "-debugify-and-strip-all-safe")
      continue;
    if (Token == "-O0" || Token == "-O1" || Token == "-O2" || Token == "-O3" ||
        Token == "-global-isel" || Token == "-global-isel-abort=0" ||
        Token == "-global-isel-abort=1" || Token == "-global-isel-abort=2") {
      Args.push_back(Token.str());
      continue;
    }
    auto [Key, Value] = Token.split('=');
    if (!Token.contains('=') && I + 1 < Tokens.size() &&
        !Tokens[I + 1].starts_with("-"))
      Value = Tokens[++I];
    if (Value.starts_with("\"") || Value.starts_with("'")) {
      if (Value.size() < 2 || Value.front() != Value.back())
        return "missing closing quote";
      Value = Value.drop_front().drop_back();
    }
    if (Key.ends_with("-only-enable-rule") || Key.ends_with("-disable-rule")) {
      Selectors.push_back((Key + "=" + Value).str());
      continue;
    }
    if (Key == "-run-pass" || Key == "-passes") {
      if (!Pipeline.empty())
        return "multiple pass lists";
      Pipeline = (Key + "=" + Value).str();
      if (Selects)
        *Selects = Value == "instruction-select";
    } else {
      if (Key != "-mtriple" && Key != "-mcpu" && Key != "-mattr")
        return "unsupported MIR expectation option";
      if (Key == "-mtriple") {
        if (!Target.empty())
          return "multiple target triples";
        Target = ("-mtriple=" + Value.split('-').first).str();
      }
      Args.push_back((Key + "=" + Value).str());
    }
    if (Value.empty() || !llvm::all_of(Value, [](char C) {
          return isAlnum(C) || StringRef("+-_.,").contains(C);
        }))
      return "invalid MIR option";
  }
  if (Pipeline.empty() || !Source)
    return "expected MIR pass and source";
  // A selector can precede its pass. Never run it during endpoint import.
  for (StringRef Selector : Selectors) {
    if (!checkCombiner("import", Pipeline, Target, Selector).empty())
      return "invalid combiner selector";
  }
  Args.push_back("-run-pass=none");
  return {};
}

Strings prepareExpectation(const Options &Opt, StringRef Run,
                           Strings &FileCheckArgs) {
  auto Input = Opt.tmp / "source.mir";
  auto Text =
      readFile((Opt.replay ? Opt.out / "input.mir" : Opt.source).native());
  save(Input, Text);
  Strings Args, Prefixes;
  bool Selects = false;
  auto Error = parseExpectation(Run, Args, Prefixes, &Selects);
  require(Error.empty(), Error);
  for (const auto &Prefix : Prefixes)
    FileCheckArgs.push_back("--check-prefix=" + Prefix);
  auto File = loadMIRFile(Input.native(), "input");
  auto &Functions = *File.getAsObject()->getObject("functions");
  require(!Functions.empty(), "no MIR functions");
  for (auto &Entry : *File.getAsObject()->getArray("order")) {
    auto &Item = *Entry.getAsArray();
    StringRef Name = *Item[0].getAsString();
    auto &Fields = *Functions.getObject(Name);
    Fields["body"] = expectedBody(Name, array(Fields, "body"), Prefixes);
    if (Selects) {
      // The captures name fresh vregs with inline classes. Input bank
      // declarations refer to a different numbering before selection.
      if (Fields.get("registers"))
        Fields["registers"] = A{"registers: []\n"};
      if (!Fields.get("selected"))
        Item[1].getAsArray()->push_back("selected");
      Fields["selected"] = A{"selected: true\n"};
    }
  }
  auto Expected = renderMIRFile(File, Input.native());
  if (Opt.replay)
    require(readFile((Opt.out / "right.mir").native()) == Expected,
            "FileCheck endpoint replay mismatch");
  save(Opt.tmp / "expected.mir", Expected);
  return Args;
}
} // namespace mir
