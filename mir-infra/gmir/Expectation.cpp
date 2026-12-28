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

static A expectedBody(StringRef Name, const A &Lines) {
  A Body;
  std::map<std::string, unsigned> Registers;
  std::string Live;
  bool Label = false, Anchor = false, Instructions = false;
  for (const V &Value : Lines) {
    StringRef Line = Value.getAsString()->trim();
    if (Line.empty())
      continue;
    if (!Line.consume_front(";")) {
      if (Body.empty()) {
        require(Line.starts_with("body:") && Line.drop_front(5).trim() == "|",
                "expected literal MIR body");
        Body.push_back(Value);
      } else if (Body.size() == 1) {
        require(Line == "bb.0:", "expected single entry block");
        Body.push_back("  bb.0:\n");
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
    if (!Line.starts_with("CHECK"))
      continue;
    if (Line.consume_front("CHECK-LABEL:")) {
      require(!Label && Body.size() == 2 &&
                  Line.trim() == ("name: " + Name).str(),
              "mismatched function label");
      Label = true;
      continue;
    }
    if (Line.consume_front("CHECK:")) {
      require(Label && !Anchor && !Live.empty() && Line.trim() == Live,
              "expected an exact live-in anchor");
      Body.push_back("    " + Live + "\n");
      Anchor = true;
      continue;
    }
    require(Anchor && Line.consume_front("CHECK-NEXT:"),
            "expected contiguous CHECK-NEXT instructions");
    Line = Line.trim();
    if (Line == "{{  $}}")
      continue;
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

// The expectation describes one test pipeline. Import with the exact target
// options, without scheduling any of its passes or executing a RUN line.
Strings prepareExpectation(const Options &Opt, StringRef Run) {
  auto Input = Opt.tmp / "source.mir";
  auto Text =
      readFile((Opt.replay ? Opt.out / "input.mir" : Opt.source).native());
  save(Input, Text);
  require(commands(Text) == Strings{Run.str()} &&
              StringRef(Text).count("RUN:") == 1,
          "expected one llc RUN");
  auto [Left, Right] = Run.split('|');
  require(Right.trim() == "FileCheck %s", "unsupported FileCheck pipeline");
  SmallVector<StringRef> Tokens;
  Left.trim().split(Tokens, ' ', -1, false);
  require(!Tokens.empty() && Tokens[0] == "llc", "missing llc");
  bool Pass = false, Source = false;
  Strings Args;
  for (unsigned I = 1; I < Tokens.size(); ++I) {
    StringRef Token = Tokens[I];
    if (Token == "-o") {
      require(++I < Tokens.size() && Tokens[I] == "-", "expected stdout");
      continue;
    }
    if (Token == "%s") {
      require(!Source, "multiple inputs");
      Source = true;
      continue;
    }
    auto [Key, Value] = Token.split('=');
    if (Key == "-run-pass") {
      require(!Pass, "multiple pass lists");
      Pass = true;
      if (Value.consume_front("\""))
        require(Value.consume_back("\""), "missing closing quote");
    } else {
      require(Key == "-mtriple" || Key == "-mcpu" || Key == "-mattr",
              "unsupported MIR expectation option");
      Args.push_back(Token.str());
    }
    require(!Value.empty() &&
                llvm::all_of(Value,
                             [](char C) {
                               return isAlnum(C) ||
                                      StringRef("+-_.,").contains(C);
                             }),
            "invalid MIR option");
  }
  require(Pass && Source, "expected MIR pass and source");
  Args.push_back("-run-pass=none");
  auto File = loadMIRFile(Input.native(), "input");
  auto &Functions = *File.getAsObject()->getObject("functions");
  require(!Functions.empty(), "no MIR functions");
  for (auto &Entry : Functions) {
    auto &Fields = *Entry.second.getAsObject();
    Fields["body"] = expectedBody(Entry.first, array(Fields, "body"));
  }
  auto Expected = renderMIRFile(File, Input.native());
  if (Opt.replay)
    require(readFile((Opt.out / "right.mir").native()) == Expected,
            "FileCheck endpoint replay mismatch");
  save(Opt.tmp / "expected.mir", Expected);
  return Args;
}
} // namespace mir
