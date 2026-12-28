//===- Tracking.cpp - Bind ValueTracking reports to LLVM MIR --------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "Diagnostic.h"
#include "Driver.h"
#include "llvm/ADT/StringExtras.h"

namespace mir {
static std::string printFields(const O &Reg, bool FP) {
  std::string Result;
  auto Add = [&](StringRef Key) {
    Result += (" " + Key + ":" + str(Reg, Key)).str();
  };
  if (FP) {
    Add("FPClasses");
    Add("SignBitKnown");
  } else {
    Add("KnownBits");
    Add("SignBits");
    Add("IsKnownNeverZero");
  }
  return Result;
}

// Derive the complete printer stream using the source-to-LLVM mapping recorded
// by MIRParser. Checking only a register number can silently bind a different
// definition when the file has gaps or out-of-order declarations.
static std::string expectedReport(const O &Function, bool IntegerOnly) {
  const auto &Registers = object(Function, "registers");
  std::string Text;
  for (bool FP : {false, true}) {
    if (IntegerOnly && FP)
      break;
    Text += "name: " + str(Function, "symbol") + "\n";
    for (const auto &Item : array(Function, "body"))
      for (const auto &Def : array(obj(Item), "defs")) {
        const auto &Reg = object(Registers, *Def.getAsString());
        if (auto Printed = Reg.getString("printedOperand"))
          Text += ("  " + *Printed + printFields(Reg, FP) + "\n").str();
      }
  }
  return Text;
}

static O readTracking(const Options &Opt, StringRef Source, StringRef LLC,
                      ArrayRef<std::string> TargetArgs, bool IntegerOnly) {
  Diagnostic Context("analysis", "VALUE_TRACKING", Source);
  auto Input = Opt.tmp / "input.mir";
  save(Input, readFile(Source));
  std::string Passes = "-passes=print<gisel-value-tracking>";
  if (!IntegerOnly)
    Passes += ",print<gisel-value-tracking-fpclass>";
  auto Run = [&](bool Local) {
    auto Path = Opt.tmp / (Local ? "native" : "printer");
    Strings Args{Local ? (Opt.bin / "mir-llc").string() : LLC.str(),
                 "-x",
                 "mir",
                 Input.string(),
                 "-o",
                 Path.string() + ".mir"};
    Args.insert(Args.end(), TargetArgs.begin(), TargetArgs.end());
    Args.push_back(Local ? "-run-pass=none" : Passes);
    if (Local)
      Args.push_back(IntegerOnly ? "-mir-value-tracking=integer"
                                 : "-mir-value-tracking=all");
    std::string Error;
    auto Log = Path.string() + ".log";
    int Status = runCommand(Args, Path, {}, 120, Log, Error);
    if (Status) {
      Context.Fields["tool"] = Args.front();
      Context.Fields["status"] = Status;
      auto Message = readFile(Log);
      Context.locateLLVM(readFile(Input.native()), Input.native(), Message);
      require(false, Error + Message.substr(0, 1200));
    }
  };
  Run(true);
  Run(false);
  require(readFile((Opt.tmp / "native.mir").native()) ==
              readFile((Opt.tmp / "printer.mir").native()),
          "llc canonical MIR differs from the native import");
  auto Records = readFile((Opt.tmp / "native").native());
  StringRef Remaining = Records;
  O Functions;
  std::string Expected;
  while (!Remaining.empty()) {
    auto [Line, Rest] = Remaining.split('\n');
    auto Record = parse(Line);
    const auto &F = obj(Record);
    (*Record.getAsObject())["index"] = Functions.size();
    Expected += expectedReport(F, IntegerOnly);
    auto Name = str(F, "name");
    require(Functions.try_emplace(Name, std::move(Record)).second,
            "duplicate machine function " + Name);
    Remaining = Rest;
  }
  require(!Functions.empty(), "no machine functions");
  auto Actual = readFile((Opt.tmp / "printer.log").native());
  if (Actual != Expected) {
    Context.Fields["offset"] =
        Context.locateMismatch(Expected, Actual, "actualByte");
    require(false, "llc ValueTracking report differs from native analysis");
  }
  return Functions;
}

namespace {
// The standalone rewrite syntax adds live-ins, ret and => around two MIR
// instruction sequences. Keep the instructions intact for LLVM's parser.
struct RewriteSide {
  std::map<StringRef, StringRef> Types;
  std::set<StringRef> Unused;
  SmallVector<StringRef> Outputs;
  std::string Body;
};

struct Rewrite {
  RewriteSide Sides[2];
  SmallVector<StringRef> Inputs;
  size_t Insert = StringRef::npos;
  bool Explicit = false;

  void declare(StringRef Name, StringRef Type, unsigned Side, bool Input) {
    StringRef ID = Name;
    require(
        ID.consume_front("%") && !ID.empty() &&
            llvm::all_of(ID, [](char C) { return isAlnum(C) || C == '_'; }) &&
            !Type.empty() && Type.find_first_of("()\n") == StringRef::npos,
        "invalid typed register " + Name);
    require(Sides[Side].Types.emplace(Name, Type).second, "duplicate " + Name);
    if (Input) {
      Inputs.push_back(Name);
      Sides[1].Types.emplace(Name, Type);
    } else {
      Sides[Side].Unused.insert(Name);
    }
  }

  void declarations(StringRef List, unsigned Side, bool Input) {
    SmallVector<StringRef> Items;
    List.split(Items, ',');
    for (auto Item : Items) {
      auto [Name, Type] = Item.trim().split(":_(");
      require(Type.consume_back(")"), "expected typed register");
      declare(Name, Type, Side, Input);
    }
  }

  void uses(StringRef Text, unsigned Side, bool Return) {
    auto &Part = Sides[Side];
    while (Text.contains('%')) {
      Text = Text.drop_front(Text.find('%') + 1);
      auto ID = Text.take_while([](char C) { return isAlnum(C) || C == '_'; });
      auto Name = StringRef(ID.data() - 1, ID.size() + 1);
      Text = Text.drop_front(ID.size());
      StringRef Type;
      if (Text.consume_front("(")) {
        require(Text.contains(')'), "missing type delimiter");
        std::tie(Type, Text) = Text.split(')');
      }
      if (!Part.Types.count(Name)) {
        require(!Side && !Explicit && !Type.empty(), "unknown live-in " + Name);
        declare(Name, Type, Side, true);
      }
      auto Known = Part.Types.at(Name);
      require(Type.empty() || Type == Known, "inconsistent type for " + Name);
      Part.Unused.erase(Name);
      if (Return) {
        Part.Outputs.push_back(Known);
        Text = Text.trim();
        if (!Text.empty()) {
          require(Text.consume_front(",") && Text.ltrim().starts_with("%"),
                  "expected register return values");
        }
      }
    }
  }

  explicit Rewrite(StringRef Text) {
    unsigned Side = 0;
    bool Header = true;
    auto Rest = Text;
    while (!Rest.empty()) {
      size_t Offset = Text.size() - Rest.size();
      auto [Raw, Next] = Rest.split('\n');
      Rest = Next;
      auto Line = Raw.split(';').first.trim();
      if (Line.empty())
        continue;
      if (Header && Line.consume_front("target ")) {
        require(!Explicit, "target must precede inputs");
        continue;
      }
      if (Header && Line.consume_front("inputs ")) {
        require(!Explicit, "duplicate inputs");
        Explicit = true;
        declarations(Line, 0, true);
        continue;
      }
      if (Header) {
        Insert = Offset;
        Header = false;
      }
      auto &Part = Sides[Side];
      if (!Side && Part.Body.empty() && Part.Outputs.empty() &&
          Line.starts_with("pre "))
        continue;
      if (!Part.Outputs.empty()) {
        require(!Side && Line == "=>", "expected => after source return");
        Side = 1;
        continue;
      }
      if (Line.consume_front("ret ")) {
        require(Line.ltrim().starts_with("%"),
                "expected register return values");
        uses(Line, Side, true);
        require(Part.Unused.empty(), "dead definition in rewrite");
        continue;
      }
      auto [LHS, RHS] = Line.split('=');
      require(!RHS.empty(), "expected assignment or ret");
      uses(RHS, Side, false);
      declarations(LHS, Side, false);
      Part.Body += ("    " + Line + "\n").str();
    }
    require(Side && Sides[0].Outputs == Sides[1].Outputs,
            "rewrite result mismatch");
  }
};
} // namespace

static void annotateRewrite(const Options &Opt, const O &Function,
                            StringRef Text, ArrayRef<std::string> TargetArgs) {
  Rewrite Rule(Text);
  std::string Guards, Definitions;
  for (auto Name : Rule.Inputs) {
    auto Type = Rule.Sides[0].Types.at(Name);
    const auto *Reg = object(Function, "registers").getObject(Name);
    require(Reg && Reg->getString("type") == Type &&
                array(*Reg, "definitions").size() == 1,
            "missing or mismatched analysis for " + Name);
    Definitions +=
        ("    " + Name + ":_(" + Type + ") = G_IMPLICIT_DEF\n").str();
    Guards += ("pre " + Name + printFields(*Reg, false)).str();
    if (Reg->get("FPClasses"))
      Guards += printFields(*Reg, true);
    Guards += "\n";
    if (auto Assertion = Reg->getString("assertion"))
      Guards += ("pre " + *Assertion + "\n").str();
    if (const auto *Ranges = Reg->getObject("range")) {
      Guards += ("pre ranges(" + Name).str();
      for (const auto &Pair : array(*Ranges, "halfOpen"))
        for (const auto &Bound : arr(Pair))
          Guards += ", " + (Bound.getAsString() ? Bound.getAsString()->str()
                                                : bytes(Bound));
      Guards += ")\n";
    }
  }
  require(!Guards.empty(), "no matching analysis facts");
  auto Path = Opt.tmp / "rewrite.mir";
  std::string YAML;
  for (unsigned I : {0u, 1u})
    YAML += "---\nname: side" + std::to_string(I) + "\nbody: |\n  bb.0:\n" +
            Definitions + Rule.Sides[I].Body + "...\n";
  save(Path, YAML);
  Strings Args{(Opt.bin / "mir-llc").string(),
               "-run-pass=none",
               "-verify-machineinstrs",
               Path.string(),
               "-o",
               "/dev/null"};
  Args.insert(Args.end(), TargetArgs.begin(), TargetArgs.end());
  require(!execute(Args, {}), "invalid MIR rewrite");
  outs() << Text.take_front(Rule.Insert) << Guards
         << Text.drop_front(Rule.Insert).rtrim('\n') << "\n";
}

int analyzeTracking(const Options &Opt, ArrayRef<char *> Args) {
  StringRef Source, LLC, Function, Rewrite;
  Strings TargetArgs;
  bool IntegerOnly = false;
  while (!Args.empty()) {
    StringRef Arg = Args.front();
    Args = Args.drop_front();
    StringRef Key, Value;
    std::tie(Key, Value) = Arg.split('=');
    auto Take = [&] {
      if (!Arg.contains('=')) {
        require(!Args.empty(), "missing value for " + Key);
        Value = Args.front();
        Args = Args.drop_front();
      }
      require(!Value.empty(), "empty value for " + Key);
      return Value;
    };
    if (Key == "--llc")
      LLC = Take();
    else if (Key == "--mtriple" || Key == "--mattr" || Key == "--mcpu")
      TargetArgs.push_back((Key.drop_front() + "=" + Take()).str());
    else if (Arg == "-O0" || Arg == "-O1" || Arg == "-O2" || Arg == "-O3")
      TargetArgs.push_back(Arg.str());
    else if (Key == "--function")
      Function = Take();
    else if (Key == "--rewrite")
      Rewrite = Take();
    else if (Arg == "--integer-only")
      IntegerOnly = true;
    else {
      require(!Arg.starts_with("-") && Source.empty(),
              "expected one YAML MIR file, got " + Arg);
      Source = Arg;
    }
  }
  require(!Source.empty() && !LLC.empty(), "analyze FILE --llc TOOL");
  auto Functions = readTracking(Opt, Source, LLC, TargetArgs, IntegerOnly);
  if (!Function.empty()) {
    O Selected;
    for (auto &Entry : Functions)
      if (Function.starts_with("@")
              ? obj(Entry.second).getString("symbol") == Function
              : StringRef(Entry.first) == Function)
        Selected.try_emplace(Entry.first, std::move(Entry.second));
    require(Selected.size() == 1, "unknown function " + Function);
    Functions = std::move(Selected);
  }
  if (!Rewrite.empty()) {
    require(Functions.size() == 1, "select one function with --function");
    const auto &Selected = obj(Functions.begin()->second);
    if (llvm::none_of(TargetArgs,
                      [](StringRef A) { return A.starts_with("-mtriple="); }))
      TargetArgs.push_back("-mtriple=" +
                           str(object(Selected, "target"), "triple"));
    annotateRewrite(Opt, Selected, readFile(Rewrite), TargetArgs);
    return 0;
  }
  outs() << V(O{{"status", "ANALYZED"},
                {"functions", std::move(Functions)},
                {"assumptions", "Imported value facts are conditional on the "
                                "supplied LLVM analysis."}})
         << "\n";
  return 0;
}
} // namespace mir
