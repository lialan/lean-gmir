//===- TrackingReports.cpp - Bind ValueTracking reports to LLVM MIR -------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#include "Diagnostic.h"
#include "TextMIR.h"
#include "Tracking.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringSwitch.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/Regex.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Support/YAMLParser.h"

namespace mir {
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

// Remove the instructions of the machine functions with these numbers. The
// blocks stay, because other fields of the function can refer to them.
static std::string dropInstructions(StringRef Text,
                                    const std::map<size_t, V> &Functions) {
  std::string Result = Text.str();
  SourceMgr Sources;
  yaml::Stream Stream(Text, Sources);
  size_t Index = 0;
  for (auto &Doc : Stream) {
    auto *Map = dyn_cast_or_null<yaml::MappingNode>(Doc.getRoot());
    // The LLVM IR module is not a mapping.
    if (!Map || !Functions.count(Index++))
      continue;
    for (auto &Entry : *Map) {
      auto *Key = dyn_cast_or_null<yaml::ScalarNode>(Entry.getKey());
      SmallString<32> Buffer;
      if (!Key || Key->getValue(Buffer) != "body")
        continue;
      size_t Start = Key->getSourceRange().Start.getPointer() - Text.begin();
      size_t Column = Start - (Text.take_front(Start).rfind('\n') + 1);
      for (size_t Pos = Text.find('\n', Start); Pos != StringRef::npos;
           Pos = Text.find('\n', Pos + 1)) {
        auto Line = Text.drop_front(Pos + 1).split('\n').first;
        size_t Indent = Line.find_first_not_of(' ');
        if (Indent == StringRef::npos)
          continue;
        if (Indent <= Column)
          break;
        if (!Line.drop_front(Indent).starts_with("bb."))
          Result.replace(Pos + 1, Line.size(), Line.size(), ' ');
      }
    }
  }
  return Result;
}

static O readTracking(Diagnostic &Context, const Options &Opt, StringRef Text,
                      StringRef LLC, ArrayRef<std::string> TargetArgs,
                      bool IntegerOnly, StringRef Snapshot = {}) {
  // The function and the pass of a dump. The command can have many of them.
  const bool Dump = !Snapshot.empty();
  auto Input = Opt.tmp / "input.mir";
  save(Input, Text);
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
    if (Local && LLC.empty()) {
      Args.push_back("-mir-value-tracking=index");
      if (Dump)
        Args.push_back("-mir-index-dump");
      if (llvm::none_of(TargetArgs, [](StringRef Arg) {
            return Arg.starts_with("-mtriple=");
          }))
        Args.push_back("-mir-infer-index-target");
    } else if (Local) {
      Args.push_back(IntegerOnly ? "-mir-value-tracking=integer"
                                 : "-mir-value-tracking=all");
    }
    std::string Error;
    auto Log = Path.string() + ".log";
    int Status = runCommand(Args, Path, {}, 120, Log, Error);
    if (isExpired(Status, Error))
      Error = stepLimit(sys::path::filename(Args.front()), 120) + "\n";
    if (Status) {
      Context.Fields["tool"] = Args.front();
      Context.Fields["status"] = Status;
      auto Message = readFile(Log);
      Context.locateLLVM(readFile(Input.native()), Input.native(), Message);
      // LLT::print has a name for this type, and the MIR parser does not.
      if (Dump && StringRef(Message).contains("type identifier") &&
          Text.contains("(ppcf128)"))
        Error += "LLVM prints the type ppcf128, but its MIR parser does not "
                 "read it: ";
      require(false, Snapshot + Error + Message.substr(0, 1200));
    }
  };
  Run(true);
  // The printer of LLVM would stop at a function that LLVM cannot track. Remove
  // its instructions, so that the other functions get their facts.
  std::map<size_t, V> Untracked;
  if (!LLC.empty()) {
    auto Native = readFile((Opt.tmp / "native").native());
    SmallVector<StringRef> Lines;
    StringRef(Native).split(Lines, '\n', -1, /*KeepEmpty=*/false);
    for (auto [I, Line] : llvm::enumerate(Lines))
      if (auto Record = parse(Line); obj(Record).get("status"))
        Untracked.emplace(I, std::move(Record));
  }
  if (!Untracked.empty()) {
    fs::remove(Input);
    save(Input, dropInstructions(Text, Untracked));
    Run(true);
  }
  auto OnError = Context.OnError;
  if (!LLC.empty()) {
    Run(false);
    Context.OnError = nullptr;
    require(readFile((Opt.tmp / "native.mir").native()) ==
                readFile((Opt.tmp / "printer.mir").native()),
            "llc canonical MIR differs from the native import");
  }
  auto Records = readFile((Opt.tmp / "native").native());
  StringRef Remaining = Records;
  O Functions;
  std::string Expected;
  while (!Remaining.empty()) {
    auto [Line, Rest] = Remaining.split('\n');
    auto Record = parse(Line);
    if (!LLC.empty())
      Expected += expectedReport(obj(Record), IntegerOnly);
    if (auto It = Untracked.find(Functions.size()); It != Untracked.end())
      Record = std::move(It->second);
    (*Record.getAsObject())["index"] = Functions.size();
    auto Name = str(obj(Record), "name");
    require(Functions.try_emplace(Name, std::move(Record)).second,
            "duplicate machine function " + Name);
    Remaining = Rest;
  }
  require(!Functions.empty(), "no machine functions");
  if (LLC.empty())
    return Functions;
  auto Actual = readFile((Opt.tmp / "printer.log").native());
  if (Actual != Expected) {
    Context.Fields["offset"] =
        Context.locateMismatch(Expected, Actual, "actualByte");
    require(false, "llc ValueTracking report differs from native analysis");
  }
  Context.OnError = OnError;
  return Functions;
}

// With no MIR there are no definitions to bind. Keep the spelling from
// both printers and expose only the supplied facts as conditional guards.
static O &reportRegister(O &Registers, StringRef Operand) {
  SmallVector<StringRef> Parts;
  static const Regex Pattern(
      R"(^((internal|dead|undef|early-clobber|renamable) )*)"
      R"((%[a-zA-Z0-9_]+):[a-zA-Z0-9_.]+(\(([^()]+)\))?$)");
  require(Pattern.match(Operand, &Parts), "invalid printer operand");
  auto [It, New] = Registers.try_emplace(Parts[3], O{});
  auto &Reg = *It->second.getAsObject();
  if (New) {
    Reg["printedOperand"] = Operand.str();
    if (!Parts[5].empty()) {
      Reg["type"] = Parts[5].str();
      Reg["scalarWidth"] = rewriteShape(Parts[5], 1024).Width;
    }
  } else {
    require(Reg.getString("printedOperand") == Operand,
            "conflicting printer operands");
  }
  return Reg;
}

// Keep the same keys as MIRParser, distinguishing unnamed slots from
// quoted numeric names. Require the printer spelling to round-trip.
static std::string printerName(StringRef Symbol) {
  require(Symbol.consume_front("@") && !Symbol.empty(),
          "invalid printer function");
  StringRef Text = Symbol;
  if (!Text.consume_front("\"")) {
    require(llvm::all_of(Text,
                         [](char C) {
                           return isAlnum(C) || C == '_' || C == '.' ||
                                  C == '-';
                         }) &&
                (!isDigit(Text.front()) || llvm::all_of(Text, isDigit)),
            "invalid printer function");
    return Text.str();
  }
  require(Text.consume_back("\"") && !Text.empty(), "invalid quoted function");
  std::string Name;
  while (!Text.empty()) {
    if (Text.consume_front("\\\\")) {
      Name += '\\';
    } else if (Text.consume_front("\\")) {
      uint8_t Byte;
      require(Text.size() >= 2 && tryGetHexFromNibbles(Text[0], Text[1], Byte),
              "invalid printer escape");
      Name += static_cast<char>(Byte);
      Text = Text.drop_front(2);
    } else {
      Name += Text.front();
      Text = Text.drop_front();
    }
  }
  std::string Escaped;
  raw_string_ostream OS(Escaped);
  printEscapedString(Name, OS);
  require(Escaped == Symbol.drop_front().drop_back() && json::isUTF8(Name) &&
              !StringRef(Name).contains('\0'),
          "invalid printer name");
  if (Name.front() == '"' || llvm::all_of(Name, isDigit))
    return Symbol.str();
  return Name;
}

// Saved printer reports can contain a subset of the definitions. Match the
// complete operand printed by LLVM, including the bank and any flags. Never
// fill a missing fact with an answer computed by a different compiler.
static void importReports(Diagnostic &Context, O &Functions,
                          ArrayRef<StringRef> Reports, StringRef FirstReport) {
  bool ReportOnly = Functions.empty();
  using Operands = std::map<std::string, O *>;
  std::map<std::string, Operands> Symbols;
  for (auto &Entry : Functions) {
    auto &F = *Entry.second.getAsObject();
    auto &Defs = Symbols[str(F, "symbol")];
    for (auto &Item : *F.getObject("registers")) {
      auto &Reg = *Item.second.getAsObject();
      auto Name = Reg.getString("printedOperand");
      if (!Name)
        continue;
      // A saved report names slots in the supplied MIR. Reimporting that
      // file can assign a different virtual register number.
      std::string Operand = Name->str();
      if (auto Printed = Reg.getString("printedRegister")) {
        size_t Pos = Name->find(*Printed);
        require(Pos != StringRef::npos, "missing printed register");
        Operand.replace(Pos, Printed->size(), StringRef(Item.first).str());
      }
      require(Defs.emplace(Operand, &Reg).second, "ambiguous printer operand");
    }
  }
  for (auto Path : Reports) {
    Context.Fields["file"] = Path.str();
    std::string Text;
    StringRef Rest = FirstReport;
    if (Rest.empty()) {
      Text = readFile(Path);
      Rest = Text;
    }
    FirstReport = {};
    const Operands *Defs = nullptr;
    O *Registers = nullptr;
    while (!Rest.empty()) {
      StringRef Line;
      std::tie(Line, Rest) = Rest.split('\n');
      Line = Line.trim();
      if (Line.empty())
        continue;
      if (Line.consume_front("name: ")) {
        if (ReportOnly) {
          auto Name = printerName(Line);
          auto It = Functions
                        .try_emplace(Name, O{{"symbol", Line.str()},
                                             {"reportOnly", true},
                                             {"registers", O{}}})
                        .first;
          require(obj(It->second).getString("symbol") == Line,
                  "ambiguous printer function");
          Registers = It->second.getAsObject()->getObject("registers");
          continue;
        }
        auto It = Symbols.find(Line.str());
        require(It != Symbols.end(), "unknown printer function " + Line);
        Defs = &It->second;
        continue;
      }
      require(Defs || Registers, "missing printer function");
      size_t Pos = Line.find(" KnownBits:");
      bool FP = Pos == StringRef::npos;
      if (FP)
        Pos = Line.find(" FPClasses:");
      require(Pos != StringRef::npos, "expected LLVM printer fields");
      auto Operand = Line.take_front(Pos);
      auto Lookup = [&]() -> O & {
        if (Registers)
          return reportRegister(*Registers, Operand);
        auto It = Defs->find(Operand.str());
        require(It != Defs->end(), "unmatched printer operand");
        return *It->second;
      };
      auto &Reg = Lookup();
      auto Fields = Line.drop_front(Pos);
      auto Take = [&](StringRef Key) {
        require(Fields.consume_front(" ") && Fields.consume_front(Key) &&
                    Fields.consume_front(":"),
                "missing printer field " + Key);
        size_t End = Fields.find(' ');
        if (Fields.starts_with("(")) {
          End = Fields.find(')');
          require(End != StringRef::npos, "unterminated printer field");
          ++End;
        }
        auto Value = Fields.take_front(End);
        Fields = Fields.drop_front(Value.size());
        require(!Value.empty() && Reg.try_emplace(Key, Value.str()).second,
                "empty or duplicate printer field " + Key);
        return Value;
      };
      if (FP) {
        parseClasses(Take("FPClasses"));
        auto Sign = Take("SignBitKnown");
        require(Sign == "0" || Sign == "1" || Sign == "?", "invalid sign bit");
      } else {
        auto Bits = Take("KnownBits");
        require((!Reg.get("scalarWidth") ||
                 Bits.size() == num(Reg, "scalarWidth")) &&
                    Bits.find_first_not_of("01?") == StringRef::npos,
                "invalid known bits");
        unsigned N;
        auto Sign = Take("SignBits");
        require(!Sign.starts_with("0") && !Sign.getAsInteger(10, N) && N &&
                    N <= Bits.size(),
                "invalid sign bit count");
        auto Nonzero = Take("IsKnownNeverZero");
        require(Nonzero == "0" || Nonzero == "1", "invalid nonzero fact");
      }
      require(Fields.empty(), "unexpected printer fields");
    }
    require(Defs || Registers, "empty printer report");
  }
}

// A new PM printer writes to the gap after its Before frame or before its
// After frame. When both are present, they must describe the same snapshot.
namespace {
struct TrackingFrame {
  StringRef Position, Pass, Subject, Properties, Body, Report;
  // The argument that selects a pass. The legacy pass manager prints it.
  StringRef ID;
};
constexpr StringLiteral FunctionTitle = "# Machine code for function ";
constexpr StringLiteral FunctionEnd = "# End machine code for function ";
constexpr StringLiteral LegacyMarker = "# *** IR Dump ";
constexpr StringLiteral LegacyIRMarker = "*** IR Dump ";
} // namespace

// The new pass manager starts each header with ";". This form has the headers
// of the legacy pass manager or none.
static bool isLegacyLog(StringRef Text) {
  for (StringRef Line : llvm::split(Text, '\n')) {
    if (Line.starts_with("---") || Line.starts_with("; *** IR Dump "))
      return false;
    if (Line.starts_with(FunctionTitle) || Line.starts_with(LegacyMarker) ||
        Line.starts_with(LegacyIRMarker))
      return true;
  }
  return false;
}

// Find the machine functions in the output of "llc -print-after". Passes on
// LLVM IR print a header without "#" and no machine function. Other lines
// between two functions are messages of llc.
static SmallVector<TrackingFrame> splitLegacyFrames(StringRef Text) {
  Regex Header(
      R"(^# \*\*\* IR Dump (Before|After) (.+) \(([^()]+)\) \*\*\*:$)");
  SmallVector<TrackingFrame> Frames;
  std::optional<TrackingFrame> Pending;
  while (!Text.empty()) {
    StringRef Line;
    std::tie(Line, Text) = Text.split('\n');
    require(!Line.starts_with("; *** IR Dump "),
            "the log has dumps of two pass managers");
    if (Line.starts_with(LegacyMarker)) {
      SmallVector<StringRef> Match;
      require(!Pending && Header.match(Line.rtrim(), &Match),
              "invalid dump header");
      Pending.emplace();
      Pending->Position = Match[1];
      Pending->Pass = Match[2];
      Pending->ID = Match[3];
      continue;
    }
    require(!Line.starts_with(FunctionEnd), "invalid machine function trailer");
    if (!Line.consume_front(FunctionTitle)) {
      require(!Pending || Line.trim().empty(),
              "expected a machine function after the dump header");
      continue;
    }
    auto Frame = Pending.value_or(TrackingFrame());
    Pending.reset();
    if (Line.contains(": "))
      std::tie(Frame.Subject, Frame.Properties) = Line.rsplit(": ");
    else if (Line.consume_back(":"))
      Frame.Subject = Line;
    else
      require(false, "invalid machine function title");
    bool Complete = false;
    const char *Begin = Text.begin();
    while (!Text.empty() && !Complete) {
      std::tie(Line, Text) = Text.split('\n');
      require(!Line.starts_with(FunctionTitle) &&
                  !Line.starts_with(LegacyMarker) &&
                  !Line.starts_with(LegacyIRMarker),
              "truncated machine function " + Frame.Subject);
      if (!Line.starts_with(FunctionEnd))
        continue;
      Frame.Body = StringRef(Begin, Line.begin() - Begin);
      require(Line.consume_front(FunctionEnd) &&
                  Line.consume_front(Frame.Subject) && Line.rtrim() == ".",
              "machine function mismatch");
      Complete = true;
    }
    if (!Complete) {
      // A person can copy one function without its last line.
      require(Frames.empty() && Frame.ID.empty(),
              "truncated machine function " + Frame.Subject);
      Frame.Body = StringRef(Begin, Text.end() - Begin);
    }
    Frames.push_back(Frame);
  }
  require(!Pending, "truncated dump header");
  require(!Frames.empty(), "no machine function in the dump");
  return Frames;
}

namespace {
// MachineFunction::print has another form than the YAML of the MIR parser for
// the tables, the names of the IR blocks and the operands of inline assembly.
// Change only this form. LLVM reads the instructions.
class PrintedFunction {
  O Offsets, IRBlocks;
  std::string Header, Code;

  static std::string quoted(StringRef Text) {
    std::string Result = "'";
    for (char C : Text)
      Result += C == '\'' ? std::string("''") : std::string(1, C);
    return Result + "'";
  }

  // Skip a name that LLVM quotes if it is not an identifier.
  static StringRef takeName(StringRef &Text) {
    size_t Size = 0;
    if (Text.starts_with("\"")) {
      Size = Text.find('"', 1);
      Size = Size == StringRef::npos ? Text.size() : Size + 1;
    } else {
      Size = Text.take_while([](char C) {
                   return isAlnum(C) || StringRef("-$._").contains(C);
                 })
                 .size();
    }
    auto Name = Text.take_front(Size);
    Text = Text.drop_front(Size);
    return Name;
  }

  void frameObject(StringRef Line, int &Fixed, std::string &FixedStack,
                   std::string &Stack) {
    static const Regex Object(
        "^  fi#(-?[0-9]+): (id=([0-9]+) )?(dead|(variable sized|size=([0-9]+)),"
        " align=([0-9]+)(, fixed)?(, at location "
        "\\[SP([+-][0-9]+)?\\])?)$");
    SmallVector<StringRef> Match;
    int Index;
    require(Object.match(Line, &Match) && !Match[1].getAsInteger(10, Index),
            "invalid frame object: " + Line);
    // The first line has the lowest index. LLVM counts fixed objects from it.
    if (Index < 0 && !Fixed)
      Fixed = -Index;
    if (Match[4] == "dead")
      return;
    bool IsFixed = !Match[8].empty();
    require(IsFixed == (Index < 0), "invalid frame object: " + Line);
    unsigned Kind = 0;
    if (!Match[3].empty())
      require(!Match[3].getAsInteger(10, Kind), "invalid stack ID");
    auto Name = StringSwitch<StringRef>(utostr(Kind))
                    .Case("0", "default")
                    .Case("1", "sgpr-spill")
                    .Case("2", "scalable-vector")
                    .Case("3", "wasm-local")
                    .Case("4", "scalable-predicate-vector")
                    .Case("5", "avr-align")
                    .Case("255", "noalloc")
                    .Default("");
    require(!Name.empty(), "unknown stack ID " + Match[3]);
    auto ID = std::to_string(IsFixed ? Index + Fixed : Index);
    auto Offset = Match[10];
    Offset.consume_front("+");
    if (Offset.empty())
      Offset = "0";
    if (!Match[9].empty()) {
      int64_t Value;
      require(!Offset.getAsInteger(10, Value), "invalid frame offset");
      Offsets[(IsFixed ? "%fixed-stack." : "%stack.") + ID] = Value;
    }
    auto &List = IsFixed ? FixedStack : Stack;
    List += "  - { id: " + ID + ", offset: " + Offset.str() +
            ", alignment: " + Match[7].str() + ", stack-id: " + Name.str();
    if (!Match[6].empty())
      List += ", size: " + Match[6].str();
    else
      List += IsFixed ? ", size: 0" : ", type: variable-sized";
    List += " }\n";
  }

  void table(StringRef Text) {
    enum { None, Frame, Points, Tables, Constants } Section = None;
    int Fixed = 0;
    std::string FixedStack, Stack, Jumps, Pool, LiveIns;
    static const Regex Jump(R"(^%jump-table\.([0-9]+):(( %bb\.[0-9]+)*)$)");
    static const Regex Constant(R"(^  cp#([0-9]+): (.*), align=([0-9]+)$)");
    static const Regex LiveIn(R"(^(\$[^ ]+)( in (%.+))?$)");
    for (StringRef Line : llvm::split(Text, '\n')) {
      Line = Line.rtrim();
      SmallVector<StringRef> Match;
      if (Line.empty())
        continue;
      if (Line == "Frame Objects:") {
        Section = Frame;
      } else if (Line == "save/restore points:") {
        Section = Points;
      } else if (Line == "Jump Tables:") {
        Section = Tables;
      } else if (Line == "Constant Pool:") {
        Section = Constants;
      } else if (Line.consume_front("Function Live Ins: ")) {
        Section = None;
        SmallVector<StringRef> Items;
        Line.split(Items, ", ");
        for (auto Item : Items) {
          require(LiveIn.match(Item, &Match), "invalid live-in: " + Item);
          LiveIns += "  - { reg: " + quoted(Match[1]);
          if (!Match[3].empty())
            LiveIns += ", virtual-reg: " + quoted(Match[3]);
          LiveIns += " }\n";
        }
      } else if (Section == Frame) {
        frameObject(Line, Fixed, FixedStack, Stack);
      } else if (Section == Points) {
        require(Line.starts_with("save points") ||
                    Line.starts_with("restore points") ||
                    Line.starts_with("%bb."),
                "invalid save point: " + Line);
      } else if (Section == Tables && Jump.match(Line, &Match)) {
        SmallVector<StringRef> Blocks;
        SplitString(Match[2], Blocks);
        Jumps += "    - id: " + Match[1].str() + "\n      blocks: [ ";
        ListSeparator Comma;
        for (auto Block : Blocks)
          Jumps += (StringRef(Comma) + quoted(Block)).str();
        Jumps += " ]\n";
      } else if (Section == Constants && Constant.match(Line, &Match)) {
        Pool += "  - id: " + Match[1].str() +
                "\n    value: " + quoted(Match[2]) +
                "\n    alignment: " + Match[3].str() + "\n";
      } else {
        require(false, "unexpected line before the first block: " + Line);
      }
    }
    for (auto [Key, List] :
         {std::pair("liveins", &LiveIns), std::pair("fixedStack", &FixedStack),
          std::pair("stack", &Stack), std::pair("constants", &Pool)})
      if (!List->empty())
        Header += (Twine(Key) + ":\n" + *List).str();
    // A dump does not have the kind, and the report does not show it.
    if (!Jumps.empty())
      Header += "jumpTable:\n  kind: block-address\n  entries:\n" + Jumps;
  }

  // Remove the references to the LLVM IR from the label of a block, and keep
  // the name for the report.
  void label(StringRef Line) {
    auto Rest = Line.drop_front(3);
    auto Block =
        ("bb." + Rest.take_while([](char C) { return isDigit(C); })).str();
    Rest = Rest.drop_front(Block.size() - 3);
    if (Rest.consume_front("."))
      IRBlocks[Block] = ("%ir-block." + takeName(Rest)).str();
    std::string Attributes;
    if (Rest.consume_front(" (")) {
      ListSeparator Comma;
      while (true) {
        auto Item = Rest;
        Item.consume_front("ir-block-address-taken ");
        if (Item.consume_front("%ir-block.")) {
          bool Taken = Rest.starts_with("ir-");
          auto Name = takeName(Item);
          if (!Taken)
            IRBlocks[Block] = ("%ir-block." + Name).str();
          Rest = Item;
        } else {
          auto Text =
              Rest.take_until([](char C) { return C == ',' || C == ')'; });
          Attributes += (StringRef(Comma) + Text).str();
          Rest = Rest.drop_front(Text.size());
        }
        if (!Rest.consume_front(", "))
          break;
      }
      require(Rest.consume_front(")"), "invalid block label: " + Line);
    }
    require(Rest.rtrim() == ":", "invalid block label: " + Line);
    Code += "  " + Block + (Attributes.empty() ? "" : " (" + Attributes + ")") +
            ":\n";
  }

  // A stack object has the name of an IR value, and a debug location is
  // metadata. A dump has neither, and the report shows neither.
  void instruction(StringRef Line) {
    bool Asm = Line.ltrim().starts_with("INLINEASM");
    bool Flags = false;
    Code += "  ";
    while (!Line.empty() && Line.front() != ';') {
      auto Rest = Line;
      auto Number = [&] {
        auto Digits = Rest.take_while([](char C) { return isDigit(C); });
        Rest = Rest.drop_front(Digits.size());
        return Digits;
      };
      if (Line.front() == '"') {
        Code += takeName(Line);
        continue;
      }
      if (Rest.consume_front("%stack.")) {
        auto ID = Number();
        if (!ID.empty() && Rest.consume_front(".")) {
          takeName(Rest);
          Code += ("%stack." + ID).str();
          Line = Rest;
          continue;
        }
      } else if (Rest.consume_front(", debug-location !") ||
                 Rest.consume_front(" debug-location !")) {
        if (!Number().empty()) {
          Line = Rest;
          continue;
        }
      } else if (Asm && Rest.consume_front(" [") && Rest.contains(']')) {
        auto [Flag, Next] = Rest.split(']');
        Code += ((Flags ? " " : ", ") + Flag).str();
        Flags = true;
        Line = Next;
        continue;
      } else if (Asm && Rest.consume_front("$")) {
        if (!Number().empty() && Rest.consume_front(":[") &&
            Rest.contains(']')) {
          auto [Kind, Next] = Rest.split(']');
          Code += Kind;
          Line = Next;
          continue;
        }
      }
      Code += Line.front();
      Line = Line.drop_front();
    }
    Code += Line;
    Code += "\n";
  }

public:
  explicit PrintedFunction(StringRef Body) {
    const char *Begin = Body.begin();
    bool Blocks = false;
    while (!Body.empty()) {
      auto [Line, Rest] = Body.split('\n');
      bool Label =
          Line.size() > 3 && Line.starts_with("bb.") && isDigit(Line[3]);
      if (Label && !Blocks)
        table(StringRef(Begin, Line.begin() - Begin));
      Blocks |= Label;
      if (Label)
        label(Line);
      else if (Blocks)
        instruction(Line);
      Body = Rest;
    }
    // Before the first pass a function has no block.
    if (!Blocks)
      table(StringRef(Begin, Body.end() - Begin));
  }

  std::string yaml() const { return Header + "body: |\n" + Code; }

  // The dump has the place of a frame object from the stack pointer. The YAML
  // has it from the start of the local area, which depends on the target.
  void restore(O &Result) const {
    if (auto *Frames = Result.getObject("frameObjects"))
      for (auto &Entry : *Frames) {
        auto &Object = *Entry.second.getAsObject();
        Object.erase("offset");
        if (const auto *Offset = Offsets.get(Entry.first))
          Object["spOffset"] = *Offset;
      }
    for (auto &Block : *Result.getArray("blocks")) {
      auto &Fields = *Block.getAsObject();
      if (const auto *Name = IRBlocks.get(str(Fields, "name")))
        Fields["irBlock"] = *Name;
    }
  }
};
} // namespace

static SmallVector<TrackingFrame> splitTrackingFrames(StringRef Text) {
  SmallVector<TrackingFrame> Frames;
  auto Attach = [&](StringRef Gap, TrackingFrame *Next) {
    Gap = Gap.trim();
    if (Gap.empty())
      return;
    require(Gap.starts_with("name: @") && !Gap.contains("\nname: "),
            "expected one adjacent printer report");
    TrackingFrame *Before =
        !Frames.empty() && Frames.back().Position == "Before" ? &Frames.back()
                                                              : nullptr;
    TrackingFrame *After = Next && Next->Position == "After" ? Next : nullptr;
    require(Before || After, "orphan printer report");
    if (Before && After)
      require(Before->Pass == After->Pass &&
                  Before->Subject == After->Subject &&
                  Before->Properties == After->Properties &&
                  Before->Body == After->Body,
              "inconsistent printer snapshots");
    auto &Frame = Before ? *Before : *After;
    bool FP = Frame.Pass == "GISelValueTrackingFPClassPrinterPass";
    require((FP || Frame.Pass == "GISelValueTrackingPrinterPass") &&
                !Gap.contains(FP ? " KnownBits:" : " FPClasses:"),
            "wrong ValueTracking pass");
    if (Before)
      Before->Report = Gap;
    if (After)
      After->Report = Gap;
  };
  constexpr StringLiteral Marker = "; *** IR Dump ";
  while (true) {
    auto [Gap, Rest] = Text.split(Marker);
    if (Rest.empty()) {
      require(!Text.contains(Marker), "truncated dump header");
      Attach(Gap, nullptr);
      break;
    }
    require(Gap.empty() || Gap.ends_with("\n"), "invalid pass delimiter");
    auto [Header, Machine] = Rest.split('\n');
    TrackingFrame Frame;
    std::tie(Frame.Position, Header) = Header.split(' ');
    require((Frame.Position == "Before" || Frame.Position == "After") &&
                Header.consume_back(" ***") && Header.contains(" on "),
            "invalid dump header");
    std::tie(Frame.Pass, Frame.Subject) = Header.split(" on ");
    require(!Frame.Pass.empty() && !Frame.Pass.contains(' '),
            "invalid pass name");
    auto [Title, Body] = Machine.split('\n');
    require(Title.consume_front("# Machine code for function ") &&
                Title.consume_front(Frame.Subject) && Title.consume_front(": "),
            "machine function mismatch");
    Frame.Properties = Title;
    auto [Instructions, Trailer] =
        Body.split("\n# End machine code for function ");
    require(!Instructions.contains(Marker) &&
                !Instructions.contains("# Machine code for function ") &&
                Trailer.consume_front(Frame.Subject) &&
                Trailer.consume_front(".") &&
                (Trailer.empty() || Trailer.starts_with("\n")),
            "invalid machine function trailer");
    Frame.Body = Instructions.trim("\n");
    Attach(Gap, &Frame);
    Frames.push_back(Frame);
    Text = Trailer;
  }
  return Frames;
}

// Only adapt the framing. MIRParser resolves the operands, definitions,
// register classes and widths in each independent machine function.
static O readTrackingFrames(Diagnostic &Context, const Options &Opt,
                            StringRef Text, ArrayRef<std::string> TargetArgs,
                            StringRef Pass, StringRef Function, O &Snapshots) {
  bool Legacy = isLegacyLog(Text);
  auto Frames = Legacy ? splitLegacyFrames(Text) : splitTrackingFrames(Text);
  bool Repeated = false;
  for (auto [I, Frame] : llvm::enumerate(Frames)) {
    auto ID = Frame.ID.empty() ? Frame.Pass : Frame.ID;
    auto Snapshot = ("function " + Frame.Subject).str();
    if (!ID.empty())
      Snapshot += (" " + Frame.Position.lower() + " pass " + ID).str();
    SmallVector<StringRef> Properties;
    Frame.Properties.split(Properties, ", ");
    if (Legacy) {
      // The log of "-print-after-all" also has functions after the register
      // allocation. Read only the ones that the user selects. The report has
      // another spelling of a name that needs quotes.
      bool Plain = isSafeCaptureName(Frame.Subject) &&
                   !llvm::all_of(Frame.Subject, isDigit);
      if ((!Pass.empty() && Pass != Frame.ID && Pass != Frame.Pass) ||
          (!Function.empty() && !Function.starts_with("@") && Plain &&
           Function != Frame.Subject))
        continue;
      require(llvm::is_contained(Properties, "IsSSA"),
              Snapshot + " is not in SSA form: select a pass with --pass");
    }
    Snapshot += ": ";
    Options Local = Opt;
    Local.tmp /= utostr(I);
    require(fs::create_directory(Local.tmp), "dump directory");
    std::string YAML =
        "---\nname: " +
        bytes(Frame.Subject.empty() ? "anonymous" : Frame.Subject.str()) + "\n";
    YAML += llvm::is_contained(Properties, "TracksLiveness")
                ? "tracksRegLiveness: true\n"
                : "tracksRegLiveness: false\n";
    PrintedFunction Printed(Frame.Body);
    YAML += Printed.yaml();
    auto Imported = readTracking(Context, Local, YAML, {}, TargetArgs,
                                 /*IntegerOnly=*/false, Snapshot);
    require(Imported.size() == 1, "expected one machine function");
    auto &Result = *Imported.begin()->second.getAsObject();
    Printed.restore(Result);
    if (Legacy && Frame.Subject.empty()) {
      // This log does not have the number of a function without a name.
      Result["name"] = "";
      Result.erase("symbol");
    } else if (Frame.Subject.empty()) {
      auto Slot = Frame.Report.split('\n').first;
      require(Slot.consume_front("name: @") && !Slot.empty() &&
                  llvm::all_of(Slot, isDigit),
              "expected anonymous function slot");
      Result["name"] = Slot.str();
      Result["symbol"] = ("@" + Slot).str();
    }
    if (!Frame.Report.empty())
      importReports(Context, Imported, {str(Context.Fields, "file")},
                    Frame.Report);
    const auto *Key = Function.starts_with("@") ? "symbol" : "name";
    if ((!Legacy && !Pass.empty() && Pass != Frame.Pass) ||
        (!Function.empty() && Result.getString(Key) != Function))
      continue;
    Result["index"] = I;
    if (!Frame.Pass.empty())
      Result["pass"] =
          O{{"position", Frame.Position}, {"name", Frame.Pass}, {"id", ID}};
    auto &Group = *Snapshots.try_emplace(str(Result, "name"), A{})
                       .first->second.getAsArray();
    Repeated |= !Group.empty();
    Group.push_back(std::move(Result));
  }
  require(!Snapshots.empty(), "no matching machine snapshots");
  O Functions;
  if (!Repeated) {
    for (auto &Entry : Snapshots)
      Functions.try_emplace(Entry.first,
                            std::move(Entry.second.getAsArray()->front()));
    Snapshots.clear();
  }
  return Functions;
}

int analyzeTracking(const Options &Opt, ArrayRef<char *> Args) {
  Diagnostic Context("analysis", "VALUE_TRACKING", "");
  Context.OnError = [](StringRef Reason) {
    outs() << V(O{{"status", "INVALID_INPUT"}, {"reason", Reason.str()}})
           << '\n';
  };
  StringRef Source, LLC, Function, Rewrite, Pass;
  SmallVector<StringRef> Reports;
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
    else if (Key == "--pass")
      Pass = Take();
    else if (Key == "--function")
      Function = Take();
    else if (Key == "--rewrite")
      Rewrite = Take();
    else if (Arg == "--integer-only")
      IntegerOnly = true;
    else {
      require(!Arg.starts_with("-"), "unexpected argument " + Arg);
      if (Source.empty())
        Source = Arg;
      else
        Reports.push_back(Arg);
    }
  }
  require(!Source.empty(), "expected MIR or printer input");
  require(LLC.empty() || Reports.empty(), "saved reports conflict with --llc");
  require(!IntegerOnly || !LLC.empty(), "--integer-only requires --llc");
  Context.Fields["file"] = Source.str();
  auto Text = readFile(Source);
  bool ReportOnly = StringRef(Text).ltrim().starts_with("name: @");
  O Functions, Snapshots;
  bool Dump = StringRef(Text).starts_with("; *** IR Dump ") ||
              (!ReportOnly && isLegacyLog(Text)) ||
              (ReportOnly && StringRef(Text).contains("\n; *** IR Dump "));
  require(Dump || Pass.empty(), "expected a named machine pass");
  if (Dump) {
    require(LLC.empty() && Reports.empty(), "expected one machine dump");
    Functions = readTrackingFrames(Context, Opt, Text, TargetArgs, Pass,
                                   Function, Snapshots);
    if (!Snapshots.empty()) {
      require(Rewrite.empty(), "ambiguous machine snapshots");
      outs() << V(O{{"status", "ANALYZED"},
                    {"assumptions", "Imported value facts are conditional on "
                                    "the supplied LLVM analysis."},
                    {"snapshots", std::move(Snapshots)}})
             << "\n";
      return 0;
    }
    ReportOnly = false;
  } else if (ReportOnly) {
    require(LLC.empty() && TargetArgs.empty(), "expected MIR for LLVM options");
    Reports.insert(Reports.begin(), Source);
  } else {
    Functions = readTracking(Context, Opt, Text, LLC, TargetArgs, IntegerOnly);
  }
  if (!Reports.empty()) {
    importReports(Context, Functions, Reports,
                  ReportOnly ? StringRef(Text) : StringRef());
    Context.Fields["file"] = Source.str();
  }
  if (!Dump && !Function.empty()) {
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
    if (Selected.get("status"))
      unsupportedRewrite(str(Selected, "reason"));
    if (llvm::none_of(TargetArgs,
                      [](StringRef A) { return A.starts_with("-mtriple="); })) {
      const auto *Target = Selected.getObject("target");
      auto Triple = Target && !Target->get("parserOnly")
                        ? str(*Target, "triple")
                        : "aarch64";
      TargetArgs.push_back("-mtriple=" + Triple);
    }
    annotateRewrite(Opt, Selected, readFile(Rewrite), TargetArgs);
    return 0;
  }
  bool Complete = llvm::none_of(Functions, [](const auto &Entry) {
    return obj(Entry.second).get("status");
  });
  outs() << V(O{{"status", Complete ? "ANALYZED" : "UNSUPPORTED"},
                {"functions", std::move(Functions)},
                {"assumptions", "Imported value facts are conditional on the "
                                "supplied LLVM analysis."}})
         << "\n";
  return Complete ? 0 : 3;
}
} // namespace mir
