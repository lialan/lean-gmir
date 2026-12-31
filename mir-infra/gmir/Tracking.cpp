//===- Tracking.cpp - Bind ValueTracking reports to LLVM MIR --------------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#include "Diagnostic.h"
#include "Driver.h"
#include "LLVMPin.h"
#include "Projection.h"
#include "TextMIR.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/FloatingPointMode.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringSwitch.h"
#include "llvm/CodeGen/MachineInstr.h"
#include "llvm/IR/IntrinsicsAMDGPU.h"
#include "llvm/IR/IntrinsicsRISCV.h"
#include "llvm/Support/Endian.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/Regex.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Support/YAMLParser.h"
#include <algorithm>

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

namespace {
// Diagnostics name a line of the user's file. The reader adds definitions
// for literals and narrow indices, so it keeps the original line of each.
class SourceMap {
  SmallVector<StringRef> Lines;

public:
  // The user's line of each line in the expanded text. Empty if the reader
  // uses the original text.
  SmallVector<unsigned> Expanded;

  explicit SourceMap(StringRef Text) { Text.split(Lines, '\n'); }

  unsigned original(unsigned Index) const {
    return Index < Expanded.size() ? Expanded[Index] : Index + 1;
  }
  std::string at(unsigned Line, bool Quote = true) const {
    if (!Line || Line > Lines.size())
      return {};
    auto Result = " at line " + utostr(Line);
    if (!Quote)
      return Result;
    constexpr size_t Limit = 160;
    auto Text = Lines[Line - 1].split(';').first.trim();
    return (Result + ": " + Text.take_front(Limit) +
            (Text.size() > Limit ? "..." : ""))
        .str();
  }
};

// The place of a scalar operation or a value fact in the user's file. Lean
// checks the canonical statement and does not know the source line.
struct SourcePlace {
  std::string Text, Opcode;
  void use() const { DiagnosticPlace::set(Text, Opcode); }
};
struct SourcePlaces {
  std::vector<SourcePlace> Nodes, Facts;
};

// Skip the flags that precede an opcode.
StringRef genericOpcode(StringRef Text) {
  SmallVector<StringRef> Words;
  SplitString(Text, Words);
  for (auto Word : Words)
    if (Word.starts_with("G_"))
      return Word;
  return Words.empty() ? StringRef() : Words.front();
}

// A memory operand follows "::" and has parentheses. No value fact does.
bool hasMemoryOperand(StringRef Line) {
  return Line.split("::").second.ltrim().starts_with("(");
}

// The standalone rewrite syntax adds live-ins, ret and => around two MIR
// instruction sequences. Keep the instructions intact for LLVM's parser.
struct RewriteSide {
  std::map<StringRef, StringRef> Types;
  // The line of the user's file that defines each register.
  std::map<StringRef, unsigned> Lines;
  // A multi-result definition is live if any of its slots is used.
  std::map<StringRef, StringRef> Producer;
  std::set<StringRef> Unused;
  SmallVector<StringRef> Outputs, Returns;
  std::string Body;
  bool InsertsElement = false;

  unsigned line(StringRef Name) const {
    auto It = Lines.find(Name);
    return It == Lines.end() ? 0 : It->second;
  }
};

struct Rewrite {
  RewriteSide Sides[2];
  SmallVector<StringRef> Inputs, Conditions;
  SmallVector<unsigned> ConditionLines;
  StringRef Target;
  // The line of the user's file that the reader is at.
  unsigned Current = 0;
  std::set<std::string> Storage;
  size_t Insert = StringRef::npos;
  bool Explicit = false, Frozen = false, Selected = false;

  // Compare vector types using the spacing emitted by LLVM's LLT printer.
  StringRef canonicalType(StringRef Type) {
    if (!Type.starts_with("<"))
      return Type;
    SmallVector<StringRef> Words;
    SplitString(Type, Words);
    return *Storage.insert(join(Words, " ")).first;
  }

  void declare(StringRef Name, StringRef Type, unsigned Side, bool Input) {
    StringRef ID = Name;
    require(
        ID.consume_front("%") && !ID.empty() &&
            llvm::all_of(ID, [](char C) { return isAlnum(C) || C == '_'; }) &&
            !Type.empty() && Type.find_first_of("()\n") == StringRef::npos,
        "invalid typed register " + Name);
    require(Sides[Side].Types.emplace(Name, Type).second, "duplicate " + Name);
    Sides[Side].Lines.emplace(Name, Current);
    if (Input) {
      Inputs.push_back(Name);
      Sides[1].Types.emplace(Name, Type);
      Sides[1].Lines.emplace(Name, Current);
    }
  }

  void declarations(StringRef List, unsigned Side, bool Input,
                    StringRef Opcode = {}) {
    SmallVector<StringRef> Items;
    List.split(Items, ',');
    StringRef First;
    for (auto Item : Items) {
      auto [Name, Type] = Item.trim().split(":_(");
      if (Side && Target == "aarch64-unknown-linux-gnu generic ieee-preserve" &&
          Type.empty()) {
        auto [Reg, Class] = Item.trim().split(':');
        require(Class == "fpr64" || Class == "gpr64all" || Class == "fpr32" ||
                    Class == "gpr32all",
                "expected AArch64 scalar register class instead of " + Class);
        if (Class.starts_with("gpr") && Opcode != "COPY")
          unsupportedRewrite("expected a GPR copy");
        Selected = true;
        Name = Reg;
        Type = Class.contains("64") ? "i64" : "i32";
      } else {
        require(Type.consume_back(")"),
                "expected typed register instead of '" + Item.trim() + "'");
      }
      declare(Name, canonicalType(Type), Side, Input);
      if (!Input) {
        if (First.empty()) {
          First = Name;
          Sides[Side].Unused.insert(Name);
        }
        Sides[Side].Producer.emplace(Name, First);
      }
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
        Type = canonicalType(Type);
      }
      if (!Part.Types.count(Name)) {
        require(!Side && !Explicit && !Type.empty(), "unknown live-in " + Name);
        declare(Name, Type, Side, true);
      }
      auto Known = Part.Types.at(Name);
      require(Type.empty() || Type == Known, "inconsistent type for " + Name);
      if (auto It = Part.Producer.find(Name); It != Part.Producer.end())
        Part.Unused.erase(It->second);
      if (Return) {
        Part.Outputs.push_back(Known);
        Part.Returns.push_back(Name);
        Text = Text.trim();
        if (!Text.empty()) {
          require(Text.consume_front(",") && Text.ltrim().starts_with("%"),
                  "expected register return values");
        }
      }
    }
  }

  // A proof has no model of a memory access. An annotation only copies the
  // instructions, and LLVM checks them.
  Rewrite(StringRef Text, const SourceMap &Map, bool Proof) {
    unsigned Side = 0, Index = 0;
    bool Header = true;
    auto Rest = Text;
    while (!Rest.empty()) {
      size_t Offset = Text.size() - Rest.size();
      auto [Raw, Next] = Rest.split('\n');
      Rest = Next;
      auto Line = Raw.split(';').first.trim();
      Current = Map.original(Index++);
      if (Line.empty())
        continue;
      DiagnosticPlace::set(Map.at(Current));
      if (Header && Line.consume_front("target ")) {
        require(!Explicit, "target must precede inputs");
        require(Target.empty() && !Line.trim().empty(),
                "invalid target declaration");
        Target = Line.trim();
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
          Line.consume_front("pre ")) {
        SmallVector<StringRef> Terms;
        Line.split(Terms, "&&");
        for (auto Term : Terms) {
          Conditions.push_back(Term.trim());
          ConditionLines.push_back(Current);
        }
        continue;
      }
      if (!Part.Outputs.empty()) {
        require(!Side && Line == "=>", "expected => after source return");
        Side = 1;
        continue;
      }
      if (Line.consume_front("ret ")) {
        require(Line.ltrim().starts_with("%"),
                "expected register return values");
        uses(Line, Side, true);
        if (!Part.Unused.empty()) {
          auto Name = *Part.Unused.begin();
          DiagnosticPlace::set(Map.at(Part.line(Name)));
          require(false, "dead definition in rewrite: no use of " + Name);
        }
        continue;
      }
      require(Line != "=>", "expected ret before =>");
      auto [LHS, RHS] = Line.split('=');
      // A standalone value rewrite has no memory observation or address model.
      auto Effect = genericOpcode(RHS.empty() ? Line : RHS);
      if (Proof &&
          (Effect == "G_LOAD" || Effect == "G_STORE" || hasMemoryOperand(Line)))
        unsupportedRewrite(("unsupported rewrite effect " + Effect).str());
      require(!RHS.empty(), "expected assignment or ret");
      auto Opcode = RHS.ltrim().take_until(llvm::isSpace);
      if (Opcode == "G_LOAD" || Opcode == "G_STORE")
        unsupportedRewrite(("unsupported rewrite effect " + Opcode).str());
      Frozen |= Opcode == "G_FREEZE";
      Part.InsertsElement |= Opcode == "G_INSERT_VECTOR_ELT";
      uses(RHS, Side, false);
      declarations(LHS, Side, false, Opcode);
      Part.Body += ("    " + Line + "\n").str();
    }
    DiagnosticPlace::clear();
    require(Side, "rewrite result mismatch: missing => and target side");
    require(Sides[0].Outputs.size() == Sides[1].Outputs.size(),
            "rewrite result mismatch: number of results is " +
                Twine(Sides[0].Outputs.size()) + " in the source and " +
                Twine(Sides[1].Outputs.size()) + " in the target");
    unsigned Result = 0;
    for (auto [Old, New] :
         llvm::zip_equal(Sides[0].Outputs, Sides[1].Outputs)) {
      ++Result;
      require(Old == New || ((Old.starts_with("s") || New.starts_with("s")) &&
                             Old.drop_front() == New.drop_front()),
              "rewrite result mismatch: result " + Twine(Result) +
                  " has type " + Old + " in the source and " + New +
                  " in the target");
    }
  }
};
} // namespace

namespace {
// The last diagnostic of an LLVM tool, without the path of its input.
struct LLVMMessage {
  std::string Text;
  unsigned Line = 0;
  // MachineVerifier has no source line. It prints the instruction.
  StringRef Function, Instruction;

  explicit LLVMMessage(StringRef Log) {
    static const Regex Location(":([0-9]+):[0-9]+: (error: )?(.*)$");
    bool Verifier = false;
    while (!Log.empty()) {
      auto [Raw, Rest] = Log.split('\n');
      Log = Rest;
      auto Message = Raw.trim();
      SmallVector<StringRef> Parts;
      if (Message.consume_front("*** Bad machine code: ")) {
        Message.consume_back(" ***");
        Text = Message.str();
        Line = 0;
        Function = Instruction = {};
        Verifier = true;
      } else if (Verifier && Message.consume_front("- function:")) {
        Function = Message.trim();
      } else if (Verifier && Message.consume_front("- instruction:")) {
        Instruction = Message.trim();
      } else if (Message.contains("error: ") &&
                 Location.match(Message, &Parts)) {
        Text = Parts[3].str();
        Parts[1].getAsInteger(10, Line);
        Verifier = false;
      } else if (Message.contains("error: ")) {
        Text = Message.split("error: ").second.str();
        Line = 0;
        Verifier = false;
      } else if (Message.consume_front("LLVM ERROR: ") &&
                 !(Verifier && Message.ends_with("machine code errors."))) {
        Text = Message.str();
        Line = 0;
        Verifier = false;
      }
    }
  }
};
} // namespace

// Run LLVM on a generated file. Keep its complete output on stderr, and put
// its last diagnostic into the reason.
static void importMIR(const Options &Opt, const Strings &Args, fs::path Output,
                      StringRef Rejected,
                      function_ref<void(const LLVMMessage &)> Locate) {
  auto Log = Opt.tmp / "import.log";
  std::string Error;
  int Status = runCommand(Args, Output, {}, 180, Log, Error);
  auto Messages = readFile(Log.native());
  errs() << Messages;
  if (!Status)
    return;
  LLVMMessage Message(Messages);
  auto Reason = Status < 0 ? describeCrash(Args.front(), Status, Error, 180)
                           : Rejected.str();
  if (isExpired(Status, Error) && Opt.command == "replay")
    stopReplay(Reason);
  if (!Message.Text.empty())
    Reason += ": " + Message.Text;
  Locate(Message);
  require(false, Reason);
}

static void importRewrite(const Options &Opt, const Rewrite &Rule,
                          const SourceMap &Map,
                          ArrayRef<std::string> TargetArgs, fs::path Output) {
  auto Path = Opt.tmp / "rewrite.mir";
  std::string YAML;
  // The side and the text of each instruction in the generated file.
  std::map<unsigned, std::pair<unsigned, StringRef>> Instructions;
  for (unsigned I : {0u, 1u}) {
    YAML += "---\nname: side" + std::to_string(I) + "\nbody: |\n  bb.0:\n";
    for (auto Name : Rule.Inputs)
      YAML += ("    " + Name + ":_(" + Rule.Sides[0].Types.at(Name) +
               ") = G_IMPLICIT_DEF\n")
                  .str();
    unsigned Line = StringRef(YAML).count('\n');
    SmallVector<StringRef> Body;
    StringRef(Rule.Sides[I].Body).split(Body, '\n', -1, false);
    for (auto Text : Body)
      Instructions[++Line] = {I, Text.trim()};
    YAML += Rule.Sides[I].Body + "...\n";
  }
  fs::remove(Path);
  save(Path, YAML);
  Strings Args{(Opt.bin / "mir-llc").string(),
               "-run-pass=none",
               "-verify-machineinstrs",
               Path.string(),
               "-o",
               "/dev/null"};
  Args.insert(Args.end(), TargetArgs.begin(), TargetArgs.end());
  if (!Output.empty())
    Args.push_back("-mir-value-tracking=types");
  importMIR(Opt, Args, Output, "invalid MIR rewrite",
            [&](const LLVMMessage &Message) {
              auto Line = [&](unsigned Side, StringRef Text) {
                return Rule.Sides[Side].line(Text.split(':').first);
              };
              unsigned Found = 0;
              if (Message.Line) {
                auto It = Instructions.find(Message.Line);
                if (It != Instructions.end())
                  Found = Line(It->second.first, It->second.second);
              } else if (!Message.Instruction.empty()) {
                // LLVM can renumber a register. Accept an instruction only if
                // its name or its opcode selects one line.
                unsigned Side = Message.Function == "side1";
                auto Opcode =
                    genericOpcode(Message.Instruction.split(" = ").second);
                auto Name = Message.Instruction.drop_front();
                if (!Name.empty() && !isDigit(Name.front()))
                  Found = Line(Side, Message.Instruction);
                std::set<unsigned> Same;
                for (const auto &[Number, Entry] : Instructions)
                  if (Entry.first == Side &&
                      genericOpcode(Entry.second.split('=').second) == Opcode)
                    Same.insert(Line(Side, Entry.second));
                if (!Found && Same.size() == 1)
                  Found = *Same.begin();
                if (!Found)
                  return DiagnosticPlace::set({}, Opcode);
              }
              DiagnosticPlace::set(Map.at(Found));
            });
}

static unsigned rewriteWidth(StringRef Type, unsigned MaxWidth = 256) {
  if (Type == "bf16")
    return 16;
  if (Type == "f16" || Type == "f32" || Type == "f64")
    Type = Type.drop_front();
  else
    require(Type.consume_front("i") || Type.consume_front("s"),
            "expected scalar rewrite type instead of '" + Type + "'");
  unsigned W;
  require(!Type.getAsInteger(10, W) && W && W <= MaxWidth,
          "invalid scalar width " + Type + ", the maximum is " +
              Twine(MaxWidth));
  return W;
}

[[noreturn]] void unsupportedRewrite(StringRef Reason) {
  outs() << V(O{{"status", "UNSUPPORTED"},
                {"reason", DiagnosticPlace::describe(Reason)}})
         << '\n';
  std::exit(3);
}

static bool isPointer(StringRef Type) {
  return Type == "p0" || Type == "p8" || Type.ends_with(" x p0>");
}

// Keep scalable LLTs intact for MIRParser. A pointwise rule has one DAG
// lane regardless of its minimum length. Check the factor independently.
static unsigned scalableFactor(StringRef Type) {
  if (!Type.consume_front("<vscale x "))
    return 0;
  unsigned Factor;
  require(!Type.split(" x ").first.getAsInteger(10, Factor) && Factor,
          "invalid scalable factor in <vscale x " + Type);
  if (Factor > 64)
    unsupportedRewrite(
        ("scalable factor exceeds 64 in <vscale x " + Type).str());
  return Factor;
}

static IntegerShape rewriteShape(StringRef Type, unsigned MaxWidth = 256) {
  // The target-independent rewrite model uses integral 64-bit p0.
  if (Type == "p0")
    return {1, 64};
  if (Type == "p8")
    return {1, 128};
  if (Type.starts_with("p") || (Type.contains(" x p") && !isPointer(Type)))
    unsupportedRewrite(("unsupported pointer address space in " + Type).str());
  if (!Type.starts_with("<"))
    return {1, rewriteWidth(Type, MaxWidth)};
  if (scalableFactor(Type)) {
    auto Element = Type.rsplit(" x ").second;
    require(Element.consume_back(">"), "invalid scalable element in " + Type);
    return {1, Element == "p0" ? 64 : rewriteWidth(Element, MaxWidth)};
  }
  auto Shape = isPointer(Type)
                   ? integerShape((Type.drop_back(3) + "i64>").str())
                   : integerShape(Type, MaxWidth);
  if (!Shape.Width || Shape.Count > 8)
    unsupportedRewrite(("unsupported vector type " + Type).str());
  return Shape;
}

// Express standalone operands as ordinary SSA instructions for MIRParser
// and MachineVerifier. The proof consumes the same expanded instructions.
static void materializeOperands(RewriteSide &Side, std::set<std::string> &Names,
                                StringRef IndexType, unsigned MaxWidth,
                                const SourceMap &Map) {
  std::string Body;
  StringRef Rest = Side.Body;
  unsigned Width = rewriteWidth(IndexType);
  unsigned Next = 0, Number = 0;
  auto Extend = [&](StringRef Arg, StringRef Type, StringRef Op) {
    std::string Name;
    do {
      Name = "%gmirext" + std::to_string(Next++);
    } while (Side.Types.count(Name));
    StringRef Saved = *Names.insert(Name).first;
    Side.Types.emplace(Saved, Type);
    Side.Lines.emplace(Saved, Number);
    Body +=
        ("    " + Name + ":_(" + Type + ") = " + Op + " " + Arg.trim() + "\n")
            .str();
    return Name;
  };
  while (!Rest.empty()) {
    auto [Line, Tail] = Rest.split('\n');
    Rest = Tail;
    auto [LHS, RHS] = Line.split('=');
    Number = Side.line(LHS.trim().split(':').first);
    DiagnosticPlace::set(Map.at(Number));
    // The pinned LLVM has no generic widening multiply. Check the operand
    // kinds before expansion, since an extension may also accept an sN.
    auto [Op, Args] = RHS.ltrim().split(' ');
    if (Op == "G_UMULL" || Op == "G_SMULL") {
      auto Def = LHS.trim().split(":_(").first;
      require(!LHS.contains(',') && Side.Types.count(Def),
              "expected one widening multiply result");
      auto Out = Side.Types.at(Def);
      auto Result = rewriteShape(Out, MaxWidth);
      auto Element = [](StringRef Type) {
        return Type.starts_with("<") ? Type.drop_back().rsplit(' ').second
                                     : Type;
      };
      require(Element(Out).starts_with("i"), "expected integer product");
      SmallVector<StringRef> Inputs;
      Args.split(Inputs, ',');
      require(Inputs.size() == 2, "expected two widening multiply operands");
      SmallVector<std::string> Extended;
      for (auto [I, Arg] : llvm::enumerate(Inputs)) {
        auto Name = Arg.trim().split('(').first;
        require(Side.Types.count(Name), "expected widening multiply register");
        auto Type = Side.Types.at(Name);
        auto Shape = rewriteShape(Type, MaxWidth);
        require((Element(Type).starts_with("i") ||
                 (I && Element(Type).starts_with("s"))) &&
                    Shape.Count == Result.Count &&
                    scalableFactor(Type) == scalableFactor(Out) &&
                    2 * Shape.Width == Result.Width,
                "invalid widening multiply type");
        Extended.push_back(
            Extend(Arg, Out, Op == "G_UMULL" ? "G_ZEXT" : "G_SEXT"));
      }
      Body +=
          (LHS + "= G_MUL " + Extended[0] + ", " + Extended[1] + "\n").str();
      continue;
    }
    // LLVM verifies indices against the parser target. The standalone
    // dialect also permits narrower unsigned indices.
    bool Insert = RHS.ltrim().starts_with("G_INSERT_VECTOR_ELT ");
    if (!Insert && !RHS.ltrim().starts_with("G_EXTRACT_VECTOR_ELT ")) {
      Body += Line.str() + "\n";
      continue;
    }
    auto [Prefix, Last] = Line.rsplit(',');
    auto Reg = Last.trim().split('(').first;
    require(Side.Types.count(Reg), "missing vector index register");
    unsigned IW = rewriteWidth(Side.Types.at(Reg));
    if (IW > Width)
      unsupportedRewrite(("incompatible vector index width: " + Reg +
                          " has type " + Side.Types.at(Reg) +
                          " and the maximum is " + IndexType)
                             .str());
    if (Insert) {
      auto Def = LHS.trim().split(":_(").first;
      require(Side.Types.count(Def), "invalid insert definition");
      auto Count = rewriteShape(Side.Types.at(Def), MaxWidth).Count;
      if (!isUIntN(IW, Count - 1))
        unsupportedRewrite("index type cannot represent every lane");
    }
    if (IW == Width) {
      Body += Line.str() + "\n";
      continue;
    }
    auto Name = Extend(Last, IndexType, "G_ZEXT");
    Body += (Prefix + ", " + Name + "\n").str();
  }
  Side.Body = std::move(Body);
}

static APInt parseInteger(unsigned W, StringRef Value) {
  Value = Value.trim();
  auto Literal = Value;
  if (W == 1 && (Value == "true" || Value == "false"))
    Value = Value == "true" ? "1" : "0";
  bool Hex = Value.consume_front("0x");
  bool Negative = !Hex && Value.consume_front("-");
  APInt Bits;
  require(!Value.empty() && Value.size() <= (Hex ? 64u : 78u) &&
              llvm::all_of(
                  Value,
                  [Hex](char C) { return Hex ? isHexDigit(C) : isDigit(C); }) &&
              !Value.getAsInteger(Hex ? 16 : 10, Bits) && Bits.isIntN(W),
          "invalid integer literal '" + Literal + "' for " + Twine(W) +
              " bits");
  Bits = Bits.zextOrTrunc(W);
  if (Negative) {
    Bits.negate();
    require(Bits.isNonPositive(), "negative literal out of range: " + Literal +
                                      " for " + Twine(W) + " bits");
  }
  return Bits;
}

// The standalone dialect permits typed literals where LLVM requires a
// register. Materialize each literal in its own SSA definition before
// MIRParser sees the instructions. Keep literal returns in the same order.
static std::string expandLiterals(StringRef Text, SourceMap &Map,
                                  unsigned Number,
                                  SmallVectorImpl<StringRef> &Facts,
                                  SmallVectorImpl<unsigned> &FactLines) {
  std::string Result;
  std::string Prefix = "%gmirliteral";
  while (Text.contains(Prefix))
    Prefix += "x";
  unsigned Count = 0;
  bool Source = true;
  size_t Printed = 0;
  auto Finish = [&] {
    auto Added = StringRef(Result).drop_front(Printed).count('\n');
    Map.Expanded.append(Added, Number++);
    Printed = Result.size();
  };
  while (!Text.empty()) {
    auto [Raw, Rest] = Text.split('\n');
    Text = Rest;
    auto Line = Raw.split(';').first.trim();
    DiagnosticPlace::set(Map.at(Number));
    auto [Head, Args] = Line.split('=');
    StringRef Access;
    if (Line == "=>")
      Source = false;
    bool Return = Line.starts_with("ret ");
    if (Return) {
      Head = "ret";
      Args = Line.drop_front(4);
    } else if (Args.contains("G_") && Line != "=>") {
      // MIRParser folds repeated flags into a bitmask. Diagnose them before
      // that distinction disappears from the MachineInstr.
      auto Flags = Args.split("G_").first;
      SmallVector<StringRef> Words;
      Flags.split(Words, ' ', -1, false);
      std::set<StringRef> Seen;
      for (auto Flag : Words)
        require(Seen.insert(Flag).second && Flag.find('\t') == StringRef::npos,
                "duplicate or malformed flag " + Flag);

      auto End = Line.find_first_of(" \t", Line.find("G_", Head.size()));
      Head = Line.take_front(End);
      Args = Line.drop_front(Head.size());
      // Keep a memory operand for the reader, which rejects the access.
      if (hasMemoryOperand(Args))
        std::tie(Args, Access) = Args.split("::");
    } else {
      Result += Line.str() + "\n";
      Finish();
      continue;
    }
    SmallVector<StringRef> Items;
    Args.split(Items, ',');
    std::string Body = Head.str();
    // Expand the standalone alias before MIRParser resolves the intrinsic.
    constexpr StringLiteral Orc = "G_ORC_B";
    if (Head.ends_with(Orc) &&
        Head.drop_back(Orc.size()).rtrim().ends_with("="))
      Body = (Head.drop_back(Orc.size()) +
              "G_INTRINSIC intrinsic(@llvm.riscv.orc.b),")
                 .str();
    // The standalone slide aliases predate the target opcode for slide-up.
    // Both preserve the tail. Slide-down uses the masked LLVM intrinsic.
    auto Opcode = Head.split('=').second.trim();
    bool Down = Opcode == "G_VSLIDE1DOWN_VL";
    bool Up = Opcode == "G_VSLIDEUP_VL";
    if (Down) {
      require(Items.size() == 5,
              "invalid slide-down operands: expected 5 operands");
      Body = (Head.split('=').first +
              "= G_INTRINSIC intrinsic(@llvm.riscv.vslide1down.mask),")
                 .str();
    }
    if (Up && Items.size() == 6 && Items.back().trim() == "i32 2")
      Items.back() = "2";
    for (auto [I, Item] : llvm::enumerate(Items)) {
      Body += I ? ", " : " ";
      Item = Item.trim();
      auto [Type, Value] = Item.split(' ');
      if (Item.starts_with("%") && Item.contains(") ")) {
        auto End = Item.find(") ") + 1;
        Type = Item.take_front(End);
        Value = Item.drop_front(End).ltrim();
      }
      if (Type.starts_with("%") && !Value.empty() && Value.contains(':')) {
        require(Source, "analysis requires a source live-in: the target side "
                        "has the fact '" +
                            Value + "' for " + Type);
        Facts.push_back(Item);
        FactLines.push_back(Number);
        Body += Type;
        continue;
      }
      if (Type.size() < 2 || !Type.starts_with("i") || !isDigit(Type[1]) ||
          Value.empty()) {
        Body += Item;
        continue;
      }
      unsigned W = rewriteWidth(Type);
      APInt Bits = parseInteger(W, Value);
      std::string Literal = (Type + " " + toString(Bits, 10, true)).str();
      // These opcodes take a typed immediate. LLVM rejects a register.
      if (Opcode.ends_with("G_CONSTANT") || Opcode == "G_VSCALE" ||
          Opcode == "G_STEP_VECTOR") {
        Body += Literal;
        continue;
      }
      auto Name = Prefix + std::to_string(Count++);
      // Returned literals carry raw bits and have no integer or FP kind.
      auto RegType = Return ? ("s" + Type.drop_front()).str() : Type.str();
      Result += Name + ":_(" + RegType + ") = G_CONSTANT " + Literal + "\n";
      // LLVM checks the kind of typed FP operands. The standalone
      // literal denotes an exact bit pattern, including NaN payloads.
      if (isFPBound(Head.rsplit(' ').second)) {
        require(W == 16 || W == 32,
                "unsupported floating bound width in " + Type);
        auto Cast = Name + "fp";
        Result +=
            Cast + ":_(f" + std::to_string(W) + ") = G_BITCAST " + Name + "\n";
        Name = Cast;
      }
      Body += Name;
    }
    if (Down)
      Body += ", 0";
    if (Up && Items.size() == 5)
      Body += ", 2";
    if (!Access.empty())
      Body += (" ::" + Access).str();
    Result += Body + "\n";
    Finish();
  }
  return Result;
}

std::string hexBits(const APInt &Bits) {
  auto Hex = toString(Bits, 16, false);
  return std::string((Bits.getBitWidth() + 3) / 4 - Hex.size(), '0') +
         StringRef(Hex).lower();
}

// Use Lean's existing framed worker for decoding and evaluation. Certificates
// go through the separate kernel and library checks in the proof driver.
static V askWorker(const Options &Opt, StringRef Method, A Items) {
  auto Request = bytes(O{{"protocol", 2},
                         {"llvm", LLVMPin},
                         {"profile", "pure-stable-scalar-v1"},
                         {"method", Method},
                         {"items", std::move(Items)}});
  require(Request.size() <= 262144, "oversized Lean worker request");
  auto In = Opt.tmp / (Method + ".in").str();
  auto Out = Opt.tmp / "worker.out";
  std::string Header(4, 0);
  support::endian::write32be(Header.data(), Request.size());
  fs::remove(In);
  save(In, Header + Request);
  require(!execute({(Opt.root / ".lake/build/bin/gmir").string()}, Out, In),
          "Lean worker failed");
  auto Reply = readFile(Out.native());
  require(Reply.size() >= 4 &&
              support::endian::read32be(Reply.data()) == Reply.size() - 4,
          "invalid Lean worker frame");
  return parse(StringRef(Reply).drop_front(4), false, 264);
}

static std::string locateDecodeError(const Options &Opt, const O &Dag,
                                     StringRef Reason,
                                     const SourcePlaces &Statement);

// Locate gives the reason for an item with a bad input value, or no text if
// the statement itself is wrong.
static V
workerBatch(const Options &Opt, StringRef Method, A Items,
            const SourcePlaces &Statement,
            function_ref<std::string(size_t, StringRef)> Locate = nullptr) {
  size_t Count = Items.size();
  // The decoder reads the same statement in each item of one request.
  const auto &First = obj(Items.front());
  O Dag(First.get("dag") ? object(First, "dag") : First);
  auto Batch = askWorker(Opt, Method, std::move(Items));
  require(arr(Batch).size() == Count, "unexpected Lean response count");
  for (auto [I, Row] : llvm::enumerate(arr(Batch))) {
    if (!Row.getAsObject() || !obj(Row).get("diagnostic"))
      continue;
    auto Reason = str(obj(Row), "reason");
    bool Unsupported = obj(Row).getString("diagnostic") == "unsupported" ||
                       Reason == "expression budget";
    auto Text = Locate ? Locate(I, Reason) : std::string();
    if (Text.empty())
      Text = locateDecodeError(Opt, Dag, Reason, Statement);
    outs() << V(O{{"status", Unsupported ? "UNSUPPORTED" : "INVALID_INPUT"},
                  {"reason", std::move(Text)}})
           << '\n';
    std::exit(Unsupported ? 3 : 2);
  }
  return Batch;
}

// Reserve space for the protocol header in a 256 KiB worker frame.
static constexpr size_t MaxBatchBytes = 250000;
static constexpr size_t MaxBatchItems = 128;

static V runWorker(const Options &Opt, StringRef Method, O Item,
                   const SourcePlaces &Statement) {
  auto Batch = workerBatch(Opt, Method, A{std::move(Item)}, Statement);
  return arr(Batch).front();
}

static A knownMasks(unsigned W, StringRef Pattern) {
  require(Pattern.size() == W &&
              Pattern.find_first_not_of("01?") == StringRef::npos,
          "invalid known bits");
  APInt Zero(W, 0), One(W, 0);
  for (auto [I, Bit] : llvm::enumerate(Pattern))
    if (Bit != '?')
      (Bit == '0' ? Zero : One).setBit(W - 1 - I);
  return A{hexBits(Zero), hexBits(One)};
}

// Lean names only the property of the value that is wrong. Evaluate each input
// alone to find the first one with the same reason.
static std::string locateBinding(const Options &Opt, const O &Item,
                                 ArrayRef<std::string> Names,
                                 StringRef Reason) {
  const auto &Widths = array(object(Item, "dag"), "inputs");
  const auto &Row = array(Item, "inputs");
  auto Dag = askWorker(Opt, "validate", A{O{{"dag", O(object(Item, "dag"))}}});
  if (obj(arr(Dag).front()).get("diagnostic"))
    return {};
  A Items;
  for (auto [Width, Value] : llvm::zip_equal(Widths, Row)) {
    V In = A{"in", 0, Width};
    Items.push_back(O{{"dag", O{{"guard", A{"true"}},
                                {"inputs", A{Width}},
                                {"nodes", A{}},
                                {"outputs", A{V(A{In, In})}}}},
                      {"purpose", "user-eval"},
                      {"inputs", A{Value}}});
  }
  auto Rows = askWorker(Opt, "eval", std::move(Items));
  for (auto [I, Result] : llvm::enumerate(arr(Rows))) {
    if (obj(Result).getString("reason") != Reason)
      continue;
    constexpr size_t Limit = 80;
    auto Print = [](const V &Value) {
      auto Text = bytes(Value);
      return Text.size() > Limit ? Text.substr(0, Limit) + "..." : Text;
    };
    const auto &Value = arr(Row[I]);
    unsigned W = integer(Widths[I]);
    auto Text = (Reason + ": input " + Names[I] + " has " + Twine(W) +
                 " bits and the value ")
                    .str() +
                Print(Value[0]);
    if (Reason == "hex width")
      Text += ", expected " + utostr((W + 3) / 4) + " hexadecimal digits";
    // A list with a pattern gives the two masks of the known bits.
    std::string Zero((W + 3) / 4, '0');
    if (Value[1] != V(Zero) || Value[2] != V(Zero))
      Text += " with the known zero bits " + Print(Value[1]) +
              " and the known one bits " + Print(Value[2]);
    return Text;
  }
  return {};
}

static O bindRewrite(const Options &Opt, StringRef Text, bool Reverse,
                     SourcePlaces &Statement);

O inspectRewrite(const Options &Opt, StringRef Rewrite, StringRef Inputs) {
  SourcePlaces Statement;
  auto Binding = bindRewrite(Opt, Rewrite, /*Reverse=*/false, Statement);
  const auto &Dag = object(Binding, "dag");
  O Item{{"dag", O(Dag)}};
  if (Opt.command == "check") {
    if (!Dag.get("model") && !Dag.get("fixedDivision") && !Dag.get("freeze")) {
      auto Result = runWorker(Opt, "validate", std::move(Item), Statement);
      require(obj(Result).getString("status") == "valid",
              "expected validated rule");
    }
    O Row{{"status", "CHECKED"}, {"dag", O(Dag)}};
    if (auto *Layout = Binding.get("layout"))
      Row["layout"] = *Layout;
    return Row;
  }
  if (Dag.get("model"))
    unsupportedRewrite("no scalar evaluator for quantified rewrites");
  if (Dag.get("fixedDivision"))
    unsupportedRewrite("evaluation requires an explicit rounding choice");
  if (Dag.get("freeze"))
    unsupportedRewrite("evaluation requires explicit freeze choices");
  require(!Inputs.empty(), "eval requires --inputs");
  auto Text = readFile(Inputs);
  auto Data = json::parse(Text);
  require(bool(Data), "invalid evaluation inputs");
  const auto &Names = array(Binding, "inputs");
  // Each binding is a bit string or an array of bit strings. The only
  // colons in this grammar separate a key from its value.
  require(obj(*Data).size() == Names.size() &&
              StringRef(Text).count(':') == Names.size(),
          "missing, duplicate or extra bindings");
  const auto *Layout = Binding.getObject("layout");
  unsigned Factor = Layout ? Layout->getInteger("scalable").value_or(0) : 0;
  auto Count = [&](unsigned I) -> const V & {
    return arr(array(*Layout, "inputs")[I])[1];
  };
  unsigned Lanes = 0;
  if (Factor) {
    for (auto [I, Name] : llvm::enumerate(Names)) {
      if (!Count(I).getAsString())
        continue;
      const auto &Values = array(obj(*Data), *Name.getAsString());
      require(!Values.empty() && Values.size() % Factor == 0 &&
                  (!Lanes || Lanes == Values.size()),
              "expected a common positive multiple of the scalable factor");
      if (Values.size() > 256)
        unsupportedRewrite("more than 256 evaluation lanes");
      Lanes = Values.size();
    }
  }
  if (!Lanes)
    Lanes = Factor ? Factor : 1;
  A Results, Items;
  // The input and the lane of each value in Items.
  std::vector<std::vector<std::string>> Slots;
  size_t Size = 0;
  auto Flush = [&]() {
    auto Batch = workerBatch(
        Opt, "eval", A(Items), Statement, [&](size_t Index, StringRef Reason) {
          return locateBinding(Opt, obj(Items[Index]), Slots[Index], Reason);
        });
    for (const auto &Result : arr(Batch)) {
      require(array(obj(Result), "outputs").size() ==
                  array(Dag, "outputs").size(),
              "expected evaluation outputs");
      Results.push_back(Result);
    }
    Items.clear();
    Slots.clear();
    Size = 0;
  };
  for (unsigned K = 0; K < Lanes; ++K) {
    A Row;
    std::vector<std::string> Slot;
    auto Add = [&](const V &Arg, StringRef Name, std::optional<unsigned> Lane) {
      Slot.push_back(Name.str() + (Lane ? " lane " + utostr(*Lane) : ""));
      DiagnosticPlace::set(" in input " + Slot.back());
      auto W = integer(array(Dag, "inputs")[Row.size()]);
      if (Arg.getAsString()) {
        std::string Empty((W + 3) / 4, '0');
        Row.push_back(A{Arg, Empty, Empty});
      } else if (arr(Arg).size() == 2) {
        auto Pattern = arr(Arg)[1].getAsString();
        require(Pattern.has_value(), "expected known bits");
        auto Masks = knownMasks(W, *Pattern);
        Row.push_back(A{arr(Arg)[0], Masks[0], Masks[1]});
      } else {
        require(arr(Arg).size() == 3, "expected value and two masks");
        Row.push_back(Arg);
      }
    };
    for (auto [I, Item] : llvm::enumerate(Names)) {
      StringRef Name = *Item.getAsString();
      const auto &Arg = field(obj(*Data), Name);
      DiagnosticPlace::set((" in input " + Name).str());
      if (Factor && Count(I).getAsString()) {
        Add(arr(Arg)[K], Name, K);
      } else if (!Layout || Count(I) == 1) {
        Add(Arg, Name, std::nullopt);
      } else {
        unsigned Size = integer(Count(I));
        require(arr(Arg).size() == Size, "vector input length " +
                                             Twine(arr(Arg).size()) +
                                             ", expected " + Twine(Size));
        for (auto [Lane, Value] : llvm::enumerate(arr(Arg)))
          Add(Value, Name, Lane);
      }
    }
    DiagnosticPlace::clear();
    Item["purpose"] = "user-eval";
    Item["inputs"] = std::move(Row);
    size_t Length = bytes(O(Item)).size() + 1;
    if (!Items.empty() &&
        (Items.size() == MaxBatchItems || Size + Length > MaxBatchBytes))
      Flush();
    Items.push_back(O(Item));
    Slots.push_back(std::move(Slot));
    Size += Length;
  }
  Flush();
  // A scalable DAG describes one lane. Flatten in output-major order so
  // that evaluation and the kernel's failing output use the same indices.
  O Result(obj(Results.front()));
  if (Factor) {
    bool Guard = true, Refines = true;
    A Outputs;
    for (const auto &Lane : Results) {
      Guard &= flag(obj(Lane), "guard");
      Refines &= flag(obj(Lane), "refines");
    }
    for (unsigned I = 0; I < array(Dag, "outputs").size(); ++I)
      for (const auto &Lane : Results)
        Outputs.push_back(array(obj(Lane), "outputs")[I]);
    Result = O{{"vscale", Lanes / Factor},
               {"outputs", std::move(Outputs)},
               {"guard", Guard},
               {"refines", Refines}};
  }
  if (Layout)
    Result["layout"] = O(*Layout);
  Result["status"] = "EVALUATED";
  return Result;
}

// These reasons say only that no rule of the decoder accepts the operation.
static bool isShapeReason(StringRef Reason, StringRef Op) {
  return Reason == "cast" || Reason == "select" || Reason == "arity" ||
         Reason == "unsupported" || Reason.ends_with(" opcode") ||
         (Reason == "unmerge shape" && Op != "G_UNMERGE_VALUES");
}

// The decoder selects a rule by the number of operands and results. A rejected
// opcode can be unknown, or have the wrong number or widths. Decode it in each
// form that has a rule, so that the text states the true cause.
static std::string describeShape(const Options &Opt, const A &Node) {
  StringRef Op = *Node[0].getAsString();
  const auto &Results = arr(Node[1]), &Args = arr(Node[2]);
  struct Form {
    A Results;
    unsigned Input, Operands;
  };
  // Both directions of a resize, and results for a value with one carry bit.
  const Form Forms[] = {{A{32}, 32, 1},     {A{16}, 32, 1},   {A{32}, 16, 1},
                        {A{16, 16}, 32, 1}, {A{32}, 32, 2},   {A{32, 1}, 32, 2},
                        {A{32}, 32, 3},     {A{32, 1}, 32, 3}};
  A Items;
  for (const auto &Form : Forms) {
    A Same;
    for (unsigned I = 0; I < Form.Operands; ++I)
      Same.push_back(A{"in", 0, Form.Input});
    V Root = A{"n", 0, 0};
    Items.push_back(
        O{{"dag", O{{"guard", A{"true"}},
                    {"inputs", A{Form.Input}},
                    {"nodes", A{V(A{Op, A(Form.Results), std::move(Same)})}},
                    {"outputs", A{V(A{Root, Root})}}}}});
  }
  auto Rows = askWorker(Opt, "validate", std::move(Items));
  const Form *Known = nullptr;
  for (const auto &[Form, Row] : llvm::zip_equal(Forms, arr(Rows))) {
    auto Reason = obj(Row).getString("reason").value_or("");
    if (isShapeReason(Reason, Op))
      continue;
    if (Form.Operands == Args.size()) {
      Known = &Form;
      break;
    }
    if (!Known)
      Known = &Form;
  }
  if (!Known)
    return "no scalar semantics";
  if (Known->Operands != Args.size())
    return "invalid operand count " + utostr(Args.size()) + ", expected " +
           utostr(Known->Operands);
  bool Many = Op == "G_UNMERGE_VALUES";
  if (Many ? Results.size() < 2 : Results.size() != Known->Results.size())
    return "invalid result count " + utostr(Results.size()) + ", expected " +
           (Many ? "at least 2" : utostr(Known->Results.size()));
  return "unsupported operand or result width";
}

// The widths of a scalar operation. JSON has no other types.
static std::string describeWidths(const A &Node) {
  auto Print = [](StringRef Name, const Strings &Widths) {
    return Widths.empty()
               ? "no " + Name.str()
               : Name.str() + " width" + (Widths.size() > 1 ? "s " : " ") +
                     join(Widths, ", ");
  };
  Strings Operands, Results;
  for (const auto &Arg : arr(Node[2])) {
    const auto &Ref = arr(Arg);
    Operands.push_back(utostr(integer(Ref[Ref[0] == "lit" ? 1 : 2])));
  }
  for (const auto &Width : arr(Node[1]))
    Results.push_back(utostr(integer(Width)));
  return " with " + Print("operand", Operands) + " and " +
         Print("result", Results);
}

// The decoder gives only the first reason, without its operation. Decode each
// operation and each fact alone to find the one with the same reason.
static std::string locateDecodeError(const Options &Opt, const O &Dag,
                                     StringRef Reason,
                                     const SourcePlaces &Statement) {
  const auto &Widths = array(Dag, "inputs"), &Nodes = array(Dag, "nodes");
  const V Zero = A{"lit", 1, "0"};
  std::vector<std::pair<O, SourcePlace>> Items;
  // The operation of each item. The items of the facts follow and have none.
  std::vector<A> Operations;
  for (auto [I, Item] : llvm::enumerate(Nodes)) {
    const auto &Node = arr(Item);
    StringRef Op = *Node[0].getAsString();
    // The operands and the guard decide if a division is safe.
    bool Division = Reason == "unsupported divisor";
    if (Division && !Op.contains("DIV") && !Op.contains("REM"))
      continue;
    // Replace each operation in the operands with an input of its width.
    A Inputs, Args;
    for (const auto &Arg : arr(Node[2])) {
      const auto &Ref = arr(Arg);
      if (Ref[0] == "lit") {
        Args.push_back(Arg);
        continue;
      }
      V Width = Ref[0] == "n"
                    ? arr(arr(Nodes[integer(Ref[1])])[1])[integer(Ref[2])]
                    : Ref[2];
      auto It = llvm::find(Inputs, Width);
      unsigned Index = It - Inputs.begin();
      if (It == Inputs.end())
        Inputs.push_back(Width);
      Args.push_back(A{"in", Index, Width});
    }
    A Alone{Node[0], Node[1], std::move(Args)};
    O Single{{"guard", A{"true"}},
             {"inputs", std::move(Inputs)},
             {"nodes", A{V(A(Alone))}},
             {"outputs", A{V(A{A{"n", 0, 0}, A{"n", 0, 0}})}}};
    if (Division) {
      Single = O(Dag);
      Single["outputs"] = A{V(A{A{"n", I, 0}, A{"n", I, 0}})};
    }
    SourcePlace Place;
    if (I < Statement.Nodes.size())
      Place = Statement.Nodes[I];
    if (Place.Opcode.empty())
      Place.Opcode = Op.str();
    // An MIR place has the types already.
    if (!StringRef(Place.Text).contains(" with "))
      Place.Text = describeWidths(Alone) + Place.Text;
    Items.emplace_back(std::move(Single), std::move(Place));
    Operations.push_back(std::move(Alone));
  }
  if (Reason != "unsupported divisor") {
    const V *Rest = &field(Dag, "guard");
    for (unsigned I = 0; Rest; ++I) {
      const auto &Guard = arr(*Rest);
      bool Pair = Guard[0] == "and";
      const V &Fact = Pair ? Guard[1] : *Rest;
      SourcePlace Place{" in the fact " + bytes(Fact), {}};
      if (I < Statement.Facts.size())
        Place = Statement.Facts[I];
      Items.emplace_back(O{{"guard", Fact},
                           {"inputs", A(Widths)},
                           {"nodes", A{}},
                           {"outputs", A{V(A{Zero, Zero})}}},
                         std::move(Place));
      Rest = Pair ? &Guard[2] : nullptr;
    }
  }
  std::string Meaning = Reason.str();
  if (Reason == "expression budget")
    Meaning += ": more than 256 terms in one value, or more than 4096 terms in "
               "all results";
  for (size_t First = 0; First < Items.size();) {
    A Batch;
    size_t Size = 0, Last = First;
    for (; Last < Items.size() && Batch.size() < MaxBatchItems; ++Last) {
      O Item{{"dag", O(Items[Last].first)}};
      Size += bytes(O(Item)).size() + 1;
      if (Size > MaxBatchBytes)
        break;
      Batch.push_back(std::move(Item));
    }
    if (Batch.empty())
      return Meaning;
    auto Rows = askWorker(Opt, "validate", std::move(Batch));
    for (auto [I, Row] : llvm::enumerate(arr(Rows))) {
      if (obj(Row).getString("reason") != Reason)
        continue;
      auto &Place = Items[First + I].second;
      const A *Node =
          First + I < Operations.size() ? &Operations[First + I] : nullptr;
      StringRef Op = Node ? *(*Node)[0].getAsString() : StringRef();
      if (Node && Reason == "cast" &&
          (Op == "G_TRUNC" || Op == "G_ZEXT" || Op == "G_SEXT"))
        Meaning = "invalid cast widths";
      else if (Node && isShapeReason(Reason, Op))
        Meaning = describeShape(Opt, *Node);
      else if (llvm::none_of(ArrayRef<StringRef>{"unsupported", "missing",
                                                 "conflicting", "empty",
                                                 "count result",
                                                 "expression budget"},
                             [&](StringRef Prefix) {
                               return Reason.starts_with(Prefix);
                             }))
        // The decoder names only the property that it checked.
        Meaning = ("invalid " + Reason).str();
      Place.use();
      Meaning = DiagnosticPlace::describe(Meaning);
      DiagnosticPlace::clear();
      return Meaning;
    }
    First = Last;
  }
  return Meaning;
}

static unsigned parseClasses(StringRef Value) {
  require(Value.consume_front("(") && Value.consume_back(")"),
          "expected FPClasses list");
  SmallVector<StringRef> Classes;
  Value.split(Classes, ' ', -1, false);
  require(!Classes.empty(), "empty FPClasses list");
  unsigned Mask = fcNone;
  for (auto Name : Classes) {
    unsigned Bits = StringSwitch<unsigned>(Name)
                        .Case("snan", fcSNan)
                        .Case("qnan", fcQNan)
                        .Case("nan", fcNan)
                        .Case("ninf", fcNegInf)
                        .Case("pinf", fcPosInf)
                        .Case("inf", fcInf)
                        .Case("nnorm", fcNegNormal)
                        .Case("pnorm", fcPosNormal)
                        .Case("norm", fcNormal)
                        .Case("nsub", fcNegSubnormal)
                        .Case("psub", fcPosSubnormal)
                        .Case("sub", fcSubnormal)
                        .Case("nzero", fcNegZero)
                        .Case("pzero", fcPosZero)
                        .Case("zero", fcZero)
                        .Case("all", fcAllFlags)
                        .Case("none", fcNone)
                        .Default(~0u);
    require(Bits <= fcAllFlags && !(Mask & Bits) &&
                (Bits || Classes.size() == 1),
            "invalid or overlapping FP class " + Name);
    Mask |= Bits;
  }
  return Mask;
}

// Lean reads the class of a value with the IEEE format of its width. So a class
// fact needs a type that names this format, as G_IS_FPCLASS does on a function.
// The raw types iN and sN name no format, and bf16 is not the IEEE half format.
static void requireClassFormat(StringRef Name, StringRef Type) {
  auto Element = Type;
  if (Element.consume_back(">"))
    Element = Element.rsplit(' ').second;
  if (Element != "f16" && Element != "f32" && Element != "f64")
    unsupportedRewrite(("unsupported floating-point class fact on " + Name +
                        ": type " + Type +
                        " does not name an IEEE format, expected f16, f32 or "
                        "f64")
                           .str());
}

// ValueTracking prints bits most significant first. Even all-unknown masks
// belong to the submitted assumptions and must survive certificate replay.
static V rewriteGuard(const Rewrite &Rule, const SourceMap &Map,
                      std::vector<SourcePlace> &Places) {
  A Atoms;
  std::map<StringRef, StringRef> Patterns;
  auto InputIndex = [&](StringRef Name) -> unsigned {
    const auto *It = llvm::find(Rule.Inputs, Name);
    require(It != Rule.Inputs.end(), "unknown guard input " + Name);
    unsigned First = 0;
    for (const auto *I = Rule.Inputs.begin(); I != It; ++I)
      First += rewriteShape(Rule.Sides[0].Types.at(*I)).Count;
    return First;
  };
  for (auto [Condition, SourceLine] :
       llvm::zip_equal(Rule.Conditions, Rule.ConditionLines)) {
    StringRef Line = Condition;
    SourcePlace Place{Map.at(SourceLine), {}};
    Place.use();
    StringRef Name, Fields;
    SmallVector<StringRef> Args;
    StringRef Op;
    if (Line.starts_with("%")) {
      // Parenthesized FP classes are facts, not a type on the input.
      if (Line.find('(') < Line.find(' ')) {
        auto Close = Line.find(") ");
        require(Close != StringRef::npos, "unterminated guard type");
        auto End = Close + 1;
        Name = Line.take_front(End);
        Fields = Line.drop_front(End);
      } else {
        std::tie(Name, Fields) = Line.split(' ');
      }
      Fields = Fields.trim();
      auto [Reg, Type] = Name.split('(');
      if (Reg != Name) {
        require(Type.consume_back(")") && Rule.Sides[0].Types.count(Reg) &&
                    Rule.Sides[0].Types.at(Reg) == Type,
                "guard type mismatch");
        Name = Reg;
      }
      if (!Fields.contains(':')) {
        Fields.split(Args, ' ', -1, false);
        require(!Args.empty(), "missing value facts");
        Op = Args.front();
        Args.erase(Args.begin());
      }
    } else {
      std::tie(Op, Line) = Line.split('(');
      require(!Op.empty() && Line.consume_back(")"), "invalid predicate");
      Line.split(Args, ',');
      for (auto &Arg : Args)
        Arg = Arg.trim();
      require(!Args.empty(), "missing guard input");
      Name = Args.front();
      Args.erase(Args.begin());
    }
    unsigned Index = InputIndex(Name);
    auto Shape = rewriteShape(Rule.Sides[0].Types.at(Name));
    unsigned W = Shape.Width;
    // The worker numbers inputs by lane. Apply each unary fact to all
    // lanes of its input, without constraining a poison lane to be defined.
    auto Add = [&](A Atom) {
      if (Atoms.size() + Shape.Count > 256)
        unsupportedRewrite("too many guards: the maximum is 256");
      for (unsigned K = 0; K < Shape.Count; ++K) {
        Atom[2] = Index + K;
        Atoms.push_back(A(Atom));
        Places.push_back(Place);
      }
    };
    auto KnownBits = [&](StringRef Pattern) {
      auto [It, Fresh] = Patterns.emplace(Name, Pattern);
      require(It->second == Pattern, "inconsistent known bits");
      if (Fresh) {
        auto Masks = knownMasks(W, Pattern);
        Add(A{"knownbits", W, Index, Masks[0], Masks[1]});
      }
    };
    auto Number = [](StringRef Value) {
      unsigned N;
      require(!Value.getAsInteger(10, N), "invalid numeric guard argument");
      return N;
    };
    if (!Op.empty()) {
      if (Op == "isPowerOf2")
        Op = "powerof2";
      if (Shape.Count > 1 && (Op == "ult" || Op == "masks" ||
                              Op == "sdivfits" || Op == "udivfits"))
        unsupportedRewrite("unsupported binary vector guard");
      A Atom{Op.str(), W, Index};
      if (Op == "nonzero" || Op == "powerof2" || Op == "defined" ||
          Op == "zero" || Op == "ones") {
        require(Args.empty(), "unexpected guard arguments");
      } else if (Op == "ult") {
        require(Args.size() == 1 && Rule.Sides[0].Types.count(Args[0]) &&
                    rewriteWidth(Rule.Sides[0].Types.at(Args[0])) == W,
                "expected two comparison operands");
        Atom.push_back(InputIndex(Args.front()));
      } else if (Op == "masks" || Op == "sdivfits" || Op == "udivfits") {
        require(Args.size() == 2 && Rule.Sides[0].Types.count(Args[0]) &&
                    rewriteWidth(Rule.Sides[0].Types.at(Args[0])) == W,
                "invalid binary guard");
        Atom.push_back(InputIndex(Args[0]));
        if (Op == "masks") {
          require(Args[1] == "true" || Args[1] == "false",
                  "invalid mask polarity");
          Atom.push_back(Args[1] == "true");
        } else {
          unsigned K = Number(Args[1]);
          require(K && K <= W, "invalid division width");
          Atom.push_back(K);
        }
      } else if (Op == "urange" || Op == "srange" || Op == "ranges") {
        require(!Args.empty() && Args.size() % 2 == 0,
                "expected pairs of bounds");
        A Bounds;
        for (auto Arg : Args) {
          auto Bits = parseInteger(W, Arg);
          require(Op != "urange" || !Arg.starts_with("-"),
                  "negative unsigned bound");
          require(Op != "srange" || Arg.starts_with("0x") ||
                      Arg.starts_with("-") || !Bits.isNegative(),
                  "signed bound out of range");
          Bounds.push_back(hexBits(Bits));
        }
        if (Op == "ranges")
          Atom.push_back(std::move(Bounds));
        else {
          require(Bounds.size() == 2, "expected one pair of bounds");
          auto Low = parseInteger(W, Args[0]);
          auto High = parseInteger(W, Args[1]);
          require(Op == "urange" ? Low.ule(High) : Low.sle(High),
                  "empty range");
          Atom.push_back(Bounds[0]);
          Atom.push_back(Bounds[1]);
        }
      } else {
        require(Args.size() == 1, "expected one guard argument");
        auto Arg = Args.front();
        if (Op == "knownbits") {
          KnownBits(Arg);
          continue;
        }
        if (Op == "required")
          Atom.push_back(hexBits(parseInteger(W, Arg)));
        else if (Op == "align") {
          auto Align = parseInteger(W + 1, Arg);
          require(!Arg.starts_with("-") && Align.isPowerOf2(),
                  "invalid alignment");
          Atom.push_back(hexBits((Align - 1).trunc(W)));
        } else if (Op == "signbits" || Op == "fpclasses") {
          if (Op == "fpclasses")
            requireClassFormat(Name, Rule.Sides[0].Types.at(Name));
          Atom.push_back(Number(Arg));
        } else if (Op == "signbit") {
          require(Arg == "0" || Arg == "1", "invalid sign bit");
          Atom.push_back(Arg == "1");
        } else
          require(false, "unsupported guard " + Op);
      }
      Add(std::move(Atom));
      continue;
    }
    std::set<StringRef> Seen;
    while (!Fields.empty()) {
      auto [Key, Tail] = Fields.split(':');
      Tail = Tail.ltrim();
      size_t End = Tail.find(' ');
      if (Tail.starts_with("(")) {
        End = Tail.find(')');
        require(End != StringRef::npos, "unterminated class list");
        ++End;
      }
      auto Value = Tail.take_front(End);
      Fields = Tail.drop_front(Value.size());
      require(Fields.empty() || Fields.starts_with(" "),
              "missing fact separator");
      Fields = Fields.ltrim();
      require(Seen.insert(Key).second, "duplicate value fact " + Key);
      if (Key == "KnownBits")
        KnownBits(Value);
      else if (Key == "SignBits")
        Add(A{"signbits", W, Index, Number(Value)});
      else if (Key == "IsKnownNeverZero" && Value == "1")
        Add(A{"nonzero", W, Index});
      else if (Key == "SignBitKnown" && (Value == "1" || Value == "0"))
        Add(A{"signbit", W, Index, Value == "1"});
      else if (Key == "FPClasses") {
        unsigned Mask = parseClasses(Value);
        if (Mask != fcAllFlags) {
          requireClassFormat(Name, Rule.Sides[0].Types.at(Name));
          Add(A{"fpclasses", W, Index, Mask});
        }
      } else
        require((Key == "IsKnownNeverZero" && Value == "0") ||
                    (Key == "SignBitKnown" && Value == "?"),
                "unsupported value fact " + Key);
    }
  }
  DiagnosticPlace::clear();
  if (Atoms.empty())
    return A{"true"};
  V Guard = Atoms.back();
  for (size_t I = Atoms.size() - 1; I; --I)
    Guard = A{"and", Atoms[I - 1], std::move(Guard)};
  return Guard;
}

// Keep lane groups until the return boundary. An unmerge has several
// distinct definitions, while a build has several lanes of one definition.
static A lowerVector(const O &MI, IntegerShape Result, const A &Widths,
                     const A &Groups, ArrayRef<StringRef> Types, A &Nodes,
                     unsigned MaxWidth) {
  StringRef Op = *MI.getString("opcode");
  auto Code = scalarOp(MI);
  auto Lanes = [&](unsigned I) -> const A & { return arr(Groups[I]); };
  unsigned Count = Result.Count, W = Result.Width;
  bool Plain = Widths.size() == 1 && !num(MI, "flags");
  A Values;
  if (Op == "G_BITCAST") {
    require(Plain && Groups.size() == 1, "invalid vector bitcast");
    auto Input = rewriteShape(Types[0], MaxWidth);
    require(Input.Count * Input.Width == Count * W, "bitcast size mismatch");
    if (Input.Width % W && W % Input.Width)
      unsupportedRewrite("unsupported bitcast shape");
    Values = regroupLanes(Nodes, Lanes(0), Input.Width, W);
  } else if (Op == "G_EXTRACT_SUBVECTOR" || Op == "G_INSERT_SUBVECTOR") {
    bool Insert = Op == "G_INSERT_SUBVECTOR";
    const auto &Operands = array(MI, "operands");
    require(Plain && Count > 1 && Groups.size() == (Insert ? 2u : 1u) &&
                Operands.size() == Groups.size() + 2 &&
                llvm::all_of(Types,
                             [&](StringRef Type) {
                               return rewriteShape(Type, MaxWidth).Width == W;
                             }),
            "invalid subvector operands");
    const auto &Offset = obj(Operands.back());
    unsigned Start;
    unsigned Size = Insert ? Lanes(1).size() : Count;
    unsigned Total = Lanes(0).size();
    require(Offset.getString("imm") && !num(Offset, "targetFlags") &&
                !Offset.getString("imm")->getAsInteger(10, Start) && Size > 1 &&
                Size <= Total && Start <= Total - Size && Start % Size == 0 &&
                (!Insert || Count == Total),
            "invalid subvector range");
    if (Insert) {
      Values = A(Lanes(0));
      llvm::copy(Lanes(1), Values.begin() + Start);
    } else {
      Values = A(ArrayRef<V>(Lanes(0)).slice(Start, Size));
    }
  } else if (Op == "G_SHUFFLE_VECTOR") {
    const auto &Operands = array(MI, "operands");
    require(Plain && Count > 1 && Groups.size() == 2 && Operands.size() == 4 &&
                Types[0] == Types[1] && Lanes(0).size() > 1 &&
                rewriteShape(Types[0], MaxWidth).Width == W,
            "invalid shuffle");
    const auto &Mask = array(obj(Operands.back()), "shuffleMask");
    require(Mask.size() == Count, "shuffle length");
    unsigned N = Lanes(0).size();
    for (const auto &Lane : Mask) {
      auto K = Lane.getAsInteger();
      require(K && *K >= -1 && *K < 2 * N, "invalid shuffle lane");
      if (*K == -1)
        Values.push_back(appendScalar(
            Nodes, "require", Widths,
            A{A{"lit", 1, "0"}, A{"lit", W, hexBits(APInt(W, 0))}}));
      else
        Values.push_back(Lanes(*K / N)[*K % N]);
    }
  } else if (Op == "G_BUILD_VECTOR" || Op == "G_BUILD_VECTOR_TRUNC" ||
             Op == "G_CONCAT_VECTORS" || Op == "G_SPLAT_VECTOR") {
    bool Splat = Op == "G_SPLAT_VECTOR", Concat = Op == "G_CONCAT_VECTORS";
    require(Plain && Count > 1 &&
                (Splat ? Groups.size() == 1 : Groups.size() >= 2),
            "invalid vector build");
    for (auto [I, Type] : llvm::enumerate(Types)) {
      auto Src = rewriteShape(Type, MaxWidth);
      require(Concat == (Src.Count > 1) && Type == Types.front() &&
                  (Splat                          ? Src.Width >= W
                   : Op == "G_BUILD_VECTOR_TRUNC" ? Src.Width > W
                                                  : Src.Width == W),
              "invalid vector element");
      for (const auto &Value : Lanes(I))
        Values.push_back(
            Src.Width == W ? Value
                           : appendScalar(Nodes, "G_TRUNC", Widths, A{Value}));
    }
    if (Splat)
      while (Values.size() < Count)
        Values.push_back(V(Values.front()));
  } else if (Op == "G_EXTRACT_VECTOR_ELT" || Op == "G_INSERT_VECTOR_ELT") {
    bool Insert = Op == "G_INSERT_VECTOR_ELT";
    require(Plain && Groups.size() == (Insert ? 3u : 2u) &&
                Lanes(0).size() > 1 &&
                rewriteShape(Types[0], MaxWidth).Width == W &&
                Lanes(Groups.size() - 1).size() == 1 &&
                (Insert ? Count == Lanes(0).size() && Lanes(1).size() == 1 &&
                              rewriteShape(Types[1], MaxWidth).Width == W
                        : Count == 1),
            "invalid indexed element");
    const auto &Index = arr(Groups.back())[0];
    unsigned IW = rewriteWidth(Types.back()), N = Lanes(0).size();
    if (arr(Index)[0] == "lit") {
      auto K = APInt(IW, *arr(Index)[2].getAsString(), 16).getLimitedValue();
      if (K >= N)
        unsupportedRewrite("out-of-range vector index");
      if (!Insert)
        return A{Lanes(0)[K]};
      Values = A(Lanes(0));
      Values[K] = Lanes(1)[0];
      return Values;
    }
    // A poison or out-of-range index poisons the entire result.
    auto Test = [&](StringRef Pred, unsigned K) {
      return appendScalar(Nodes, Pred, A{1},
                          A{Index, A{"lit", IW, hexBits(APInt(IW, K))}});
    };
    auto Valid = Test("G_ICMP:ult", N);
    auto Check = [&](V Value) {
      return appendScalar(Nodes, "require", Widths, A{Valid, Value});
    };
    if (Insert) {
      for (unsigned K = 0; K < N; ++K)
        Values.push_back(Check(
            appendScalar(Nodes, "G_SELECT", Widths,
                         A{Test("G_ICMP:eq", K), Lanes(1)[0], Lanes(0)[K]})));
    } else {
      V Value = Lanes(0)[N - 1];
      for (unsigned K = N - 1; K--;)
        Value = appendScalar(Nodes, "G_SELECT", Widths,
                             A{Test("G_ICMP:eq", K), Lanes(0)[K], Value});
      Values.push_back(Check(Value));
    }
  } else if (Op.consume_front("G_VECREDUCE_")) {
    require(Plain && Count == 1 && Groups.size() == 1 && Lanes(0).size() > 1 &&
                integerShape(Types[0]).Width == W &&
                (Op == "ADD" || Op == "MUL" || Op == "AND" || Op == "OR" ||
                 Op == "XOR" || Op == "SMIN" || Op == "SMAX" || Op == "UMIN" ||
                 Op == "UMAX"),
            "unsupported vector reduction");
    V Acc = Lanes(0)[0];
    for (const auto &Value : llvm::drop_begin(Lanes(0)))
      Acc = appendScalar(Nodes, ("G_" + Op).str(), Widths, A{Acc, Value});
    Values.push_back(std::move(Acc));
  } else {
    require(Count > 1 && !Code.empty() && !Groups.empty() &&
                (Widths.size() == 1 ||
                 (Widths.size() == 2 && isOverflowPair(Op))) &&
                (Op != "G_OR" || !(num(MI, "flags") & MachineInstr::FmNoNans)),
            "invalid lane operation");
    bool Copy = Op == "COPY" || Op == "G_CONSTANT_FOLD_BARRIER";
    if (Copy) {
      require(Plain && Groups.size() == 1 &&
                  rewriteShape(Types[0], MaxWidth).Width == W,
              "invalid vector copy");
    } else {
      require(Op.starts_with("G_") && Op != "G_UBFX" && Op != "G_SBFX",
              "invalid vector opcode");
      if ((Op.starts_with("G_F") && Op != "G_FSHL" && Op != "G_FSHR") ||
          Op == "G_AMDGPU_FMED3" || Op == "G_ANYEXT" || Op == "G_INTRINSIC" ||
          Op == "G_MERGE_VALUES" || Op == "G_UNMERGE_VALUES")
        unsupportedRewrite("unsupported vector operation");
    }
    for (unsigned K = 0; K < Count; ++K) {
      A Args;
      for (auto [I, Group] : llvm::enumerate(Groups)) {
        bool Broadcast = Op == "G_SELECT" && !I && arr(Group).size() == 1;
        require(Broadcast || arr(Group).size() == Count, "vector lane count");
        Args.push_back(arr(Group)[Broadcast ? 0 : K]);
      }
      if (isDivision(Op)) {
        // Canonicalization may discard an unused lane. It must not hide a
        // trapping divisor, even if the result is never extracted.
        const auto &Divisor = arr(Args[1]);
        if (Divisor[0] != "lit")
          unsupportedRewrite("unsupported divisor");
        APInt Bits(W, *Divisor[2].getAsString(), 16);
        if (Bits.isZero() || (Op.starts_with("G_S") && Bits.isAllOnes()))
          unsupportedRewrite("unsupported divisor");
      }
      Values.push_back(Copy ? Args[0]
                            : appendScalar(Nodes, Code, Widths, Args));
    }
  }
  require(Values.size() == Count, "vector result length");
  return Values;
}

namespace {
// Track the original live-in lane before interning. Splat, shuffle and
// build reuse scalar references. A computed address inherits its base's
// object, while a pointer synthesized from integer bits has no bounds.
struct RewritePointers {
  std::map<unsigned, unsigned> Origins;
  std::map<unsigned, unsigned> Checks;

  V address(A &Nodes, const V &Base, const V &Offset, bool Mask,
            unsigned Flags) {
    using MI = MachineInstr;
    require(Mask ? !Flags
                 : !(Flags & ~(unsigned(MI::NoUWrap) | unsigned(MI::NoUSWrap) |
                               unsigned(MI::InBounds))),
            "invalid pointer flags");
    auto Value =
        appendScalar(Nodes, Mask ? "G_AND" : "G_ADD", A{64}, A{Base, Offset});
    auto Result = Value;
    auto Check = [&](const V &OK) {
      Result = appendScalar(Nodes, "require", A{64}, A{OK, Result});
    };
    if (Flags) {
      auto Carry = appendScalar(Nodes, "G_UADDO", A{64, 1}, A{Base, Offset});
      (*Carry.getAsArray())[2] = 1;
      if (Flags & MI::NoUWrap)
        Check(
            appendScalar(Nodes, "G_ICMP:eq", A{1}, A{Carry, A{"lit", 1, "0"}}));
      if (Flags & (unsigned(MI::NoUSWrap) | unsigned(MI::InBounds))) {
        // A negative signed displacement requires unsigned carry.
        auto Sign = appendScalar(Nodes, "G_ICMP:slt", A{1},
                                 A{Offset, A{"lit", 64, "0000000000000000"}});
        Check(appendScalar(Nodes, "G_ICMP:eq", A{1}, A{Carry, Sign}));
      }
    }
    std::optional<unsigned> Origin;
    const auto &Ref = arr(Base);
    if (Ref[0] == "in")
      Origin = integer(Ref[1]);
    else if (Ref[0] == "n" && Origins.count(integer(Ref[1])))
      Origin = Origins.at(integer(Ref[1]));
    if (Flags & MI::InBounds) {
      if (!Origin)
        unsupportedRewrite("inbounds needs a tracked pointer live-in");
      Checks.emplace(Nodes.size(), *Origin);
      Check(appendScalar(Nodes, "within", A{1}, A{Base, Value}));
    }
    if (Origin)
      Origins.emplace(integer(arr(Result)[1]), *Origin);
    return Result;
  }

  // Allocate one pair of bounds per object, in live-in order, shared
  // across both sides. Preserve separate bounds for distinct vector lanes.
  void bind(A &Nodes, A &Inputs, A &Names, A &Widths, const Rewrite &Rule) {
    if (Checks.empty())
      return;
    unsigned First = 0;
    for (auto [I, Name] : llvm::enumerate(Rule.Inputs)) {
      auto Type = Rule.Sides[0].Types.at(Name);
      unsigned Count = rewriteShape(Type).Count;
      unsigned Start = Widths.size();
      for (auto [Index, Origin] : Checks) {
        if (Origin < First || Origin >= First + Count)
          continue;
        if (!isPointer(Type))
          unsupportedRewrite(("inbounds needs a tracked pointer live-in: " +
                              Name + " has type " + Type)
                                 .str());
        if (Start == Widths.size())
          for (StringRef Suffix : {".lo", ".hi"}) {
            Names.push_back((Name + Suffix).str());
            Inputs.push_back(A{Names.back(), arr(Inputs[I])[1], 64});
            for (unsigned K = 0; K < Count; ++K)
              Widths.push_back(64);
          }
        auto &Args = *(*Nodes[Index].getAsArray())[2].getAsArray();
        unsigned Lane = Origin - First;
        Args.push_back(A{"in", Start + Lane, 64});
        Args.push_back(A{"in", Start + Count + Lane, 64});
      }
      First += Count;
    }
  }
};
} // namespace

static void checkPointerTypes(StringRef Op, StringRef Out,
                              ArrayRef<StringRef> Types) {
  bool Ptr = isPointer(Out);
  auto Integer = [](StringRef Type) {
    return Type.starts_with("i") || Type.starts_with("s") ||
           Type.contains(" x i") || Type.contains(" x s");
  };
  bool Valid = false;
  if (Op == "G_PTR_ADD" || Op == "G_PTRMASK")
    Valid = Ptr && Types.size() == 2 && Types[0] == Out && Integer(Types[1]) &&
            rewriteShape(Types[1]).Width == 64;
  else if (Op == "G_INTTOPTR" || Op == "G_PTRTOINT" || Op == "G_BITCAST")
    Valid = Types.size() == 1 && Ptr != isPointer(Types[0]) &&
            Integer(Ptr ? Types[0] : Out) &&
            (Op == "G_BITCAST"
                 ? rewriteShape(Out).Count > 1 &&
                       rewriteShape(Types[0]).Width == rewriteShape(Out).Width
                 : Ptr == (Op == "G_INTTOPTR"));
  else if (Op == "G_ICMP")
    Valid = Integer(Out) && Types.size() == 2 && isPointer(Types[0]) &&
            Types[0] == Types[1];
  else if (Op == "G_SELECT")
    Valid = Ptr && Types.size() == 3 && Integer(Types[0]) && Types[1] == Out &&
            Types[2] == Out;
  else if (Op == "G_INSERT_VECTOR_ELT" || Op == "G_EXTRACT_VECTOR_ELT")
    Valid = Ptr && !Types.empty() && Integer(Types.back()) &&
            llvm::all_of(Types.drop_back(), isPointer);
  else if (Op == "COPY" || Op == "G_CONSTANT_FOLD_BARRIER" ||
           Op == "G_BUILD_VECTOR" || Op == "G_CONCAT_VECTORS" ||
           Op == "G_SPLAT_VECTOR" || Op == "G_SHUFFLE_VECTOR" ||
           Op == "G_ASSERT_ALIGN")
    Valid = Ptr && llvm::all_of(Types, isPointer);
  require(Valid, "invalid pointer signature for " + Op);
}

// A buffer resource is a descriptor. Only the low index bits participate
// in G_PTRMASK. Splitting and reassembling it must retain every other bit.
static V lowerBuffer(StringRef Op, StringRef Out, ArrayRef<StringRef> Types,
                     const A &Widths, const A &Args, A &Nodes) {
  auto Word = [](StringRef T) { return T == "i64" || T == "s64"; };
  if (Op == "G_PTRMASK") {
    require(Out == "p8" && Widths.size() == 1 && Types.size() == 2 &&
                Types[0] == "p8" && (Types[1] == "i48" || Types[1] == "s48"),
            "invalid buffer mask");
    auto Ext = appendScalar(Nodes, "G_ZEXT", A{128}, A{Args[1]});
    auto Pad = hexBits(APInt::getHighBitsSet(128, 128 - 48));
    auto Mask = appendScalar(Nodes, "G_OR", A{128}, A{Ext, A{"lit", 128, Pad}});
    return appendScalar(Nodes, "G_AND", A{128}, A{Args[0], Mask});
  }
  if (Op == "COPY") {
    require(Out == "p8" && Widths.size() == 1 && Types.size() == 1 &&
                Types[0] == "p8",
            "invalid buffer copy");
    return Args[0];
  }
  if (Op == "G_MERGE_VALUES")
    require(Out == "p8" && Widths.size() == 1 && Types.size() == 2 &&
                llvm::all_of(Types, Word),
            "invalid buffer merge");
  else if (Op == "G_UNMERGE_VALUES")
    require(Word(Out) && Widths == A{64, 64} && Types.size() == 1 &&
                Types[0] == "p8",
            "invalid buffer split");
  else
    unsupportedRewrite("unsupported buffer operation");
  return appendScalar(Nodes, Op, Widths, Args);
}

namespace {
// Preserve identity before DAG interning. An "undef" lane has no value: each
// G_FREEZE of it makes a choice. An operation that moves lanes reads the lane,
// and its result depends on it (a "read" lane). LLVM has two readings: all
// freezes of the result have one value, or with `Every` each one has another.
// Re-freezing a frozen value reuses its choice.
struct FrozenLanes {
  bool Every = false;
  unsigned Reads = 0, Choices = 0;
  std::map<unsigned, unsigned> ReadChoices;

  void read(A &Groups, A &Args) {
    require(Groups.size() == Args.size(), "invalid freeze operands");
    for (unsigned K = 0; K < Groups.size(); ++K) {
      auto &Lanes = *Groups[K].getAsArray();
      for (auto &Lane : Lanes)
        if (arr(Lane)[0] == "undef")
          Lane = A{"read", Reads++, arr(Lane)[1]};
      Args[K] = Lanes.front();
    }
  }

  A lower(StringRef Op, IntegerShape Result, const A &Groups) {
    A Values;
    if (Op == "G_IMPLICIT_DEF") {
      require(Groups.empty(), "unexpected undef operand");
      for (unsigned I = 0; I < Result.Count; ++I)
        Values.push_back(A{"undef", Result.Width});
      return Values;
    }
    require(Groups.size() == 1 && arr(Groups[0]).size() == Result.Count,
            "invalid freeze lane count");
    for (const auto &Item : arr(Groups[0])) {
      const auto &Lane = arr(Item);
      if (Op == "G_TRUNC") {
        if (Lane[0] != "frozen")
          unsupportedRewrite("expected truncation of a frozen value");
        require(Result.Width < integer(Lane[4]), "invalid frozen truncation");
        Values.push_back(A{"frozen", Lane[1], Lane[2], Lane[3], Result.Width});
      } else if (Lane[0] == "frozen") {
        require(Lane[4] == Result.Width, "inconsistent freeze width");
        Values.push_back(Item);
      } else {
        bool Read = Lane[0] == "read", Undef = Lane[0] == "undef";
        if (Lane[0] != "in" && !Read && !Undef)
          unsupportedRewrite("expected a live-in or implicit definition");
        require(Lane.back() == Result.Width, "invalid freeze width");
        unsigned Choice = Choices;
        if (Read && !Every)
          Choice =
              ReadChoices.try_emplace(integer(Lane[1]), Choices).first->second;
        if (Choice == Choices)
          ++Choices;
        Values.push_back(A{"frozen", Read || Undef ? V(nullptr) : Lane[1],
                           Choice, Result.Width, Result.Width});
      }
    }
    return Values;
  }
};
} // namespace

// Standalone MIR lacks the machine mode. For an unflagged median the
// signaling NaN case is immaterial only if the source observation is
// already poison there. Follow strict min/max and nnan checks only.
static bool checksNaN(const A &Nodes, const A &Source, const V &Input) {
  if (Source.size() != 1 || arr(Input)[0] != "in")
    return false;
  const V *Ref = &Source.front();
  while (arr(*Ref)[0] == "n") {
    const auto &Node = arr(Nodes[integer(arr(*Ref)[1])]);
    const auto &Args = arr(Node[2]);
    if (Node[0] == "require") {
      const auto &Test = arr(Args[0]);
      if (Test[0] != "n")
        return false;
      const auto &Pred = arr(Nodes[integer(Test[1])]);
      if (Pred[0] == "G_IS_FPCLASS:1020" && arr(Pred[2])[0] == Input)
        return true;
      Ref = &Args[1];
    } else if (Node[0] == "G_SMIN" || Node[0] == "G_SMAX") {
      Ref = &Args[arr(Args[0])[0] == "lit"];
    } else {
      return false;
    }
  }
  return false;
}

// RISC-V uses untyped LLTs. Check the original integer spelling before
// comparing with MIRParser's normalized type.
static std::string integerLLT(StringRef Type) {
  auto Element =
      scalableFactor(Type) ? Type.rsplit(" x ").second.drop_back() : Type;
  if (!Element.starts_with("s") && !Element.starts_with("i"))
    unsupportedRewrite("expected integer insert operands");
  return (Type.take_front(Element.data() - Type.data()) + "s" +
          Element.drop_front() + (Element == Type ? "" : ">"))
      .str();
}

// Keep the tested constant and predicate together. A different true value,
// a broadcast predicate or a rearranged input would require another theorem.
static A lowerFPSelect(const O &MI, const A &Groups, IntegerShape Result) {
  auto Op = str(MI, "opcode");
  unsigned Flags = num(MI, "flags");
  const auto &Operands = array(MI, "operands");
  bool Select = Op == "G_SELECT";
  bool Compare = Op == "G_FCMP";
  if (Flags && !(Select && Flags == MachineInstr::FmNsz))
    unsupportedRewrite("unsupported binary32 flags");
  if (Op == "G_CONSTANT") {
    require(Result.Count == 1 && Result.Width == 32 && Operands.size() == 2 &&
                num(obj(Operands[1]), "width") == 32,
            "expected binary32 constant");
    return A{APInt(32, str(obj(Operands[1]), "bits"), 16).getZExtValue()};
  }
  A Lanes;
  if (Op == "G_BUILD_VECTOR") {
    require(Result.Width == 32 && Groups.size() == Result.Count,
            "expected constant vector");
    for (const auto &Group : Groups) {
      require(arr(Group).size() == 1, "expected scalar element");
      Lanes.push_back(integer(arr(Group).front()));
    }
    return Lanes;
  }
  if (!Select && !Compare && Op != "G_FMAXIMUM")
    unsupportedRewrite("unsupported binary32 instruction " + Op);
  require(Result.Width == (Compare ? 1u : 32u) &&
              Groups.size() == (Select ? 3u : 2u) &&
              Operands.size() == (Op == "G_FMAXIMUM" ? 3u : 4u) &&
              llvm::all_of(Groups,
                           [&](const V &Group) {
                             return arr(Group).size() == Result.Count;
                           }),
          "invalid binary32 operands");
  for (unsigned I = 0; I < Result.Count; ++I) {
    const auto &Input = arr(Groups[Select ? 2 : 0])[I];
    require(Input == V(A{"in", I, 32}), "expected corresponding input lane");
    unsigned Bits = integer(arr(Groups[1])[I]);
    if (Compare) {
      unsigned Mask = num(obj(Operands[1]), "predicate");
      require(Mask < 16, "invalid floating predicate");
      Lanes.push_back(A{"cmp", Bits, Mask});
    } else if (Select) {
      const auto &Test = arr(arr(Groups[0])[I]);
      require(Test.size() == 3 && Test[0] == "cmp" && Test[1] == Bits,
              "select must use the compared constant");
      Lanes.push_back(A{Bits, Test[2], bool(Flags)});
    } else {
      Lanes.push_back(A{Bits});
    }
  }
  return Lanes;
}

// Name the instruction, its types and its line. An operand in the user's
// line does not show the type if another line declares it.
static SourcePlace instructionPlace(const O &MI, const RewriteSide &Side,
                                    const SourceMap &Map) {
  std::string Defs, Uses, Name;
  unsigned Results = 0, Line = 0;
  for (const auto &Item : array(MI, "operands")) {
    const auto &MO = obj(Item);
    if (auto Intrinsic = MO.getString("intrinsic"))
      Name = (" @" + *Intrinsic).str();
    auto Reg = MO.getString("register");
    if (!Reg || !Side.Types.count(*Reg))
      continue;
    bool Def = flag(MO, "def");
    if (Def && !Results++)
      Line = Side.line(*Reg);
    auto &Types = Def ? Defs : Uses;
    Types += ((Types.empty() ? "" : ", ") + Side.Types.at(*Reg)).str();
  }
  std::string Text = Name;
  if (!Uses.empty())
    Text += (StringRef(Uses).contains(", ") ? " with operand types "
                                            : " with operand type ") +
            Uses + " and";
  else
    Text += " with";
  Text += (Results > 1 ? " result types " : " result type ") + Defs +
          Map.at(Line, /*Quote=*/false);
  return {std::move(Text), str(MI, "opcode")};
}

static A lowerRewrite(const O &Function, const RewriteSide &Side,
                      ArrayRef<StringRef> Inputs, bool GFX1100, A &Nodes,
                      RewritePointers &Pointers, bool Frozen, bool BFloatResult,
                      const A &Source, bool Insert, bool FPSelect,
                      const SourceMap &Map, std::vector<SourcePlace> &Places,
                      bool Every = false) {
  FrozenLanes LanesByChoice;
  LanesByChoice.Every = Every;
  unsigned MaxWidth = Frozen ? 1024 : 256;
  const auto &Regs = object(Function, "registers");
  std::map<StringRef, A> Values;
  std::set<StringRef> MaskExtensions, NumericBounds;
  SourcePlace Place;
  unsigned Input = 0;
  for (const auto &[I, Item] : llvm::enumerate(array(Function, "body"))) {
    const auto &MI = obj(Item);
    const auto &Defs = array(MI, "defs");
    auto Op = str(MI, "opcode");
    // All operations since the last iteration belong to its instruction.
    Places.resize(Nodes.size(), Place);
    Place = instructionPlace(MI, Side, Map);
    if (I < Inputs.size())
      Place.Opcode.clear();
    Place.use();
    // LLVM accepts the immediate, but one DAG lane has no value for vscale.
    if (Op == "G_VSCALE" || Op == "G_STEP_VECTOR")
      unsupportedRewrite("unsupported rewrite operation " + Op);
    bool LaneRead = GFX1100 && Op == "G_INTRINSIC_CONVERGENT";
    require(!Defs.empty() && !flag(MI, "load") && !flag(MI, "store") &&
                !flag(MI, "sideEffects") &&
                flag(MI, "convergent") == LaneRead && !flag(MI, "bundlePred") &&
                !flag(MI, "bundleSucc"),
            "unsupported rewrite effect " + Op);
    A Widths, Args, Groups;
    auto Result =
        rewriteShape(Side.Types.at(*Defs.front().getAsString()), MaxWidth);
    SmallVector<StringRef> ArgTypes;
    bool UsesMaskExtension = false;
    bool HasPointerResult = false;
    bool Buffer = false;
    bool WordResults = true;
    for (const auto &Def : Defs) {
      StringRef Name = *Def.getAsString();
      auto It = Side.Types.find(Name);
      auto Type = object(Regs, Name).getString("type");
      require(It != Side.Types.end() && (Insert ? Type == integerLLT(It->second)
                                                : Type == It->second),
              "rewrite definition type mismatch " + Name);
      HasPointerResult |= isPointer(It->second);
      Buffer |= It->second == "p8";
      WordResults &= It->second == "i64" || It->second == "s64";
      auto Shape = rewriteShape(It->second, MaxWidth);
      require(Shape.Count == Result.Count, "inconsistent definition lanes");
      Widths.push_back(Shape.Width);
    }
    const auto &Operands = array(MI, "operands");
    bool Slide = Insert && (Op == "G_INTRINSIC" || Op == "G_VSLIDEUP_VL");
    bool HasImmediate = Slide || Op == "G_IS_FPCLASS" || Op == "G_EXTRACT" ||
                        Op == "G_INSERT" || Op == "G_EXTRACT_SUBVECTOR" ||
                        Op == "G_INSERT_SUBVECTOR";
    for (const auto &Operand : Operands) {
      const auto &MO = obj(Operand);
      if (auto Name = MO.getString("register")) {
        require(!flag(MO, "implicit") && !flag(MO, "undef") &&
                    !num(MO, "sub") && !flag(MO, "internal") &&
                    !MO.get("tiedTo"),
                "unsupported register operand");
        if (!flag(MO, "def")) {
          require(Values.count(*Name), "unbound rewrite operand " + *Name);
          if (MaskExtensions.count(*Name)) {
            if (Op != "G_OR" || !Args.empty() || num(MI, "flags"))
              unsupportedRewrite("observable G_ANYEXT");
            UsesMaskExtension = true;
          }
          ArgTypes.push_back(Side.Types.at(*Name));
          Groups.push_back(A(Values.at(*Name)));
          Args.push_back(Values.at(*Name).front());
        }
      } else {
        require((Op == "G_SHUFFLE_VECTOR" && MO.getArray("shuffleMask") &&
                 num(MO, "operand") == 3 && !num(MO, "targetFlags")) ||
                    ((Op == "G_INTRINSIC" || LaneRead) &&
                     MO.getString("intrinsic") &&
                     MO.getInteger("intrinsicID") && !num(MO, "targetFlags") &&
                     num(MO, "operand") == 1) ||
                    (Op == "G_CONSTANT" && MO.getString("bits")) ||
                    (Op == "G_ICMP" && MO.getString("integerPredicate")) ||
                    (Op == "G_FCMP" && MO.getInteger("predicate")) ||
                    ((Op == "G_SEXT_INREG" || isAssertion(Op) || HasImmediate ||
                      isFixedDivision(Op)) &&
                     MO.getString("imm")),
                "unsupported rewrite operand " + Op);
      }
    }
    V Ref(nullptr);
    if (I < Inputs.size()) {
      require(Op == "G_IMPLICIT_DEF" && Defs.size() == 1 &&
                  Defs[0] == Inputs[I],
              "missing rewrite input");
      A Lanes;
      for (unsigned K = 0; K < Result.Count; ++K)
        Lanes.push_back(A{"in", Input++, Widths[0]});
      Values.emplace(Inputs[I], std::move(Lanes));
      continue;
    }
    if (FPSelect) {
      require(Defs.size() == 1, "expected one binary32 definition");
      Values.emplace(*Defs.front().getAsString(),
                     lowerFPSelect(MI, Groups, Result));
      continue;
    }
    // Preserve the conversion format until both roots are checked. Other
    // uses of bfloat are restricted to raw payload transfers.
    auto BFloat = [](StringRef Type) {
      return Type == "bf16" || Type.ends_with(" x bf16>");
    };
    auto Out = Side.Types.at(*Defs.front().getAsString());
    if (Insert && Op != "G_CONSTANT") {
      // Keep cross-lane operations intact. The closed theorem checks all
      // operand slots and scalable factors, including the word bitcasts.
      if (num(MI, "flags") || (Defs.size() != 1 && Op != "G_UNMERGE_VALUES") ||
          (Defs.size() > 1 && llvm::any_of(Defs, [&](const V &Def) {
             return Side.Types.at(*Def.getAsString()) != Out;
           })))
        unsupportedRewrite("invalid insert flags or results");
      auto Code = Op;
      if (Op == "G_ICMP")
        Code = scalarOp(MI);
      if (Slide) {
        bool Down = Op == "G_INTRINSIC";
        if (Operands.size() != (Down ? 8u : 7u) ||
            obj(Operands.back()).getString("imm") != (Down ? "0" : "2") ||
            num(obj(Operands.back()), "targetFlags") ||
            (Down && obj(Operands[1]).getInteger("intrinsicID") !=
                         Intrinsic::riscv_vslide1down_mask))
          unsupportedRewrite("invalid slide intrinsic or policy");
        if (Down)
          Code = "G_VSLIDE1DOWN_VL";
      }
      if (auto N = scalableFactor(Out))
        Code += ":nxv" + utostr(N);
      for (auto [Slot, Def] : llvm::enumerate(Defs))
        require(
            Values.emplace(*Def.getAsString(), A{V(A{"n", Nodes.size(), Slot})})
                .second,
            "duplicate insert definition");
      Nodes.push_back(A{Code, std::move(Widths), std::move(Args)});
      continue;
    }
    if (scalableFactor(Out) || llvm::any_of(ArgTypes, scalableFactor)) {
      // A scalar select condition is shared. No instruction may read
      // another lane or collapse a vector to a scalar.
      if (!scalableFactor(Out) || Defs.size() != 1)
        unsupportedRewrite("non-pointwise scalable result");
      if (Op == "G_SPLAT_VECTOR") {
        require(!num(MI, "flags") && ArgTypes.size() == 1 &&
                    !scalableFactor(ArgTypes[0]) &&
                    isPointer(Out) == isPointer(ArgTypes[0]),
                "invalid scalable splat");
        unsigned W = rewriteShape(ArgTypes[0]).Width;
        require(W >= Result.Width, "narrow splat operand");
        auto Lane = W == Result.Width
                        ? Args[0]
                        : appendScalar(Nodes, "G_TRUNC", Widths, Args);
        Values.emplace(*Defs.front().getAsString(), A{Lane});
        continue;
      }
      for (auto [K, Type] : llvm::enumerate(ArgTypes))
        if (!scalableFactor(Type) && !(K == 0 && Op == "G_SELECT"))
          unsupportedRewrite("non-pointwise scalable operand");
      static const std::set<StringRef> Pointwise{
          "COPY",         "G_CONSTANT_FOLD_BARRIER",
          "G_BITCAST",    "G_PTR_ADD",
          "G_PTRMASK",    "G_PTRTOINT",
          "G_INTTOPTR",   "G_ADD",
          "G_SUB",        "G_MUL",
          "G_AND",        "G_OR",
          "G_XOR",        "G_LSHR",
          "G_ASHR",       "G_SHL",
          "G_FSHL",       "G_FSHR",
          "G_ROTL",       "G_ROTR",
          "G_SEXT",       "G_ZEXT",
          "G_TRUNC",      "G_SEXT_INREG",
          "G_SELECT",     "G_ICMP",
          "G_IS_FPCLASS", "G_ABS",
          "G_SMIN",       "G_SMAX",
          "G_UMIN",       "G_UMAX",
          "G_BSWAP",      "G_BITREVERSE",
          "G_CTPOP",      "G_CTLZ",
          "G_CTTZ",       "G_UADDSAT",
          "G_USUBSAT",    "G_SADDSAT",
          "G_SSUBSAT",    "G_SMULH",
          "G_UMULH"};
      if (!Pointwise.count(Op))
        unsupportedRewrite("non-pointwise or unmodeled scalable operation");
    }
    if (BFloatResult && Defs.size() == 1 && ArgTypes.size() == 1 &&
        !num(MI, "flags") &&
        ((Op == "G_FPEXT" && ArgTypes[0] == "bf16" && Out == "f32") ||
         (Op == "G_FPTRUNC" && ArgTypes[0] == "f32" && Out == "bf16") ||
         ((Op == "G_SITOFP" || Op == "G_UITOFP") && Out == "bf16" &&
          (ArgTypes[0] == "i32" || ArgTypes[0] == "i64")))) {
      Ref = appendScalar(Nodes, Op + ":bf16", Widths, Args);
      require(Values.emplace(*Defs.front().getAsString(), A{Ref}).second,
              "duplicate definition");
      continue;
    }
    if (Op != "G_BITCAST" && Op != "G_UNMERGE_VALUES" && Op != "COPY" &&
        (llvm::any_of(ArgTypes, BFloat) ||
         llvm::any_of(Defs, [&](const V &Def) {
           return BFloat(Side.Types.at(*Def.getAsString()));
         })))
      unsupportedRewrite("unsupported bfloat operation");
    if (Frozen) {
      if (num(MI, "flags"))
        unsupportedRewrite("flags in freeze region");
      if (Op == "G_FREEZE" || Op == "G_IMPLICIT_DEF" || Op == "G_TRUNC") {
        require(Defs.size() == 1, "invalid frozen definition");
        Values.emplace(*Defs.front().getAsString(),
                       LanesByChoice.lower(Op, Result, Groups));
        continue;
      }
      // Permit only lane routing and materialized constant indices.
      if (Op != "COPY" && Op != "G_BUILD_VECTOR" && Op != "G_SPLAT_VECTOR" &&
          Op != "G_UNMERGE_VALUES" && Op != "G_CONCAT_VECTORS" &&
          Op != "G_SHUFFLE_VECTOR" && Op != "G_EXTRACT_VECTOR_ELT" &&
          Op != "G_INSERT_VECTOR_ELT" && Op != "G_CONSTANT" &&
          !(Op == "G_ZEXT" && Args.size() == 1 && arr(Args[0])[0] == "lit"))
        unsupportedRewrite("unsupported operation in freeze region");
      // A COPY does not read the value.
      if (Op != "COPY")
        LanesByChoice.read(Groups, Args);
    }
    if (UsesMaskExtension &&
        (Args.size() != 2 || Args[1] != V(A{"lit", 64, "ffff000000000000"})))
      unsupportedRewrite("observable G_ANYEXT");
    Buffer |= llvm::is_contained(ArgTypes, "p8");
    if (Buffer)
      require(Result.Count == 1 && llvm::all_of(Groups,
                                                [](const V &Group) {
                                                  return arr(Group).size() == 1;
                                                }),
              "unsupported buffer vector");
    if (!Buffer && (HasPointerResult || llvm::any_of(ArgTypes, isPointer) ||
                    Op == "G_PTR_ADD" || Op == "G_PTRMASK" ||
                    Op == "G_INTTOPTR" || Op == "G_PTRTOINT")) {
      require(Defs.size() == 1, "invalid pointer result count");
      checkPointerTypes(Op, Out, ArgTypes);
      if (Op == "G_PTR_ADD" || Op == "G_PTRMASK" || Op == "G_INTTOPTR" ||
          Op == "G_PTRTOINT") {
        A Lanes;
        for (const auto &Group : Groups)
          require(arr(Group).size() == Result.Count, "pointer lane count");
        unsigned W = rewriteShape(ArgTypes[0]).Width;
        for (unsigned K = 0; K < Result.Count; ++K) {
          const auto &Base = arr(Groups[0])[K];
          if (Groups.size() == 2)
            Lanes.push_back(Pointers.address(Nodes, Base, arr(Groups[1])[K],
                                             Op == "G_PTRMASK",
                                             num(MI, "flags")));
          else {
            require(!num(MI, "flags"), "invalid pointer cast flags");
            Lanes.push_back(
                W == Result.Width
                    ? Base
                    : appendScalar(Nodes,
                                   W < Result.Width ? "G_ZEXT" : "G_TRUNC",
                                   Widths, A{Base}));
          }
        }
        require(Values.emplace(*Defs.front().getAsString(), std::move(Lanes))
                    .second,
                "duplicate definition");
        continue;
      }
    }
    if (isFixedDivision(Op)) {
      unsigned Scale;
      if (num(MI, "flags") || Result.Count != 1 || Defs.size() != 1 ||
          Operands.size() != 4 || ArgTypes.size() != 2 || ArgTypes[0] != Out ||
          ArgTypes[1] != Out || !obj(Operands[3]).getString("imm") ||
          num(obj(Operands[3]), "targetFlags") ||
          str(obj(Operands[3]), "imm").empty() ||
          StringRef(str(obj(Operands[3]), "imm")).getAsInteger(10, Scale) ||
          Scale > Result.Width - unsigned(StringRef(Op).starts_with("G_S")))
        unsupportedRewrite("invalid fixed-point division");
      Args.push_back(A{"lit", 32, hexBits(APInt(32, Scale))});
    }
    if (Op == "G_FABS" || Op == "G_FNEG") {
      unsigned Flags = num(MI, "flags");
      if (Flags & ~(MachineInstr::FmNoNans | MachineInstr::FmNoInfs))
        unsupportedRewrite("unsupported floating sign flags");
      require(Defs.size() == 1 && Groups.size() == 1 &&
                  arr(Groups[0]).size() == Result.Count &&
                  rewriteShape(ArgTypes[0]).Width == Result.Width &&
                  (Result.Width == 32 || Result.Width == 64 ||
                   (Result.Width == 16 &&
                    (Out == "f16" || Out.ends_with(" x f16>")) &&
                    ArgTypes[0] == Out)),
              "invalid floating sign type");
      auto Code = Op + (Flags & MachineInstr::FmNoNans ? "!nnan" : "");
      A Lanes;
      for (const auto &Lane : arr(Groups[0])) {
        auto Value = appendScalar(Nodes, Code, Widths, A{Lane});
        // Both sign operations preserve infinity. Keep this promise local
        // to the result, including when the same input has other uses.
        if (Flags & MachineInstr::FmNoInfs) {
          auto FiniteOrNaN =
              appendScalar(Nodes, "G_IS_FPCLASS:507", A{1}, A{Lane});
          Value = appendScalar(Nodes, "require", Widths, A{FiniteOrNaN, Value});
        }
        Lanes.push_back(std::move(Value));
      }
      Values.emplace(*Defs.front().getAsString(), std::move(Lanes));
      continue;
    }
    if (Result.Count > 1 || llvm::any_of(Groups, [](const V &Group) {
          return arr(Group).size() > 1;
        })) {
      if (Op == "G_BITCAST")
        require(ArgTypes.size() == 1 &&
                    ArgTypes[0] != Side.Types.at(*Defs.front().getAsString()),
                "bitcast must change the type");
      if (Op == "G_UNMERGE_VALUES") {
        require(!num(MI, "flags") && Groups.size() == 1 && Defs.size() >= 2,
                "invalid vector unmerge");
        auto Src = rewriteShape(ArgTypes[0], MaxWidth);
        require(Src.Count > 1 &&
                    Src.Count * Src.Width ==
                        Defs.size() * Result.Count * Result.Width &&
                    (Result.Count == 1 || Src.Width == Result.Width),
                "invalid vector unmerge shape");
        if (Src.Width % Result.Width && Result.Width % Src.Width)
          unsupportedRewrite("unaligned vector unmerge");
        auto Parts =
            regroupLanes(Nodes, arr(Groups[0]), Src.Width, Result.Width);
        unsigned K = 0;
        for (auto [I, Def] : llvm::enumerate(Defs)) {
          require(Widths[I] == Widths[0], "unmerge element width");
          A Lanes;
          for (unsigned J = 0; J < Result.Count; ++J)
            Lanes.push_back(Parts[K++]);
          Values.emplace(*Def.getAsString(), std::move(Lanes));
        }
        continue;
      }
      auto Lanes =
          lowerVector(MI, Result, Widths, Groups, ArgTypes, Nodes, MaxWidth);
      for (auto [Slot, Def] : llvm::enumerate(Defs)) {
        if (Slot)
          for (auto &Lane : Lanes)
            (*Lane.getAsArray())[2] = Slot;
        require(Values.emplace(*Def.getAsString(), Lanes).second,
                "duplicate definition");
      }
      continue;
    }
    if (Buffer) {
      require(!num(MI, "flags") && (Op != "G_UNMERGE_VALUES" || WordResults),
              "invalid buffer result or flags");
      Ref = lowerBuffer(Op, Out, ArgTypes, Widths, Args, Nodes);
    } else if (Op == "G_IMPLICIT_DEF" && !GFX1100) {
      if (num(MI, "flags") || Defs.size() != 1 || !Args.empty())
        unsupportedRewrite("invalid implicit definition");
      Ref = appendScalar(Nodes, Op, Widths, Args);
    } else if (Op == "G_ANYEXT" && !GFX1100) {
      // Keep the choice visible until a quantified theorem matches both
      // complete roots. Never pass this node to the deterministic decoder.
      if (num(MI, "flags") || Defs.size() != 1 || ArgTypes.size() != 1 ||
          rewriteWidth(ArgTypes.front()) >= Result.Width)
        unsupportedRewrite("invalid G_ANYEXT");
      Ref = appendScalar(Nodes, Op, Widths, Args);
    } else if (Op == "G_ANYEXT") {
      // GMIR.paddedMask allows a zero fill only if every use overwrites
      // the upper 16 bits. A return is an independent observable use.
      StringRef Name = *Defs.front().getAsString();
      if (!GFX1100 || num(MI, "flags") || Defs.size() != 1 ||
          (Out != "i64" && Out != "s64") || ArgTypes.size() != 1 ||
          (ArgTypes[0] != "i48" && ArgTypes[0] != "s48") ||
          llvm::is_contained(Side.Returns, Name))
        unsupportedRewrite("observable G_ANYEXT");
      MaskExtensions.insert(Name);
      Ref = appendScalar(Nodes, "G_ZEXT", Widths, Args);
    } else if (Op == "G_ZEXT" && !num(MI, "flags") && Args.size() == 1 &&
               arr(Args[0])[0] == "lit") {
      const auto &Lit = arr(Args[0]);
      APInt Bits(integer(Lit[1]), *Lit[2].getAsString(), 16);
      require(Bits.getBitWidth() < Result.Width, "invalid constant extension");
      Ref = A{"lit", Result.Width, hexBits(Bits.zext(Result.Width))};
    } else if (Op == "G_CONSTANT") {
      require(!num(MI, "flags") && Operands.size() == 2 &&
                  num(obj(Operands[1]), "width") == integer(Widths[0]),
              "invalid rewrite constant");
      Ref = A{"lit", Widths[0],
              hexBits(APInt(integer(Widths[0]), str(obj(Operands[1]), "bits"),
                            16))};
    } else if (LaneRead || Op == "G_AMDGPU_READANYLANE") {
      if (!GFX1100 || Defs.size() != 1 || num(MI, "flags") || Out != "i32" ||
          ArgTypes.size() != 1 || ArgTypes.front() != "i32" ||
          Operands.size() != (LaneRead ? 3 : 2))
        unsupportedRewrite("invalid lane read");
      if (LaneRead && (obj(Operands[1]).getInteger("intrinsicID") !=
                           Intrinsic::amdgcn_readfirstlane ||
                       obj(Operands[1]).getString("intrinsic") !=
                           "llvm.amdgcn.readfirstlane"))
        unsupportedRewrite("unsupported convergent intrinsic");
      Ref = appendScalar(
          Nodes,
          LaneRead ? "G_INTRINSIC_CONVERGENT:llvm.amdgcn.readfirstlane" : Op,
          Widths, Args);
    } else if (Op == "G_INTRINSIC" && scalarOp(MI) == "G_ORC_B") {
      require(
          !GFX1100 && Defs.size() == 1 && Args.size() == 1 &&
              (Out == "i32" || Out == "s32" || Out == "i64" || Out == "s64") &&
              (ArgTypes.front().starts_with("i") ||
               ArgTypes.front().starts_with("s")) &&
              ArgTypes.front().drop_front() == Out.drop_front(),
          "invalid ORC.B type or target");
      Ref = appendScalar(Nodes, "G_ORC_B", Widths, Args);
    } else if (Op == "G_INTRINSIC") {
      require(GFX1100, "missing target declaration for intrinsic");
      require(Defs.size() == 1 && !num(MI, "flags") &&
                  Operands.size() == Args.size() + 2,
              "invalid intrinsic operands or flags");
      // MIRParser resolves the intrinsic ID. The hook records LLVM's base
      // name for that ID. AMDGCN.decode checks the overload and signature.
      auto Name = str(obj(Operands[1]), "intrinsic");
      if ((Name == "llvm.amdgcn.cvt.pk.fp8.f32" ||
           Name == "llvm.amdgcn.cvt.pk.bf8.f32") &&
          (Out != "i32" ||
           ArgTypes != ArrayRef<StringRef>({"f32", "f32", "i32", "i32"})))
        unsupportedRewrite("invalid packed conversion signature");
      if (!ArgTypes.empty() && rewriteWidth(ArgTypes.front()) == 16)
        require(ArgTypes.front() == "f16", "ambiguous intrinsic format");
      Ref = appendScalar(
          Nodes, "G_INTRINSIC:amdgcn-amd-amdhsa:gfx1100:ieee-preserve:" + Name,
          Widths, Args);
    } else if (Op == "G_BITCAST" || Op == "COPY" ||
               Op == "G_CONSTANT_FOLD_BARRIER") {
      auto ResultType = Side.Types.at(*Defs.front().getAsString());
      require(!num(MI, "flags") && Defs.size() == 1 && Args.size() == 1 &&
                  rewriteShape(ArgTypes[0], MaxWidth).Width ==
                      integer(Widths[0]) &&
                  ((Op == "G_BITCAST") == (ArgTypes[0] != ResultType)),
              "invalid scalar copy or bitcast");
      Ref = Args[0];
    } else {
      auto Code = scalarOp(MI);
      unsigned Flags = num(MI, "flags");
      require(!Code.empty() && StringRef(Op).starts_with("G_") &&
                  Op != "G_IMPLICIT_DEF" && Op != "G_FREEZE",
              "unsupported standalone operation " + Op);
      // Standalone rewrites do not inherit legalization flags.
      require(Op != "G_OR" || !(num(MI, "flags") & MachineInstr::FmNoNans),
              "invalid floating-point flag on integer OR");
      if (isFPBound(Op)) {
        if (Defs.size() != 1 || !validFPBound(Op, Result.Width, Args) ||
            !Out.starts_with("f") ||
            !llvm::all_of(ArgTypes,
                          [&](StringRef Type) { return Type == Out; }))
          unsupportedRewrite("expected positive normal floating bounds");
        if (!num(MI, "flags")) {
          if (Op == "G_AMDGPU_FMED3") {
            auto Reg = str(obj(Operands[1]), "register");
            if (!NumericBounds.count(Reg) &&
                !positiveNormal(Result.Width, Args[0]) &&
                !checksNaN(Nodes, Source, Args[0]))
              unsupportedRewrite("unresolved signaling NaN mode");
          } else {
            // A previous checked bound cannot produce a defined NaN.
            for (auto [Index, Arg] : llvm::enumerate(Args)) {
              auto Reg = str(obj(Operands[Index + 1]), "register");
              if (!NumericBounds.count(Reg) &&
                  !positiveNormal(Result.Width, Arg))
                unsupportedRewrite("unresolved signaling NaN input");
            }
          }
        }
        NumericBounds.insert(*Defs.front().getAsString());
      }
      if (HasImmediate && Op != "G_IS_FPCLASS") {
        require(Operands.size() == (Op == "G_INSERT" ? 4 : 3) &&
                    obj(Operands.back()).getString("imm"),
                "invalid immediate on " + Op);
        Code += ":" + str(obj(Operands.back()), "imm");
      }
      if (Op == "G_FCMP") {
        require(Operands.size() == 4 &&
                    obj(Operands[1]).getInteger("predicate"),
                "invalid floating predicate");
        unsigned Pred = num(obj(Operands[1]), "predicate");
        // scalarOp encodes a numeric program predicate. Decode.instruction
        // requires a name and has no fast-math operand.
        if (Flags)
          unsupportedRewrite("unsupported floating comparison flags");
        Code = (Op + ":" + fpPredicateName(Pred)).str();
      }
      // A 16-bit float must name its format. In particular s16 cannot
      // distinguish IEEE half from bfloat16.
      auto CheckFormat = [](StringRef Type) {
        require(rewriteShape(Type).Width != 16 || Type == "f16" ||
                    Type.ends_with(" x f16>"),
                "ambiguous 16-bit floating-point format");
      };
      bool FP =
          StringRef(Op).starts_with("G_F") && Op != "G_FSHL" && Op != "G_FSHR";
      if (Op == "G_FLDEXP" || Op == "G_FFREXP") {
        bool Split = Op == "G_FFREXP";
        require(ArgTypes.size() == (Split ? 1 : 2) &&
                    Defs.size() == (Split ? 2 : 1),
                "invalid floating scale arity");
        CheckFormat(ArgTypes.front());
        auto Exponent =
            Split ? Side.Types.at(*Defs[1].getAsString()) : ArgTypes[1];
        require(Exponent.starts_with("i") || Exponent.starts_with("s"),
                "expected integer exponent");
      } else if (FP || Op == "G_IS_FPCLASS")
        for (auto Type : ArgTypes)
          CheckFormat(Type);
      if ((FP && !StringRef(Op).starts_with("G_FPTO") && Op != "G_FCMP") ||
          Op == "G_SITOFP" || Op == "G_UITOFP")
        CheckFormat(Side.Types.at(*Defs.front().getAsString()));
      if (Op == "G_UBFX" || Op == "G_SBFX") {
        require(Args.size() == 3, "invalid bitfield operands");
        if (arr(Args[1])[0] != "lit" || arr(Args[2])[0] != "lit")
          unsupportedRewrite("standalone bitfield requires constant bounds");
      }
      Ref = appendScalar(Nodes, Code, Widths, Args);
    }
    for (const auto &[Slot, Def] : llvm::enumerate(Defs)) {
      if (Slot)
        (*Ref.getAsArray())[2] = Slot;
      require(Values.emplace(*Def.getAsString(), A{Ref}).second,
              "duplicate definition");
    }
  }
  Places.resize(Nodes.size(), Place);
  DiagnosticPlace::clear();
  A Results;
  for (auto Name : Side.Returns) {
    require(Values.count(Name), "unbound return value " + Name);
    for (const auto &Lane : Values.at(Name))
      Results.push_back(Lane);
  }
  return Results;
}

// The scalar evaluator chooses one permitted payload. Before structural
// interning, distinguish two conversion sites from two uses of one site.
// A proof can share a target choice among several source sites, but it
// cannot make one source site follow two independent target choices.
static void bindConversionChoices(O &Binding, const A &Nodes, const A &Roots) {
  std::set<unsigned> Choices, NeverNaN;
  for (auto [I, Raw] : llvm::enumerate(Nodes)) {
    const auto &Node = arr(Raw);
    if (Node[0] == "G_SITOFP" || Node[0] == "G_UITOFP")
      NeverNaN.insert(I);
    // Even infinity has an unspecified frexp exponent.
    if (Node[0] == "G_FFREXP") {
      Choices.insert(I);
      continue;
    }
    if (Node[0] != "G_FPEXT" && Node[0] != "G_FPTRUNC")
      continue;
    const auto &Args = arr(Node[2]);
    require(Args.size() == 1, "invalid floating conversion");
    const auto &Arg = arr(Args[0]);
    bool Fixed = Arg[0] == "n" && NeverNaN.count(integer(Arg[1]));
    if (Arg[0] == "lit") {
      unsigned W = integer(Arg[1]);
      require(W == 16 || W == 32 || W == 64, "invalid floating literal");
      APInt Bits(W, *Arg[2].getAsString(), 16);
      unsigned Fraction = W == 16 ? 10 : W == 32 ? 23 : 52;
      Bits.clearSignBit();
      Fixed = Bits.ule(APInt::getBitsSet(W, Fraction, W - 1));
    }
    (Fixed ? NeverNaN : Choices).insert(I);
  }
  if (Choices.empty())
    return;

  auto Reach = [&](const V &Root) {
    SmallVector<const V *> Work{&Root};
    std::set<unsigned> Seen, Sites;
    while (!Work.empty()) {
      const auto &Ref = arr(*Work.pop_back_val());
      if (Ref[0] != "n")
        continue;
      unsigned I = integer(Ref[1]);
      if (!Seen.insert(I).second)
        continue;
      if (Choices.count(I))
        Sites.insert(I);
      for (const auto &Arg : arr(arr(Nodes[I])[2]))
        Work.push_back(&Arg);
    }
    return Sites;
  };
  std::map<unsigned, unsigned> Partners;
  A Resizes;
  std::set<std::pair<unsigned, unsigned>> Matched;
  auto Match = [&](auto &&Self, const V &Old, const V &New) -> bool {
    const auto &L = arr(Old), &R = arr(New);
    if (L[0] != "n" || R[0] != "n")
      return Old == New;
    unsigned I = integer(L[1]), J = integer(R[1]);
    const auto &Left = arr(Nodes[I]), &Right = arr(Nodes[J]);
    // Bind both projections to one target site before interning. For an
    // unspecified exponent choose the resized target bits at the source.
    if (Left[0] == "G_FFREXP") {
      bool Cast = Right[0] == "G_TRUNC" || Right[0] == "G_SEXT";
      if (Cast && (arr(Right[2]).size() != 1 || arr(Right[1]).size() != 1))
        return false;
      const auto &Ref = Cast ? arr(arr(Right[2])[0]) : R;
      if (Ref[0] != "n" || L[2] != Ref[2] || (Cast && L[2] != 1))
        return false;
      unsigned Site = integer(Ref[1]);
      const auto &Split = arr(Nodes[Site]);
      if (Split[0] != Left[0] || arr(Left[1])[0] != arr(Split[1])[0] ||
          Partners.emplace(I, Site).first->second != Site)
        return false;
      unsigned Dst = integer(arr(Left[1])[1]), Mid = integer(arr(Split[1])[1]);
      if (Cast) {
        if ((Mid != 16 && Mid != 32) || integer(arr(Right[1])[0]) != Dst ||
            (Right[0] == "G_TRUNC" ? Dst >= Mid : Dst <= Mid))
          return false;
        Resizes.push_back(A{arr(Left[1])[0], Mid, Dst});
      } else if (L[2] == 1 && Mid != Dst)
        return false;
      return !Matched.emplace(I, Site).second ||
             Self(Self, arr(Left[2])[0], arr(Split[2])[0]);
    }
    if (L[2] != R[2])
      return false;
    if (!Matched.emplace(I, J).second)
      return true;
    if (Left[0] != Right[0] || Left[1] != Right[1] ||
        arr(Left[2]).size() != arr(Right[2]).size())
      return false;
    if (Choices.count(I) && Partners.emplace(I, J).first->second != J)
      return false;
    for (auto [X, Y] : llvm::zip_equal(arr(Left[2]), arr(Right[2])))
      if (!Self(Self, X, Y))
        return false;
    return true;
  };

  bool Covered = true;
  std::set<unsigned> FixedOutputs;
  A Operands, Groups, Finite;
  std::map<unsigned, unsigned> Indices;
  for (const auto &Pair : Roots) {
    const auto &Old = arr(Pair)[0], &New = arr(Pair)[1];
    auto Source = Reach(Old);
    if (Reach(New).empty())
      FixedOutputs.insert(Source.begin(), Source.end());
    else
      Covered &= Match(Match, Old, New);
    // A discrepancy refutes a slot only if every source conversion that
    // reaches it is deterministic on the concrete witness.
    A Group;
    for (unsigned I : Source) {
      auto [It, Fresh] = Indices.emplace(I, Operands.size());
      if (Fresh) {
        const auto &Arg = arr(arr(Nodes[I])[2])[0];
        if (arr(Nodes[I])[0] == "G_FFREXP")
          Finite.push_back(Operands.size());
        Operands.push_back(A{Arg, Arg});
      }
      Group.push_back(It->second);
    }
    Groups.push_back(std::move(Group));
  }
  if (!Covered ||
      llvm::any_of(FixedOutputs, [&](unsigned I) { return Partners.count(I); }))
    Binding["unmatchedNaN"] = true;
  if (!Resizes.empty())
    Binding["frexpResizes"] = std::move(Resizes);
  if (!Finite.empty())
    Binding["finiteOperands"] = std::move(Finite);
  if (Operands.empty())
    return;
  const auto &Dag = object(Binding, "dag");
  auto Checked = Canonical{Nodes}.dag(array(Dag, "inputs"), Operands);
  (*Checked.getAsObject())["guard"] = field(Dag, "guard");
  Binding["conversionOperands"] = std::move(Checked);
  Binding["conversionGroups"] = std::move(Groups);
}

// Freeze.Valid quantifies over all target choices before selecting one
// source assignment for the entire tuple. A conflict needs at most two slots.
static O frozenRule(const A &Widths, const A &Roots) {
  unsigned Width = 0, Low = 0;
  A Outputs, Mapping, Conflict;
  for (const auto &Root : Roots) {
    DiagnosticPlace::set(
        (" in result lane " + Twine(Outputs.size() + 1)).str());
    A Pair;
    for (const auto &Item : arr(Root)) {
      const auto &Lane = arr(Item);
      if (Lane[0] != "frozen")
        unsupportedRewrite("expected frozen live-outs");
      if (Width && (Lane[3] != Width || Lane[4] != Low))
        unsupportedRewrite("mixed frozen lane widths");
      Width = integer(Lane[3]);
      Low = integer(Lane[4]);
      Pair.push_back(A{Lane[1], Lane[2]});
    }
    const auto &Source = arr(Pair[0]);
    const auto &Target = arr(Pair[1]);
    unsigned Choice = integer(Source[1]);
    if (Choice >= 64)
      unsupportedRewrite("too many source choices: the maximum is 64");
    while (Mapping.size() <= Choice)
      Mapping.push_back(nullptr);
    auto &Slot = Mapping[Choice];
    if (Conflict.empty()) {
      if (Source[0] != V(nullptr) && Source[0] != Target[0])
        Conflict.push_back(Outputs.size());
      else if (Slot != V(nullptr) && arr(Outputs[integer(Slot)])[1] != Pair[1])
        Conflict = A{Slot, Outputs.size()};
    }
    Slot = Outputs.size();
    Outputs.push_back(std::move(Pair));
  }
  DiagnosticPlace::clear();
  require(Width, "missing frozen output");
  O Dag{{"freeze", Width},
        {"inputs", A(Widths)},
        {"outputs", std::move(Outputs)},
        {"guard", A{"true"}}};
  if (Width != Low) {
    if (!Conflict.empty())
      unsupportedRewrite("unmatched projected freeze choices");
    Dag["low"] = Low;
  }
  if (Conflict.empty()) {
    for (auto &Slot : Mapping)
      if (Slot == V(nullptr))
        Slot = 0;
    Dag["choices"] = std::move(Mapping);
  } else {
    Dag["conflict"] = std::move(Conflict);
  }
  return Dag;
}

// Copies and the return only make the physical interface.
static std::string opcodes(const O &Facts) {
  SmallVector<std::string> Names;
  for (const auto &Item : array(Facts, "mi")) {
    auto Op = str(obj(Item), "mnemonic");
    if (Op != "COPY" && Op != "RET_ReallyLR" && !llvm::is_contained(Names, Op))
      Names.push_back(std::move(Op));
  }
  return Names.empty() ? "only copies" : join(Names, ", ");
}

// The standalone form supplies two MIR bodies. Use the same LLVM facts as
// pass capture, including the physical register reads and intrinsic ID.
static O importAArch64(const Options &Opt, StringRef Text, bool Reverse,
                       const SourceMap *Map = nullptr) {
  SmallVector<StringRef> Lines;
  // Only the user's text has lines that a diagnostic can name.
  unsigned Number = Text.take_while(llvm::isSpace).count('\n') + 1;
  auto At = [&](unsigned Line) {
    DiagnosticPlace::set(Map ? Map->at(Line) : std::string());
  };
  Text.trim().split(Lines, '\n');
  bool Banks = Lines.front().trim() == "banks aarch64";
  require(Banks || Lines.front().trim() == "interleave aarch64",
          "expected AArch64");
  SmallVector<StringRef> Bodies[2];
  unsigned Starts[2] = {Number, Number};
  unsigned Side = 0;
  bool ExplicitLive = false;
  for (auto Line : ArrayRef(Lines).drop_front()) {
    Line = Line.trim();
    ++Number;
    if (Line == "=>") {
      At(Number);
      require(!Side, "expected two MIR bodies, found a second =>");
      Starts[++Side] = Number;
    } else if (!Line.empty()) {
      if (Bodies[Side].empty())
        Starts[Side] = Number;
      ExplicitLive |= Line.starts_with("liveins:");
      Bodies[Side].push_back(Line);
    }
  }
  // Pass dumps refer to an IR argument and the unnamed entry block.
  // Declare the same argument on both sides so LLVM resolves the MMO
  // against it and rejects a different pointer name.
  StringRef Pointer = "ptr";
  if (Text.contains(" into %ir.")) {
    Pointer = Text.split(" into %ir.").second.take_while([](char C) {
      return isAlnum(C) || C == '_' || C == '.';
    });
    require(!Pointer.empty() && !isDigit(Pointer.front()),
            "invalid IR argument");
  }
  DiagnosticPlace::clear();
  std::string YAML = "--- |\n";
  for (unsigned I : {0u, 1u})
    YAML += ("  define void @side" + utostr(I) + "(ptr %" + Pointer +
             ") { ret void }\n")
                .str();
  YAML += "...\n";
  for (auto [I, Body] : llvm::enumerate(Bodies)) {
    At(Starts[I]);
    require(!Body.empty() && Body.front().starts_with("bb."),
            StringRef("expected MIR block bb.N in the ") +
                (I ? "target" : "source"));
    YAML += "---\nname: side" + utostr(I) + "\n";
    if (Banks) {
      require(ExplicitLive, "missing selection live-ins: expected a liveins: "
                            "line in the block");
      YAML +=
          "legalized: true\nregBankSelected: true\ntracksRegLiveness: true\n";
      if (I)
        YAML += "selected: true\n";
    }
    YAML += "body: |\n    " + Body.front().str() + "\n";
    if (!ExplicitLive) {
      // The short form declares physical inputs through its entry copies.
      SmallVector<StringRef> Live;
      for (auto Line : Body) {
        auto Reg = Line.split(" = COPY ").second;
        if (Reg.starts_with("$"))
          Live.push_back(Reg);
      }
      require(!Live.empty(), "missing physical inputs: expected a COPY from a "
                             "physical register in the block");
      YAML += "      liveins: " + join(Live, ", ") + "\n";
    }
    for (auto Line : ArrayRef(Body).drop_front())
      YAML += ("    " + Line + "\n").str();
    YAML += "...\n";
  }
  DiagnosticPlace::clear();
  auto Path = Opt.tmp / "interleave.mir";
  auto Log = Opt.tmp / "interleave.run";
  fs::remove(Path);
  fs::remove(Log);
  save(Path, YAML);
  require(!setenv("MIR_CAPTURE", Log.c_str(), 1) &&
              !setenv("MIR_PASSES", "@import", 1),
          "capture environment");
  importMIR(Opt,
            {(Opt.bin / "mir-llc").string(), "-mtriple=aarch64",
             "-run-pass=none", "-verify-machineinstrs", Path.string(), "-o",
             "/dev/null"},
            {}, "invalid AArch64 MIR", [](const LLVMMessage &Message) {
              if (!Message.Instruction.empty())
                DiagnosticPlace::set((" in " + Message.Instruction).str());
            });
  unsetenv("MIR_CAPTURE");
  unsetenv("MIR_PASSES");
  auto Run = decode(Log.native());
  require(Run.imports.size() == 2 && str(Run.header, "inputHash") == sha(YAML),
          "AArch64 import mismatch");
  auto Facts = [&](unsigned I) -> const O & {
    return object(object(obj(Run.imports[I]), "side"), "facts");
  };
  if (Banks) {
    if (auto Selection = bindRegisterBytes(Facts(0), Facts(1), Reverse,
                                           /*Standalone=*/true)) {
      if (auto Reason = Selection->getString("reason"))
        unsupportedRewrite(*Reason);
      return std::move(*Selection);
    }
    unsupportedRewrite(
        "unsupported AArch64 selection or physical register boundary: " +
        opcodes(Facts(0)) + " => " + opcodes(Facts(1)));
  }
  auto Store = bindInterleave(Facts(0), Facts(1), !ExplicitLive);
  if (!Store)
    unsupportedRewrite("unsupported AArch64 structure store: " +
                       opcodes(Facts(0)) + " => " + opcodes(Facts(1)));
  (*Store->getObject("dag"))["reverse"] = Reverse;
  return std::move(*Store);
}

// Materialize the GPR interface of a scalar selection fragment. Let LLVM
// resolve the classes and opcode, then check each operand and returned byte
// with the same transfer model as a complete register-bank selection.
static O importSelection(const Options &Opt, const Rewrite &Rule,
                         bool Reverse) {
  const auto &Source = Rule.Sides[0];
  if (!Rule.Conditions.empty() || Rule.Inputs.empty() ||
      Rule.Inputs.size() > 3 || Source.Returns.size() != 1 ||
      (Source.Outputs.front() != "i64" && Source.Outputs.front() != "i32"))
    unsupportedRewrite(
        "unsupported scalar selection interface: expected 1 to 3 "
        "inputs, one i32 or i64 result and no pre facts");
  auto Type = Source.Outputs.front();
  bool Wide = Type == "i64";
  StringRef Class = Wide ? ":gpr64all" : ":gpr32all";
  StringRef Bank = Wide ? ":gpr(i64)" : ":gpr(i32)";
  SmallVector<std::string> Live;
  for (auto [I, Name] : llvm::enumerate(Rule.Inputs)) {
    if (Source.Types.at(Name) != Type)
      unsupportedRewrite(("mixed scalar selection types: " + Name +
                          " has type " + Source.Types.at(Name) +
                          " and the result has type " + Type)
                             .str());
    Live.push_back((Wide ? "$x" : "$w") + utostr(I));
  }
  std::string Text = "banks aarch64\n";
  for (auto [I, Side] : llvm::enumerate(Rule.Sides)) {
    if (I)
      Text += "=>\n";
    Text += "bb.0:\nliveins: " + join(Live, ", ") + "\n";
    for (auto [Name, Reg] : llvm::zip_equal(Rule.Inputs, Live))
      Text += (Name + (I ? Class : Bank) + " = COPY " + Reg + "\n").str();
    if (I) {
      Text += Side.Body;
    } else {
      StringRef Body = Side.Body;
      auto [Def, Rest] = Body.split(":_(");
      require(!Rest.empty() && Def.trim() == Side.Returns.front() &&
                  Rest.trim().count('\n') == 0,
              "expected one generic result");
      Text += (Def + ":gpr(" + Rest).str();
    }
    Text += (Live.front() + " = COPY " + Side.Returns.front() +
             "\nRET_ReallyLR implicit " + Live.front() + "\n")
                .str();
  }
  auto Binding = importAArch64(Opt, Text, Reverse);
  if (object(Binding, "dag").getString("model") != "neonTransfer")
    unsupportedRewrite("expected scalar NEON transfer");
  return Binding;
}

static O selectRewriteProof(const Options &Opt, O Binding,
                            const SourcePlaces &Statement) {
  // A worker result only selects a library lemma. The generated proof checks
  // the same predicate on the complete decoded statement in the kernel.
  if (Opt.command == "prove" || Opt.command == "verify" ||
      Opt.command == "export-lean") {
    auto Choice =
        runWorker(Opt, "proofChoice", O(object(Binding, "dag")), Statement);
    if (Choice.getAsString())
      Binding["wordSym"] = std::move(Choice);
    else if (auto Index = Choice.getAsInteger())
      Binding["registry"] = *Index;
    else
      require(Choice == V(nullptr), "invalid proof selector");
  }
  return Binding;
}

O selectRewriteProof(const Options &Opt, O Binding) {
  // A function binding has no source map for the scalar rewrite decoder.
  return selectRewriteProof(Opt, std::move(Binding), {});
}

// Interning keeps the first of several equal operations. Name that one.
static SourcePlaces canonicalPlaces(const Canonical &Graph,
                                    ArrayRef<SourcePlace> Raw) {
  SourcePlaces Places;
  std::map<unsigned, SourcePlace> Nodes;
  for (const auto &[Index, Ref] : Graph.seen)
    if (Index < Raw.size())
      Nodes.emplace(integer(arr(Ref)[1]), Raw[Index]);
  for (auto &[Index, Place] : Nodes) {
    Places.Nodes.resize(Index);
    Places.Nodes.push_back(std::move(Place));
  }
  return Places;
}

// Numeric JSON is a named scalar SSA dialect. Resolve references separately
// for each side before interning the observable DAG, just as for MIR input.
static O bindJSONRewrite(StringRef Text, bool Reverse,
                         SourcePlaces &Statement) {
  require(Text.size() <= 65536,
          "rewrite too large: the maximum is 65536 bytes");
  // Clear the place before the caller starts the worker.
  DiagnosticPlace Scope;
  // LLVM JSON retains only the last duplicate member. This grammar contains
  // exactly one object. Count its separators outside quoted opcode strings.
  bool Quoted = false, Escaped = false;
  unsigned Members = 0, Depth = 0, Line = 1;
  DiagnosticPlace::set(" at line 1");
  for (auto [I, C] : llvm::enumerate(Text)) {
    if (C == '\n')
      DiagnosticPlace::set(" at line " + utostr(++Line));
    if (Escaped) {
      Escaped = false;
      continue;
    }
    if (Quoted && C == '\\') {
      Escaped = true;
    } else if (C == '"') {
      Quoted = !Quoted;
    } else if (!Quoted) {
      if (C == '[' || C == '{')
        require(++Depth <= 264, "rewrite nesting: more than 264 levels");
      if (C == ']' || C == '}')
        require(Depth-- != 0, "rewrite delimiters: unexpected bracket");
      if (C == ':')
        ++Members;
      // JSON floating numbers, including integral doubles, are not widths.
      if (isDigit(C)) {
        if (C == '0' && (I == 0 || !isDigit(Text[I - 1])))
          require(I + 1 == Text.size() || !isDigit(Text[I + 1]),
                  "leading zero in a number");
      } else {
        require(C != '.' && C != 'E' && C != '+' &&
                    !(C == 'e' && I && isDigit(Text[I - 1])),
                "invalid JSON number");
      }
    }
  }
  DiagnosticPlace::clear();
  auto Parsed = json::parse(Text);
  if (!Parsed)
    require(false, "invalid JSON: " + toString(Parsed.takeError()));
  const auto &Rule = obj(*Parsed);
  require(Members == 5 && Rule.size() == 5,
          "duplicate or unexpected member: expected inputs, guard, source, "
          "target and outputs");
  const auto &Inputs = array(Rule, "inputs");
  const auto &Outputs = array(Rule, "outputs");
  if (Inputs.size() > 16 || Outputs.size() > 64)
    unsupportedRewrite("too many inputs or outputs: the maximum is 16 inputs "
                       "and 64 outputs");
  require(!Outputs.empty(), "missing live-outs");

  auto String = [](const V &Value) {
    auto S = Value.getAsString();
    require(S.has_value(), "expected string");
    return *S;
  };
  auto Width = [](const V &Value) {
    unsigned W = integer(Value);
    require(W, "expected positive width");
    if (W > 256)
      unsupportedRewrite("width above 256: " + utostr(W));
    return W;
  };
  Regex Register("^%([a-zA-Z_][a-zA-Z_0-9]*|0|[1-9][0-9]*)$");
  A Names, Widths, Nodes, Roots;
  std::map<StringRef, unsigned> LiveIns, Defs[2];
  std::vector<SourcePlace> Places;
  for (const auto &Entry : Inputs) {
    DiagnosticPlace::set(" in input " + utostr(Names.size() + 1));
    const auto &Pair = arr(Entry);
    require(Pair.size() == 2, "input shape: expected [name, width]");
    auto Name = String(Pair[0]);
    require(Register.match(Name) && LiveIns.emplace(Name, Names.size()).second,
            "invalid or duplicate input " + Name);
    Names.push_back(Pair[0]);
    Widths.push_back(Width(Pair[1]));
  }
  auto Ref = [&](const V &Value, unsigned Side) -> V {
    if (auto *Lit = Value.getAsArray()) {
      require(Lit->size() == 3 && Lit->front() == "lit", "expected literal");
      unsigned W = Width((*Lit)[1]);
      auto Bits = String((*Lit)[2]);
      require(Bits.size() == (W + 3) / 4 &&
                  Bits.find_first_not_of("0123456789abcdef") ==
                      StringRef::npos &&
                  APInt(Bits.size() * 4, Bits, 16).isIntN(W),
              "invalid hexadecimal literal");
      return Value;
    }
    auto Name = String(Value);
    auto In = LiveIns.find(Name);
    if (In != LiveIns.end())
      return A{"in", In->second, Widths[In->second]};
    auto [Base, Suffix] = Name.split('.');
    auto It = Defs[Side].find(Base);
    require(It != Defs[Side].end(),
            "undefined or forward reference to " + Name);
    unsigned Slot = 0;
    if (Base != Name)
      require(Suffix.size() <= 2 && !Suffix.getAsInteger(10, Slot) &&
                  Suffix == utostr(Slot),
              "invalid result slot in " + Name);
    require(Slot < arr(arr(Nodes[It->second])[1]).size(),
            "result slot range: no result " + Name);
    return A{"n", It->second, Slot};
  };
  for (unsigned Side : {0u, 1u}) {
    const auto &Rows = array(Rule, Side ? "target" : "source");
    if (Rows.size() > 64)
      unsupportedRewrite(
          "too many instructions: the maximum is 64 on one side");
    for (auto [Index, Row] : llvm::enumerate(Rows)) {
      SourcePlace Place{(StringRef(Side ? " in target" : " in source") +
                         " statement " + Twine(Index + 1))
                            .str(),
                        {}};
      Place.use();
      const auto &Stmt = arr(Row);
      require(Stmt.size() == 4,
              "statement shape: expected [name, opcode, widths, operands]");
      auto Name = String(Stmt[0]), Op = String(Stmt[1]);
      Place.Opcode = Op.str();
      Place.use();
      const auto &Results = arr(Stmt[2]);
      require(!Results.empty() && Results.size() <= 64 &&
                  arr(Stmt[3]).size() <= (Op == "G_MERGE_VALUES" ? 64 : 8),
              "instruction shape: expected 1 to 64 results and at most " +
                  Twine(Op == "G_MERGE_VALUES" ? 64 : 8) + " operands");
      for (const auto &W : Results)
        Width(W);
      if (Op == "G_LOAD" || Op == "G_STORE")
        unsupportedRewrite(("unsupported rewrite effect " + Op).str());
      if (!Op.starts_with("G_"))
        unsupportedRewrite(("unsupported opcode " + Op).str());
      A Args;
      for (const auto &Arg : arr(Stmt[3]))
        Args.push_back(Ref(Arg, Side));
      if (Op.contains("FIX")) {
        if (Op != "G_SMULFIXSAT:0" && Op != "G_UMULFIXSAT:0")
          unsupportedRewrite("fixed-point choice or partial result");
        require(Args.size() == 3 && Args[2] == V(A{"lit", 1, "0"}),
                "invalid fixed-point rounding operand");
      }
      if (Op == "G_SBFX" || Op == "G_UBFX") {
        require(Args.size() == 3, "invalid bitfield operands");
        if (arr(Args[1])[0] != "lit" || arr(Args[2])[0] != "lit")
          unsupportedRewrite("variable bitfield range");
      }
      if (Op == "G_FPEXT" || Op == "G_FPTRUNC") {
        require(Results.size() == 1 && Args.size() == 1,
                "conversion signature: expected one operand and one result");
        const auto &Arg = arr(Args.front());
        unsigned Src =
            Arg[0] == "n"
                ? integer(arr(arr(Nodes[integer(Arg[1])])[1])[integer(Arg[2])])
                : integer(Arg[Arg[0] == "lit" ? 1 : 2]);
        unsigned Dst = integer(Results.front());
        require(Op == "G_FPEXT" ? Src < Dst : Src > Dst,
                "floating cast from " + Twine(Src) + " to " + Twine(Dst) +
                    " bits");
        if (Src == 16 || Dst == 16)
          unsupportedRewrite(
              "fp-format-unknown: JSON does not distinguish f16 from bf16");
      }
      require(Register.match(Name) && !LiveIns.count(Name) &&
                  Defs[Side].emplace(Name, Nodes.size()).second,
              "invalid or duplicate definition of " + Name);
      Nodes.push_back(A{Stmt[1], Stmt[2], std::move(Args)});
      Places.push_back(std::move(Place));
    }
  }
  for (const auto &Entry : Outputs) {
    DiagnosticPlace::set(" in output " + utostr(Roots.size() + 1));
    const auto &Pair = arr(Entry);
    require(Pair.size() == 2, "output shape: expected [source, target]");
    Roots.push_back(
        A{Ref(Pair[Reverse], Reverse), Ref(Pair[!Reverse], !Reverse)});
  }
  Canonical Graph{Nodes};
  V Dag = Graph.dag(Widths, Roots);
  for (unsigned I = 0; I < Nodes.size(); ++I)
    if (!Graph.seen.count(I)) {
      Places[I].use();
      require(false, "dead definition");
    }
  DiagnosticPlace::clear();
  if (array(obj(Dag), "nodes").size() > 64)
    unsupportedRewrite("too many nodes: the maximum is 64");
  Statement = canonicalPlaces(Graph, Places);
  DiagnosticPlace::set(" in the guard");
  auto Input = [&](const V &Name) {
    auto It = LiveIns.find(String(Name));
    require(It != LiveIns.end(), "unknown guard input " + String(Name));
    return It->second;
  };
  auto Guard = [&](auto &Self, const A &G, unsigned Limit) -> V {
    require(!G.empty(), "missing guard");
    auto Op = String(G[0]);
    if (Op == "true" && G.size() == 1)
      return A{"true"};
    if (Op == "and" && Limit > 1 && G.size() == 3)
      return A{"and", Self(Self, arr(G[1]), 1),
               Self(Self, arr(G[2]), Limit - 1)};
    // Only public guard names can be translated to input indices. The Lean
    // decoder also has internal guards with different operand positions.
    unsigned Size =
        StringSwitch<unsigned>(Op)
            .Cases({"defined", "zero", "ones", "nonzero", "powerof2"}, 2)
            .Cases({"ranges", "signbits", "signbit", "fpclasses", "align",
                    "required", "knownbits", "ult"},
                   3)
            .Cases({"masks", "srange", "urange", "udivfits", "sdivfits"}, 4)
            .Default(0);
    if (!Size)
      unsupportedRewrite(("unsupported guard " + Op).str());
    require(G.size() == Size, "guard shape: " + Op + " expects " +
                                  Twine(Size - 1) + " arguments");
    unsigned I = Input(G[1]);
    if (Op == "fpclasses" && Widths[I] == 16)
      unsupportedRewrite(
          "fp-format-unknown: JSON does not distinguish f16 from bf16");
    A Atom{G[0], Widths[I], I};
    if (Op == "knownbits") {
      for (const auto &Mask : knownMasks(integer(Widths[I]), String(G[2])))
        Atom.push_back(Mask);
    } else {
      for (unsigned K = 2; K < G.size(); ++K) {
        if (K == 2 && (Op == "masks" || Op == "ult" || Op == "udivfits" ||
                       Op == "sdivfits"))
          Atom.push_back(Input(G[K]));
        else
          Atom.push_back(G[K]);
      }
    }
    return Atom;
  };
  (*Dag.getAsObject())["guard"] = Guard(Guard, array(Rule, "guard"), 256);
  DiagnosticPlace::clear();
  O Binding{{"dag", std::move(Dag)}, {"inputs", std::move(Names)}};
  bindConversionChoices(Binding, Nodes, Roots);
  return Binding;
}

static O bindRewrite(const Options &Opt, StringRef Text, bool Reverse,
                     SourcePlaces &Statement) {
  require(Text.size() <= 262144 && !Text.contains('\0'),
          "invalid rewrite size or encoding: expected at most 262144 bytes "
          "without a NUL byte");
  DiagnosticPlace Scope;
  SourceMap Map(Text);
  if (Text.ltrim().starts_with("{")) {
    auto Binding = bindJSONRewrite(Text, Reverse, Statement);
    return selectRewriteProof(Opt, std::move(Binding), Statement);
  }
  if (Text.ltrim().starts_with("interleave ") ||
      Text.ltrim().starts_with("banks aarch64"))
    return importAArch64(Opt, Text, Reverse, &Map);
  if (isPolicyRewrite(Text)) {
    // A projection is one fixed form. Its first line selects the form.
    DiagnosticPlace::set(
        Map.at(Text.take_while(llvm::isSpace).count('\n') + 1));
    if (Reverse)
      unsupportedRewrite("directional policy projection");
    return bindPolicy(Text);
  }
  SmallVector<StringRef> Facts;
  SmallVector<unsigned> FactLines;
  bool FPSelect = Text.consume_front("fp32 ieee\n");
  auto Expanded = expandLiterals(Text, Map, FPSelect ? 2 : 1, Facts, FactLines);
  Rewrite Rule(Expanded, Map, /*Proof=*/true);
  Rule.Conditions.append(Facts);
  Rule.ConditionLines.append(FactLines);
  if (FPSelect) {
    const auto &Side = Rule.Sides[0];
    if (!Rule.Target.empty() || !Rule.Conditions.empty() ||
        Rule.Inputs.size() != 1 || Side.Returns.size() != 1)
      unsupportedRewrite("expected one unguarded binary32 input and result");
    auto Type = Side.Types.at(Rule.Inputs.front());
    if (scalableFactor(Type) || !(Type == "f32" || Type.ends_with(" x f32>")) ||
        Side.Outputs.front() != Type)
      unsupportedRewrite("expected fixed binary32 input and matching result");
  }
  if (Rule.Selected)
    return importSelection(Opt, Rule, Reverse);
  bool GFX1100 = Rule.Target == "amdgcn-amd-amdhsa gfx1100 ieee-preserve";
  bool Arm = Rule.Target == "aarch64-unknown-linux-gnu generic ieee-preserve";
  bool BFloatResult = Rule.Sides[0].Outputs.size() == 1 &&
                      Rule.Sides[0].Outputs.front() == "bf16";
  if (!Rule.Target.empty() && !GFX1100 && !(Arm && BFloatResult)) {
    require(Opt.command != "replay", "unsupported certificate target");
    outs() << V(O{{"status", "UNSUPPORTED"},
                  {"reason", ("unsupported target " + Rule.Target).str()}})
           << '\n';
    std::exit(3);
  }
  require(Rule.Inputs.size() <= 16 && Rule.Sides[0].Returns.size() <= 64,
          "unsupported rewrite size: the maximum is 16 inputs and 64 results");
  if (Rule.Frozen && (!Rule.Conditions.empty() || !Rule.Target.empty()))
    unsupportedRewrite("guarded or target-dependent freeze: G_FREEZE permits "
                       "no pre facts and no target line");
  unsigned MaxWidth = Rule.Frozen ? 1024 : 256;
  bool Insert = scalableFactor(Rule.Sides[0].Outputs.front()) &&
                Rule.Sides[0].InsertsElement;
  unsigned Factor = 0;
  bool Fixed = false;
  for (const auto &Side : Rule.Sides)
    for (auto [Name, Type] : Side.Types) {
      DiagnosticPlace::set(Map.at(Side.line(Name)));
      if (auto N = scalableFactor(Type)) {
        if (!Insert && Factor && Factor != N)
          unsupportedRewrite("mixed scalable factors " + utostr(Factor) +
                             " and " + utostr(N));
        Factor = N;
      } else if (Type.starts_with("<"))
        Fixed = true;
    }
  DiagnosticPlace::clear();
  if (Factor && (Fixed || Rule.Frozen || !Rule.Target.empty() ||
                 !llvm::all_of(Rule.Sides[0].Outputs, scalableFactor)))
    unsupportedRewrite("expected pointwise scalable results: a rewrite with a "
                       "scalable vector permits no fixed vector, no scalar "
                       "result, no G_FREEZE and no target line");
  auto Count = [](StringRef Type, unsigned Lanes) -> V {
    if (auto N = scalableFactor(Type))
      return "vscale x " + utostr(N);
    return Lanes;
  };
  A Widths, Names, Nodes, Roots, Inputs, Outputs;
  bool Vector = false, Buffer = false;
  A PointerInputs, PointerOutputs;
  RewritePointers Pointers;
  for (auto Name : Rule.Inputs) {
    DiagnosticPlace::set(Map.at(Rule.Sides[0].line(Name)));
    if (isPointer(Rule.Sides[0].Types.at(Name)))
      PointerInputs.push_back(Name.str());
    Names.push_back(Name.str());
    auto Shape = rewriteShape(Rule.Sides[0].Types.at(Name), MaxWidth);
    Inputs.push_back(A{Name.str(),
                       Count(Rule.Sides[0].Types.at(Name), Shape.Count),
                       Shape.Width});
    for (unsigned K = 0; K < Shape.Count; ++K)
      Widths.push_back(Shape.Width);
  }
  for (auto [Name, Type] :
       llvm::zip_equal(Rule.Sides[0].Returns, Rule.Sides[0].Outputs)) {
    DiagnosticPlace::set(Map.at(Rule.Sides[0].line(Name)));
    auto Shape = rewriteShape(Type, MaxWidth);
    if (isPointer(Type))
      PointerOutputs.push_back(Outputs.size());
    Outputs.push_back(A{Count(Type, Shape.Count), Shape.Width});
  }
  for (const auto &Side : Rule.Sides)
    for (auto [Name, Type] : Side.Types) {
      DiagnosticPlace::set(Map.at(Side.line(Name)));
      if (Rule.Frozen && isPointer(Type))
        unsupportedRewrite(
            ("pointer in freeze region: " + Name + " has type " + Type).str());
      Vector |= rewriteShape(Type, MaxWidth).Count > 1;
      Buffer |= Type == "p8";
      if (isPointer(Type) && (Type == "p8") != GFX1100)
        unsupportedRewrite(("unsupported target pointer profile: " + Name +
                            " has type " + Type)
                               .str());
    }
  DiagnosticPlace::clear();
  if (Widths.size() > 16)
    unsupportedRewrite("scalar input budget: " + utostr(Widths.size()) +
                       " input lanes, the maximum is 16");
  V Guard = A{"true"};
  SourcePlaces Places;
  if (BFloatResult) {
    if (Reverse || Vector || Rule.Frozen || !PointerInputs.empty() ||
        !PointerOutputs.empty())
      unsupportedRewrite("expected a forward scalar bfloat lowering");
    if (!Rule.Conditions.empty()) {
      DiagnosticPlace::set(Map.at(Rule.ConditionLines.front()));
      auto [Name, Args] = Rule.Conditions.front().split('(');
      auto [First, Second] = Args.split(',');
      if (Rule.Conditions.size() != 1 || Name != "quietpayload" ||
          !Second.consume_back(")") || Rule.Inputs.size() != 2 ||
          First.trim() != Rule.Inputs[0] || Second.trim() != Rule.Inputs[1])
        unsupportedRewrite("invalid bfloat payload premise");
      Guard = A{"quietpayload", 0, 1};
      DiagnosticPlace::clear();
    }
  } else if (GFX1100 && Rule.Conditions.size() == 1 &&
             Rule.Conditions.front().starts_with("uniform(")) {
    DiagnosticPlace::set(Map.at(Rule.ConditionLines.front()));
    auto Argument = Rule.Conditions.front().drop_front(8);
    if (!Argument.consume_back(")") || Rule.Inputs.size() != 1 ||
        Argument.trim() != Rule.Inputs.front())
      unsupportedRewrite("expected uniform input");
    Guard = A{"uniform", 0};
    DiagnosticPlace::clear();
  } else {
    Guard = rewriteGuard(Rule, Map, Places.Facts);
  }
  auto Path = Opt.tmp / "sides";
  bool AMD = GFX1100 || StringRef(Expanded).contains("G_AMDGPU_");
  if (!Insert)
    for (auto &Side : Rule.Sides)
      materializeOperands(Side, Rule.Storage, AMD ? "i32" : "i64", MaxWidth,
                          Map);
  DiagnosticPlace::clear();
  if (Insert) {
    const auto &Source = Rule.Sides[0];
    Factor = scalableFactor(Source.Outputs.front());
    if (Reverse || !Rule.Conditions.empty() || Source.Outputs.size() != 1 ||
        (Rule.Inputs.size() != 2 && Rule.Inputs.size() != 3) ||
        scalableFactor(Source.Types.at(Rule.Inputs[0])) != Factor ||
        llvm::any_of(ArrayRef(Rule.Inputs).drop_front(), [&](StringRef Name) {
          return scalableFactor(Source.Types.at(Name));
        }))
      unsupportedRewrite("expected a forward scalable insert");
    bool Wide = llvm::any_of(Source.Types, [&](const auto &Item) {
      return Item.first != Rule.Inputs[1] &&
             (Item.second == "i64" || Item.second == "s64");
    });
    importRewrite(Opt, Rule, Map,
                  {Wide ? "-mtriple=riscv64" : "-mtriple=riscv32", "-mattr=+v"},
                  Path);
  } else if (AMD)
    importRewrite(Opt, Rule, Map,
                  {"-mtriple=amdgcn-amd-amdhsa", "-mcpu=gfx1100"}, Path);
  else
    importRewrite(Opt, Rule, Map, {"-mtriple=aarch64"}, Path);
  constexpr StringLiteral BufferLayout = "p8:128:128:128:48";
  auto Data = readFile(Path.native());
  StringRef Rest = Data;
  // The other reading of an undefined value in a freeze region.
  A Results[2], EveryUse[2];
  for (unsigned I : {0u, 1u}) {
    auto [Line, Tail] = Rest.split('\n');
    Rest = Tail;
    auto Side = parse(Line);
    require(str(obj(Side), "name") == "side" + std::to_string(I),
            "rewrite side mismatch");
    if (Buffer) {
      auto Layout = str(object(obj(Side), "target"), "datalayout");
      require(StringRef(Layout).contains(("-" + BufferLayout + "-").str()),
              "unexpected LLVM buffer layout");
    }
    Results[I] =
        lowerRewrite(obj(Side), Rule.Sides[I], Rule.Inputs, GFX1100, Nodes,
                     Pointers, Rule.Frozen, BFloatResult, Results[Reverse],
                     Insert, FPSelect, Map, Places.Nodes);
    if (Rule.Frozen) {
      // The two readings have different claims.
      EveryUse[I] = lowerRewrite(obj(Side), Rule.Sides[I], Rule.Inputs, GFX1100,
                                 Nodes, Pointers, Rule.Frozen, BFloatResult, {},
                                 Insert, FPSelect, Map, Places.Nodes,
                                 /*Every=*/true);
      continue;
    }
    // GMIR/ScalableInsert.lean has a tail for each slide.
    if (auto Shared =
            sharedUndefined(obj(Side), Rule.Inputs.size(),
                            Rule.Sides[I].Returns, /*EachUse=*/Insert)) {
      const auto &MI = obj(array(obj(Side), "body")[Shared->first]);
      instructionPlace(MI, Rule.Sides[I], Map).use();
      unsupportedRewrite(str(MI, "opcode") + ": " + Shared->second);
    }
  }
  require(Rest.empty(), "unexpected rewrite side");
  Pointers.bind(Nodes, Inputs, Names, Widths, Rule);
  if (Widths.size() > 16)
    unsupportedRewrite("scalar input budget: " + utostr(Widths.size()) +
                       " input lanes, the maximum is 16");
  // Change the ordered roots before computing conversion partners. Swapping
  // the canonical DAG afterwards would lose independent NaN choices.
  require(Results[0].size() == Results[1].size() && Results[0].size() <= 64,
          "rewrite output size: the maximum is 64 result lanes");
  if (Reverse)
    std::swap(Results[0], Results[1]);
  for (const auto &[Old, New] : llvm::zip_equal(Results[0], Results[1]))
    Roots.push_back(A{Old, New});
  if (FPSelect) {
    for (const auto &Pair : Roots)
      for (const auto &Lane : arr(Pair))
        require(Lane.getAsArray() &&
                    (arr(Lane).size() == 1 || arr(Lane).size() == 3) &&
                    arr(Lane)[0].getAsInteger(),
                "expected maximum or select result");
    return O{{"dag", O{{"model", "fpSelect"},
                       {"guard", std::move(Guard)},
                       {"outputs", std::move(Roots)}}},
             {"inputs", std::move(Names)},
             {"layout", O{{"inputs", std::move(Inputs)},
                          {"outputs", std::move(Outputs)}}}};
  }
  if (Rule.Frozen) {
    if (!Nodes.empty()) {
      Places.Nodes.front().use();
      unsupportedRewrite("nonconstant routing in freeze region");
    }
    // A proof has the most behaviors of the new side and the fewest of the old
    // side, and a counterexample has the opposite.
    auto Compare = [&](const A &Old, const A &New) {
      A Pairs;
      for (const auto &[X, Y] : llvm::zip_equal(Old, New))
        Pairs.push_back(A{X, Y});
      return frozenRule(Widths, Pairs);
    };
    if (Reverse)
      std::swap(EveryUse[0], EveryUse[1]);
    auto Dag = Compare(Results[0], EveryUse[1]);
    if (Dag.get("conflict")) {
      Dag = Compare(EveryUse[0], Results[1]);
      if (!Dag.get("conflict"))
        return O{{"dag", std::move(Dag)},
                 {"inputs", std::move(Names)},
                 {"undefinedUses",
                  "two G_FREEZE read one value that depends on "
                  "a register without a value"}};
    }
    return O{{"dag", std::move(Dag)},
             {"inputs", std::move(Names)},
             {"layout", O{{"inputs", std::move(Inputs)},
                          {"outputs", std::move(Outputs)}}}};
  }
  Canonical Graph{Nodes};
  auto Dag = Graph.dag(Widths, Roots);
  require(array(obj(Dag), "nodes").size() <= 64,
          "rewrite node limit: more than 64 scalar operations");
  Statement = canonicalPlaces(Graph, Places.Nodes);
  Statement.Facts = std::move(Places.Facts);
  (*Dag.getAsObject())["guard"] = std::move(Guard);
  O Binding{{"dag", std::move(Dag)}, {"inputs", std::move(Names)}};
  // A closed pattern fails as a whole. Name the operation that needs it.
  auto Blame = [&](function_ref<bool(StringRef)> Match) {
    for (auto [Node, Place] : llvm::zip_equal(Nodes, Places.Nodes))
      if (Match(*arr(Node)[0].getAsString()))
        return Place.use();
  };
  auto CheckUsed = [&](StringRef Reason) {
    for (unsigned I = 0; I < Nodes.size(); ++I)
      if (!Graph.seen.count(I)) {
        Places.Nodes[I].use();
        unsupportedRewrite(Reason);
      }
  };
  if (Insert) {
    CheckUsed("unused insert operation");
    Blame(
        [](StringRef Code) { return Code.starts_with("G_INSERT_VECTOR_ELT"); });
    auto &Closed = *Binding.getObject("dag");
    Closed["model"] = "scalableInsert";
    Closed["factor"] = Factor;
    auto Term = closedRewriteTerm(Closed);
    O Layout{{"inputs", std::move(Inputs)}, {"outputs", std::move(Outputs)}};
    if (Term == "@Legalizer.slideRV32")
      Layout["laneCountLessThan"] = "2^32";
    Binding["layout"] = std::move(Layout);
    return Binding;
  }
  bool Lane = false, Packed = false;
  for (const auto &Node : Nodes) {
    auto Code = *arr(Node)[0].getAsString();
    Lane |= Code == "G_INTRINSIC_CONVERGENT:llvm.amdgcn.readfirstlane" ||
            Code == "G_AMDGPU_READANYLANE";
    Packed |= Code.ends_with(":llvm.amdgcn.cvt.pk.fp8.f32") ||
              Code.ends_with(":llvm.amdgcn.cvt.pk.bf8.f32");
  }
  if (Lane || Packed) {
    Blame([](StringRef Code) {
      return Code.contains("readfirstlane") || Code == "G_AMDGPU_READANYLANE" ||
             Code.contains(".cvt.pk.");
    });
    if (!GFX1100 || Reverse || Vector || Buffer || BFloatResult ||
        !PointerInputs.empty() || !PointerOutputs.empty() ||
        Graph.seen.size() != Nodes.size())
      unsupportedRewrite("expected a forward scalar AMDGPU rewrite");
    auto &Closed = *Binding.getObject("dag");
    Closed["model"] = Lane ? "readFirstUniform" : "packedMask";
    Binding["target"] = Rule.Target.str();
    closedRewriteTerm(Closed);
    return Binding;
  }
  if (arr(field(object(Binding, "dag"), "guard"))[0] == "uniform") {
    DiagnosticPlace::set(Map.at(Rule.ConditionLines.front()));
    unsupportedRewrite("uniformity requires a lane read");
  }
  if (BFloatResult) {
    CheckUsed("unused bfloat operation");
    Blame([](StringRef Code) { return Code.ends_with(":bf16"); });
    auto &Closed = *Binding.getObject("dag");
    if (Widths.size() == 2 && !GFX1100 &&
        llvm::all_of(Rule.Inputs, [&](StringRef Name) {
          return Rule.Sides[0].Types.at(Name) == "bf16";
        }))
      Closed["model"] = Arm ? "aarch64Binary" : "quietPayload";
    else if (!Arm && Widths.size() == 1 &&
             Rule.Sides[0].Types.at(Rule.Inputs.front()) ==
                 (GFX1100 ? "i64" : "i32"))
      Closed["model"] = GFX1100 ? "roundToOdd64" : "roundToOdd32";
    else
      unsupportedRewrite("unsupported bfloat inputs or target");
    if (!Rule.Target.empty())
      Binding["target"] = Rule.Target.str();
    closedRewriteTerm(Closed);
    return Binding;
  }
  bool HasChoice = llvm::any_of(Nodes, [](const V &Node) {
    return arr(Node)[0] == "G_ANYEXT" || arr(Node)[0] == "G_IMPLICIT_DEF";
  });
  if (HasChoice || llvm::any_of(Nodes, [](const V &Node) {
        return isFixedDivision(*arr(Node)[0].getAsString());
      })) {
    Blame([](StringRef Code) {
      return Code == "G_ANYEXT" || Code == "G_IMPLICIT_DEF" ||
             isFixedDivision(Code);
    });
    // Every node must belong to the checked lowering. Neither arbitrary
    // fills nor trapping fixed-point operations have scalar Rule semantics.
    if (Factor || Graph.seen.size() != Nodes.size() || GFX1100 ||
        !Rule.Conditions.empty() || Reverse)
      unsupportedRewrite("expected a forward, unguarded lowering");
    auto &Closed = *Binding.getObject("dag");
    if (Vector) {
      if (!HasChoice || (Widths.size() != 3 && Widths.size() != 5) ||
          Inputs.size() != 1 || Outputs.size() != 1 || !PointerInputs.empty() ||
          !PointerOutputs.empty() || arr(Inputs.front())[1] != Widths.size() ||
          arr(Outputs.front())[0] != 1)
        unsupportedRewrite("unsupported vector lowering");
      Closed["model"] = Widths.size() == 3 ? "packThree" : "packFive";
      closedRewriteTerm(Closed);
      Binding["layout"] =
          O{{"inputs", std::move(Inputs)}, {"outputs", std::move(Outputs)}};
      return Binding;
    }
    for (const auto &Side : Rule.Sides)
      for (const auto &[Name, Type] : Side.Types)
        if (!Type.starts_with("i") && !Type.starts_with("s"))
          unsupportedRewrite(
              ("non-integer lowering operand: " + Name + " has type " + Type)
                  .str());
    if (HasChoice)
      Closed["model"] =
          arr(Outputs.front())[1] == 32 ? "widenRotate" : "truncateRotate";
    else
      Closed["fixedDivision"] = true;
    closedRewriteTerm(Closed);
    return Binding;
  }
  if (Factor || Vector || Buffer || !PointerInputs.empty() ||
      !PointerOutputs.empty()) {
    O Layout{{"inputs", std::move(Inputs)}, {"outputs", std::move(Outputs)}};
    if (!PointerInputs.empty() || !PointerOutputs.empty()) {
      Layout["pointer_inputs"] = std::move(PointerInputs);
      Layout["pointer_outputs"] = std::move(PointerOutputs);
    }
    if (Factor)
      Layout["scalable"] = Factor;
    if (Buffer)
      Layout["pointer_layout"] = BufferLayout.str();
    Binding["layout"] = std::move(Layout);
  }
  if (GFX1100)
    Binding["target"] = Rule.Target.str();
  if (Factor && llvm::any_of(Nodes, [](const V &Node) {
        return arr(Node)[0] == "G_FPTRUNC" || arr(Node)[0] == "G_FPEXT";
      })) {
    Blame([](StringRef Code) {
      return Code == "G_FPTRUNC" || Code == "G_FPEXT";
    });
    unsupportedRewrite("shared scalable conversion choices");
  }
  bindConversionChoices(Binding, Nodes, Roots);
  return selectRewriteProof(Opt, std::move(Binding), Statement);
}

O bindRewrite(const Options &Opt, StringRef Text, bool Reverse) {
  SourcePlaces Statement;
  return bindRewrite(Opt, Text, Reverse, Statement);
}

// The two functions have the instructions that the rewrite path imports. The
// facts keep their text, and an annotation on an operand becomes a fact line.
// A form with a meaning outside these instructions is declined. Nothing that
// the file states is dropped.
RewriteFunctions rewriteFunctions(StringRef Text) {
  RewriteFunctions Result;
  auto Decline = [&](const Twine &Reason) {
    Result.Declined = Reason.str();
    return Result;
  };
  require(Text.size() <= 262144 && !Text.contains('\0'),
          "invalid rewrite size or encoding");
  auto Form = Text.ltrim();
  if (Form.starts_with("{") || Form.starts_with("interleave ") ||
      Form.starts_with("banks aarch64") || Form.starts_with("fp32 ieee\n") ||
      isPolicyRewrite(Text))
    return Decline("no instruction list");
  if (Text.contains("G_AMDGPU_"))
    return Decline("target instruction");
  DiagnosticPlace Scope;
  SourceMap Map(Text);
  SmallVector<StringRef> Facts;
  SmallVector<unsigned> FactLines;
  auto Expanded = expandLiterals(Text, Map, 1, Facts, FactLines);
  Rewrite Rule(Expanded, Map, /*Proof=*/true);
  if (Rule.Selected || !Rule.Target.empty())
    return Decline("target line");
  Rule.Conditions.append(Facts);
  Rule.ConditionLines.append(FactLines);
  for (auto &Side : Rule.Sides) {
    for (auto [Name, Type] : Side.Types)
      if (StringRef(Type).contains("vscale"))
        return Decline("scalable type " + Type);
    for (StringRef Opcode : {"G_VSCALE", "G_FCONSTANT"})
      if (StringRef(Side.Body).contains(Opcode))
        return Decline(Opcode);
    materializeOperands(Side, Rule.Storage, "i64", 1024, Map);
  }
  SourcePlaces Places;
  Result.Guard = rewriteGuard(Rule, Map, Places.Facts);
  raw_string_ostream Interface(Result.Interface);
  for (auto [I, Name] : llvm::enumerate(Rule.Inputs))
    Interface << (I ? ", " : "inputs ") << Name << ":_("
              << Rule.Sides[0].Types.at(Name) << ")";
  if (!Rule.Inputs.empty())
    Interface << "\n";
  for (auto Fact : Rule.Conditions)
    Interface << "pre " << Fact << "\n";
  Interface << "ret " << join(Rule.Sides[0].Outputs, ", ") << "\n";
  for (unsigned I : {0u, 1u}) {
    raw_string_ostream MIR(Result.Sides[I]);
    MIR << "---\nname: rewrite\nbody: |\n  bb.0:\n";
    for (auto Name : Rule.Inputs)
      MIR << "    " << Name << ":_(" << Rule.Sides[0].Types.at(Name)
          << ") = G_IMPLICIT_DEF\n";
    MIR << Rule.Sides[I].Body << "    FAKE_USE "
        << join(Rule.Sides[I].Returns, ", ") << "\n...\n";
  }
  return Result;
}

A factLines(StringRef Text, const V &Guard) {
  A Lines;
  if (Text.ltrim().starts_with("{") || isPolicyRewrite(Text))
    return Lines;
  // The import reads these two facts without rewriteGuard, which rejects them.
  // Each one is the complete guard of its rule.
  auto Kind = arr(Guard)[0].getAsString();
  if (Kind == "quietpayload" || Kind == "uniform")
    return Lines;
  DiagnosticPlace Scope;
  SourceMap Map(Text);
  SmallVector<StringRef> Facts;
  SmallVector<unsigned> FactLines;
  auto Expanded = expandLiterals(Text, Map, 1, Facts, FactLines);
  Rewrite Rule(Expanded, Map, /*Proof=*/true);
  if (Rule.Selected)
    return Lines;
  Rule.Conditions.append(Facts);
  Rule.ConditionLines.append(FactLines);
  std::vector<SourcePlace> Places;
  if (rewriteGuard(Rule, Map, Places) == Guard)
    for (const auto &Place : Places) {
      StringRef Line = Place.Text;
      Line.consume_front(" at ");
      Lines.push_back(Line.str());
    }
  return Lines;
}

static void annotateRewrite(const Options &Opt, const O &Function,
                            StringRef Text, ArrayRef<std::string> TargetArgs) {
  DiagnosticPlace Scope;
  SourceMap Map(Text);
  Rewrite Rule(Text, Map, /*Proof=*/false);
  std::string Guards;
  for (auto Name : Rule.Inputs) {
    auto Type = Rule.Sides[0].Types.at(Name);
    const auto *Reg = object(Function, "registers").getObject(Name);
    require(Reg, "missing analysis for " + Name);
    if (Function.getBoolean("reportOnly").value_or(false)) {
      if (auto Printed = Reg->getString("type"))
        require(*Printed == Type, "report type mismatch for " + Name);
      if (auto Bits = Reg->getString("KnownBits"))
        require(Bits->size() == rewriteShape(Type, 1024).Width,
                "report width mismatch for " + Name);
    } else {
      require(Reg->getString("type") == Type &&
                  array(*Reg, "definitions").size() == 1,
              "mismatched analysis for " + Name);
    }
    if (Reg->get("KnownBits") || Reg->get("FPClasses")) {
      Guards += ("pre " + Name).str();
      if (Reg->get("KnownBits"))
        Guards += printFields(*Reg, false);
      if (Reg->get("FPClasses"))
        Guards += printFields(*Reg, true);
      Guards += "\n";
    }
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
  importRewrite(Opt, Rule, Map, TargetArgs, {});
  outs() << Text.take_front(Rule.Insert) << Guards
         << Text.drop_front(Rule.Insert).rtrim('\n') << "\n";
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
