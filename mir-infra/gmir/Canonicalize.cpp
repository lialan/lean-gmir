//===- Canonicalize.cpp - Observable floating-point choices ---------------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#include "FloatFlow.h"
#include "Licence.h"
#include "llvm/ADT/APFloat.h"
#include "llvm/ADT/FloatingPointMode.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/AsmParser/Parser.h"
#include "llvm/IR/Module.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Support/YAMLParser.h"

namespace mir {
// Check the IR contract independently of the machine's denormal controls.
std::optional<V> fpEnvironment(const O &Side, StringRef Name, bool Selection) {
  const auto &Facts = object(Side, "facts");
  auto *GPU = Facts.getObject("amdgpu");
  auto Arch = Facts.getString("triple").value_or("").split('-').first;
  bool Standard = !GPU && (Arch == "aarch64" || Arch == "arm64" ||
                           Arch == "riscv32" || Arch == "riscv64");
  if (snapshotVersion(Facts) < 13 ||
      (!Standard && (!GPU || !flag(*GPU, "ieee"))))
    return std::nullopt;
  if (Selection &&
      (!GPU || snapshotVersion(Facts) < 15 || !flag(*GPU, "dx10Clamp")))
    return std::nullopt;
  auto ModuleText = str(Side, "module");
  SourceMgr SM;
  yaml::Stream Docs(ModuleText, SM);
  auto Doc = Docs.begin();
  if (Doc == Docs.end())
    return std::nullopt;
  auto *IR = dyn_cast_or_null<yaml::BlockScalarNode>(Doc->getRoot());
  if (!IR)
    return std::nullopt;
  LLVMContext Context;
  SMDiagnostic Error;
  auto M = parseAssemblyString(IR->getValue(), Error, Context);
  auto *F = M ? M->getFunction(Name) : nullptr;
  if (!F || F->isDeclaration() || F->hasFnAttribute(Attribute::StrictFP) ||
      (F->getCallingConv() != CallingConv::C &&
       (Standard || F->getCallingConv() != CallingConv::AMDGPU_KERNEL)))
    return std::nullopt;
  for (Attribute Attr : F->getAttributes().getFnAttrs()) {
    if (!Attr.isStringAttribute())
      continue;
    StringRef Key = Attr.getKindAsString();
    if (Key.starts_with("denormal-fp-math") ||
        (Key.ends_with("-fp-math") && Attr.getValueAsString() != "false") ||
        ((Key == "amdgpu-ieee" || (Selection && Key == "amdgpu-dx10-clamp")) &&
         Attr.getValueAsString() != "true"))
      return std::nullopt;
  }
  auto Env = F->getDenormalFPEnv();
  if (Standard) {
    if (Env != DenormalFPEnv::getDefault())
      return std::nullopt;
    return V("ieee-preserve");
  }
  // SIMode serializes only whether each mode is PreserveSign, so a true bit
  // also stands for PositiveZero. The passes that read the IR attribute then
  // flush to +0, but fpDenormModeSPValue() gives FLUSH_NONE, so the device and
  // the passes that read the machine mode keep subnormals. AMDGPUUsage.md calls
  // this behavior undefined. A claim in one of the two modes is false in the
  // other one.
  O Modes;
  auto Check = [&](StringRef Key, DenormalMode::DenormalModeKind Mode) {
    if (Mode == DenormalMode::Invalid || Mode == DenormalMode::Dynamic ||
        Mode == DenormalMode::PositiveZero)
      return false;
    const auto *Serialized =
        Mode == DenormalMode::PreserveSign ? "preserve-sign" : "ieee";
    if (GPU->getString(Key) != Serialized)
      return false;
    Modes[Key] = denormalModeKindName(Mode, false).str();
    return true;
  };
  if (!Check("fp32Input", Env.F32Mode.Input) ||
      !Check("fp32Output", Env.F32Mode.Output) ||
      !Check("fp64FP16Input", Env.DefaultMode.Input) ||
      !Check("fp64FP16Output", Env.DefaultMode.Output))
    return std::nullopt;
  if (Env == DenormalFPEnv::getDefault())
    return V("ieee-preserve");
  return V(std::move(Modes));
}

static bool isCast(const A &MI) {
  return MI[3] == "G_FPEXT" || MI[3] == "G_FPTRUNC";
}

static StringRef formatName(const A &MI, unsigned Width) {
  if (Width == 16)
    return MI.size() > 5 && MI[5] == "bf16" ? "bfloat" : "half";
  return Width == 32 ? "single" : "double";
}

static void emitCast(raw_ostream &OS, const A &MI) {
  const auto &Arg = arr(arr(MI[4])[0]);
  OS << ".cast ." << formatName(MI, integer(Arg[1])) << " ."
     << formatName(MI, integer(MI[1])) << " " << MI[2] << " " << Arg[2];
}

// A conditional edge carries both the equation defining the condition
// and its actual value. Do not use either fact at a join. FactFlow checks
// their origin and preservation across the body and parallel PHI copies.
static void emitGuardedBlocks(raw_ostream &OS, const A &Old, const A &New) {
  struct Guard {
    unsigned Block;
    const A &Compare;
    bool Taken;
  };
  std::map<unsigned, Guard> Incoming;
  std::map<unsigned, unsigned> Definitions;
  SmallVector<unsigned> Predecessors(Old.size(), 0);
  for (const auto &B : Old)
    for (const auto &Edge : array(obj(B), "edges"))
      ++Predecessors[integer(arr(Edge)[0])];

  OS << R"(def liftB (c : List Inst) := (c.map ChoiceInst.det).map FPInst.base
theorem stepOn (fs gs a b : List Inst) (ok : chunkOK {} b = true)
    (flow : FactFlow fs a none [] gs)
    (eq : ∀ s, FactsOn s fs → execInsts a s = execInsts b s) :
    FPSimOn fs {} [] (liftB a) (liftB b) {} (keepFacts (liftB a) []) gs := by
  refine .base (.det (.step ?_ flow))
  intro so sn hs hd t run
  rw [eq so hs] at run
  exact InstsSim.same ok so sn hd t run
)";
  for (auto [I, Block] : enumerate(Old)) {
    const auto &B = obj(Block);
    const auto &Edges = array(B, "edges");
    if (Edges.size() != 2)
      continue;
    for (auto [J, Step] : enumerate(array(B, "insts"))) {
      const auto &MI = arr(Step);
      if (integer(MI[2]) != num(B, "condition") ||
          !MI[3].getAsString()->starts_with("G_FCMP:"))
        continue;
      OS << "def g" << I << " : Inst := ";
      emitInstruction(OS, MI);
      OS << "\n";
      Definitions.emplace(I, J);
      for (auto [K, Edge] : enumerate(Edges)) {
        unsigned Target = integer(arr(Edge)[0]);
        if (Predecessors[Target] == 1)
          Incoming.emplace(Target, Guard{unsigned(I), MI, K == 0});
      }
    }
  }
  OS << "def facts : Nat → List Inst\n";
  for (const auto &[I, G] : Incoming)
    OS << "  | " << I << " => [g" << G.Block << ",.edge " << G.Compare[2]
       << (G.Taken ? " true" : " false") << "]\n";
  OS << R"(  | _ => []
theorem programVerified : beforeP.Refines afterP := by
  apply FPProgram.refines_of_factBlocks facts (fun _ => {}) rfl (by decide)
)";
  for (auto [I, Block] : enumerate(Old)) {
    const auto &B = obj(Block);
    const auto &Edges = array(B, "edges");
    bool Made = Definitions.count(I);
    OS << "  refine .cons (.mk (stepOn (facts " << I << ") [";
    if (Made)
      OS << "g" << I;
    OS << "]";
    for (const auto *Body : {&B, &obj(New[I])}) {
      OS << " [";
      interleaveComma(array(*Body, "insts"), OS,
                      [&](const V &Step) { emitInstruction(OS, arr(Step)); });
      OS << "]";
    }
    OS << " (by decide) (.mk [";
    if (Made)
      OS << ".made " << Definitions.at(I);
    bool UseGuard =
        Incoming.count(I) && array(B, "insts") != array(obj(New[I]), "insts");
    OS << "] (by decide) rfl) " << (UseGuard ? "?_" : "(by intros; rfl)")
       << ") ";
    if (Edges.empty())
      OS << "True.intro";
    else if (Edges.size() == 1)
      OS << "(FactFlow.mk [] (by decide) rfl)";
    else {
      OS << "⟨";
      interleaveComma(Edges, OS, [&](const V &Edge) {
        OS << ".mk [";
        if (Incoming.count(integer(arr(Edge)[0])))
          OS << ".before 0,.edge";
        OS << "] (by decide) rfl";
      });
      OS << "⟩";
    }
    OS << " (by decide)) ?_\n";
    if (!UseGuard)
      continue;
    const auto &G = Incoming.at(I);
    auto &Args = arr(G.Compare[4]);
    const auto &X = arr(Args[0])[2];
    const auto &Y = arr(Args[1])[2];
    OS << "  · intro s hs\n    have h := (hs g" << G.Block
       << " (by simp [facts])).symm.trans (Inst.edge_on.mp (hs (.edge "
       << G.Compare[2] << (G.Taken ? " true" : " false")
       << ") (by simp [facts])))\n    simp only [g" << G.Block
       << ", Expr.eval, Regs.env] at h\n"
       << "    simp only [execInsts, Inst.exec, Expr.eval, Regs.env, "
          "Expr.traps]\n"
       << "    cases hx : s 32 " << X;
    if (X == Y)
      OS << R"( <;> simp only [hx, FPBits.compare, FPBits.order_self] at h ⊢
    · split at h <;> rename_i hc <;> simp [hc] at h ⊢
    contradiction
)";
    else
      OS << " <;> cases hy : s 32 " << Y
         << R"( <;> simp only [hx, hy, FPBits.compare] at h ⊢
    · rename_i x y
      rcases FPBits.order_cases x y with ⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b,_⟩ <;> simp [a,b] at h ⊢
    all_goals contradiction
)";
  }
  OS << "  exact .nil _\n";
}

// A block proof relates the result of the round trip to its operand until
// the outgoing PHI copies run. The kernel checks both complete instruction
// lists, the branch condition, and every successor's entry relation.
bool emitFPControl(raw_ostream &OS, const O &Binding, bool Negative) {
  const auto &Sides = array(Binding, "effects");
  const auto &Old = arr(Sides[0]);
  const auto &New = arr(Sides[1]);
  SmallVector<unsigned> Kill;
  StringRef Narrow;
  for (auto [Side, Blocks] : enumerate(Sides)) {
    OS << "def " << (Side ? "afterP" : "beforeP") << " : FPProgram := ⟨[";
    interleaveComma(arr(Blocks), OS, [&](const V &Value) {
      const auto &B = obj(Value);
      OS << "⟨[";
      interleaveComma(array(B, "insts"), OS, [&](const V &Step) {
        const auto &MI = arr(Step);
        if (isCast(MI)) {
          emitCast(OS, MI);
          Kill.push_back(integer(MI[2]));
          if (MI[3] == "G_FPEXT")
            Narrow = formatName(MI, integer(arr(arr(MI[4])[0])[1]));
        } else {
          OS << ".base (.det ";
          emitInstruction(OS, MI);
          OS << ")";
        }
      });
      OS << "]";
      emitJump(OS, array(B, "edges"), num(B, "condition"), nullptr,
               &array(Binding, "observations"));
      OS << "⟩";
    });
    OS << "],by decide,by decide⟩\n";
  }
  if (Negative) {
    unsigned Fuel = std::max(Old.size(), New.size());
    OS << "def entryContract : GMIR.EntryContract := ⟨[";
    interleaveComma(array(Binding, "entry"), OS, [&](const V &Port) {
      OS << "(32," << (1048576 + integer(arr(Port)[1])) << ")";
    });
    auto Premise = inputPremise(Binding, "entryContract", /*Entries=*/true);
    OS << "]⟩\nrun_cmd GMIR.Separate.solveFloating beforeP afterP "
          "entryContract.defined "
       << Fuel << Premise.Query
       << "\ntheorem programVerified : beforeP.RefutedOn afterP ("
       << Premise.Holds << ") :=\n"
       << "  FPProgram.refutedOn_of_refutes (z:=regs) (fuel:=" << Fuel
       << ") (coins:=coins)\n    (" << Premise.Evidence
       << R"() (by decide +kernel)
#eval IO.println ("WITNESS " ++ (GMIR.witnessJson (regs,
  ((beforeP.at .none).traceEnd coins (entryRegs regs), (afterP.at .none).traceEnd coins (entryRegs regs)))).compress)
)";
    return true;
  }
  if (Kill.empty()) {
    emitGuardedBlocks(OS, Old, New);
    return true;
  }
  OS << "def D : Rel := { kill := killSet [";
  interleaveComma(Kill, OS);
  OS << R"(] }
def liftB (c : List Inst) := (c.map ChoiceInst.det).map FPInst.base
theorem stepD (d : Rel) (c : List Inst) (ok : chunkOK d c = true) :
    FPSim d [] (liftB c) (liftB c) d (keepFacts (liftB c) []) :=
  .base (.det (.same ok))
theorem programVerified : beforeP.Refines afterP := by
  apply FPProgram.refines_of_blocks (fun _ => D) (by decide)
)";
  auto Same = [&](ArrayRef<V> Code, StringRef Relation) {
    OS << "(stepD " << Relation << " [";
    interleaveComma(Code, OS,
                    [&](const V &MI) { emitInstruction(OS, arr(MI)); });
    OS << "] (by decide))";
  };
  for (auto [I, Block] : enumerate(Old)) {
    const auto &Code = array(obj(Block), "insts");
    SmallVector<unsigned> Sites;
    for (auto [J, MI] : enumerate(Code))
      if (isCast(arr(MI)))
        Sites.push_back(J);
    if (Sites.empty()) {
      OS << "  refine .cons (.mk ";
      Same(Code, "D");
    } else {
      if (Sites.size() != 2 || Sites[0] + 1 != Sites[1])
        return false;
      const auto &Ext = arr(Code[Sites[0]]);
      const auto &Trunc = arr(Code[Sites[1]]);
      if (Ext[3] != "G_FPEXT" || Trunc[3] != "G_FPTRUNC")
        return false;
      const auto &Arg = arr(arr(Ext[4])[0]);
      OS << "  let e" << I << " : Rel := {D with pairs := [(" << Arg[1] << ","
         << Trunc[2] << "," << Arg[2] << ")]}\n"
         << "  have h" << I << " : FPSim D [] [";
      emitCast(OS, Ext);
      OS << ",";
      emitCast(OS, Trunc);
      OS << "] [] e" << I << " [] :=\n    .region (FPConvert.trip_region (a:=."
         << formatName(Ext, integer(Arg[1])) << ") (b:=."
         << formatName(Ext, integer(Ext[1])) << ") (by decide) " << Arg[2]
         << " " << Arg[2] << " " << Ext[2] << " " << Trunc[2]
         << ") (by decide)\n"
         << "  refine .cons (.mk ((";
      Same(ArrayRef<V>(Code).take_front(Sites[0]), "D");
      OS << ".append h" << I << ").append ";
      Same(ArrayRef<V>(Code).drop_front(Sites[1] + 1), "e" + std::to_string(I));
      OS << ")";
    }
    OS << " (by decide)) ?_\n";
  }
  OS << "  exact .nil _\n";
  return true;
}

static std::map<unsigned, StringRef> literals(const A &Code) {
  std::map<unsigned, StringRef> Values;
  for (const auto &Step : Code) {
    const auto &MI = arr(Step);
    unsigned Dst = integer(MI[2]);
    if (arr(MI[4]).empty()) {
      Values.erase(Dst);
      continue;
    }
    const auto &Arg = arr(arr(MI[4])[0]);
    if (Arg[0] == "lit")
      Values[Dst] = *Arg[2].getAsString();
    else if ((MI[3] == "COPY" || MI[3] == "G_ZEXT") &&
             Values.count(integer(Arg[2])))
      Values[Dst] = Values.at(integer(Arg[2]));
    else
      Values.erase(Dst);
  }
  return Values;
}

// Binary16 and bfloat16 share a width. The latter occupies the upper
// half of binary32. Up to 24 bits, conversion to single is exact, so only
// the final ties-to-even step rounds. Wider inputs need a direct FP site.
static void emitConversion(raw_ostream &OS, const A &MI) {
  auto [Op, Flags] = MI[3].getAsString()->split('!');
  const auto &Arg = arr(arr(MI[4])[0]);
  bool BFloat = MI.size() > 5 && MI[5] == "bf16";
  StringRef Signed = Op.contains("SI") ? "true" : "false";
  if (BFloat && isIntToFP(Op) && integer(Arg[1]) > 24) {
    OS << ".int " << Signed << " " << Arg[1] << " .bfloat " << MI[2] << " "
       << Arg[2];
    return;
  }
  OS << ".base (.det ⟨" << MI[1] << "," << MI[2] << ", ";
  OS << "let x := Expr.input (n:=" << Arg[1] << ") " << Arg[2] << "; ";
  if (Flags == "nneg")
    OS << ".requireBit (.cmp .sge x (.lit 0)) (";
  if (isFPToInt(Op)) {
    OS << (Op.ends_with("_SAT") ? ".fromFPSat " : ".fromFP ") << Signed;
    OS << (BFloat ? " (.shl (.resize (n:=32) false x) (.lit 16#32))" : " x");
  } else if (BFloat) {
    OS << "let y : Expr 32 := .toFP " << Signed
       << " x; .resize false (.lshr (.bin .add (.bin .add y (.lit 0x7fff#32)) "
          "(.bin .and (.lshr y (.lit 16#32)) (.lit 1#32))) (.lit 16#32))";
  } else {
    OS << ".toFP " << Signed << " x";
  }
  if (Flags == "nneg")
    OS << ")";
  OS << "⟩)";
}

StringRef flushMode(const O &Env, unsigned Width, bool Input) {
  auto Mode =
      str(Env, Width == 32 ? (Input ? "fp32Input" : "fp32Output")
                           : (Input ? "fp64FP16Input" : "fp64FP16Output"));
  if (Mode == "preservesign")
    return ".preserveSign";
  assert(Mode == "ieee");
  return ".ieee";
}

static std::string flushModes(const O *Env, unsigned Width) {
  if (!Env)
    return {};
  auto Input = flushMode(*Env, Width, true);
  auto Output = flushMode(*Env, Width, false);
  if (Input == ".ieee" && Output == ".ieee")
    return {};
  return (Input + " " + Output).str();
}

// The direct and lowered operations need not read the same format.
// Integer lowerings read the original bits. Narrowing double to bfloat
// can also flush an intermediate single independently of the final result.
static std::string unaryOperation(const O &Env, const A &MI) {
  unsigned Src = integer(arr(arr(MI[4])[0])[1]), Dst = integer(MI[1]);
  auto From = formatName(MI, Src), To = formatName(MI, Dst);
  auto Input = flushMode(Env, Src, true), Output = flushMode(Env, Dst, false);
  if (!isCast(MI))
    return ("canonIn " + Input + " " + Output + " ." + To).str();
  bool BFloat = From == "bfloat" || To == "bfloat";
  bool Integer =
      (BFloat && (Src == 32 || Dst == 32)) || (Src == 64 && To == "half");
  StringRef Wide = Integer  ? ".ieee"
                   : BFloat ? flushMode(Env, 32, true)
                            : Input;
  StringRef Mid =
      Src == 64 && To == "bfloat" ? flushMode(Env, 32, false) : ".ieee";
  return ("castIn " + Input + " " + Wide + " " + Mid + " " + Output + " ." +
          From + " ." + To)
      .str();
}

A freeResultSigns(const O &Binding) {
  std::set<std::string> Names;
  auto Read = [&](const O &Program) {
    for (const auto &Step : array(Program, "insts")) {
      const auto &MI = arr(Step);
      auto [Op, Flags] = MI[3].getAsString()->split('!');
      if (!Flags.ends_with("nsz") || !fpExtreme(Op).empty())
        continue;
      // A G_PHI with flags is a G_SELECT of two equal values (splitPhis).
      const auto &Args = arr(MI[4]);
      bool Phi = Op == "G_SELECT" && Args[1] == Args[2];
      Names.insert(Phi ? "G_PHI" : Op.str());
    }
  };
  const auto *Sides = Binding.getArray("effects");
  // A common store context has an array of steps on each side, without
  // the instruction flags of a floating-point program.
  if (!Sides || Sides->empty() || !Sides->front().getAsObject())
    return {};
  const auto &Old = obj(Sides->front());
  if (Old.get("insts"))
    Read(Old);
  else if (isFloatFlow(Binding))
    for (const auto &Block : array(Old, "blocks"))
      for (const auto &Step : array(obj(Block), "steps"))
        if (const auto *Part = obj(Step).getObject("part"))
          Read(*Part);
  return A(Names);
}

StringRef signSearch(const O &Binding) {
  return freeResultSigns(Binding).empty() ? "" : " (signs := true)";
}

// The result is a truth value or an integer that is computed from numbers, so
// it is not a zero with a sign. Each other operation passes a free sign on,
// also one that only moves bits: LLVM can see the floating-point value through
// it. An operation that is missing here can only remove a counterexample.
static bool isIntegerResult(StringRef Op) {
  static const StringSet<> Names = {"G_ICMP",   "G_FCMP",   "G_IS_FPCLASS",
                                    "G_FPTOSI", "G_FPTOUI", "G_ADD",
                                    "G_SUB",    "G_MUL"};
  return Names.count(Op.split(':').first);
}

bool isFloatWidth(const V &Width) {
  return Width == 16 || Width == 32 || Width == 64;
}

bool hasFreeSign(const A &MI, const std::set<unsigned> &Signs) {
  auto [Op, Flags] = MI[3].getAsString()->split('!');
  if (Flags.ends_with("nsz") && fpExtreme(Op).empty())
    return true;
  return !isIntegerResult(Op) && llvm::any_of(arr(MI[4]), [&](const V &Arg) {
    return arr(Arg)[0] == "read" && Signs.count(integer(arr(Arg)[2]));
  });
}

// The sign of a zero operand can change only the sign of a zero result, or
// nothing. A sum with a number that is not zero is this number, and a product
// with a zero is a zero or a NaN. The result has a free sign (hasFreeSign), so
// each read of the result has the choice, and the operand needs none.
// G_FCMP: IEEE 754 compares the two zeros as equal numbers. So no predicate
// sees the sign: each one is a set of the results less, equal, greater and
// unordered (FPBits.compare).
static bool hidesZeroSign(StringRef Op) {
  static const StringSet<> Names = {"COPY",   "mark",   "G_SELECT",
                                    "G_FNEG", "G_FABS", "G_FADD",
                                    "G_FSUB", "G_FMUL", "G_FMA"};
  return Names.count(Op) || Op.starts_with("G_FCMP:");
}

// Add a flip for each read of a register with a free sign, if the read can see
// the sign (hidesZeroSign). An output reads its register one time.
static O splitSigns(const O &P, std::set<unsigned> Signs) {
  std::set<unsigned> Observed;
  if (const auto *List = P.getArray("observations"))
    for (const auto &Item : *List)
      Observed.insert(integer(arr(Item)[1]));
  else
    Observed.insert(num(P, "location"));
  A Code;
  unsigned Next = FirstSplit;
  auto Split = [&](const A &MI, const V &Width, V Dst, V Src) {
    Code.push_back(A{MI[0], Width, std::move(Dst), "flip",
                     A{V(A{"read", Width, std::move(Src)})}});
  };
  for (const auto &Step : array(P, "insts")) {
    A MI = arr(Step);
    unsigned Dst = integer(MI[2]);
    bool Free = hasFreeSign(MI, Signs);
    auto [Op, Flags] = MI[3].getAsString()->split('!');
    // Extrema with nsz still observe a single zero's sign.
    if ((!Flags.ends_with("nsz") || !fpExtreme(Op).empty()) &&
        !hidesZeroSign(Op))
      for (auto &Operand : *MI[4].getAsArray()) {
        auto &Read = *Operand.getAsArray();
        if (Read[0] != "read" || !Signs.count(integer(Read[2])) ||
            !isFloatWidth(Read[1]))
          continue;
        Split(MI, Read[1], Next, Read[2]);
        Read[2] = Next++;
      }
    if (!Free) {
      Signs.erase(Dst);
      Code.push_back(std::move(MI));
      continue;
    }
    Signs.insert(Dst);
    bool Output = Observed.count(Dst) && isFloatWidth(MI[1]);
    if (Output)
      MI[2] = Next;
    Code.push_back(A(MI));
    if (Output)
      Split(MI, MI[1], Dst, Next++);
  }
  O Result = P;
  Result["insts"] = std::move(Code);
  return Result;
}

// LangRef permits either ordering only when both operands are zeros. Keep
// the ordinary operation for NaNs and single zeros. Choose once per lane,
// before any user reads the result (RegionFastMathTest.extremeChoice).
static void expandExtreme(A &Code, const A &MI, StringRef Op, const V &Result,
                          unsigned &Next) {
  const auto &Args = arr(MI[4]);
  auto Emit = [&](const V &Width, StringRef Name, A Operands) {
    unsigned Dst = Next++;
    Code.push_back(A{MI[0], Width, Dst, Name.str(), std::move(Operands)});
    return V(A{"read", Width, Dst});
  };
  A Ordered = MI;
  Ordered[3] = Op.str();
  Ordered[2] = Next;
  V Normal(A{"read", MI[1], Next++});
  Code.push_back(std::move(Ordered));
  // The zero classes have the same bit patterns in half and bfloat.
  auto X = Emit(1, "G_IS_FPCLASS:96", A{Args[0]});
  auto Y = Emit(1, "G_IS_FPCLASS:96", A{Args[1]});
  auto Both = Emit(1, "G_AND", A{X, Y});
  auto PreferX =
      Emit(1, Op.starts_with("G_FMAX") ? "G_IS_FPCLASS:32" : "G_IS_FPCLASS:64",
           A{Args[0]});
  auto Other = Emit(MI[1], "G_SELECT", A{PreferX, Args[0], Args[1]});
  auto Alternate = Emit(MI[1], "G_SELECT", A{Both, Other, Normal});
  auto Pick = Emit(1, "zeroPick", A{});
  Code.push_back(
      A{MI[0], MI[1], Result, "G_SELECT", A{Pick, Alternate, Normal}});
}

// Expand value promises before matching choice indices. A non-NaN pair
// can still produce a NaN (for instance, infinity times zero). Check the
// actual result of the site as well as its operands, separately per lane.
//
// LangRef gives nsz a meaning for a zero operand only, but LLVM also changes
// the sign of a zero result: it makes G_FSUB z, x from a G_FNEG of
// nsz G_FSUB x, z (TargetLowering.cpp, getNegatedExpression). It can change one
// use and keep the other uses (InstructionSimplify.cpp, simplifyFNegInst). With
// FreeSigns each read of such a result has its own choice, and also each read
// of a value that an instruction computes from it, because LLVM can replace the
// value by the first one. The set has the registers of other parts with a free
// sign. The program then has more results than the function, so it is only for
// the old side of a counterexample.
A expandSites(const O &P, const O *Env, bool Single,
              const std::set<unsigned> *FreeSigns) {
  if (FreeSigns)
    return expandSites(splitSigns(P, *FreeSigns), Env, Single);
  A Code;
  // Temporaries are above the 512 program slots and below the entry registers.
  // An added instruction has other ones, so that the numbers of the original
  // instructions do not depend on it.
  unsigned Original = 512, Added = FirstAdded;
  for (const auto &Step : array(P, "insts")) {
    const auto &MI = arr(Step);
    unsigned &Next = isAdded(integer(MI[2])) ? Added : Original;
    auto [Op, Flags] = MI[3].getAsString()->split('!');
    bool Flip = Flags.consume_back("nsz");
    // The register of the result before the tests.
    V Result = MI[2];
    if (Flip) {
      Flags.consume_back("!");
      if (Single && !Flags.empty())
        Result = Next++;
      if (!fpExtreme(Op).empty()) {
        expandExtreme(Code, MI, Op, Result, Next);
      } else {
        // Even repeated uses of one register may choose different zero signs.
        // Each execution still produces one shared result for all its users.
        A Args = arr(MI[4]);
        for (auto &Operand : llvm::drop_begin(Args, Op == "G_SELECT")) {
          auto &Read = *Operand.getAsArray();
          Code.push_back(A{MI[0], Read[1], Next, "flip", A{Operand}});
          Read[2] = Next++;
        }
        Code.push_back(A{MI[0], MI[1], Result, Op.str(), std::move(Args)});
      }
      if (Flags.empty())
        continue;
    }
    if (Env && Op.starts_with("G_FCMP:")) {
      auto Width = integer(arr(arr(MI[4])[0])[1]);
      if (str(*Env, Width == 32 ? "fp32Input" : "fp64FP16Input") != "ieee") {
        // A comparison has no floating result. Read each distinct operand
        // in its input mode, retaining aliases within the instruction.
        A Compare = MI;
        std::map<unsigned, unsigned> Reads;
        for (auto &Operand : *Compare[4].getAsArray()) {
          auto &Arg = *Operand.getAsArray();
          auto [It, Fresh] = Reads.emplace(integer(Arg[2]), Next);
          if (Fresh)
            Code.push_back(A{MI[0], Width, Next++, "readFP", A{Operand}});
          Arg[2] = It->second;
        }
        Code.push_back(std::move(Compare));
        continue;
      }
    }
    // Comparisons have an integer result. Sign operations preserve the
    // classes tested here. Both can check their operands directly.
    unsigned Mask = allowedFPClasses(Flags);
    if (!Mask || Op.starts_with("G_FCMP:") ||
        (!Flip && (Op == "G_FNEG" || Op == "G_FABS"))) {
      Code.push_back(Step);
      continue;
    }
    if (!Flip) {
      if (Single)
        Result = Next++;
      Code.push_back(A{MI[0], MI[1], Result, Op.str(), MI[4]});
    }
    // Flipping a zero never changes whether it is finite. Test the original
    // reads and the single shared result, including overflow and invalid ops.
    // A select tests only the selected result. An integer conversion
    // can overflow to infinity but its input is not a floating value.
    A Reads = Op == "G_SELECT" || isIntToFP(Op) ? A{} : arr(MI[4]);
    Reads.push_back(A{"read", MI[1], Result});
    Code.push_back(A{MI[0], MI[1], MI[2], "guard", std::move(Reads), Mask});
  }
  return Code;
}

static std::string wideOperation(StringRef Op, StringRef Modes) {
  if (auto Rounding = fpRounding(Op); !Rounding.empty() || isFPSelection(Op)) {
    if (Modes.empty())
      Modes = ".ieee .ieee";
    if (isFPSelection(Op)) {
      StringRef Kind = Op == "G_AMDGPU_FMED3" ? "med3" : "clamp";
      return ("integral " + Modes + " (." + Kind + " .gfx1250)").str();
    }
    return ("integral " + Modes + " ." + Rounding).str();
  }
  // expandOperations accepts only the default mode.
  if (Op == DivFmas)
    return "moded .ieee .ieee .divFmas";
  auto Extreme = fpExtreme(Op);
  if (!Extreme.empty())
    return Modes.empty() ? ("extreme ." + Extreme).str()
                         : ("extremeIn " + Modes + " ." + Extreme).str();
  if (Modes.empty())
    return Op == "G_FMA" ? "fma" : "";
  if (Op == "readFP")
    return ("moded " + Modes.split(' ').first + " .ieee .read").str();
  if (Op == "G_FMA" || Op == "G_FSQRT")
    return ("moded " + Modes + (Op == "G_FMA" ? " .fma" : " .root")).str();
  if (auto Arithmetic = fpArithmetic(Op); !Arithmetic.empty())
    return ("moded " + Modes + " (.arith ." + Arithmetic + ")").str();
  return {};
}

// Track the last choice reaching each output through unary operations.
// This map only proposes witnesses. Lean executes the full instructions,
// including earlier choices and all intermediate register writes.
std::map<unsigned, unsigned> emitSites(raw_ostream &OS, StringRef Name,
                                       const A &Code, const O *Env) {
  std::map<unsigned, unsigned> Sites;
  OS << "def " << Name << "A : List FPInst := [";
  for (auto [I, Value] : llvm::enumerate(Code)) {
    const auto &MI = arr(Value);
    unsigned Width = integer(MI[1]), Dst = integer(MI[2]);
    if (I)
      OS << ",\n";
    if (MI[3] == "G_IMPLICIT_DEF") {
      OS << ".base (.pick " << Width << " " << Dst << ")";
      Sites[Dst] = I;
      continue;
    }
    if (MI[3] == "pick" || MI[3] == "zeroPick") {
      OS << ".base (.pick " << Width << " " << Dst << ")";
      continue;
    }
    const auto &Arg = arr(arr(MI[4])[0]);
    auto Op = MI[3].getAsString()->split('!').first;
    if (Op == "mark") {
      OS << ".mark (.hole ⟨\"" << *MI[6].getAsString() << "\",["
         << licenceList(integer(MI[7])) << "]⟩ ." << formatName(MI, Width)
         << ") " << Dst << " " << Arg[2];
    } else if (Op == "flip") {
      OS << ".mark (.flip ." << formatName(MI, Width) << ") " << Dst << " "
         << Arg[2];
      Sites[Dst] = I;
    } else if (Op == "guard") {
      OS << ".base (.det ⟨" << Width << "," << Dst << ",";
      for (const auto &Read : arr(MI[4]))
        OS << ".requireBit (.fpClass " << MI[5]
           << " (.input (n:=" << arr(Read)[1] << ") " << arr(Read)[2] << ")) (";
      unsigned Tested = integer(arr(arr(MI[4]).back())[2]);
      OS << ".input " << Tested << std::string(arr(MI[4]).size(), ')') << "⟩)";
      if (Sites.count(Tested))
        Sites[Dst] = Sites.at(Tested);
    } else if (isIntToFP(Op) || isFPToInt(Op)) {
      emitConversion(OS, MI);
      Sites.erase(Dst);
    } else if (isCast(MI) || MI[3] == "G_FCANONICALIZE") {
      if (Env)
        OS << "." << unaryOperation(*Env, MI) << " " << Dst << " " << Arg[2];
      else if (isCast(MI))
        emitCast(OS, MI);
      else
        OS << ".canon ." << formatName(MI, Width) << " " << Dst << " "
           << Arg[2];
      Sites[Dst] = I;
    } else if (auto Wide = wideOperation(Op, flushModes(Env, Width));
               !Wide.empty()) {
      OS << ".wide (" << (Env ? "FPWide." : ".") << Wide << " ."
         << formatName(MI, Width) << ") " << Dst;
      // Reuse the first operand for unused slots without introducing
      // a new poison dependency or choice.
      const auto &Args = arr(MI[4]);
      for (unsigned J = 0; J < 3; ++J)
        OS << " " << arr(Args[J < Args.size() ? J : 0])[2];
      Sites[Dst] = I;
    } else if (isReciprocal(Op)) {
      OS << ".base (.call \"" << Op << "\" 32 32 32 "
         << (isDeviceReciprocal(*MI[3].getAsString()) ? "DeviceReciprocal"
                                                      : "Reciprocal")
         << ".run " << Dst << " " << Arg[2] << ")";
      Sites.erase(Dst);
    } else if (Op == "G_FSQRT") {
      OS << ".root ." << formatName(MI, Width) << " " << Dst << " " << Arg[2];
      Sites[Dst] = I;
    } else if (!fpArithmetic(Op).empty()) {
      OS << ".arith ." << fpArithmetic(Op) << " ." << formatName(MI, Width)
         << " " << Dst << " " << Arg[2] << " " << arr(arr(MI[4])[1])[2];
      Sites[Dst] = I;
    } else if (Op == "G_FREEZE") {
      OS << ".base (.freeze " << Width << " " << Dst << " " << Arg[2] << ")";
      Sites[Dst] = I;
    } else if (MI[3] == "G_ANYEXT") {
      OS << ".base (.anyext " << Arg[1] << " " << Width << " " << Dst << " "
         << Arg[2] << ")";
      Sites[Dst] = I;
    } else {
      OS << ".base (.det ";
      emitInstruction(OS, MI);
      OS << ")";
      if (Arg[0] == "read" && arr(MI[4]).size() == 1 &&
          Sites.count(integer(Arg[2])))
        Sites[Dst] = Sites.at(integer(Arg[2]));
      else
        Sites.erase(Dst);
    }
  }
  OS << "]\n";
  return Sites;
}

std::map<unsigned, unsigned> emitBlock(raw_ostream &OS, StringRef Name,
                                       const O &P, const A &Code,
                                       const O *Env) {
  auto Sites = emitSites(OS, Name, Code, Env);
  OS << "def " << Name << "P := oneBlock \"" << str(P, "terminal") << "\" [";
  std::map<unsigned, unsigned> Outputs;
  auto Observe = [&](unsigned Width, unsigned Loc) {
    OS << "(" << Width << "," << Loc << ")";
    if (Sites.count(Loc))
      Outputs[Loc] = Sites.at(Loc);
  };
  if (const auto *List = P.getArray("observations")) {
    for (auto [I, Item] : llvm::enumerate(*List)) {
      if (I)
        OS << ",";
      Observe(integer(arr(Item)[0]), integer(arr(Item)[1]));
    }
  } else {
    Observe(num(P, "width"), num(P, "location"));
  }
  OS << "] " << Name << "A (by decide)\n";
  return Outputs;
}

std::optional<std::string> printedBits(const V &Value, unsigned Width) {
  std::string Digits;
  if (auto Text = Value.getAsString())
    Digits = Text->str();
  else if (auto Number = Value.getAsUINT64())
    Digits = std::to_string(*Number);
  APInt Bits;
  if (Digits.empty() || Digits.size() > 78 ||
      !llvm::all_of(Digits, [](char C) { return isDigit(C); }) ||
      StringRef(Digits).getAsInteger(10, Bits) || Bits.getActiveBits() > Width)
    return std::nullopt;
  return Digits;
}

std::string floatingAssignmentProblem(const O &Binding, const A &Inputs,
                                      const A &Choices) {
  const auto &Widths = array(Binding, "widths");
  if (Inputs.size() != Widths.size())
    return "wrong number of inputs";
  for (auto [I, W] : llvm::enumerate(Widths)) {
    const auto *Entry = Inputs[I].getAsArray();
    const auto *Reg =
        Entry && Entry->size() == 2 ? (*Entry)[1].getAsArray() : nullptr;
    if (!Reg || Reg->size() != 2 || (*Entry)[0] != W ||
        (*Reg)[0] != V(1048576 + int64_t(I)))
      return "unexpected register of input " + std::to_string(I);
    if (!printedBits((*Reg)[1], integer(W)))
      return "invalid bits of input " + std::to_string(I);
  }
  const auto *Row = Choices.size() == 1 ? Choices[0].getAsArray() : nullptr;
  unsigned Sites = isLicensed(Binding)
                       ? licensedRow(Binding)
                       : expandSites(obj(array(Binding, "effects")[1]),
                                     Binding.getObject("environment"))
                             .size();
  if (!Row || Row->size() > Sites || !llvm::all_of(*Row, [](const V &Choice) {
        return Choice.getAsString() && printedBits(Choice, 256);
      }))
    return "invalid choices of the new side";
  return {};
}

void emitAssignment(raw_ostream &OS, const A &Widths, const A &Inputs,
                    const A &Choices) {
  OS << "def regs : List (Nat × Nat × Nat) := [";
  for (auto [I, W] : llvm::enumerate(Widths)) {
    // Only the bits come from the certificate. Reconstruct the register
    // and width from the independently checked program.
    const auto &Reg = arr(arr(Inputs[I])[1]);
    OS << (I ? "," : "") << "(" << W << "," << (1048576 + I) << ","
       << *printedBits(Reg[1], integer(W)) << ")";
  }
  // A row has no trailing zeros. The Lean definitions of an execution
  // use zero for each instruction after the end of the row.
  OS << "]\ndef coins : List (List Nat) := [[";
  interleaveComma(arr(Choices.front()), OS,
                  [&](const V &Choice) { OS << *Choice.getAsString(); });
  OS << "]]\n";
}

// An unmerge after a merge gives the words of the value again, and a merge of
// these words gives the value.
static bool splitsWords(const A &Code) {
  auto Has = [&](StringRef Op) {
    return llvm::any_of(Code,
                        [&](const V &Step) { return arr(Step)[3] == Op; });
  };
  return Has("G_MERGE_VALUES") && Has("G_UNMERGE_VALUES");
}

void emitCanonicalization(raw_ostream &OS, const O &Binding, bool Negative,
                          const A *WitnessInputs, const A *WitnessChoices) {
  const auto &Programs = array(Binding, "effects");
  const auto &Old = obj(Programs[0]);
  const auto &New = obj(Programs[1]);
  const auto *Env = Binding.getObject("environment");
  bool Single = Binding.get("singleDefinitions");
  const std::set<unsigned> NoSigns;
  const auto Source =
      expandSites(Old, Env, Single, Negative ? &NoSigns : nullptr);
  const auto Target = expandSites(New, Env, Single);
  auto Before = emitBlock(OS, "before", Old, Source, Env);
  auto After = emitBlock(OS, "after", New, Target, Env);
  const auto &Widths = array(Binding, "widths");
  bool Defined = Binding.getString("entryPolicy") == EntryPolicy;
  // A counterexample of a function always satisfies the entry contract. An
  // input of an interface is not a physical register.
  if (Negative && str(Binding, "profile") != "interface-fp-choice/v1")
    Defined = true;
  if (Defined) {
    OS << "def inputs : GMIR.EntryContract := ⟨[";
    for (auto [I, W] : llvm::enumerate(Widths)) {
      if (I)
        OS << ",";
      OS << "(" << W << "," << (1048576 + I) << ")";
    }
    OS << "]⟩\n";
  }
  auto FloatLiteral = [](StringRef Format, unsigned Width, StringRef Bits) {
    const auto &Semantics = Format == "bfloat" ? APFloat::BFloat()
                            : Width == 16      ? APFloat::IEEEhalf()
                            : Width == 32      ? APFloat::IEEEsingle()
                                               : APFloat::IEEEdouble();
    return APFloat(Semantics, APInt(Width, Bits, 16));
  };
  bool FromInt = false, ToInt = false, Byte = false;
  bool Guarded = false, Arithmetic = false, HasExtreme = false, Compare = false;
  bool Selection = false, Flip = false, Select = false;
  std::set<StringRef> Formats, Fused, Subtractions, Medians;
  for (const auto *Code : {&Source, &Target})
    for (const auto &Step : *Code) {
      auto [Op, Flags] = arr(Step)[3].getAsString()->split('!');
      Guarded |= Op == "guard" || allowedFPClasses(Flags) != 0;
      Compare |= Op.starts_with("G_FCMP:") || Op.starts_with("G_IS_FPCLASS:");
      Selection |= isFPSelection(Op);
      Select |= Op == "G_SELECT";
      Flip |= Op == "flip";
      HasExtreme |= !fpExtreme(Op).empty();
      Arithmetic |= Op == "G_FSQRT" || isFPSelection(Op) ||
                    !fpRounding(Op).empty() || !fpArithmetic(Op).empty();
      if (Op == "G_FSUB")
        Subtractions.insert(formatName(arr(Step), integer(arr(Step)[1])));
      if (Op == "G_AMDGPU_FMED3")
        Medians.insert(formatName(arr(Step), integer(arr(Step)[1])));
      if (Op == "G_FMA" || Op == "G_FMUL")
        Fused.insert(formatName(arr(Step), integer(arr(Step)[1])));
      FromInt |= isIntToFP(Op);
      // Only the conversion of a byte has a shift by a literal amount.
      Byte |= Op == "G_LSHR" && arr(arr(arr(Step)[4])[1])[0] == "lit";
      ToInt |= isFPToInt(Op);
      if (Op.starts_with("G_FCMP:") || Op.starts_with("G_IS_FPCLASS:") ||
          (!Widths.empty() && !fpExtreme(Op).empty())) {
        const auto &MI = arr(Step);
        Formats.insert(formatName(MI, integer(arr(arr(MI[4])[0])[1])));
      }
    }
  if (Negative) {
    auto Premise = inputPremise(Binding, "inputs", /*Entries=*/true);
    if (WitnessInputs) {
      auto Problem = WitnessChoices
                         ? floatingAssignmentProblem(Binding, *WitnessInputs,
                                                     *WitnessChoices)
                         : "missing choices";
      require(Problem.empty(), "floating witness: " + Problem);
      emitAssignment(OS, Widths, *WitnessInputs, *WitnessChoices);
    } else {
      // Solve for the entry and the choices of the target. No permitted
      // result of the source can allow the result of this execution.
      OS << "run_cmd GMIR.Separate.solveFloating beforeP afterP [";
      interleaveComma(llvm::seq<unsigned>(0, Widths.size()), OS,
                      [&](unsigned I) {
                        OS << "(" << Widths[I] << "," << (1048576 + I) << ")";
                      });
      OS << "] 1" << (Defined ? Premise.Query : "") << signSearch(Binding)
         << "\n";
    }
    if (Defined)
      OS << "theorem programVerified : beforeP.RefutedOn afterP ("
         << Premise.Holds << R"() :=
  FPProgram.refutedOn_of_refutes (z:=regs) (fuel:=1) (coins:=coins)
    ()" << Premise.Evidence
         << ") (by decide +kernel)\n";
    else
      OS << R"(theorem programVerified : beforeP.Refuted afterP :=
  FPProgram.refuted_of_refutes (z:=regs) (fuel:=1) (coins:=coins) (by decide +kernel)
)";
    OS << R"(#eval IO.println ("WITNESS " ++ (GMIR.witnessJson (regs,
  ((beforeP.at .none).traceEnd [[]] (entryRegs regs), (afterP.at .none).traceEnd coins (entryRegs regs)))).compress)
#eval IO.println ("CHOICES " ++ (Lean.toJson (coins.map fun row => row.map (toString ·))).compress)
)";
    return;
  }
  std::vector<std::string> Coins(Source.size(), "0");
  auto Match = [&](unsigned I, unsigned J) {
    Coins[I] = J ? "ns[" + std::to_string(J) + "]?.getD 0" : "ns.head?.getD 0";
  };
  // A binary consumer may hide the correspondence from the output map.
  // Multiple old sites can use the same target choice after CSE.
  std::set<StringRef> Choices{
      "zeroPick", "flip",           "G_FPEXT",  "G_FPTRUNC",
      "G_ANYEXT", "G_IMPLICIT_DEF", "G_FREEZE", "readFP",
      "G_FMA",    "G_FADD",         "G_FSUB",   "G_FMUL",
      "G_FDIV",   "G_FREM",         "G_FSQRT",  DivFmas};
  for (const auto &Step : Source) {
    auto Op = *arr(Step)[3].getAsString();
    if (!fpRounding(Op).empty() || isFPSelection(Op) || !fpExtreme(Op).empty())
      Choices.insert(Op);
  }
  for (StringRef Op : Choices) {
    SmallVector<unsigned> Sites;
    for (auto [I, Step] : llvm::enumerate(Target))
      if (arr(Step)[3] == Op)
        Sites.push_back(I);
    // An outer choice such as ANYEXT can hide a guarded subtraction
    // lowered to addition. Prefer the same opcode when it survives.
    if (Sites.empty() && Guarded && (Op == "G_FSUB" || Op == "G_FADD")) {
      StringRef Other = Op == "G_FSUB" ? "G_FADD" : "G_FSUB";
      for (auto [I, Step] : llvm::enumerate(Target))
        if (arr(Step)[3] == Other)
          Sites.push_back(I);
    }
    if (Sites.empty())
      continue;
    unsigned Next = 0;
    for (auto [I, Step] : llvm::enumerate(Source))
      if (arr(Step)[3] == Op) {
        Match(I, Sites[Next]);
        if (Next + 1 < Sites.size())
          ++Next;
      }
  }
  bool FixedArithmetic = false, FixedMad = false;
  auto Inputs = literals(Source);
  auto Outputs = literals(Target);
  for (auto [Loc, I] : Before) {
    if (After.count(Loc)) {
      Match(I, After.at(Loc));
      continue;
    }
    const auto &MI = arr(Source[I]);
    auto Op = fpArithmetic(*MI[3].getAsString());
    auto Extreme = fpExtreme(*MI[3].getAsString());
    bool Unary = Env && (isCast(MI) || MI[3] == "G_FCANONICALIZE");
    if (!Unary && !isCast(MI) && MI[3] != "G_FSQRT" && MI[3] != "G_FMA" &&
        Extreme.empty() && Op.empty() &&
        fpRounding(*MI[3].getAsString()).empty())
      continue;
    const auto &Arg = arr(arr(MI[4])[0]);
    unsigned R = integer(Arg[2]);
    // The multiply and add may flush independently. Let Lean pick both
    // coins from the constant inputs and the observed result.
    auto Modes = flushModes(Env, integer(MI[1]));
    if (Op == "add" && !Modes.empty() && Outputs.count(Loc) && R < I &&
        arr(Source[R])[3] == "G_FMUL") {
      const auto &Mul = arr(arr(Source[R])[4]);
      unsigned X = integer(arr(Mul[0])[2]), Y = integer(arr(Mul[1])[2]);
      unsigned Z = integer(arr(arr(MI[4])[1])[2]);
      if (Inputs.count(X) && Inputs.count(Y) && Inputs.count(Z)) {
        auto Pair = ("(FPWide.madChoices " + Modes + " ." +
                     formatName(MI, integer(MI[1])) + " 0x" + Inputs.at(X) +
                     " 0x" + Inputs.at(Y) + " 0x" + Inputs.at(Z) + " 0x" +
                     Outputs.at(Loc) + ")")
                        .str();
        Coins[R] = Pair + ".1";
        Coins[I] = Pair + ".2";
        FixedMad = true;
        continue;
      }
    }
    if (!Inputs.count(R) || !Outputs.count(Loc))
      continue;
    // Derive the choice number from the target result. GMIR.nanChoices and
    // GMIR.wideChoices have a number for each result that no FPEnv can change
    // (nanFixed_choices, FPOp.fixed_choices, FPWide.fixed_choices). A payload
    // that only a target can add never justifies a fold under every FPEnv.
    StringRef Format = formatName(MI, integer(MI[1]));
    std::string Candidate;
    raw_string_ostream Witness(Candidate);
    auto Wide =
        wideOperation(*MI[3].getAsString(), flushModes(Env, integer(MI[1])));
    if (Unary) {
      Witness << "((nanChoices 1).find? (fun k => (FPOp."
              << unaryOperation(*Env, MI) << ").fixed 0x" << Inputs.at(R);
    } else if (!Wide.empty()) {
      const auto &Args = arr(MI[4]);
      unsigned S = Args.size() > 1 ? integer(arr(Args[1])[2]) : R;
      unsigned T = Args.size() > 2 ? integer(arr(Args[2])[2]) : R;
      if (!Inputs.count(S) || !Inputs.count(T))
        continue;
      Witness << "((wideChoices ." << Format
              << ").find? (fun k => (FPWide." << Wide << " ." << Format << ").fixed 0x" << Inputs.at(R) << " 0x"
              << Inputs.at(S) << " 0x" << Inputs.at(T);
    } else if (Op.empty()) {
      Witness << "((nanChoices 1).find? (fun k => (FPOp.";
      if (isCast(MI))
        Witness << "cast ." << formatName(MI, integer(Arg[1]));
      else
        Witness << "root";
      Witness << " ." << Format << ").fixed 0x" << Inputs.at(R);
    } else {
      unsigned S = integer(arr(arr(MI[4])[1])[2]);
      if (!Inputs.count(S))
        continue;
      Witness << "((nanChoices 2).find? (fun k => nanFixed ."
              << Format << " (FPFormat.arithExact ." << Format << " ." << Op
              << " 0x" << Inputs.at(R) << " 0x" << Inputs.at(S) << ") [0x"
              << Inputs.at(R) << ",0x" << Inputs.at(S) << "]";
    }
    Witness << " k == some 0x" << Outputs.at(Loc) << ")).getD 0";
    FixedArithmetic |= !Unary && !isCast(MI);
    Coins[I] = std::move(Candidate);
  }
  // A closed block may have several observers of one signed zero. Split
  // on every joint sign assignment and check the matching assignment
  // against every target execution, just like a literal witness.
  SmallVector<unsigned> Signs, NeutralSums;
  std::set<StringRef> SignFormats;
  std::map<unsigned, unsigned> Flips;
  for (auto [I, Step] : llvm::enumerate(Source)) {
    const auto &MI = arr(Step);
    if (MI[3] == "zeroPick" && Coins[I] == "0")
      Signs.push_back(I);
    if (MI[3] != "flip")
      continue;
    SignFormats.insert(formatName(MI, integer(MI[1])));
    Flips[integer(MI[2])] = I;
    if (Coins[I] == "0")
      Signs.push_back(I);
  }
  if (Widths.empty() && !Signs.empty() && Signs.size() <= 6) {
    OS << "def pickedSigns := matchingSigns beforeP afterP " << Signs.size()
       << " (fun m => [";
    std::vector<std::string> Assigned(Source.size(), "0");
    for (auto [K, I] : llvm::enumerate(Signs)) {
      auto Bit = " / " + std::to_string(1u << K) + " % 2";
      Assigned[I] = "m" + Bit;
      Coins[I] = "pickedSigns" + Bit;
    }
    llvm::interleaveComma(Assigned, OS);
    OS << "])\n";
  }
  if (Old.get("loads")) {
    for (auto [Side, Program] : llvm::enumerate(Programs)) {
      const auto &Read = arr(array(obj(Program), "loads")[0]);
      OS << "def " << (Side ? "after" : "before") << "Read : PickedRead := ⟨1,"
         << Read[6] << "," << *Read[5].getAsString() << "," << Read[3] << ","
         << Read[4] << "," << Read[2] << "⟩\n";
    }
  }
  std::string Facts;
  auto HasScale = [](const A &Steps) {
    return llvm::any_of(
        Steps, [](const V &Step) { return arr(Step)[3] == "G_FLDEXP"; });
  };
  bool Scale = HasScale(Source) || HasScale(Target);
  // The match in the term of G_FLDEXP has a premise for all 2^32 values of a
  // word. `decide` stops at a conversion that it cannot unfold, and does not
  // try each value.
  if (Scale)
    OS << "attribute [local irreducible] convert in\n";
  if (Defined) {
    OS << R"(theorem programVerified : beforeP.RefinesOn afterP (GMIR.EntryContract.Holds inputs) := by
  unfold beforeP afterP
  apply refines_of_entry_on
  intro env s hs ns
)";
    for (auto [I, W] : llvm::enumerate(Widths)) {
      OS << "  obtain ⟨x" << I << ",hx" << I << "⟩ := hs " << W << " "
         << (1048576 + I) << " (by decide)\n";
      Facts += ", hx" + std::to_string(I);
    }
    Facts += ", Pieces.eval_more, Pieces.eval_last, FPConvert.unpack_low, "
             "FPConvert.unpack_high";
  } else {
    if (Old.get("loads"))
      OS << R"(theorem programVerified : beforeRead.Refines afterRead beforeP afterP := by
  apply PickedRead.same
)";
    else
      OS << "theorem programVerified : beforeP.Refines afterP := by\n";
    OS << R"(  unfold beforeP afterP
  apply refines_of_entry
  intro env s ns
)";
  }
  // Use the actual prefix state, including its earlier choices. Reuse
  // the same coins for every reader, even if the round trip is folded.
  auto EmitPrefix = [&](unsigned End, const A &Arg, StringRef Fact, unsigned I,
                        const A *Other = nullptr) {
    auto Read = [&](const A &Reg) {
      OS << "(((fpRun env (beforeA.take " << End << ") [";
      llvm::interleaveComma(ArrayRef(Coins).take_front(End), OS);
      OS << "] s).getD s) " << Reg[1] << " " << Reg[2] << ")";
    };
    Read(Arg);
    if (Other) {
      OS << " ";
      Read(*Other);
    }
    OS << "\n  simp [beforeA, fpRun, FPInst.step, ChoiceInst.run, Inst.exec, "
          "Expr.traps, Regs.env, Regs.set, siteRegs, siteRegs₂, siteRegs₃, "
          "FPWide.format, Expr.eval, "
          "FPFormat.bfloat, FPFormat.half, FPFormat.single, FPFormat.double"
       << Facts << "] at " << Fact << I << "\n";
    Facts += ", " + Fact.str() + std::to_string(I);
  };
  // An extreme feeding another operation need not be a live-out. Match
  // in program order and let Lean check the complete dependency chain.
  std::map<StringRef, SmallVector<unsigned>> Extremes;
  for (auto [J, Step] : llvm::enumerate(Target)) {
    auto Op = fpExtreme(*arr(Step)[3].getAsString());
    if (!Op.empty())
      Extremes[Op].push_back(J);
  }
  std::set<std::pair<StringRef, StringRef>> GuardedExtremes;
  std::map<StringRef, unsigned> Next;
  std::set<StringRef> NumberFormats;
  SmallVector<unsigned> NaNSites;
  std::map<unsigned, bool> Integers;
  std::map<unsigned, unsigned> Extensions;
  for (auto [I, Step] : llvm::enumerate(Source)) {
    const auto &MI = arr(Step);
    auto Extreme = fpExtreme(*MI[3].getAsString());
    if (!Extreme.empty() && !Widths.empty()) {
      const auto &X = arr(arr(MI[4])[0]);
      const auto &Y = arr(arr(MI[4])[1]);
      StringRef To = Extreme;
      if (!Extremes.count(To) && (Extreme == "minnum" || Extreme == "maxnum"))
        To = Extreme == "minnum" ? "minimumnum" : "maximumnum";
      if (Extremes.count(To)) {
        auto &Sites = Extremes.at(To);
        auto &J = Next[To];
        Match(I, Sites[J]);
        if (J + 1 < Sites.size())
          ++J;
        if (To != Extreme) {
          auto Modes = flushModes(Env, integer(MI[1]));
          OS << "  obtain ⟨n" << I << ",hExtreme" << I << "⟩ := "
             << (Modes.empty() ? "relaxed_extreme_site env"
                               : "relaxed_extreme_in_site env " + Modes)
             << " (op:=." << Extreme << ") (op':=." << To
             << ") (by decide) (f:=." << formatName(MI, integer(MI[1]))
             << ") (by decide) (" << Coins[I] << ") ";
          EmitPrefix(I, X, "hExtreme", I, &Y);
          Coins[I] = "n" + std::to_string(I);
        }
      } else if (I + 1 < Source.size() && arr(Source[I + 1])[3] == "guard") {
        GuardedExtremes.emplace(Extreme, formatName(MI, integer(MI[1])));
        // For nnan legalization the IEEE ordering is the zero-coin choice.
        Coins[I] = "0";
      } else if (!Inputs.empty() &&
                 (Extreme == "minnum" || Extreme == "maxnum") &&
                 Extremes.count(Extreme == "minnum" ? "minnum_ieee"
                                                    : "maxnum_ieee")) {
        // Lean must establish a numeric operand at every step, including
        // intermediate results. Neither input is assumed to exclude NaNs.
        NumberFormats.insert(formatName(MI, integer(MI[1])));
        Coins[I] = "0";
      } else if (X == Y && !Extreme.ends_with("_ieee") && Coins[I] == "0") {
        OS << "  obtain ⟨n" << I << ",hSame" << I
           << "⟩ := same_extreme_site env (op:=." << Extreme
           << ") (by decide) (f:=." << formatName(MI, integer(MI[1]))
           << ") (by decide) ";
        EmitPrefix(I, X, "hSame", I);
        Coins[I] = "n" + std::to_string(I);
      } else if (!Env && Coins[I] == "0" &&
                 (Extreme == "minimum" || Extreme == "maximum" ||
                  Extreme == "minnum" || Extreme == "maxnum")) {
        // For two NaNs the source may propagate either original payload.
        // Ask Lean to construct a choice for the actual prefix value.
        unsigned Width = integer(MI[1]);
        auto Format = formatName(MI, Width);
        for (bool Left : {false, true}) {
          auto It = Inputs.find(integer((Left ? X : Y)[2]));
          if (It == Inputs.end() ||
              !FloatLiteral(Format, Width, It->second).isNaN())
            continue;
          OS << "  obtain ⟨n" << I << ",hNaN" << I
             << "⟩ := nan_extreme_site env (op:=." << Extreme
             << ") (by decide) (f:=." << Format << ") (by decide) "
             << (Left ? "true" : "false") << " 0x" << It->second << "#" << Width
             << " (by decide) ";
          EmitPrefix(I, Left ? Y : X, "hNaN", I);
          Coins[I] = "n" + std::to_string(I);
          NaNSites.push_back(I);
          break;
        }
      }
    }
    if (MI[3] == "G_FPTOSI" || MI[3] == "G_FPTOUI")
      Integers[integer(MI[2])] = MI[3] == "G_FPTOSI";
    if (MI[3] == "G_ANYEXT" && Coins[I] == "0") {
      const auto &Arg = arr(arr(MI[4])[0]);
      auto It = Integers.find(integer(Arg[2]));
      if (It != Integers.end()) {
        // Keep all output bits. A widened conversion determines which
        // high bits the source may choose for its narrow result.
        OS << "  obtain ⟨n" << I << ",hExt" << I
           << "⟩ := anyext_resize (w:=" << MI[1] << ") "
           << (It->second ? "true " : "false ");
        EmitPrefix(I, Arg, "hExt", I);
        Coins[I] = "n" + std::to_string(I);
      }
    }
    auto Op = fpArithmetic(*MI[3].getAsString());
    if (!Widths.empty() && (MI[3] == "G_FMA" || !Op.empty()) &&
        Coins[I] == "0") {
      const auto &Args = arr(MI[4]);
      unsigned W = integer(MI[1]);
      for (unsigned K : {1u, 0u}) {
        unsigned R = integer(arr(Args[K])[2]);
        // A flagged addition can use negative zero as its neutral
        // operand. Keep the other input, including its NaN payload.
        if (Op == "add" && Flips.count(R) &&
            Flips.count(integer(arr(Args[1 - K])[2]))) {
          unsigned J = Flips.at(R);
          unsigned C = integer(arr(arr(arr(Source[J])[4])[0])[2]);
          if (Inputs.count(C) && Coins[J] == "0" &&
              APInt(W, Inputs.at(C), 16).isZero()) {
            Coins[J] = "1";
            NeutralSums.push_back(I);
            OS << "  obtain ⟨n" << I << ",hKeep" << I
               << "⟩ := neutral_site env (op:=.add) (f:=." << formatName(MI, W)
               << ") (left:=" << (K ? "false" : "true")
               << ") (c:=" << (uint64_t(1) << (W - 1))
               << ") (by decide) (by decide) ";
            unsigned Other = integer(arr(Args[1 - K])[2]);
            EmitPrefix(J, arr(arr(arr(Source[Flips.at(Other)])[4])[0]), "hKeep",
                       I);
            Coins[I] = "n" + std::to_string(I);
            break;
          }
        }
        if (!Inputs.count(R))
          continue;
        // Do not commit to a neutral witness for an arbitrary constant.
        // Other proofs may evaluate the operation on each select arm.
        auto C = FloatLiteral(formatName(MI, W), W, Inputs.at(R));
        if (!((Op == "add" && C.isNegZero()) ||
              (Op == "sub" && K && C.isPosZero()) ||
              ((Op == "mul" || (Op == "div" && K) || MI[3] == "G_FMA") &&
               C.isExactlyValue(1.0))))
          continue;
        // Lean checks neutrality and chooses a result using the actual
        // value of the other operand, including all earlier choices.
        if (MI[3] == "G_FMA") {
          unsigned Z = integer(arr(Args[2])[2]);
          if (!Inputs.count(Z) ||
              !FloatLiteral(formatName(MI, W), W, Inputs.at(Z)).isNegZero())
            continue;
          OS << "  obtain ⟨n" << I << ",hKeep" << I
             << "⟩ := neutral_fma_site env (f:=." << formatName(MI, W)
             << ") (by decide) " << (K ? "false" : "true") << " (one:=0x"
             << Inputs.at(R) << ") (negZero:=0x" << Inputs.at(Z)
             << ") (by decide) (by decide) ";
        } else
          OS << "  obtain ⟨n" << I << ",hKeep" << I
             << "⟩ := neutral_site env (op:=." << Op << ") (f:=."
             << formatName(MI, W) << ") (left:=" << (K ? "false" : "true")
             << ") (c:=0x" << Inputs.at(R) << ") (by decide) (by decide) ";
        EmitPrefix(I, arr(Args[1 - K]), "hKeep", I);
        Coins[I] = "n" + std::to_string(I);
        break;
      }
    }
    if (MI[3] == "G_FPEXT")
      Extensions[integer(MI[2])] = I;
    if (MI[3] != "G_FPTRUNC" || Coins[I] != "0")
      continue;
    auto It = Extensions.find(integer(arr(arr(MI[4])[0])[2]));
    if (It == Extensions.end())
      continue;
    unsigned J = It->second;
    const auto &Ext = arr(Source[J]);
    const auto &Arg = arr(arr(Ext[4])[0]);
    unsigned W = integer(Arg[1]);
    if (Coins[J] != "0" || W != integer(MI[1]) ||
        formatName(Ext, W) != formatName(MI, W))
      continue;
    unsigned B = integer(Ext[1]);
    auto AName = formatName(Ext, W);
    if (Env && (flushMode(*Env, W, true) != ".ieee" ||
                (flushMode(*Env, B, true) != ".ieee" &&
                 (B != 32 || AName != "half")) ||
                (AName == "bfloat" && B == 64 &&
                 flushMode(*Env, 32, true) != ".ieee")))
      continue;
    OS << "  obtain ⟨n" << I << ",m" << I << ",hTrip" << I << "⟩ := ";
    if (Env) {
      auto Input = flushMode(*Env, B, true);
      const auto *Keeps =
          Input == ".ieee" ? "(Keeps.ieee _ _)" : "(Keeps.half _)";
      OS << "tripIn_site (a:=." << AName << ") (b:=." << formatName(Ext, B)
         << ") (p:=" << flushMode(*Env, B, false) << ") (i:=" << Input
         << ") (w:=" << Input << ") (u:="
         << (AName == "bfloat" && B == 64 ? flushMode(*Env, 32, false)
                                          : ".ieee")
         << ") (o:=" << flushMode(*Env, W, false)
         << ") (FPConvert.trip_pairs (by decide)) " << Keeps << " " << Keeps
         << " (by decide) env ";
    } else
      OS << "FPConvert.trip_site (a:=." << formatName(Ext, W) << ") (b:=."
         << formatName(Ext, integer(Ext[1])) << ") (by decide) env ";
    EmitPrefix(J, Arg, "hTrip", I);
    Coins[J] = "n" + std::to_string(I);
    Coins[I] = "m" + std::to_string(I);
  }
  // Widening may replace an observed undef with the result of an extra
  // arithmetic lane. Its choice number alone does not give its value.
  std::string Picks;
  std::set<unsigned> Picked;
  for (auto [Loc, I] : Before) {
    const auto &MI = arr(Source[I]);
    if (MI[3] != "G_IMPLICIT_DEF" || !After.count(Loc) ||
        arr(Target[After.at(Loc)])[3] == "G_IMPLICIT_DEF" ||
        !Picked.insert(I).second)
      continue;
    Coins[I] = "nPick" + std::to_string(I);
    std::string Fact = "hPick" + std::to_string(I);
    Picks += " " + Fact;
    Facts += ", " + Fact;
    OS << "  obtain ⟨" << Coins[I] << "," << Fact
       << "⟩ := FPConvert.pick_output " << MI[1] << " " << Loc
       << " (fpRun env afterA ns s) rfl\n";
  }
  std::string At = Picks.empty() ? "" : " at" + Picks + " ⊢";
  bool Packed =
      Defined && llvm::any_of(Target, [](const V &Step) {
        return arr(Step)[3] == "G_OR" || arr(Step)[3] == "G_MERGE_VALUES";
      });
  std::string PackFacts =
      "siteValue, siteValue₂, Op.eval, FPConvert.pack_or, FPConvert.part_low, "
      "FPConvert.part_high, FPConvert.unpack_low, FPConvert.unpack_high, "
      "show (Value.val 0#32) = resizeVal false (.val 0#16) by rfl";
  if (Packed) {
    // A packed result can define the upper bits of an old ANYEXT. Use
    // one witness per source instruction, shared by all its observers.
    for (auto [Loc, I] : Before) {
      const auto &MI = arr(Source[I]);
      if (MI[3] != "G_ANYEXT" || Coins[I] != "0")
        continue;
      const auto &Arg = arr(arr(MI[4])[0]);
      OS << "  obtain ⟨n" << I << ",hWord" << I
         << "⟩ := FPConvert.anyext_output (v:=" << Arg[1] << ") (w:=" << MI[1]
         << ") (by decide) " << Loc << " (fpRun env afterA ns s) rfl\n"
         << "  simp [Regs.env, Regs.set, siteRegs, siteRegs₂, siteRegs₃, "
            "FPWide.format, Expr.eval, "
            "FPFormat.half, FPFormat.single, FPFormat.double, "
         << PackFacts << Facts << "] at hWord" << I << "\n";
      Coins[I] = "n" + std::to_string(I);
      PackFacts += ", hWord" + std::to_string(I);
    }
  }
  OS << "  refine ⟨[";
  llvm::interleaveComma(Coins, OS);
  OS << R"(], .inr ⟨_, _, rfl, rfl, ?_⟩⟩
  have h16 := canonSite_last (f:=.half) (by decide) env
  have h32 := canonSite_last (f:=.single) (by decide) env
  have h64 := canonSite_last (f:=.double) (by decide) env
  have k16 := @canonSite_number .half
  have k32 := @canonSite_number .single
  have k64 := @canonSite_number .double
  simp only [FPFormat.half, FPFormat.single, FPFormat.double] at h16 h32 h64 k16 k32 k64
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  -- Resolve concrete reads before splitting the outputs. Expanding the entire
  -- register file per lane also repeatedly normalizes long lists of choices.
  simp (disch := decide) only [FPFormat.bfloat, FPFormat.half, FPFormat.single, FPFormat.double,
    siteRegs, siteRegs₂, siteRegs₃, FPWide.format, FPMark.format, Expr.eval, Regs.env, ↓Regs.set_same, ↓Regs.set_other, Pieces.eval_more, Pieces.eval_last])"
     << At << R"(
  try simp only [List.tail_cons, List.headD_cons, List.headD_eq_head?_getD, List.head?_tail, List.getElem?_tail,
    Nat.reduceAdd, BitVec.ofNat_eq_ofNat])"
     << At << "\n";
  bool Words = splitsWords(Source) || splitsWords(Target);
  if (Words)
    OS << "  try simp only [joinWords, joinHalfwords]\n";
  if (!Picks.empty())
    OS << "  simp [siteValue, siteValue₂] at" << Picks << "\n";
  for (StringRef Format : SignFormats) {
    OS << "  have keep_" << Format << " := keep_sign env ." << Format
       << "\n  simp only [FPFormat." << Format << ", FPFormat.width] at keep_"
       << Format << "\n";
    Facts += (", keep_" + Format).str();
  }
  OS << R"(  repeat' apply And.intro
  all_goals
    try simp [FPBits.doubleNeg)"
     << Facts << "]\n";
  for (unsigned I : NeutralSums)
    OS << "    try erw [hKeep" << I << "]\n";
  OS << R"(    try simp only [Op.eval, band, strict_assoc BitVec.and_assoc]
    first
)";
  // Subtraction and addition may admit different extra NaN payloads.
  // Normalize only under a result guard that excludes both NaN classes.
  for (StringRef Format : Subtractions) {
    if (!Guarded || Format == "bfloat")
      continue;
    OS << "    | have hFlip := flip_neg (f:=." << Format
       << ") (by decide) env\n"
          "      have hSub := sub_neg_result (f:=."
       << Format
       << ") (by decide) env\n"
          "      simp only [FPFormat."
       << Format
       << ", FPFormat.width] at hFlip hSub\n"
          "      simp (disch := decide) only [hFlip, number_neg, hSub]\n"
          "      exact Refines.refl _\n";
  }
  for (unsigned I : NaNSites)
    OS << "    | exact hNaN" << I << "\n";
  for (StringRef Format : NumberFormats) {
    OS << "    | have hmin := number_extreme_site (f:=." << Format
       << ") (by decide) (op:=.minnum) (ieee:=.minnum_ieee) rfl rfl rfl env\n"
          "      have hmax := number_extreme_site (f:=."
       << Format
       << ") (by decide) (op:=.maxnum) (ieee:=.maxnum_ieee) rfl rfl rfl env\n"
          "      simp only [FPFormat.half, FPFormat.single, FPFormat.double] "
          "at hmin hmax\n";
    if (Packed)
      OS << "      try simp only [FPConvert.unpack_low, FPConvert.unpack_high, "
            "Op.eval]\n";
    OS << "      try simp (disch := decide) only [k16, k32, k64]\n"
          "      simp (disch := first | decide | simp (disch := decide) only "
          "[hmin, hmax]) only [hmin, hmax]\n";
    if (Packed)
      OS << "      try simp [siteValue₃, FPConvert.pack_or, "
            "FPConvert.part_low, FPConvert.part_high, Op.eval]\n";
    OS << "      exact Refines.refl _\n";
  }
  for (auto [From, Format] : GuardedExtremes) {
    StringRef To = From.starts_with("min") ? "minnum_ieee" : "maxnum_ieee";
    if (!Extremes.count(To))
      continue;
    unsigned J = Extremes.at(To).front();
    bool Keep = J + 1 < Target.size() && arr(Target[J + 1])[3] == "guard";
    OS << "    | exact (nnan_extreme_site (f:=." << Format << ") nan_" << Format
       << " (op:=." << From << ") (ieee:=." << To << ") rfl rfl _ _ _ _)."
       << (Keep ? 1 : 2) << "\n";
  }
  if (Guarded) {
    OS << R"(    | exact select_rejected_arm (by decide +kernel)
    | simp only [classify_required]
      try apply mono1 (f:=resizeVal false) (y:=.val 0#1) rfl
      repeat' first | (apply excluded_class; decide +kernel) | apply drop_requirement
      done
)";
  }
  // Fold the ordinary result even under a sign operation on a later use.
  if (Widths.empty() && HasExtreme && !Signs.empty())
    OS << R"(    | erw [chosen_wide_site (n:=0) (by decide +kernel)]
      apply refines_iff.mpr
      decide +kernel
)";
  // Split the shared condition on both sides, including poison. Only
  // discharge closed arms when the selected payload is environment independent.
  if (Select && (Arithmetic || HasExtreme))
    OS << R"(    | unfold choose
      split
      all_goals try simp_all only
      all_goals try split
      all_goals try erw [chosen_arith_site (by decide +kernel)]
      all_goals try erw [chosen_wide_site (n:=0) (by decide +kernel)]
      all_goals first | exact refines_iff.mpr (.inl rfl) | (apply refines_iff.mpr; decide +kernel)
)";
  if (Widths.empty() && Arithmetic && (Guarded || Flip)) {
    OS << "    | try simp only [FPMark.run, siteValue]\n";
    for (const auto &Step : Source) {
      auto Op = fpArithmetic(*arr(Step)[3].getAsString());
      if (!Op.empty())
        OS << "      try erw [chosen_arith_site (op:=." << Op << ")]\n";
    }
    OS << "      all_goals first | decide +kernel | (apply refines_iff.mpr; "
          "decide +kernel)\n";
  }
  if (Guarded)
    OS << R"(    | try apply mono1 (f:=resizeVal false) rfl
      repeat' apply drop_requirement
      exact Refines.refl _
)";
  // Evaluate the inner bound first, then prove that the next site is
  // independent of both the environment and the target's choice.
  if (Selection && HasExtreme && Widths.empty())
    OS << R"(    | conv => lhs; erw [exact_wide_site (n:=0), exact_wide_site] <;> try tactic => decide +kernel
      conv => rhs; erw [exact_wide_site] <;> try tactic => decide +kernel
      exact Refines.refl _
)";
  if (FixedMad)
    OS << R"(    | erw [chosen_wide_site (o:=.moded _ _ (.arith .mul) _)]
      · apply refines_iff.mpr
        right
        apply fixed_wide_site
        decide +kernel
      · decide +kernel
)";
  if (Env)
    OS << R"(    | first | erw [chosen_cast_site] | erw [chosen_canon_site]
      · apply refines_iff.mpr
        right
        decide +kernel
      · decide +kernel
)";
  if (FixedArithmetic)
    OS << R"(    | try apply mono1 (f:=resizeVal false) rfl
      apply refines_iff.mpr
      right
      -- Match the site before unification can unfold a closed square root.
      first
      | (conv => lhs; pattern siteValue₂ ..)
        apply fixed_arith_site
      | (conv => lhs; pattern siteValue₃ ..)
        apply fixed_wide_site
      | apply fixed_root_site
      decide +kernel
)";
  OS << R"(    | exact Refines.refl _
)";
  // A part of the conversion can have no effect on this operand.
  if (Byte)
    OS << "    | byteFold\n      exact Refines.refl _\n";
  if (Widths.empty() && !Fused.empty())
    OS << R"(    | erw [exact_arith_site (op:=.mul), exact_arith_site (op:=.add)]
      try erw [exact_wide_site]
      all_goals
        first
        | apply refines_iff.mpr
          right
          decide +kernel
        | decide +kernel
        | exact Refines.refl _
)";
  OS << R"(    | exact refines_iff.mpr (.inl rfl)
)";
  if (Scale)
    OS << R"(    | open scoped GMIR.FactFolds in decide +kernel
    | refine closed_arith_site (f:=.double) ?_
      decide +kernel
)";
  if (Binding.get("approximate"))
    OS << R"(    | rw [Reciprocal.exact_site (by decide +kernel)]
      decide +kernel
)";
  // One of the first two operands is a number, so they can change places. A
  // result of 16 bits is observed in a wider register.
  for (StringRef Format : Medians)
    for (StringRef Side : {"inl", "inr"})
      for (StringRef Step :
           {"", "apply mono1 (f:=resizeVal false) rfl\n      "})
        OS << "    | " << Step
           << "exact refines_iff.mpr (.inr (median_exchange (f:=." << Format
           << ") (by decide) _ _ _ _ _ (." << Side
           << " ⟨_, rfl, by decide +kernel⟩)))\n";
  // The IEEE result is observed only on ordered inputs. The source can
  // choose a canonical NaN on the other path with zero choice bits.
  for (StringRef Op : {"minnum_ieee", "maxnum_ieee"}) {
    if (!Extremes.count(Op))
      continue;
    for (StringRef Format : Formats) {
      if (Format == "bfloat")
        continue;
      OS << "    | ";
      if (Packed)
        OS << "try simp only [siteValue₃, FPConvert.unpack_low, "
              "FPConvert.unpack_high, Op.eval]\n      ";
      OS << "erw [ordered_extreme_site (f:=." << Format << ") classBit_"
         << Format << " (op:=." << (Op == "minnum_ieee" ? "minimum" : "maximum")
         << ") (ieee:=." << Op
         << ") rfl rfl rfl]\n      exact Refines.refl _\n";
    }
  }
  if (Packed)
    OS << "    | simp [" << PackFacts << "]\n      exact Refines.refl _\n";
  if (Guarded)
    OS << "    | exact refines_iff.mpr (.inr (FPConvert.extend_half_nnan _ _ _ "
          "_ _))\n";
  if (Compare)
    OS << R"(    | have xorZero {w : Nat} (x : Value w) : bxor x (.val (BitVec.ofNat w 0)) = x := by
        cases x <;> simp [bxor, strict]
      have orZero {w : Nat} (x : Value w) : bor x (.val (BitVec.ofNat w 0)) = x := by
        cases x <;> simp [bor, strict]
      simp only [xorZero, orZero]
      exact Refines.refl _
    | have promoted := @FPConvert.compare_half
      simp only [FPFormat.half, FPFormat.single] at promoted
      simp only [promoted, FPConvert.unpack_low, FPConvert.unpack_high]
      exact Refines.refl _
)";
  if ((Compare || (Guarded && !Arithmetic)) && !Defined && Widths.size() <= 8) {
    // Split only the inputs that reach this observation. fpFold reasons
    // about ordered and unordered outcomes after the poison cases.
    OS << "    | skip\n";
    for (auto [I, W] : llvm::enumerate(Widths))
      OS << "      all_goals try\n        conv => pattern s " << W << " "
         << 1048576 + I << "\n        cases s " << W << " " << 1048576 + I
         << "\n";
    if (Guarded)
      OS << "      all_goals try simp only [classify_required]\n";
    if (Arithmetic)
      OS << "      all_goals try simp only [siteValue₂, siteValue]\n";
    if (Formats.count("bfloat"))
      OS << R"(      all_goals
        try simp only [resizeVal, show shift (· <<< ·) (.poison : Value 32) (.val 16#32) = .poison by rfl]
        first
        | fpEval
          all_goals first | exact True.intro | (fpSplit <;> decide)
        | fpFold
)";
    else
      OS << "      all_goals fpFold\n";
    OS << "      done\n";
  }
  if (Words)
    OS << "    | exact lowPart _ _ rfl\n    | exact highPart _ _ rfl\n";
  OS << R"(    | have viaHalf := @FPConvert.integer_half
      simp only [FPFormat.half, FPFormat.single] at viaHalf
      simp (disch := decide) only [FPConvert.mask_integer, convertExtended, convertZeroExtended, viaHalf]
      exact Refines.refl _
    | rw [FPConvert.convert_bit]
      exact Refines.refl _
    | exact FPGuard.convert_nneg _
    | exact FPConvert.saturateValue _ _
    | exact FPConvert.widen_integer (by decide) (by decide) _ _
    | apply Refines.trans (FPConvert.widen_integer (w:=32) (by decide) (by decide) _ _)
      exact FPConvert.extend_half (by decide) _ _ _ _
    | exact FPConvert.truncate_widened (by decide) (by decide) _ _
    | apply Refines.trans (FPConvert.truncate_widened (w:=32) (by decide) (by decide) _ _)
      apply mono1 (f:=resizeVal false) rfl
      exact FPConvert.extend_half (by decide) _ _ _ _
    | apply Refines.trans (FPConvert.narrow_half _ _)
      apply mono1 rfl
      refine Refines.trans ?_ (FPConvert.extend_half (w:=32) (by decide) _ _ _ _)
      apply refines_iff.mpr
      right
      congr 1
      all_goals simp [mergeStep, resizeVal, shift]
      all_goals
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp [hi]
        grind
    | apply mono1 (f:=resizeVal false) rfl
      exact FPConvert.saturateValue _ _
    | simp only [Refines]; decide +kernel
)";
  if (Defined)
    OS << R"(    | simp [Refines, FPBits.signOp, Op.eval, band, bxor, strict, mergeStep, resizeVal, extractBits,
        BitVec.ushiftRight_xor_distrib, BitVec.ushiftRight_and_distrib]
      congr 1 <;> first | decide +kernel | (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]; grind)
)";
  if (FromInt && ToInt && Widths.size() == 1)
    OS << "    | cases s " << array(Binding, "widths")[0]
       << " 1048576 <;> roundTrips\n";
  // The kernel unfolds each conversion.
  StringRef Decide = Scale ? "decide" : "decide +kernel";
  OS << "    | try simp (disch := " << Decide
     << ") only [h16, h32, h64, k16, k32, k64]\n"
     << "      try simp (disch := " << Decide
     << R"() only [resizeVal, siteValue, castRun_value]
      exact Refines.refl _
)";
}
} // namespace mir
