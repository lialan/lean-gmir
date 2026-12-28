//===- Canonicalize.cpp - Observable floating-point choices ---------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "Control.h"
#include "llvm/ADT/FloatingPointMode.h"
#include "llvm/AsmParser/Parser.h"
#include "llvm/IR/Module.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Support/YAMLParser.h"

namespace mir {
// Check the IR contract independently of the machine's denormal controls.
bool hasIEEEEnvironment(StringRef ModuleText, StringRef Name) {
  SourceMgr SM;
  yaml::Stream Docs(ModuleText, SM);
  auto Doc = Docs.begin();
  if (Doc == Docs.end())
    return false;
  auto *IR = dyn_cast_or_null<yaml::BlockScalarNode>(Doc->getRoot());
  if (!IR)
    return false;
  LLVMContext Context;
  SMDiagnostic Error;
  auto M = parseAssemblyString(IR->getValue(), Error, Context);
  auto *F = M ? M->getFunction(Name) : nullptr;
  if (!F || F->isDeclaration() || F->hasFnAttribute(Attribute::StrictFP) ||
      F->getDenormalFPEnv() != DenormalFPEnv::getDefault() ||
      (F->getCallingConv() != CallingConv::C &&
       F->getCallingConv() != CallingConv::AMDGPU_KERNEL))
    return false;
  for (Attribute Attr : F->getAttributes().getFnAttrs()) {
    if (!Attr.isStringAttribute())
      continue;
    StringRef Key = Attr.getKindAsString();
    if (Key.starts_with("denormal-fp-math") ||
        (Key.ends_with("-fp-math") && Attr.getValueAsString() != "false") ||
        (Key == "amdgpu-ieee" && Attr.getValueAsString() != "true"))
      return false;
  }
  return true;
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
    OS << "def regs : List (Nat × Nat × Nat) := [";
    interleaveComma(array(Binding, "entry"), OS, [&](const V &Port) {
      unsigned I = integer(arr(Port)[1]);
      OS << "(32," << (1048576 + I) << ","
         << (I                    ? "0"
             : Narrow == "bfloat" ? "0x7f81"
             : Narrow == "half"   ? "0x7c01"
                                  : "0x7f800001")
         << ")";
    });
    OS << "]\ndef coins : List (List Nat) := List.replicate " << New.size()
       << " []\ntheorem programVerified : beforeP.Refuted afterP :=\n"
       << "  FPProgram.refuted_of_refutes (z:=regs) (fuel:=" << Old.size()
       << R"() (coins:=coins) (by decide +kernel)
#eval IO.println ("WITNESS " ++ (GMIR.witnessJson (regs,
  ((beforeP.at .none).traceEnd coins (entryRegs regs), (afterP.at .none).traceEnd coins (entryRegs regs)))).compress)
)";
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
    const auto &Arg = arr(arr(MI[4])[0]);
    unsigned Dst = integer(MI[2]);
    if (Arg[0] == "lit")
      Values[Dst] = *Arg[2].getAsString();
    else if (MI[3] == "COPY" && Values.count(integer(Arg[2])))
      Values[Dst] = Values.at(integer(Arg[2]));
    else
      Values.erase(Dst);
  }
  return Values;
}

// Track the last choice reaching each output through unary operations.
// This map only proposes witnesses. Lean executes the full instructions,
// including earlier choices and all intermediate register writes.
static std::map<unsigned, unsigned> emitBlock(raw_ostream &OS, StringRef Name,
                                              const O &P) {
  std::map<unsigned, unsigned> Sites;
  OS << "def " << Name << "A : List FPInst := [";
  for (auto [I, Value] : llvm::enumerate(array(P, "insts"))) {
    const auto &MI = arr(Value);
    unsigned Width = integer(MI[1]), Dst = integer(MI[2]);
    const auto &Arg = arr(arr(MI[4])[0]);
    if (I)
      OS << ",\n";
    if (isCast(MI) || MI[3] == "G_FCANONICALIZE") {
      if (isCast(MI))
        emitCast(OS, MI);
      else
        OS << ".canon ." << formatName(MI, Width) << " " << Dst << " "
           << Arg[2];
      Sites[Dst] = I;
    } else if (MI[3] == "G_FMA") {
      OS << ".wide (.fma ." << formatName(MI, Width) << ") " << Dst;
      for (const auto &Input : arr(MI[4]))
        OS << " " << arr(Input)[2];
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
  OS << "]\ndef " << Name << "P := oneBlock \"" << str(P, "terminal") << "\" [";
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

void emitCanonicalization(raw_ostream &OS, const O &Binding, bool Negative) {
  const auto &Programs = array(Binding, "effects");
  const auto &Old = obj(Programs[0]);
  auto Before = emitBlock(OS, "before", Old);
  const auto &New = obj(Programs[1]);
  auto After = emitBlock(OS, "after", New);
  const auto &Source = array(Old, "insts");
  const auto &Target = array(New, "insts");
  if (Negative) {
    // A signaling NaN distinguishes a raw copy from every quiet result.
    std::set<StringRef> Narrow;
    for (const auto *Code : {&Source, &Target})
      for (const auto &Step : *Code) {
        auto &MI = arr(Step);
        if ((isCast(MI) || MI[3] == "G_FCANONICALIZE") &&
            arr(arr(MI[4])[0])[1] == 16)
          Narrow.insert(formatName(MI, 16));
      }
    OS << "def regs : List (Nat × Nat × Nat) := [";
    for (auto [I, W] : llvm::enumerate(array(Binding, "widths"))) {
      if (I)
        OS << ",";
      OS << "(" << W << "," << (1048576 + I) << ","
         << (Narrow.size() > 1 ? "0x3c00"
             : !Narrow.empty() && integer(W) >= 16
                 ? (Narrow.count("half") ? "0x7c0f" : "0x7f8f")
             : W == 16 ? "0x7c01"
             : W == 32 ? "0x7f800001"
             : W == 64 ? "0x7ff0000000000001"
                       : "0")
         << ")";
    }
    // Independent casts may choose opposite NaN signs.
    OS << "]\ndef targetCoins : List (List Nat) := [[";
    unsigned Casts = 0;
    for (auto [I, Step] : llvm::enumerate(Target)) {
      if (I)
        OS << ",";
      OS << (isCast(arr(Step)) ? Casts++ % 2 : 0);
    }
    OS << R"(]]
theorem programVerified : beforeP.Refuted afterP :=
  FPProgram.refuted_of_refutes (z:=regs) (fuel:=1) (coins:=targetCoins) (by decide +kernel)
#eval IO.println ("WITNESS " ++ (GMIR.witnessJson (regs,
  ((beforeP.at .none).traceEnd [[]] (entryRegs regs), (afterP.at .none).traceEnd targetCoins (entryRegs regs)))).compress)
)";
    return;
  }
  std::vector<std::string> Coins(Source.size(), "0");
  auto Match = [&](unsigned I, unsigned J) {
    Coins[I] = "ns[" + std::to_string(J) + "]?.getD 0";
  };
  // A binary consumer may hide the correspondence from the output map.
  // Multiple old sites can use the same target choice after CSE.
  for (StringRef Op : {"G_FPEXT", "G_FPTRUNC", "G_ANYEXT", "G_FMA"}) {
    SmallVector<unsigned> Sites;
    for (auto [I, Step] : llvm::enumerate(Target))
      if (arr(Step)[3] == Op)
        Sites.push_back(I);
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
  auto Inputs = literals(Source);
  auto Outputs = literals(Target);
  for (auto [Loc, I] : Before) {
    if (After.count(Loc)) {
      Match(I, After.at(Loc));
      continue;
    }
    const auto &MI = arr(Source[I]);
    const auto &Arg = arr(arr(MI[4])[0]);
    unsigned R = integer(Arg[2]);
    if (!isCast(MI) || !Inputs.count(R) || !Outputs.count(Loc))
      continue;
    // Test preferred, quieted and unchanged NaNs with either sign.
    // Target-specific extra payloads cannot justify a fold for every FPEnv.
    Coins[I].clear();
    raw_string_ostream Witness(Coins[I]);
    Witness << "([0,1,2,3,4,5].find? (fun k => (FPOp.cast ."
            << formatName(MI, integer(Arg[1])) << " ."
            << formatName(MI, integer(MI[1])) << ").fixed 0x" << Inputs.at(R)
            << " k == some 0x" << Outputs.at(Loc) << ")).getD 0";
  }
  OS << R"(theorem programVerified : beforeP.Refines afterP := by
  unfold beforeP afterP
  apply refines_of_entry
  intro env s ns
)";
  std::string Facts;
  // Use the actual prefix state, including its earlier choices. Reuse
  // the same coins for every reader, even if the round trip is folded.
  std::map<unsigned, unsigned> Extensions;
  for (auto [I, Step] : llvm::enumerate(Source)) {
    const auto &MI = arr(Step);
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
    OS << "  obtain ⟨n" << I << ",m" << I << ",hTrip" << I
       << "⟩ := FPConvert.trip_site (a:=." << formatName(Ext, W) << ") (b:=."
       << formatName(Ext, integer(Ext[1]))
       << ") (by decide) env (((fpRun env (beforeA.take " << J << ") [";
    llvm::interleaveComma(ArrayRef(Coins).take_front(J), OS);
    OS << "] s).getD s) " << W << " " << Arg[2] << ")\n"
       << "  simp [beforeA, fpRun, FPInst.step, ChoiceInst.run, Inst.exec, "
          "Expr.traps, "
          "Regs.env, Regs.set, siteRegs, Expr.eval, FPFormat.bfloat, "
          "FPFormat.half, "
          "FPFormat.single, FPFormat.double] at hTrip"
       << I << "\n";
    Coins[J] = "n" + std::to_string(I);
    Coins[I] = "m" + std::to_string(I);
    Facts += ", hTrip" + std::to_string(I);
  }
  OS << "  refine ⟨[";
  llvm::interleaveComma(Coins, OS);
  OS << R"(], .inr ⟨_, _, rfl, rfl, ?_⟩⟩
  intro o ho
  have h16 := canonSite_last (f:=.half) (by decide) env
  have h32 := canonSite_last (f:=.single) (by decide) env
  have h64 := canonSite_last (f:=.double) (by decide) env
  have k16 := @canonSite_number .half
  have k32 := @canonSite_number .single
  have k64 := @canonSite_number .double
  simp only [FPFormat.half, FPFormat.single, FPFormat.double] at h16 h32 h64 k16 k32 k64
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl)";
  if (const auto *List = Old.getArray("observations"))
    for (unsigned I = 1; I < List->size(); ++I)
      OS << " | rfl";
  OS << R"(
  all_goals
    simp [Expr.eval, FPBits.doubleNeg, Regs.env, siteRegs, Regs.set, FPFormat.bfloat, FPFormat.half, FPFormat.single, FPFormat.double)"
     << Facts << R"(]
    try simp only [Op.eval, band, strict_assoc BitVec.and_assoc]
    try simp (disch := decide +kernel) only [h16, h32, h64, k16, k32, k64]
    try simp (disch := decide +kernel) only [resizeVal, siteValue, castRun_value]
    exact Refines.refl _
)";
}
} // namespace mir
