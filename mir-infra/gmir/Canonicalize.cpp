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

// Track only the last choice reaching each physical output through COPYs.
// Lean executes the full instructions, including earlier choices and all
// intermediate register writes. A shared result must use one witness.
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
    if (MI[3] == "G_FCANONICALIZE") {
      OS << ".canon ."
         << (Width == 32   ? "single"
             : Width == 64 ? "double"
                           : "half")
         << " " << Dst << " " << Arg[2];
      Sites[Dst] = I;
    } else {
      OS << ".base (.det ";
      emitInstruction(OS, MI);
      OS << ")";
      if (MI[3] == "COPY" && Sites.count(integer(Arg[2])))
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
  auto After = emitBlock(OS, "after", obj(Programs[1]));
  if (Negative) {
    // A signaling NaN distinguishes a raw copy from every quiet result.
    OS << "def regs : List (Nat × Nat × Nat) := [";
    for (auto [I, W] : llvm::enumerate(array(Binding, "widths"))) {
      if (I)
        OS << ",";
      OS << "(" << W << "," << (1048576 + I) << ","
         << (W == 16   ? "0x7c01"
             : W == 32 ? "0x7f800001"
             : W == 64 ? "0x7ff0000000000001"
                       : "0")
         << ")";
    }
    OS << R"(]
theorem programVerified : beforeP.Refuted afterP :=
  FPProgram.refuted_of_refutes (z:=regs) (fuel:=1) (coins:=[[]]) (by decide +kernel)
#eval IO.println ("WITNESS " ++ (GMIR.witnessJson (regs,
  ((beforeP.at .none).traceEnd [[]] (entryRegs regs), (afterP.at .none).traceEnd [[]] (entryRegs regs)))).compress)
)";
    return;
  }
  std::map<unsigned, unsigned> Coins;
  for (auto [Loc, Site] : Before)
    if (After.count(Loc))
      Coins.emplace(Site, After.at(Loc));
  OS << R"(theorem programVerified : beforeP.Refines afterP := by
  unfold beforeP afterP
  apply refines_of_entry
  intro env s ns
  refine ⟨[)";
  for (unsigned I = 0; I < array(Old, "insts").size(); ++I) {
    if (I)
      OS << ",";
    if (Coins.count(I))
      OS << "ns[" << Coins.at(I) << "]?.getD 0";
    else
      OS << "0";
  }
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
    simp [Regs.env, siteRegs, Regs.set, FPFormat.half, FPFormat.single, FPFormat.double]
    try simp (disch := decide +kernel) only [h16, h32, h64, k16, k32, k64]
    exact Refines.refl _
)";
}
} // namespace mir
