//===- Selected.cpp - Check selected SSA at physical COPY boundaries ------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "Binding.h"
#include "llvm/CodeGen/MachineInstr.h"
#include <optional>

namespace mir {
static std::optional<unsigned> vgpr(StringRef Name) {
  unsigned N;
  if (!Name.consume_front("VGPR") || Name.getAsInteger(10, N) || N >= 256)
    return std::nullopt;
  return N;
}

static bool reg(const O &Op, bool Def, bool Implicit = false, int Tied = -1) {
  return num(Op, "kind") == MachineOperand::MO_Register &&
         flag(Op, "def") == Def && flag(Op, "readsReg") != Def &&
         flag(Op, "implicit") == Implicit && !num(Op, "sub") &&
         !flag(Op, "debug") && !flag(Op, "undef") && !flag(Op, "internal") &&
         !flag(Op, "earlyClobber") && !flag(Op, "dead") &&
         Op.getInteger("tiedTo").value_or(-1) == Tied;
}

static bool immediate(const O &Op, unsigned Limit, unsigned &Value) {
  return num(Op, "kind") == MachineOperand::MO_Immediate &&
         !num(Op, "targetFlags") &&
         !StringRef(str(Op, "imm")).getAsInteger(10, Value) && Value <= Limit;
}

namespace {
// Map one SSA definition through its unique architectural write. Every other
// write must restore the original physical word, including on inactive lanes.
struct Block {
  std::map<unsigned, unsigned> Inputs, Outputs;
  std::optional<unsigned> Result;
  A Code, Returns;
  std::string Flags;

  bool decode(const O &Facts, bool Machine, O &Location) {
    const auto *GPU = Facts.getObject("amdgpu");
    auto Properties = str(Facts, "properties");
    StringRef Props(Properties);
    if (snapshotVersion(Facts) < 5 || !GPU || num(*GPU, "waveSize") != 32 ||
        flag(*GPU, "wholeWave") || flag(*GPU, "initWholeWave") ||
        !flag(Facts, "ssa") || Props.contains("FailsVerification") ||
        Props.contains("NoVRegs") ||
        (Machine && !Props.contains("RegBankSelected")) ||
        (Props.contains("RegBankSelected") && !Props.contains("Legalized")) ||
        array(Facts, "blocks").size() != 1)
      return false;
    const auto &BB = obj(array(Facts, "blocks")[0]);
    if (flag(BB, "eh") || !array(BB, "succ").empty() ||
        !array(BB, "pred").empty())
      return false;
    std::set<unsigned> Live, Virtual;
    for (const auto &Entry : array(BB, "live")) {
      auto R = vgpr(str(obj(Entry), "reg"));
      if (!R || str(obj(Entry), "lanes") != "18446744073709551615" ||
          !Live.insert(*R).second)
        return false;
    }
    for (const auto &Entry : array(Facts, "vregs")) {
      const auto &VReg = obj(Entry);
      auto Class = VReg.getString("class"), Bank = VReg.getString("bank");
      auto Type = VReg.getString("llt");
      if (Machine ? (Class != "VGPR_32" || Bank || Type)
                  : (Class || (Bank && *Bank != "VGPR") ||
                     (Type != "i32" && Type != "s32")))
        return false;
      Virtual.insert(num(VReg, "vreg"));
    }
    const auto &Instructions = array(Facts, "mi");
    for (const auto &Inst : Instructions) {
      const auto &MI = obj(Inst);
      auto Op = str(MI, "mnemonic");
      const auto &Ops = array(MI, "operands");
      Location["mi"] = num(MI, "i");
      Location["opcode"] = Op;
      unsigned Bits = num(MI, "flags");
      if (flag(MI, "bundlePred") || flag(MI, "bundleSucc") ||
          !array(MI, "memory").empty() || flag(MI, "sideEffects") ||
          flag(MI, "load") || flag(MI, "store") || flag(MI, "call"))
        return false;
      for (const auto &Arg : Ops)
        if (auto R = obj(Arg).getInteger("vreg"); R && !Virtual.count(*R))
          return false;
      if (Op == "SI_RETURN") {
        if (&Inst != &Instructions.back() || Bits || !Result || Code.empty() ||
            Ops.size() != Outputs.size())
          return false;
        std::set<unsigned> Seen;
        for (const auto &Arg : Ops) {
          auto R = vgpr(obj(Arg).getString("phys").value_or(""));
          if (!R || !reg(obj(Arg), false, true) || !Outputs.count(*R) ||
              !Seen.insert(*R).second)
            return false;
          Returns.push_back(*R);
        }
        return true;
      }
      if (Code.size() > 3)
        return false;
      if (Op == "COPY") {
        if (Bits || Ops.size() != 2 || !reg(obj(Ops[0]), true) ||
            !reg(obj(Ops[1]), false))
          return false;
        auto R = vgpr(obj(Ops[Result ? 0 : 1]).getString("phys").value_or(""));
        auto Id = obj(Ops[Result ? 1 : 0]).getInteger("vreg");
        if (!R || !Id)
          return false;
        if (!Result) {
          if (!Live.count(*R) || !Inputs.emplace(*Id, *R).second)
            return false;
        } else {
          if (!Outputs.emplace(*R, *Id).second)
            return false;
          if (*Id == *Result) {
            if (Code[0] != V(nullptr))
              return false;
            Code[0] = *R;
          } else if (!Inputs.count(*Id) || Inputs.at(*Id) != *R)
            return false;
        }
        continue;
      }
      if (!Result) {
        bool Clamp = Op == "V_ADD_U32_e64";
        if ((Machine ? (!Clamp && Op != "V_ADD_U32_e32") : Op != "G_ADD") ||
            Ops.size() != (Machine ? (Clamp ? 5u : 4u) : 3u) ||
            (Bits & ~(unsigned(MachineInstr::NoUWrap) |
                      unsigned(MachineInstr::NoSWrap))))
          return false;
        unsigned Zero;
        if (Machine && (!reg(obj(Ops.back()), false, true) ||
                        obj(Ops.back()).getString("phys") != "EXEC" ||
                        (Clamp && !immediate(obj(Ops[3]), 0, Zero))))
          return false;
        for (unsigned I = 0; I < 3; ++I)
          if (!reg(obj(Ops[I]), I == 0) || !obj(Ops[I]).get("vreg"))
            return false;
        Result = num(obj(Ops[0]), "vreg");
        unsigned L = num(obj(Ops[1]), "vreg"), R = num(obj(Ops[2]), "vreg");
        if (Inputs.count(*Result) || !Inputs.count(L) || !Inputs.count(R))
          return false;
        Code = A{nullptr, Inputs.at(L), Inputs.at(R)};
        if (Bits)
          Flags = Bits == MachineInstr::NoUWrap   ? "nuw"
                  : Bits == MachineInstr::NoSWrap ? "nsw"
                                                  : "both";
        continue;
      }
      if (!Machine || Bits)
        return false;
      unsigned X, Y;
      if (Op == "S_CMP_EQ_U32" && Ops.size() == 3 &&
          immediate(obj(Ops[0]), 64, X) && immediate(obj(Ops[1]), 64, Y) &&
          reg(obj(Ops[2]), true, true) &&
          obj(Ops[2]).getString("phys") == "SCC") {
        Code.push_back(X);
        Code.push_back(Y);
      } else if (Op == "V_WRITELANE_B32" && Ops.size() == 4 &&
                 reg(obj(Ops[0]), true, false, 3) &&
                 reg(obj(Ops[3]), false, false, 0) &&
                 immediate(obj(Ops[1]), 64, X) &&
                 immediate(obj(Ops[2]), 31, Y)) {
        auto D = obj(Ops[0]).getString("phys");
        auto R = vgpr(D.value_or(""));
        if (!R || !Outputs.count(*R) || D != obj(Ops[3]).getString("phys"))
          return false;
        Code.push_back(*R);
        Code.push_back(X);
        Code.push_back(Y);
      } else
        return false;
    }
    return false;
  }

  O program() const {
    A Reads, Writes;
    for (auto [Id, R] : Inputs)
      Reads.push_back(A{Register(Id).virtRegIndex(), R});
    for (auto [R, Id] : Outputs)
      Writes.push_back(A{R, Register(Id).virtRegIndex()});
    return O{{"code", A(Code)},
             {"result", Register(*Result).virtRegIndex()},
             {"inputs", std::move(Reads)},
             {"outputs", std::move(Writes)},
             {"flags", Flags}};
  }
};
} // namespace

V bindSelected(const O &Old, const O &New, bool Cross, O &Location) {
  auto Gap = [](StringRef Why) -> V {
    return O{{"kind", "UNSUPPORTED"}, {"reason", Why.str()}};
  };
  if (str(Old, "cpu") != "gfx1250" ||
      str(Old, "triple") != "amdgcn-amd-amdhsa" ||
      !StringRef(str(Old, "layout")).starts_with("e-"))
    return Gap("selected target requires little-endian gfx1250 HSA");
  // The pinned GCNSubtarget prepends HSA defaults and disables the
  // other two sizes when Wave32 is explicitly requested.
  auto Features = str(Old, "features");
  StringRef Options(Features);
  if (!Options.consume_front("+load-store-opt,+enable-ds128,+flat-for-global,"
                             "+unaligned-access-mode,+trap-handler,"
                             "+enable-prt-strict-null,") ||
      (!Options.empty() &&
       Options != "-wavefrontsize16,-wavefrontsize64,+wavefrontsize32"))
    return Gap("unsupported selected subtarget features");
  Block Before, After;
  Location["side"] = "old";
  auto Unsupported = [&]() {
    auto Opcode = Location.getString("opcode");
    return Gap(Opcode ? ("unsupported selected block at " + *Opcode).str()
                      : "unsupported selected block context");
  };
  if (!Before.decode(Old, !Cross, Location) || Before.Code[0] == V(nullptr))
    return Unsupported();
  Location = O{{"side", "new"}};
  if (!After.decode(New, true, Location) || After.Code[0] == V(nullptr))
    return Unsupported();
  if (Before.Returns != After.Returns)
    return Gap("different SI_RETURN locations");
  if ((!Cross && !Before.Flags.empty()) ||
      (!After.Flags.empty() &&
       (!Cross || Before.Flags != After.Flags || Before.Code != After.Code)))
    return Gap("unmatched selected overflow flags");
  std::set<unsigned> Reads, Frame;
  for (auto *B : {&Before, &After})
    for (auto [Id, R] : B->Inputs)
      Reads.insert(R);
  Frame = Reads;
  for (const auto &R : Before.Returns)
    Frame.insert(integer(R));
  A Entry;
  for (unsigned R : Frame)
    Entry.push_back(
        O{{"vgpr", R},
          {"origin", Reads.count(R) ? "physicalLiveIn" : "incomingFrame"}});
  return O{{"kind", "Selected"},
           {"selected", Cross ? "gmir-to-machine-v1" : "machine-v1"},
           {"target", "amdgcn-amd-amdhsa/gfx1250"},
           {"features", Features},
           {"waveSize", 32},
           {"entry", std::move(Entry)},
           {"returns", std::move(Before.Returns)},
           {"observations",
            "SI_RETURN, full register frame, memory and continuation"},
           {"assumptions",
            A{"shared physical live-ins with arbitrary defined bits",
              "shared defined incoming frame preserved on inactive lanes",
              "one ready Wave32, bank zero, full allocation, EXEC covered by "
              "write mask",
              "no external writes or intermediate observations"}},
           {"old", Before.program()},
           {"new", After.program()}};
}

static void emitCode(raw_ostream &OS, StringRef Name, const O &Program) {
  const auto &Code = array(Program, "code");
  OS << "def " << Name << " : Code := ⟨⟨" << integer(Code[0]) << ", "
     << integer(Code[1]) << ", " << integer(Code[2]) << "⟩, "
     << (Code.size() == 3   ? ".done"
         : Code.size() == 5 ? ".compare"
                            : ".writeLane");
  for (unsigned I = 3; I < Code.size(); ++I)
    OS << " " << integer(Code[I]);
  OS << ", " << num(Program, "result") << ", " << num(Program, "result")
     << "⟩\n";
}

// Search sparse assignments for the differing cell. Only a kernel proof of
// Separates for the two actual programs can promote a candidate to REFUTED.
static bool emitWitness(raw_ostream &OS, const A &Left, const A &Right) {
  std::set<unsigned> Words, Destinations, Lanes{0};
  for (const auto *Code : {&Left, &Right}) {
    for (unsigned I = 0; I < 3; ++I)
      Words.insert(integer((*Code)[I]));
    Destinations.insert(integer((*Code)[0]));
    if (Code->size() == 6) {
      Words.insert(integer((*Code)[3]));
      Destinations.insert(integer((*Code)[3]));
      Lanes.insert(integer((*Code)[5]));
    }
  }
  for (unsigned Lane : Lanes)
    for (bool Active : {false, true})
      for (unsigned Dst : Destinations)
        for (unsigned Word : Words)
          for (unsigned Value : {0u, 1u})
            for (bool SCC : {false, true}) {
              auto Read = [&](const A &Code) {
                auto Input = [&](unsigned R) { return Word == R ? Value : 0u; };
                unsigned Result = Input(Dst);
                if (Active && Dst == integer(Code[0]))
                  Result = Input(integer(Code[1])) + Input(integer(Code[2]));
                if (Code.size() == 6 && Dst == integer(Code[3]) &&
                    Lane == integer(Code[5]))
                  Result = integer(Code[4]);
                return std::make_pair(
                    Result, Code.size() == 5 ? Code[3] == Code[4] : SCC);
              };
              if (Read(Left) == Read(Right))
                continue;
              OS << "def witness : Witness := ⟨" << (Active ? 1u << Lane : 0u)
                 << ", " << (SCC ? "true" : "false") << ", [(" << Word << ", "
                 << Value << ")], " << Dst << ", " << Lane << "⟩\n";
              return true;
            }
  return false;
}

static std::string waveSource(const O &Binding, bool Refute) {
  const auto &Old = object(Binding, "old"), &New = object(Binding, "new");
  const auto &Left = array(Old, "code"), &Right = array(New, "code");
  bool Cross = str(Binding, "selected") == "gmir-to-machine-v1";
  auto Flags = str(Old, "flags");
  bool Retained = !str(New, "flags").empty();
  A Swapped = Left;
  std::swap(Swapped[1], Swapped[2]);
  bool Swap = Left != Right && Swapped == Right;
  if (Refute ? (!Flags.empty() || Swap || Left == Right)
             : (!Swap && Left != Right))
    return {};
  std::string Source;
  raw_string_ostream OS(Source);
  OS << "import GMIR.Machine.Selected\nimport Lean.Util.CollectAxioms\n"
        "import Lean.Elab.Command\nopen GMIR.Machine.Selected\n";
  emitCode(OS, "before", Old);
  emitCode(OS, "after", New);
  if (Refute && !emitWitness(OS, Left, Right))
    return {};
  OS << "theorem programVerified : ";
  if (Refute)
    OS << "¬ ";
  if (!Cross)
    OS << "Preserved before after";
  else if (Retained)
    OS << "RetainedFlaggedLowering ." << Flags << " ." << Flags
       << " before.op after";
  else if (!Flags.empty())
    OS << "FlaggedLowering ." << Flags << " before.op after";
  else
    OS << "Lowering before.op after";
  OS << " :=\n  ";
  if (Refute) {
    OS << (Cross ? "wrongLowering before.op" : "wrong before")
       << " after witness (by decide +kernel)\n";
    OS << R"(open Lean in
#eval do
  let w := witness
  let read := fun (p : Code) =>
    let (v, scc) := w.read (p.run w.state)
    toJson (v.toNat, scc)
  let values := w.values.map fun (p : GMIR.Machine.Reg × GMIR.Machine.Word) =>
    (p.1.val, p.2.toNat)
  let entry := Json.mkObj [("$exec", toJson w.mask.toNat), ("$scc", toJson w.scc),
    ("lane", toJson w.lane.val), ("register", toJson w.reg.val),
    ("vgprDefault", toJson 0), ("vgpr", toJson values)]
  IO.println ("WITNESS " ++ (toJson [entry, toJson [read before, read after]]).compress)
)";
  } else if (!Cross)
    OS << (Swap ? "renameSwap" : "renameResult")
       << " before.op before.suffix before.result after.result\n";
  else if (Retained)
    OS << "retainFlags ." << Flags << " before.op after.result\n";
  else {
    OS << "lower";
    if (!Flags.empty())
      OS << "Flags";
    if (Swap)
      OS << "Swap";
    if (!Flags.empty())
      OS << " ." << Flags;
    OS << " before.op after.result\n";
  }
  return Source;
}

std::string selectedSource(const O &Binding, bool Refute, const A *Inputs) {
  std::string Source;
  raw_string_ostream OS(Source);
  if (Binding.get("conditions")) {
    emitConditions(OS, Binding, Refute, Inputs);
  } else {
    OS << waveSource(Binding, Refute);
    if (Source.empty())
      return {};
  }
  OS << R"(open Lean
run_cmd do
  for ax in (← collectAxioms ``programVerified) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println "KERNEL_CHECKED"
)";
  return Source;
}
} // namespace mir
