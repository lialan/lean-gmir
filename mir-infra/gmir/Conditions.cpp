//===- Conditions.cpp - AArch64 scalar comparison and selection -----------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#include "Binding.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/CodeGen/MachineInstr.h"
#include "llvm/IR/InstrTypes.h"

namespace mir {
// S and D read the low bits of the same physical input. W registers
// occupy a separate range. No physical read may follow an output copy.
static unsigned inputIndex(StringRef Name) {
  unsigned Index;
  if (!aarch64Width(Name) || Name.drop_front().getAsInteger(10, Index))
    return ~0u;
  if (Name.front() == 'W')
    return 32 + Index;
  return Name.front() == 'S' || Name.front() == 'D' ? Index : ~0u;
}

namespace {
struct ConditionBlock {
  std::map<unsigned, std::string> Types;
  std::map<unsigned, std::string> Values;
  std::set<std::string> Live;
  A Writes, Returns;
  std::string Body, Flags;
  std::set<unsigned> Comparisons;
  bool ComparesFP = false;

  bool decode(const O &Facts, bool Machine) {
    auto Props = str(Facts, "properties");
    const auto &Code = array(Facts, "mi");
    if (!flag(Facts, "ssa") || array(Facts, "blocks").size() != 1 ||
        Code.empty() || Code.size() > 64 ||
        !StringRef(Props).contains("Legalized, RegBankSelected") ||
        StringRef(Props).contains("FailsVerification"))
      return false;
    const auto &BB = obj(array(Facts, "blocks")[0]);
    if (flag(BB, "eh") || !array(BB, "pred").empty() ||
        !array(BB, "succ").empty())
      return false;
    for (const auto &Item : array(BB, "live")) {
      auto Name = str(obj(Item), "reg");
      if (inputIndex(Name) == ~0u ||
          str(obj(Item), "lanes") != "18446744073709551615" ||
          !Live.insert(Name).second)
        return false;
    }
    for (const auto &Item : array(Facts, "vregs")) {
      const auto &R = obj(Item);
      auto Class = R.getString("class"), Bank = R.getString("bank");
      auto Type = R.getString("llt");
      if (Machine ? !Class || Bank || Type : Class || !Bank || !Type)
        return false;
      StringRef T;
      if (Machine) {
        if (Class == "GPR32" || Class == "GPR32sp" || Class == "GPR32common")
          T = "i32";
        else if (Class == "FPR32" || Class == "FPR64")
          T = Class == "FPR32" ? "f32" : "f64";
      } else if ((Bank == "GPR" && Type == "i32") ||
                 (Bank == "FPR" && (Type == "f32" || Type == "f64"))) {
        T = *Type;
      }
      if (T.empty() || !Types.emplace(num(R, "vreg"), T.str()).second)
        return false;
    }
    raw_string_ostream OS(Body);
    SmallVector<std::string> Outputs;
    for (auto [I, Item] : llvm::enumerate(Code)) {
      const auto &MI = obj(Item);
      const auto &Ops = array(MI, "operands");
      auto Op = str(MI, "mnemonic");
      bool FP = Op == "FCMPSri" || Op == "FCMPDri" || Op == "FCMPSrr" ||
                Op == "FCMPDrr";
      bool Ret = I + 1 == Code.size();
      if (Ops.empty() || flag(MI, "bundlePred") || flag(MI, "bundleSucc") ||
          !array(MI, "memory").empty() || flag(MI, "load") ||
          flag(MI, "store") || flag(MI, "call") || flag(MI, "sideEffects") ||
          num(MI, "flags") != (FP ? unsigned(MachineInstr::NoFPExcept) : 0u))
        return false;
      auto Arg = [&](unsigned J) -> const O & { return obj(Ops[J]); };
      auto Reg = [&](unsigned J) -> unsigned {
        return Arg(J).getInteger("vreg").value_or(0);
      };
      auto Phys = [&](unsigned J) {
        return Arg(J).getString("phys").value_or("");
      };
      auto Type = [&](unsigned J) -> StringRef {
        return Reg(J) ? StringRef(Types.at(Reg(J))) : StringRef();
      };
      auto Read = [&](unsigned J) -> std::string {
        return Reg(J) ? Values.at(Reg(J)) : "0#32";
      };
      auto Word = [&](unsigned J) {
        return Type(J) == "i32" || Phys(J) == "WZR";
      };
      auto Imm = [&](unsigned J) {
        unsigned Value;
        auto Text = Arg(J).getString("imm");
        return Text && !Text->getAsInteger(10, Value) ? Value : ~0u;
      };
      bool Sets = Op == "SUBSWri" || Op == "ANDSWri";
      for (auto [J, Operand] : llvm::enumerate(Ops)) {
        const auto &R = obj(Operand);
        if (num(R, "kind") != MachineOperand::MO_Register) {
          if (num(R, "targetFlags") || Ret || !J)
            return false;
          continue;
        }
        bool Control = Phys(J) == "NZCV" || Phys(J) == "FPCR";
        bool Def =
            !Ret && (Control ? Phys(J) == "NZCV" && (Sets || FP) : !FP && !J);
        if (flag(R, "def") != Def || flag(R, "readsReg") == Def ||
            flag(R, "implicit") != (Ret || Control) || num(R, "sub") ||
            flag(R, "undef") || flag(R, "debug") || flag(R, "internal") ||
            flag(R, "earlyClobber") || R.get("tiedTo") ||
            (Reg(J) && (!Types.count(Reg(J)) || Values.count(Reg(J)) == Def)))
          return false;
      }
      if (Ret) {
        if (Op != "RET_ReallyLR" || Writes.empty())
          return false;
        for (unsigned J = 0; J < Ops.size(); ++J) {
          if (!llvm::is_contained(Writes, V(Phys(J))))
            return false;
          Returns.push_back(Phys(J).str());
        }
        OS << "  [" << join(Outputs, ", ") << "]\n";
        return true;
      }
      if (Op == "COPY" && Ops.size() == 2 && !Reg(0)) {
        if (!Reg(1) || inputIndex(Phys(0)) == ~0u ||
            aarch64Width(Phys(0)) != (Type(1) == "f64" ? 64u : 32u))
          return false;
        Writes.push_back(Phys(0).str());
        Outputs.push_back(Read(1) + ".setWidth 64");
        continue;
      }
      if (!Writes.empty() || (!FP && !Reg(0)))
        return false;
      std::string Name = "r" + utostr(I);
      StringRef T = Type(0);
      unsigned W = T == "f64" ? 64 : 32;
      if (FP) {
        ComparesFP = true;
        unsigned N = Op.back() == 'i' ? 1 : 2;
        if (!Machine || Ops.size() != N + 2 || Phys(N) != "NZCV" ||
            Phys(N + 1) != "FPCR" || T != (Op[4] == 'S' ? "f32" : "f64") ||
            (N == 2 && Type(1) != T))
          return false;
        Flags = "f" + utostr(I);
        OS << "  let " << Flags << " := fcmp (FPBits.orderBit " << Read(0)
           << " " << (N == 1 ? "0" : Read(1)) << ")\n";
        continue;
      }
      OS << "  let " << Name << " : BitVec " << W << " := ";
      if (Op == "COPY" && Ops.size() == 2) {
        if (Reg(1) && Type(1) == T)
          OS << Read(1);
        else if (Phys(1) == "WZR" && T == "i32")
          OS << "0";
        else if (Live.count(Phys(1).str()) && aarch64Width(Phys(1)) == W)
          OS << "(input " << inputIndex(Phys(1)) << ").setWidth " << W;
        else
          return false;
      } else if (!Machine) {
        if ((Op == "G_FCONSTANT" || Op == "G_CONSTANT") && Ops.size() == 2) {
          bool Float = Op == "G_FCONSTANT";
          uint64_t Bits;
          auto Text = Arg(1).getString("bits");
          if (Float != (T != "i32") ||
              num(Arg(1), "kind") != (Float ? MachineOperand::MO_FPImmediate
                                            : MachineOperand::MO_CImmediate) ||
              num(Arg(1), "width") != W || !Text ||
              Text->getAsInteger(16, Bits) || !isUIntN(W, Bits) ||
              (Float &&
               Arg(1).getString("fpFormat") != (W == 32 ? "float" : "double")))
            return false;
          OS << Bits;
        } else if ((Op == "G_FCMP" || Op == "G_ICMP") && Ops.size() == 4 &&
                   T == "i32" && Reg(2) && Type(2) == Type(3) &&
                   num(Arg(1), "kind") == MachineOperand::MO_Predicate) {
          unsigned P = num(Arg(1), "predicate");
          if (Op == "G_FCMP" && Type(2) != "i32" && P <= CmpInst::FCMP_TRUE)
            OS << "word (FPBits.orderBit " << Read(2) << " " << Read(3)
               << " &&& " << P << " != 0)";
          else if (Op == "G_ICMP" && Type(2) == "i32" &&
                   (P == CmpInst::ICMP_EQ || P == CmpInst::ICMP_NE))
            OS << "word (" << Read(2)
               << (P == CmpInst::ICMP_EQ ? " == " : " != ") << Read(3) << ")";
          else
            return false;
          ComparesFP |= Op == "G_FCMP";
          Comparisons.insert(Reg(0));
        } else if (Op == "G_SELECT" && Ops.size() == 4 &&
                   Comparisons.count(Reg(1)) && Type(2) == T && Type(3) == T) {
          OS << "if " << Read(1) << " != 0 then " << Read(2) << " else "
             << Read(3);
        } else {
          return false;
        }
      } else if ((Op == "FMOVS0" || Op == "FMOVD0") && Ops.size() == 1 &&
                 T == (Op == "FMOVS0" ? "f32" : "f64")) {
        OS << "0";
      } else if ((Op == "FMOVSi" || Op == "FMOVDi") && Ops.size() == 2 &&
                 T == (Op == "FMOVSi" ? "f32" : "f64") && Imm(1) < 256) {
        OS << "fmov " << W << " " << Imm(1);
      } else if (Sets && T == "i32" &&
                 Ops.size() == (Op == "SUBSWri" ? 5u : 4u) && Type(1) == T &&
                 Phys(Ops.size() - 1) == "NZCV") {
        Flags = "f" + utostr(I);
        if (Op == "SUBSWri" && Imm(2) < 4096 && Imm(3) == 0)
          OS << Read(1) << " - " << Imm(2) << "\n  let " << Flags << " := subs "
             << Read(1) << " " << Imm(2);
        else if (Op == "ANDSWri" && Imm(2) == 0)
          OS << Read(1) << " &&& 1\n  let " << Flags << " := ands " << Name;
        else
          return false;
      } else if (Op == "ORRWrr" && Ops.size() == 3 && T == "i32" && Word(1) &&
                 Word(2)) {
        OS << Read(1) << " ||| " << Read(2);
      } else if (Ops.size() == 5 && !Flags.empty() && Phys(4) == "NZCV" &&
                 Imm(3) <= 15 &&
                 (((Op == "CSINCWr" || Op == "CSELWr") && T == "i32" &&
                   Word(1) && Word(2)) ||
                  ((Op == "FCSELSrrr" || Op == "FCSELDrrr") &&
                   T == (Op == "FCSELSrrr" ? "f32" : "f64") && Type(1) == T &&
                   Type(2) == T))) {
        OS << "if holds " << Flags << " " << Imm(3) << " then " << Read(1)
           << " else " << Read(2);
        if (Op == "CSINCWr")
          OS << " + 1";
      } else {
        return false;
      }
      OS << "\n";
      Values.emplace(Reg(0), Name);
    }
    return false;
  }
};
} // namespace

std::optional<O> bindConditions(const O &Old, const O &New) {
  ConditionBlock L, R;
  if (!StringRef(str(Old, "layout")).starts_with("e-") ||
      !L.decode(Old, false) || L.Comparisons.empty() || !R.decode(New, true) ||
      L.Live != R.Live || L.Writes != R.Writes || L.Returns != R.Returns)
    return std::nullopt;
  A Entry, Indices;
  for (const auto &Reg : L.Live) {
    Entry.push_back(Reg);
    Indices.push_back(inputIndex(Reg));
  }
  A Assumptions{"defined physical live-ins", "normal return"};
  bool NeedsFP = L.ComparesFP || R.ComparesFP;
  if (NeedsFP) {
    Assumptions.push_back("ieee-preserve");
    Assumptions.push_back("masked FP exceptions");
  }
  return O{{"kind", "Selected"},
           {"selected", "gmir-to-machine-v1"},
           {"target", str(Old, "triple")},
           {"features", str(Old, "features")},
           {"entry", std::move(Entry)},
           {"returns", std::move(L.Returns)},
           {"observations",
            O{{"physicalWrites", std::move(L.Writes)}, {"statusFlags", false}}},
           {"assumptions", std::move(Assumptions)},
           {"comparesFP", NeedsFP},
           {"conditions", std::move(Indices)},
           {"old", std::move(L.Body)},
           {"new", std::move(R.Body)}};
}

// Solve for an input that separates the two programs. This is the ordering of
// FPBits.orderBit without natural numbers, so that the bit vector solver of
// Lean can decide it. The model is only a proposal. The kernel checks the
// solution against the original definitions.
static constexpr StringLiteral ConditionModel = R"(namespace Search
def infinity (w : Nat) : BitVec w :=
  BitVec.ofNat w (2^(w-1) - 2^(if w == 32 then 23 else 52))
def magnitude {w} (x : BitVec w) := x &&& ~~~(BitVec.intMin w)
def FPBits.orderBit {w} (x y : BitVec w) : BitVec 4 :=
  if (infinity w).ult (magnitude x) || (infinity w).ult (magnitude y) then 8
  else if x == y || (magnitude x == 0 && magnitude y == 0) then 1
  else if x.msb != y.msb then if x.msb then 4 else 2
  else if x.ult y != x.msb then 4 else 2
def fcmp (order : BitVec 4) : NZCV :=
  ⟨order == 4, order == 1, order != 4, order == 8⟩
)";

// Reduce the first solution to the least one in the order of the entry
// registers. The driver starts the search and the check in two processes, see
// GMIR/Separate/Circuit.lean. A model has 64 bits for each register.
static constexpr StringLiteral ConditionSolver = R"(
def size := 64 * inputs.length
def encode (model : List (Nat × Nat)) : Nat :=
  inputs.foldr (fun i n => n <<< 64 + (model.lookup i).getD 0) 0
def decode (n : Nat) : List (Nat × Nat) :=
  inputs.zipIdx.map fun (i, k) => (i, n >>> (64 * k) % 2 ^ 64)
open Lean Meta Elab GMIR.Separate in
def solve : TermElabM (List (Nat × Nat)) := do
  let limit ← match ← mode.get with
    | .record size' model =>
      unless size' == size do throwError "no separating input"
      return decode model
    | .propose limit => pure limit
    | .solve => pure none
  let goal ← mkFreshExprSyntheticOpaqueMVar
    (mkApp2 (mkConst ``agrees) (mkConst ``before) (mkConst ``after))
  let (goals, _) ← runTactic goal.mvarId! (← `(tactic|
    (intro input
     simp only [before, after, FPBits.orderBit, infinity, magnitude, fcmp,
       subs, ands, holds, word, fmov, List.cons.injEq, and_true])))
  let [base] := goals | throwError "no separating input"
  base.withContext do
    let some input := (← getLCtx).lastDecl | throwError "missing input"
    let bits (i : Nat) := mkApp input.toExpr (mkNatLit i)
    -- Each fact fixes the bits of one register from a position upwards.
    let query (facts : List (Nat × Nat × Nat)) :
        TermElabM (Option (List (Nat × Nat))) := withoutModifyingEnv do
      let mut type ← base.getType
      for (i, low, value) in facts do
        let high ← mkAppM ``HShiftRight.hShiftRight #[bits i, mkNatLit low]
        type ← mkArrow (← mkEq high (toExpr (BitVec.ofNat 64 value))) type
      let goal ← mkFreshExprSyntheticOpaqueMVar type
      IO.FS.withTempFile fun _ file => do
        -- The time limit of the Lean process also ends the solver.
        let ctx ← Tactic.BVDecide.TacticContext.new file { timeout := 1000000 }
        let params ← Grind.mkDefaultParams {}
        match ← Grind.GrindM.run (params := params)
            (Tactic.BVDecide.bvDecide' (.mvarIdTarget goal.mvarId!) ctx) with
        | .ok _ => return none
        | .error model =>
          return some <| inputs.map fun i =>
            (i, ((model.equations.find? (·.1 == bits i)).map
              (·.2.bv.toNat)).getD 0)
    let some first ← query [] | throwError "no separating input"
    let mut model := first
    found size (encode model)
    let mut fixed := []
    let mut queries := limit
    let mut stop := none
    for i in inputs.eraseDups do
      let mut low := 64
      while low > 0 do
        low := low - 1
        let value := (model.lookup i).getD 0 >>> low
        if value % 2 == 1 then
          if queries == some 0 then
            stop := some .queries
          else
            queries := queries.map (· - 1)
            if let some smaller ← query ((i, low, value - 1) :: fixed) then
              model := smaller
              found size (encode model)
      fixed := (i, 0, (model.lookup i).getD 0) :: fixed
    finish stop
    return model
end Search
open Lean Elab Command in
run_cmd do
  let model ← liftTermElabM Search.solve
  elabCommand (← `(def $(mkIdent `model) : List (Nat × Nat) := $(quote model)))
def witness : Input := fun i => BitVec.ofNat 64 ((model.lookup i).getD 0)
)";

void emitConditions(raw_ostream &OS, const O &Binding, bool Refute,
                    const A *Inputs) {
  bool Search = Refute && !Inputs;
  OS << "import GMIR.Machine.Conditions\nimport Lean.Util.CollectAxioms\n"
        "import Lean.Elab.Command\n";
  if (Search)
    OS << "import GMIR.Separate.Circuit\nimport "
          "Lean.Elab.Tactic.BVDecide\nimport Lean.Elab.Tactic.Meta\n"
          "import Lean.Meta.Tactic.BVDecide.TacticContext\n"
          "import Lean.Meta.Tactic.Grind.Main\nimport Std.Tactic.BVDecide\n";
  OS << "open GMIR GMIR.Machine.Conditions\n"
        "set_option maxHeartbeats 1000000\n";
  auto Programs = [&] {
    OS << "def before : Program := fun input =>\n"
       << str(Binding, "old") << "def after : Program := fun input =>\n"
       << str(Binding, "new");
  };
  Programs();
  if (!Refute) {
    OS << R"(theorem programVerified : agrees before after := by
  intro input
  simp only [before, after]
  try rw [swapEq 0]
  first
  | (with_reducible rfl)
  | (within 20 rfl)
  | simp only [FPBits.orderBit]
    repeat' first | (with_reducible rfl) | (within 20 rfl) | split
    all_goals first | contradiction | grind | (within 400 rfl)
  | (simp [holds, subs, word]; done)
  | (within 400 rfl)
)";
    return;
  }
  const auto &Entry = array(Binding, "entry");
  if (Inputs) {
    require(Inputs->size() == Entry.size(), "condition witness arity");
    OS << "def witness : Input := fun i =>\n";
    for (auto [I, Reg] : llvm::enumerate(Entry)) {
      auto Name = *Reg.getAsString();
      auto Bits = (*Inputs)[I].getAsUINT64();
      require(Bits && isUIntN(aarch64Width(Name), *Bits),
              "condition witness bits");
      // D precedes its S alias in Entry. Both views are read back below.
      OS << "  if i == " << inputIndex(Name) << " then " << *Bits << " else\n";
    }
    OS << "  0\n";
  } else {
    // Elaborate the same bodies again over the bit vector definitions.
    OS << ConditionModel;
    Programs();
    OS << "def inputs : List Nat := " << field(Binding, "conditions") << "\n"
       << ConditionSolver;
  }
  OS << R"(theorem programVerified : ¬ agrees before after :=
  mismatch before after witness (by decide +kernel)
open Lean in
#eval do
  let read := fun (p : Program) => (p witness).map BitVec.toNat
  let entry : List Nat := [)";
  for (auto [I, Reg] : llvm::enumerate(Entry)) {
    auto Name = *Reg.getAsString();
    if (I)
      OS << ", ";
    OS << "((witness " << inputIndex(Name) << ").setWidth "
       << aarch64Width(Name) << ").toNat";
  }
  OS << R"(]
  IO.println ("WITNESS " ++ (toJson (entry, [read before, read after])).compress)
)";
}
} // namespace mir
