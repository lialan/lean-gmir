//===- StoreContext.cpp - Store observations in a common context ----------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "Control.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/CodeGen/MachineMemOperand.h"
#include "llvm/CodeGen/MachineOperand.h"

namespace mir {
// Local MMO identifiers cannot establish identity or disjointness across
// captures. Use the actual pointer operands and do not infer permissions.
static bool plainObject(const O &Mem) {
  const auto &Object = field(Mem, "object");
  return Object == nullptr ||
         (Object.getAsObject() && obj(Object).getString("kind") == "ir");
}

// Compare the entire prefix including pointer flags and register types.
// Its continuation need not run if a common access fails.
static unsigned commonReadPrefix(const Graph &Old, const Graph &New) {
  unsigned End = 0;
  for (unsigned I = 0; I < std::min(Old.nodes.size(), New.nodes.size()); ++I) {
    const auto &MI = Old.mi(I);
    StringRef Op = Old.nodes[I].op;
    if (MI != New.mi(I) || flag(MI, "bundleSucc") || flag(MI, "bundlePred") ||
        (Op != "COPY" && Op != "G_CONSTANT" && Op != "G_PTR_ADD" &&
         Op != "G_LOAD" && Op != "G_UNMERGE_VALUES"))
      break;
    for (const auto &Mem : array(MI, "memory"))
      if (!plainObject(obj(Mem)))
        return End;
    for (const auto &Operand : array(MI, "operands")) {
      const auto &Arg = obj(Operand);
      auto R = Arg.getInteger("vreg");
      if (Arg.get("detail") ||
          (R && Old.RegisterAttrs.at(*R) != New.RegisterAttrs.at(*R)))
        return End;
    }
    if (Op == "G_LOAD" || (End && Op == "G_UNMERGE_VALUES"))
      End = I + 1;
  }
  return End;
}

static bool plainRegister(const O &Op, bool Def) {
  return Op.getInteger("vreg") && flag(Op, "def") == Def &&
         flag(Op, "readsReg") != Def && !flag(Op, "implicit") &&
         !flag(Op, "debug") && !flag(Op, "undef") && !flag(Op, "internal") &&
         !flag(Op, "earlyClobber") && !num(Op, "sub") && !Op.get("tiedTo");
}

// A shared prefix can perform arbitrary volatile transactions, including
// failure. Only physical entry copies may feed the continuation. In
// particular, a choice made for a store address cannot escape the prefix.
unsigned commonVolatilePrefix(const Graph &Old, const Graph &New) {
  if (field(Old.facts, "blocks") != field(New.facts, "blocks") ||
      field(Old.facts, "amdgpu") != field(New.facts, "amdgpu"))
    return 0;
  unsigned End = 0;
  std::set<unsigned> Inputs, Picks;
  for (unsigned I = 0; I < std::min(Old.nodes.size(), New.nodes.size()); ++I) {
    const auto &MI = Old.mi(I);
    StringRef Op = Old.nodes[I].op;
    if (Op != "COPY" && Op != "G_IMPLICIT_DEF" && Op != "G_STORE")
      break;
    const auto &Args = array(MI, "operands");
    const auto &Memory = array(MI, "memory");
    if (MI != New.mi(I) || num(MI, "flags") || flag(MI, "bundlePred") ||
        flag(MI, "bundleSucc") || flag(MI, "sideEffects") || flag(MI, "call") ||
        flag(MI, "terminator") || flag(MI, "load") ||
        flag(MI, "store") != (Op == "G_STORE") ||
        Memory.size() != unsigned(Op == "G_STORE") ||
        Args.size() != (Op == "G_IMPLICIT_DEF" ? 1u : 2u))
      break;
    for (const auto &Arg : Args)
      if (auto R = obj(Arg).getInteger("vreg"))
        if (Old.RegisterAttrs.at(*R) != New.RegisterAttrs.at(*R))
          return 0;
    const auto &First = obj(Args[0]);
    if (!plainRegister(First, Op != "G_STORE"))
      break;
    unsigned Reg = num(First, "vreg");
    if (Op == "COPY") {
      if (!obj(Args[1]).get("phys"))
        break;
      Inputs.insert(Reg);
    } else if (Op == "G_IMPLICIT_DEF") {
      Picks.insert(Reg);
    } else {
      const auto &Mem = obj(Memory.front());
      const auto &Ptr = obj(Args[1]);
      if (!plainRegister(Ptr, false) || !Inputs.count(Reg) ||
          !plainObject(Mem) || num(Mem, "success") || num(Mem, "failure") ||
          num(Mem, "flags") !=
              (MachineMemOperand::MOStore | MachineMemOperand::MOVolatile))
        break;
      unsigned Address = num(Ptr, "vreg");
      if (!Picks.count(Address) && !Inputs.count(Address))
        break;
      End = I + 1;
    }
  }
  if (!End)
    return 0;
  for (const auto *G : {&Old, &New})
    for (unsigned I = End; I < G->nodes.size(); ++I)
      for (const auto &Arg : array(G->mi(I), "operands"))
        if (auto R = obj(Arg).getInteger("vreg"))
          if (Picks.count(*R))
            return 0;
  return End;
}

// Each active lane sees the same SGPR inputs. An SGPR-to-VGPR copy may
// leave inactive lanes arbitrary, so reject all reads back into an SGPR.
// The only externally visible use of a VGPR is the masked final store.
static bool lowerBody(const Graph &G, unsigned Start, A &Code) {
  std::set<unsigned> Defined;
  for (unsigned I = 0; I < Start; ++I)
    for (unsigned R : G.nodes[I].defs)
      if (G.RegisterAttrs.at(R) == V(A{"i64", nullptr, "SGPR"})) {
        Defined.insert(R);
        Code.push_back(A{"live", R});
      }
  for (unsigned I = Start; I + 1 < G.nodes.size(); ++I) {
    const auto &MI = G.mi(I);
    const auto &Ops = array(MI, "operands");
    StringRef Op = G.nodes[I].op;
    bool Store = I + 2 == G.nodes.size();
    bool Literal = Op == "G_CONSTANT" || Op == "G_FCONSTANT";
    bool Binary = Op == "G_ADD" || Op == "G_FMUL";
    if (Store != (Op == "G_STORE") || Ops.size() != (Binary ? 3u : 2u) ||
        num(MI, "flags") || flag(MI, "bundlePred") || flag(MI, "bundleSucc") ||
        flag(MI, "load") || flag(MI, "store") != Store ||
        num(MI, "mmoCount") != unsigned(Store) || flag(MI, "call") ||
        flag(MI, "debug") || flag(MI, "branch") || flag(MI, "terminator") ||
        flag(MI, "sideEffects") || flag(MI, "convergent") ||
        flag(MI, "mayRaiseFPException"))
      return false;

    A Inst{Op.str()};
    SmallVector<StringRef, 3> Types;
    bool Scalar = false;
    for (unsigned J = 0; J < Ops.size(); ++J) {
      const auto &Operand = obj(Ops[J]);
      if (Literal && J == 1) {
        auto Kind = Op == "G_CONSTANT" ? MachineOperand::MO_CImmediate
                                       : MachineOperand::MO_FPImmediate;
        auto Bits = Operand.getString("bits");
        if (num(Operand, "kind") != Kind || num(Operand, "targetFlags") ||
            (Op == "G_FCONSTANT" && Operand.getString("fpFormat") != "half") ||
            num(Operand, "width") != 16 || !Bits || Bits->empty() ||
            Bits->size() > 4 || !llvm::all_of(*Bits, isHexDigit))
          return false;
        Inst.push_back(Bits->str());
        continue;
      }
      bool Def = !Store && J == 0;
      if (!plainRegister(Operand, Def))
        return false;
      unsigned Reg = num(Operand, "vreg");
      const auto &Attrs = arr(G.RegisterAttrs.at(Reg));
      if (!Attrs[0].getAsString() || Attrs[1] != nullptr ||
          (Attrs[2] != "SGPR" && Attrs[2] != "VGPR"))
        return false;
      if (Def)
        Scalar = Attrs[2] == "SGPR";
      else if (!Defined.count(Reg) || (Scalar && Attrs[2] != "SGPR"))
        return false;
      Inst.push_back(Reg);
      Types.push_back(*Attrs[0].getAsString());
    }
    StringRef D = Types.front();
    bool Narrow = D == "i16" || D == "f16";
    if (Store) {
      const auto &Mem = obj(array(MI, "memory")[0]);
      if (!plainObject(Mem) || D != "i32" || Types[1] != "p1" ||
          num(Mem, "flags") != MachineMemOperand::MOStore ||
          num(Mem, "addressSpace") != 1 || num(Mem, "success") ||
          num(Mem, "failure") || !flag(Mem, "precise") ||
          flag(Mem, "scalable") || str(Mem, "bytes") != "2" ||
          (Mem.getString("llt") != "i16" && Mem.getString("llt") != "f16"))
        return false;
    } else if (Literal) {
      if (D != (Op == "G_CONSTANT" ? "i16" : "f16"))
        return false;
    } else if (Binary) {
      if (Types[1] != D || Types[2] != D ||
          (Op == "G_FMUL" ? D != "f16" : D != "i16" && D != "i32"))
        return false;
    } else if (Op == "G_TRUNC") {
      if (!Narrow || (Types[1] != "i64" && Types[1] != "i32"))
        return false;
    } else if (Op == "G_ANYEXT") {
      if (D != "i32" || (Types[1] != "i16" && Types[1] != "f16"))
        return false;
    } else if (Op == "G_INTTOPTR") {
      if (D != "p1" || Types[1] != "i64")
        return false;
    } else if (Op != "COPY" || D != Types[1])
      return false;
    if (!Store && !Defined.insert(integer(Inst[1])).second)
      return false;
    Code.push_back(std::move(Inst));
  }
  return true;
}

V bindStoreContext(const Graph &Old, const Graph &New) {
  const auto &F = Old.facts;
  const auto *GPU = F.getObject("amdgpu");
  if (!GPU || !flag(F, "ssa") || flag(*GPU, "wholeWave") ||
      flag(*GPU, "initWholeWave") || array(F, "blocks").size() != 1 ||
      field(F, "blocks") != field(New.facts, "blocks") ||
      field(F, "amdgpu") != field(New.facts, "amdgpu") ||
      !StringRef(str(F, "layout")).starts_with("e-") ||
      !StringRef(str(F, "layout")).contains("-p1:64:64-"))
    return nullptr;
  const auto &Block = obj(array(F, "blocks")[0]);
  if (flag(Block, "eh") || !array(Block, "pred").empty() ||
      !array(Block, "succ").empty())
    return nullptr;
  unsigned Start = commonReadPrefix(Old, New);
  if (!Start || Start + 2 > std::min(Old.nodes.size(), New.nodes.size()))
    return nullptr;
  A Bodies;
  for (const auto *G : {&Old, &New}) {
    const auto &End = G->mi(G->nodes.size() - 1);
    const auto &Args = array(End, "operands");
    A Code;
    if (G->nodes.back().op != "S_ENDPGM" || num(End, "flags") ||
        flag(End, "bundlePred") || flag(End, "bundleSucc") ||
        num(End, "mmoCount") || Args.size() != 1 ||
        obj(Args[0]).getString("imm") != "0" ||
        num(obj(Args[0]), "targetFlags") || !lowerBody(*G, Start, Code))
      return nullptr;
    Bodies.push_back(std::move(Code));
  }
  const auto &Store = array(Old.mi(Old.nodes.size() - 2), "memory");
  if (Store != array(New.mi(New.nodes.size() - 2), "memory"))
    return nullptr;
  A Prefix;
  for (unsigned I = 0; I < Start; ++I)
    Prefix.push_back(O(Old.mi(I)));
  return O{{"kind", "Memory"},
           {"direction", "new_refines_old"},
           {"effects", std::move(Bodies)},
           {"commonPrefix", std::move(Prefix)},
           {"store", A(Store)},
           {"terminal", "S_ENDPGM 0"},
           {"memory", O{{"model", "common-context"},
                        {"prefixLength", Start},
                        {"scope", "active-lane-store"},
                        {"waveSize", num(*GPU, "waveSize")},
                        {"fpMultiply", "arbitrary common operation"}}}};
}

// The context receives the input to the same p1 conversion and the exact
// low bits of the store. It may depend on the entire vector of active lanes.
void emitStoreContext(raw_ostream &S, const O &Binding) {
  S << R"(open BankLegalize
set_option linter.unusedVariables false
abbrev Multiply := Nat → Value 16 → Value 16 → Value 16
abbrev Body := (Nat → Value 64) → Bool → Option (Value 64 × Value 16)
)";
  for (unsigned Side : {0u, 1u}) {
    S << "def " << (Side ? "after" : "before")
      << R"( (mul : Multiply) (coin : Nat → BitVec 32) : Body :=
  fun regs active =>
)";
    unsigned Product = 0;
    for (const auto &Step : arr(array(Binding, "effects")[Side])) {
      const auto &Inst = arr(Step);
      auto Op = *Inst[0].getAsString();
      if (Op == "G_STORE") {
        S << "    if active then some (r" << Inst[2] << ", low r" << Inst[1]
          << ") else none\n";
        continue;
      }
      S << "    let r" << Inst[1];
      if (Op == "G_CONSTANT" || Op == "G_FCONSTANT") {
        S << " : Value 16 := .val 0x" << *Inst[2].getAsString() << "\n";
        continue;
      }
      S << " := ";
      if (Op == "live") {
        S << "regs " << Inst[1];
      } else if (Op == "G_TRUNC") {
        S << "low r" << Inst[2];
      } else if (Op == "G_ANYEXT") {
        S << "anyext r" << Inst[2] << " (coin " << Inst[1] << ")";
      } else if (Op == "G_ADD") {
        S << "add r" << Inst[2] << " r" << Inst[3];
      } else if (Op == "G_FMUL") {
        // Distinct products may make independent NaN choices.
        S << "mul " << Product++ << " r" << Inst[2] << " r" << Inst[3];
      } else {
        require(Op == "COPY" || Op == "G_INTTOPTR",
                "unknown context operation");
        S << "r" << Inst[2];
      }
      S << "\n";
    }
  }
  S << R"(theorem verified (mul : Multiply) (a b : Nat → BitVec 32) :
    before mul a = after mul b := by
  funext regs active
  simp only [before, after, lowExt, promoted]
theorem programVerified {n : Nat} {Result : Type} (run : (Fin n → Body) → Result)
    (mul : Fin n → Multiply) (a b : Fin n → Nat → BitVec 32) :
    run (fun i => before (mul i) (a i)) = run (fun i => after (mul i) (b i)) :=
  congrArg run (funext fun i => verified (mul i) (a i) (b i))
)";
}
} // namespace mir
