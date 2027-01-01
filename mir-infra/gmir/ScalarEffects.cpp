//===- ScalarEffects.cpp - Scalar profile selection -----------------------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//
#include "ScalarEffects.h"
#include "Control.h"
#include "llvm/CodeGen/MachineMemOperand.h"
#include "llvm/IR/Intrinsics.h"
#include "llvm/IR/IntrinsicsAMDGPU.h"

namespace mir {
static V gap(StringRef Reason) {
  return O{{"kind", "UNSUPPORTED"}, {"reason", Reason.str()}};
}

std::optional<V> ScalarEffects::scan(Scalar &S, const Graph &Old,
                                     const Graph &New) {
  S.Straight = Old.facts.get("straightMemory");
  S.Divided = Old.facts.get("divided");
  for (auto *G : {&Old, &New})
    for (unsigned I = 0; I < G->nodes.size(); ++I) {
      const auto &N = G->nodes[I];
      S.Wave |= AMDGPU && N.op == "G_INTRINSIC_CONVERGENT";
      if ((AMDGPU || S.Straight) && isPlainLoad(N.op))
        ++(G == &Old ? OldLoads : NewLoads);
      S.memory |= (AMDGPU || AArch64) && N.op == "G_STORE";
      S.choice |= N.op == "G_IMPLICIT_DEF" || N.op == "G_FREEZE";
      AnyExt |= N.op == "G_ANYEXT";
      S.Division |= isDivision(N.op) || isDivRem(N.op);
      if (N.op == "G_FFREXP") {
        // The source may specialize unspecified non-finite results. A
        // target choice would require quantifying over every exponent.
        if (G == &New)
          return gap("unconstrained target frexp results");
        Frexp = SourceFrexp = true;
      }
      if (XLen && N.op == "G_INTRINSIC") {
        const auto &Ops = array(G->mi(I), "operands");
        if (Ops.size() == 2 &&
            obj(Ops[1]).getInteger("intrinsicID") == Intrinsic::thread_pointer)
          S.ThreadPointer = true;
      }
      if (AMDGPU && N.op == "G_INTRINSIC" && !G->mi(I).get("opaque")) {
        const auto &Ops = array(G->mi(I), "operands");
        if (Ops.size() == 2 && obj(Ops[1]).getInteger("intrinsicID") ==
                                   Intrinsic::amdgcn_workitem_id_x)
          S.Workitem = true;
        else if (Ops.size() == 2 && obj(Ops[1]).getInteger("intrinsicID") ==
                                        Intrinsic::amdgcn_groupstaticsize)
          S.Group = true;
        else if (StringRef(scalarOp(*G, I)).starts_with(FrexpPrefix))
          Frexp = true;
        else if (scalarOp(*G, I) != SignScan)
          return gap("unsupported AMDGPU intrinsic");
      }
      if ((AMDGPU || AArch64) && N.op == "COPY") {
        const auto &Ops = array(G->mi(I), "operands");
        if (Ops.size() == 2 && obj(Ops[1]).get("phys")) {
          auto Name = str(obj(Ops[1]), "phys");
          S.EntryReads[Name][G == &Old] = I;
          // A dead entry COPY can be absent on either side. Seed the common
          // lane layout before projecting the source, then validate every
          // actual read against that layout in project().
          if (auto Reg = obj(Ops[0]).getInteger("vreg")) {
            const auto &Attrs = arr(G->RegisterAttrs.at(*Reg));
            auto Shape = integerShape(Attrs[0].getAsString().value_or(""));
            if (Shape.Count > 1 && Shape.Width)
              S.EntryViews.emplace(Name, Shape);
          }
        }
      }
    }
  return std::nullopt;
}

// The first operation that is not a function of its operands, or that reads a
// value of the context. The proof for an ordered list of accesses has neither.
static std::string nameExtra(const Graph &Old, const Graph &New) {
  for (const auto *G : {&Old, &New})
    for (unsigned I = 0; I < G->nodes.size(); ++I) {
      const auto &Op = G->nodes[I].op;
      if (Op == "G_IMPLICIT_DEF" || Op == "G_FREEZE" || Op == "G_ANYEXT" ||
          Op == "G_FFREXP")
        return Op;
      if (StringRef(Op).starts_with("G_INTRINSIC"))
        return scalarOp(*G, I);
    }
  return "an operation with a choice or a context value";
}

std::optional<V> ScalarEffects::select(Scalar &S, const Graph &Old,
                                       const Graph &New, const Pair &P) {
  if (auto Result = scan(S, Old, New))
    return Result;
  // dividedOK has a rule for an arbitrary value, but not for a frozen one.
  auto HasFreeze = [](const Graph &G) {
    return llvm::any_of(G.nodes,
                        [](const Node &N) { return N.op == "G_FREEZE"; });
  };
  if (S.Divided && S.choice && !HasFreeze(Old) && !HasFreeze(New)) {
    S.choice = false;
    S.DividedPicks = true;
  }
  OldEnd = Old.executableEnd();
  NewEnd = New.executableEnd();
  if (!OldEnd || !NewEnd)
    return gap("missing executable instruction");
  const auto &OldLast = Old.nodes[OldEnd - 1], &NewLast = New.nodes[NewEnd - 1];
  auto EndsWithStore = [](const Graph &G, unsigned End) {
    const auto &Op = G.nodes[End - 1].op;
    if (Op != "SI_RETURN" && Op != "S_ENDPGM" && Op != "RET_ReallyLR")
      return Op == "G_STORE";
    unsigned Prev = G.skipDebugValues(End - 1);
    return Prev && G.nodes[Prev - 1].op == "G_STORE";
  };
  if (BankSelection && S.Workitem)
    return gap("workitem ID in a function with register banks");
  WaveExtensions = S.Wave && AnyExt && !S.choice;
  S.Reads = OldLoads || NewLoads;
  TerminalStores = EndsWithStore(Old, OldEnd) && EndsWithStore(New, NewEnd);
  if (AArch64 && S.memory &&
      (OldLast.op != "RET_ReallyLR" || NewLast.op != "RET_ReallyLR" || AnyExt ||
       S.choice))
    return gap("unsupported AArch64 store context");
  S.FinalStore = S.Straight || (AMDGPU ? TerminalStores : S.memory);
  // A flat address can name a byte of local or private memory. The memory
  // model has separate bytes for these spaces, and it rejects a program with
  // both (coherent in GMIR/MemoryEffect.lean). Give the reason before the
  // proof. Accesses on different sides count also.
  if (AMDGPU) {
    std::set<unsigned> Spaces;
    for (const auto *G : {&Old, &New})
      for (unsigned I = 0; I < G->nodes.size(); ++I)
        for (const auto &Mem : array(G->mi(I), "memory"))
          Spaces.insert(num(obj(Mem), "addressSpace"));
    for (unsigned AS : {3u, 5u})
      if (Spaces.count(0) && Spaces.count(AS))
        return gap(
            ("address spaces 0 and " + Twine(AS) + " can name the same memory")
                .str());
  }
  if (S.Straight && ((AnyExt && !S.Divided) || S.choice || S.Wave ||
                     S.Workitem || S.Group || Frexp || (!AMDGPU && !AArch64)))
    return gap(nameExtra(Old, New) + " together with " +
               str(Old.facts, "straightCause"));
  // The single-store proof may only move a total computation into its prefix.
  auto MultipleStores = [](const Graph &G) {
    return llvm::count_if(G.nodes,
                          [](const Node &N) { return N.op == "G_STORE"; }) > 1;
  };
  if (S.FinalStore && !S.Straight && !S.Reads && !AnyExt && !S.Workitem &&
      !S.Group && !S.Wave && S.Division &&
      field(obj(P.old), "module") == field(obj(P.now), "module")) {
    S.VolatilePrefix = commonVolatilePrefix(Old, New);
    if (S.VolatilePrefix) {
      for (const auto *G : {&Old, &New})
        for (unsigned I = S.VolatilePrefix; I < G->nodes.size(); ++I)
          if (G->nodes[I].op == "G_IMPLICIT_DEF" ||
              G->nodes[I].op == "G_FREEZE")
            return gap("choice after volatile prefix");
      S.choice = false;
    }
  }
  // Keep interleaved stores and trapping arithmetic in execution order.
  S.OrderedStores =
      S.Straight ||
      (S.FinalStore && !S.Reads && !S.choice && !AnyExt && !S.Workitem &&
       (!TerminalStores || S.Division || MultipleStores(Old) ||
        MultipleStores(New)));
  if (S.FinalStore && S.Reads && AnyExt &&
      field(obj(P.old), "module") == field(obj(P.now), "module")) {
    auto Context = bindStoreContext(Old, New);
    if (Context.getAsObject())
      return Context;
  }
  if (S.memory && !Wave32 && !S.FinalStore)
    return gap("unsupported store profile");
  S.Mixed = S.Reads && S.memory && !S.FinalStore;
  if (S.Mixed && (!OldLoads || !NewLoads || OldLoads > 2 || NewLoads > 2 ||
                  (OldLoads == 2 && NewLoads == 2) || AnyExt))
    return gap("unsupported mixed memory profile");
  if (S.Reads && !S.FinalStore) {
    S.OneSidedRead = !OldLoads || !NewLoads;
    // Separate programs bind their own raw load registers. Only the
    // ordered effects can establish that both reads use the same bytes.
    S.RepeatedRead =
        (OldLoads == 2 && NewLoads == 1) || (OldLoads == 1 && NewLoads == 2);
    S.LoadChoice = AnyExt;
    // Try the target's extension for a single read. Lean validates the
    // candidate on the complete source stream, including all uses.
    S.SignWitness = NewLoads == 1 && llvm::any_of(New.nodes, [](const auto &N) {
                      return N.op == "G_SEXTLOAD";
                    });
  } else if (S.FinalStore) {
    // The candidate DAG tracks dependencies only. The store simulation
    // checks both original choice streams, including arbitrary high bits.
    S.LoadChoice = AnyExt;
  } else {
    S.choice |= AnyExt;
  }
  // An unconstrained address can be matched before the volatile request.
  // Keep the MMO space even when an anonymous MMO uses the default space.
  // project() checks the pointer type and its single use independently.
  auto PickedRead = [](const Graph &G) {
    if (G.nodes.size() < 3 || G.nodes[0].op != "G_IMPLICIT_DEF" ||
        G.nodes[1].op != "G_LOAD")
      return false;
    const auto &Pick = array(G.mi(0), "operands");
    const auto &Args = array(G.mi(1), "operands");
    const auto &Memory = array(G.mi(1), "memory");
    if (Pick.size() != 1 || Args.size() != 2 || Memory.size() != 1 ||
        !obj(Pick[0]).get("vreg") ||
        obj(Pick[0]).getInteger("vreg") != obj(Args[1]).getInteger("vreg"))
      return false;
    const auto &Mem = obj(Memory[0]);
    return num(Mem, "flags") ==
               (MachineMemOperand::MOLoad | MachineMemOperand::MOVolatile) &&
           field(Mem, "object") == V(nullptr) && str(Mem, "offset") == "0" &&
           num(Mem, "addressSpace") <= 1;
  };
  ReadFP = !S.memory && OldLoads == 1 && NewLoads == 1 && PickedRead(Old) &&
           PickedRead(New) &&
           field(Old.mi(1), "memory") == field(New.mi(1), "memory");
  S.memory |= S.Reads;
  if ((S.choice && S.memory && !ReadFP) ||
      (S.Division && S.memory && !S.OrderedStores))
    return gap("mixed effects");
  DividedChoice = S.Division && S.choice;
  if (Frexp && (S.memory || S.Wave || S.Group || S.Workitem || S.Division))
    return gap("unsupported frexp context");
  if (S.Wave && S.memory)
    return gap("lane read in a function with a memory access");
  if (S.Wave || S.Group || S.Workitem) {
    const auto *GPU = Old.facts.getObject("amdgpu");
    if (!GPU || !New.facts.getObject("amdgpu") ||
        *GPU != object(New.facts, "amdgpu") ||
        (S.memory && !(S.Workitem && S.FinalStore && !S.Reads)) || S.Division ||
        (S.Group && (S.Wave || S.choice)) ||
        (S.Workitem && (S.Group || S.Wave || S.choice)))
      return gap("missing or different intrinsic context");
    if (S.Workitem) {
      const auto *X = GPU->getObject("workitemX");
      if (!X || num(*X, "mask") != 1023 || num(*X, "max") != 1023 ||
          (str(*X, "reg") != "VGPR31" && str(*X, "reg") != "VGPR0"))
        return gap("missing workitem X preload or range");
      S.Preload = str(*X, "reg");
      S.EntryReads.try_emplace(S.Preload);
    }
    // selectGroupStaticSize gives a number for two operating systems only. The
    // code for the others has a symbol, and the linker gives its value.
    if (S.Group && !flag(*GPU, "immediateSize"))
      return gap("the size of the local memory is a symbol for the target "
                 "triple " +
                 str(Old.facts, "triple"));
    if (S.Group && (flag(*GPU, "localGlobals") || flag(*GPU, "ldsAttribute") ||
                    str(*GPU, "dynamicAlign") != "1" ||
                    num(*GPU, "ldsSize") > num(*GPU, "ldsLimit") ||
                    num(*GPU, "ldsSize") > 327680))
      return gap("unresolved static LDS size");
    if (S.Wave && num(*GPU, "waveSize") != 32 && num(*GPU, "waveSize") != 64)
      return gap("unsupported wave width");
  }
  return std::nullopt;
}
} // namespace mir
