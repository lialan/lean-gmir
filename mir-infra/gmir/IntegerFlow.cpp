//===- IntegerFlow.cpp - Integer operations with more than one block ------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#include "FloatFlow.h"
#include "Projection.h"
#include "llvm/ADT/StringExtras.h"
// An acyclic function with integer operations has the same binding as a
// function with floating-point operations (FloatFlow.cpp). This file proposes
// its proof if a pass changes the operations. Each block has one local rule.
// Its inputs are pairs of registers at the start of the block, and its outputs
// are the pairs that a return, a branch or a later block needs. A wrong pair
// can lose a proof but cannot make one: GMIR/BlockRegion.lean checks each rule,
// each edge and each return.
namespace mir {
static constexpr unsigned FirstEntry = 1u << 20, EntryCount = 256;

bool isIntegerFlowOperation(StringRef Op) {
  static const std::set<StringRef> Names = {"G_ADD",
                                            "G_SUB",
                                            "G_MUL",
                                            "G_AND",
                                            "G_OR",
                                            "G_XOR",
                                            "G_SHL",
                                            "G_LSHR",
                                            "G_ASHR",
                                            "G_SMIN",
                                            "G_SMAX",
                                            "G_UMIN",
                                            "G_UMAX",
                                            "G_ICMP",
                                            "G_SELECT",
                                            "G_ZEXT",
                                            "G_SEXT",
                                            "G_TRUNC",
                                            "G_SEXT_INREG",
                                            "G_ANYEXT",
                                            "G_FREEZE",
                                            "G_IMPLICIT_DEF",
                                            "G_BITCAST",
                                            "G_MERGE_VALUES",
                                            "G_UNMERGE_VALUES",
                                            "G_EXTRACT",
                                            "G_INSERT",
                                            "G_CONCAT_VECTORS",
                                            "G_BUILD_VECTOR",
                                            "G_EXTRACT_VECTOR_ELT",
                                            "G_PTR_ADD",
                                            "G_PTRTOINT",
                                            "G_INTTOPTR",
                                            "G_UADDO",
                                            "G_UADDE",
                                            "G_USUBO",
                                            "G_USUBE"};
  return Names.count(Op);
}

// A loop needs an invariant over its iterations, so a function with a cycle is
// not here. A block that no path reaches says nothing about the function.
// Lowering::classify refuses S_SETPC_B64. It is here only for the reason.
bool isIntegerFlow(const Graph &G) {
  if (num(G.cfg, "blocks") < 2 || num(G.cfg, "cyclicSCCs") ||
      num(G.cfg, "reachable") != num(G.cfg, "blocks"))
    return false;
  for (unsigned I = 0; I < G.nodes.size(); ++I) {
    StringRef Op = G.nodes[I].op;
    if (!isIntegerFlowOperation(Op) && Op != "COPY" && Op != "G_CONSTANT" &&
        Op != "G_PHI" && Op != "G_BR" && Op != "G_BRCOND" && Op != "S_ENDPGM" &&
        Op != "SI_RETURN" && Op != "S_SETPC_B64" && !isDebugValue(G, I))
      return false;
  }
  return true;
}

namespace {
// The width, the old register and the new register.
using RegPair = std::array<unsigned, 3>;
// The width and the number of a register.
using Reg = std::pair<unsigned, unsigned>;

// One side. Each block has one part, because there is no access.
struct FlowSide {
  std::vector<const O *> Jumps;
  std::vector<const A *> Insts;
  // The registers that the PHIs and the part of each block define, in order.
  std::vector<std::vector<Reg>> Phis, Results;
  // The block that defines a register, and its position in the list above.
  struct Place {
    unsigned Block, Index;
    bool Phi;
  };
  std::map<Reg, Place> Places;
  std::vector<std::set<Reg>> Defs;

  static bool isEntry(Reg R) {
    return R.second >= FirstEntry && R.second < FirstEntry + EntryCount;
  }
  bool build(ArrayRef<FlowCode> Blocks, bool New);
};
} // namespace

bool FlowSide::build(ArrayRef<FlowCode> Blocks, bool New) {
  Phis.resize(Blocks.size());
  Results.resize(Blocks.size());
  Defs.resize(Blocks.size());
  for (auto [B, Block] : llvm::enumerate(Blocks)) {
    Insts.push_back(&array(*Block.Program[New], "insts"));
    Jumps.push_back(Block.Jump[New]);
    for (const auto &Step : *Insts.back()) {
      const auto &MI = arr(Step);
      Reg R{integer(MI[1]), integer(MI[2])};
      if (!Defs[B].insert(R).second)
        return false;
      if (R.second < FirstShared || R.second >= FirstEntry)
        continue;
      Places.emplace(R, Place{unsigned(B), unsigned(Results[B].size()), false});
      Results[B].push_back(R);
    }
  }
  for (const auto *Jump : Jumps)
    if (const auto *Edges = Jump->getArray("edges"))
      for (const auto &Edge : *Edges) {
        unsigned To = integer(arr(Edge)[0]);
        if (!Phis[To].empty())
          continue;
        for (const auto &Copy : arr(arr(Edge)[1])) {
          Reg R{integer(arr(Copy)[1]), integer(arr(Copy)[2])};
          Places.emplace(R, Place{To, unsigned(Phis[To].size()), true});
          Phis[To].push_back(R);
        }
      }
  return true;
}

// The register of the other side that has the same position among the PHIs, or
// among the results with this width.
static std::optional<unsigned> counterpart(const FlowSide &From,
                                           const FlowSide &To, Reg R) {
  if (FlowSide::isEntry(R))
    return R.second;
  auto It = From.Places.find(R);
  if (It == From.Places.end())
    return std::nullopt;
  const auto &P = It->second;
  if (P.Phi) {
    const auto &List = To.Phis[P.Block];
    if (P.Index < List.size() && List[P.Index].first == R.first)
      return List[P.Index].second;
    return std::nullopt;
  }
  auto SameWidth = [&](Reg Other) { return Other.first == R.first; };
  const auto &Own = From.Results[P.Block];
  unsigned Rank = llvm::count_if(ArrayRef(Own).take_front(P.Index), SameWidth);
  for (Reg Other : To.Results[P.Block])
    if (SameWidth(Other) && !Rank--)
      return Other.second;
  return std::nullopt;
}

namespace {
// The expression of each register after a part, over the pairs of the rule.
struct PartValues {
  const FlowSide &Side, &Other;
  bool New;
  A &Nodes;
  std::vector<RegPair> &Inputs;
  std::map<Reg, const A *> Steps;
  std::map<Reg, V> Values;

  PartValues(const FlowSide &Side, const FlowSide &Other, bool New, unsigned B,
             A &Nodes, std::vector<RegPair> &Inputs)
      : Side(Side), Other(Other), New(New), Nodes(Nodes), Inputs(Inputs) {
    for (const auto &Step : *Side.Insts[B])
      Steps.emplace(Reg(integer(arr(Step)[1]), integer(arr(Step)[2])),
                    &arr(Step));
  }
  std::optional<V> input(Reg R) {
    auto Mate = counterpart(Side, Other, R);
    if (!Mate)
      return std::nullopt;
    RegPair P{R.first, New ? *Mate : R.second, New ? R.second : *Mate};
    auto It = llvm::find(Inputs, P);
    unsigned Index = It - Inputs.begin();
    if (It == Inputs.end())
      Inputs.push_back(P);
    return V(A{"in", Index, R.first});
  }
  std::optional<V> compute(const A &MI);
  // A part has at most 128 instructions, so the recursion is not deep.
  std::optional<V> value(Reg R) {
    if (auto It = Values.find(R); It != Values.end())
      return It->second;
    auto Step = Steps.find(R);
    auto Result = Step == Steps.end() ? input(R) : compute(*Step->second);
    if (Result)
      Values.emplace(R, *Result);
    return Result;
  }
};
} // namespace

std::optional<V> PartValues::compute(const A &MI) {
  unsigned W = integer(MI[1]);
  StringRef Op = *MI[3].getAsString();
  A Args;
  for (const auto &Item : arr(MI[4])) {
    const auto &Arg = arr(Item);
    if (Arg[0] == "lit") {
      unsigned Width = integer(Arg[1]);
      auto Bits = Arg[2].getAsString()->lower();
      Args.push_back(A{"lit", Width,
                       std::string((Width + 3) / 4 - Bits.size(), '0') + Bits});
      continue;
    }
    auto Value = value({integer(Arg[1]), integer(Arg[2])});
    if (!Value)
      return std::nullopt;
    Args.push_back(std::move(*Value));
  }
  if (Op == "COPY" || Op == "G_CONSTANT")
    return Args[0];
  auto Node = [&](A Widths, unsigned Slot) -> V {
    Nodes.push_back(A{Op, std::move(Widths), std::move(Args)});
    return A{"n", Nodes.size() - 1, Slot};
  };
  if (Op == "G_MERGE_VALUES")
    return Node(A{W}, 0);
  if (Op == "G_UNMERGE_VALUES") {
    unsigned Source = integer(arr(arr(MI[4])[0])[1]);
    return Node(A(std::vector<V>(Source / W, V(W))), integer(MI[5]));
  }
  if (isOverflowPair(Op)) {
    unsigned Word = integer(arr(arr(MI[4])[0])[1]);
    return Node(A{Word, 1}, integer(MI[5]));
  }
  // A choice needs a proof about each of its values.
  auto Name = Op.split('!').first.split(':').first;
  if (!isIntegerFlowOperation(Name) || Name == "G_ANYEXT" ||
      Name == "G_FREEZE" || Name == "G_IMPLICIT_DEF")
    return std::nullopt;
  return appendScalar(Nodes, Op, A{W}, Args);
}

static A pairList(const std::vector<RegPair> &Pairs) {
  A List;
  for (const auto &P : Pairs)
    List.push_back(A{P[0], P[1], P[2]});
  return List;
}

// The registers that a pair reads before the PHIs of an edge. There is no value
// if a PHI has a constant on this edge.
static std::optional<unsigned> beforeEdge(const A &Copies, unsigned W,
                                          unsigned R) {
  for (const auto &Copy : Copies) {
    const auto &MI = arr(Copy);
    if (integer(MI[1]) != W || integer(MI[2]) != R)
      continue;
    const auto &Arg = arr(arr(MI[4])[0]);
    if (Arg[0] != "read")
      return std::nullopt;
    return integer(Arg[2]);
  }
  return R;
}

static const A *constantOnEdge(const A &Copies, unsigned W, unsigned R) {
  for (const auto &Copy : Copies) {
    const auto &MI = arr(Copy);
    if (integer(MI[1]) == W && integer(MI[2]) == R &&
        arr(arr(MI[4])[0])[0] == "lit")
      return &arr(arr(MI[4])[0]);
  }
  return nullptr;
}

std::optional<std::vector<FlowRegion>>
planFlowRegions(ArrayRef<FlowCode> Blocks) {
  FlowSide Old, New;
  if (!Old.build(Blocks, false) || !New.build(Blocks, true))
    return std::nullopt;
  unsigned N = Old.Insts.size();
  // Visit each block after all blocks that can follow it.
  std::vector<unsigned> Order, State(N);
  bool Cycle = false;
  std::function<void(unsigned)> Visit = [&](unsigned B) {
    State[B] = 1;
    if (const auto *Edges = Old.Jumps[B]->getArray("edges"))
      for (const auto &Edge : *Edges) {
        unsigned To = integer(arr(Edge)[0]);
        Cycle |= State[To] == 1;
        if (!State[To])
          Visit(To);
      }
    State[B] = 2;
    Order.push_back(B);
  };
  Visit(0);
  if (Cycle || Order.size() != N)
    return std::nullopt;
  std::vector<std::set<RegPair>> Needs(N);
  std::vector<FlowRegion> Regions(N);
  for (unsigned B : Order) {
    // The pairs that the end of the block needs.
    std::set<RegPair> After;
    const auto &L = *Old.Jumps[B], &R = *New.Jumps[B];
    if (L.getString("return")) {
      const auto &X = array(*Blocks[B].Program[0], "observations"),
                 &Y = array(*Blocks[B].Program[1], "observations");
      if (X.size() != Y.size())
        return std::nullopt;
      for (auto [P, Q] : llvm::zip_equal(X, Y)) {
        if (arr(P)[0] != arr(Q)[0])
          return std::nullopt;
        After.insert({unsigned(integer(arr(P)[0])),
                      unsigned(integer(arr(P)[1])),
                      unsigned(integer(arr(Q)[1]))});
      }
    } else {
      if (auto Condition = L.getInteger("condition"))
        After.insert({1, unsigned(*Condition), num(R, "condition")});
      for (auto [P, Q] :
           llvm::zip_equal(array(L, "edges"), array(R, "edges"))) {
        const auto &X = arr(arr(P)[1]), &Y = arr(arr(Q)[1]);
        for (const auto &Need : Needs[integer(arr(P)[0])]) {
          const auto *K = constantOnEdge(X, Need[0], Need[1]);
          const auto *M = constantOnEdge(Y, Need[0], Need[2]);
          if (K && M && *K == *M)
            continue;
          auto From = beforeEdge(X, Need[0], Need[1]);
          auto To = beforeEdge(Y, Need[0], Need[2]);
          if (!From || !To)
            return std::nullopt;
          After.insert({Need[0], *From, *To});
        }
      }
    }
    A Nodes, Roots, Widths;
    std::vector<RegPair> Inputs, Outputs;
    PartValues Before(Old, New, false, B, Nodes, Inputs);
    PartValues Changed(New, Old, true, B, Nodes, Inputs);
    for (const auto &P : After) {
      if (!Old.Defs[B].count({P[0], P[1]}) &&
          !New.Defs[B].count({P[0], P[2]})) {
        Needs[B].insert(P);
        continue;
      }
      auto X = Before.value({P[0], P[1]}), Y = Changed.value({P[0], P[2]});
      if (!X || !Y)
        return std::nullopt;
      Outputs.push_back(P);
      Roots.push_back(A{std::move(*X), std::move(*Y)});
    }
    Needs[B].insert(Inputs.begin(), Inputs.end());
    for (const auto &P : Inputs)
      Widths.push_back(P[0]);
    auto &Region = Regions[B];
    Region.Needs = pairList({Needs[B].begin(), Needs[B].end()});
    Region.Inputs = pairList(Inputs);
    Region.Outputs = pairList(Outputs);
    Region.After = pairList({After.begin(), After.end()});
    if (!Outputs.empty())
      Region.Rule = O(obj(Canonical{Nodes}.dag(Widths, Roots)));
  }
  // At the entry both sides have the same registers and no other relation.
  if (llvm::any_of(Needs[0], [](const RegPair &P) { return P[1] != P[2]; }))
    return std::nullopt;
  return Regions;
}

void emitFlowRegions(raw_ostream &OS, ArrayRef<FlowCode> Blocks,
                     const std::vector<FlowRegion> &Regions) {
  auto List = [&](const A &Pairs) {
    OS << "[";
    interleaveComma(Pairs, OS, [&](const V &P) {
      OS << "(" << arr(P)[0] << "," << arr(P)[1] << "," << arr(P)[2] << ")";
    });
    OS << "]";
  };
  OS << "def rel (pairs : List (Nat × Nat × Nat)) : Rel := {kill := 2^(2^22) - "
        "1, pairs := pairs}\ndef starts : List Rel := [";
  interleave(
      Regions, OS,
      [&](const FlowRegion &R) {
        OS << "rel ";
        List(R.Needs);
      },
      ",\n  ");
  OS << "]\n";
  for (auto [B, R] : llvm::enumerate(Regions)) {
    OS << "namespace R" << B << "\n";
    for (unsigned K : {0u, 1u}) {
      OS << "def " << (K ? "b" : "a") << " : List Inst := [";
      interleave(
          array(*Blocks[B].Program[K], "insts"), OS,
          [&](const V &MI) { emitInstruction(OS, arr(MI)); }, ",\n");
      OS << "]\n";
    }
    OS << "def ins : List (Nat × Nat × Nat) := ";
    List(R.Inputs);
    OS << "\ndef outs : List (Nat × Nat × Nat) := ";
    List(R.Outputs);
    OS << "\n";
    if (R.Rule.empty()) {
      OS << "theorem valid : (regionRule a b ins [] [] outs).Valid := "
            "regionRule_unread a b ins\n";
    } else {
      emitRewrite(OS, R.Rule);
      emitValid(OS, R.Rule);
      OS << "theorem link : regionRule a b ins [] [] outs = rewrite := by "
            "kernel_rfl\ntheorem valid : (regionRule a b ins [] [] "
            "outs).Valid := link ▸ verified\n";
    }
    auto Place = std::to_string(B) + "_0A";
    OS << "theorem sim : FPMemorySim (flowRel starts " << B << ") {} (o"
       << Place << ".map .fp) (n" << Place << ".map .fp) (rel ";
    List(R.After);
    OS << ") {} :=\n  (show pureSites a = o" << Place
       << " by kernel_rfl) ▸ (show pureSites b = n" << Place
       << " by kernel_rfl) ▸\n    FPMemorySim.region valid (by decide +kernel) "
          "(by decide +kernel)\nend R"
       << B << "\n";
  }
  OS << "theorem programVerified : beforeP.Refines contract afterP :=\n  "
        "FPMemoryProgram.refines_of_regions starts (by decide +kernel)\n";
  for (unsigned B = 0; B < Regions.size(); ++B)
    OS << "    (.cons R" << B << ".sim (by decide +kernel)\n";
  OS << "      (.nil " << Regions.size() << ")"
     << std::string(Regions.size(), ')') << "\n";
}
} // namespace mir
