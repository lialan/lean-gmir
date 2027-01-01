//===- ScalarChoices.cpp - Track picks and freezes in projection order ----===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//
#include "ScalarProjection.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/STLExtras.h"

namespace mir {
bool Scalar::projectChoice(bool old, bool Pick, StringRef Op, const A &Operands,
                           unsigned W, unsigned Count, unsigned Def,
                           const std::map<unsigned, unsigned> &Widths,
                           std::map<unsigned, V> &Values) {
  A Lanes;
  for (unsigned K = 0; K < Count; ++K) {
    // Mirror ChoiceRegion.coined in instruction and lane order.
    // A target pick contributes its whole word, an extension only
    // the high bits. Keep these separate from physical live-ins.
    bool Coined = PairedChoices && !old;
    // Match independent source picks to target picks in order.
    // The plan must prove that each reused target coin is defined.
    bool SourcePick = PairedChoices && old && Pick;
    auto &Choices = SourcePick ? PickWidths : CoinWidths;
    unsigned CoinWidth = SourcePick && WidePick ? WidePick : W;
    V Coin = A{"in", inputs.size() + Choices.size(), CoinWidth};
    if (Coined || SourcePick)
      Choices.push_back(CoinWidth);
    if (CoinWidth != W) {
      if (CoinWidth < W)
        return fail("narrow target choice");
      Coin = appendScalar(nodes, "G_TRUNC", A{W}, A{Coin});
    }
    if (Pick) {
      if (Coined || SourcePick)
        Lanes.push_back(std::move(Coin));
      else
        Lanes.push_back(A{"lit", W, std::string((W + 3) / 4, '0')});
      continue;
    }
    auto &Input = Values.at(num(obj(Operands[1]), "vreg"));
    auto &Arg = Count == 1 ? Input : arr(arr(Input)[1])[K];
    if (Op == "G_FREEZE") {
      if (old) {
        if (arr(Arg)[0] != "in" || integer(arr(Arg)[1]) >= inputs.size())
          return fail("expected a frozen input lane");
        Coin = A{"in", inputs.size() + SourceFreezes.size(), W};
        SourceFreezes.push_back(Arg);
      } else {
        FrozenOperands.emplace(integer(arr(Coin)[1]), Arg);
      }
      Lanes.push_back(std::move(Coin));
      continue;
    }
    auto Result = appendScalar(nodes, old && SignWitness ? "G_SEXT" : "G_ZEXT",
                               A{W}, A{Arg});
    if (Coined) {
      unsigned Low = Widths.at(num(obj(Operands[1]), "vreg"));
      SmallString<32> Mask;
      APInt::getHighBitsSet(W, W - Low).toStringUnsigned(Mask, 16);
      auto High = appendScalar(nodes, "G_AND", A{W},
                               A{Coin, A{"lit", W, Mask.str().lower()}});
      Result = appendScalar(nodes, "G_OR", A{W}, A{Result, High});
    }
    Lanes.push_back(std::move(Result));
  }
  Values.emplace(Def, Count == 1 ? Lanes[0] : V(A{"lanes", std::move(Lanes)}));
  return true;
}

bool Scalar::pickWitnesses(A &PickWitnesses) {
  // Reuse target lanes cyclically when a vector of independent picks
  // shrinks. The target coins remain independent and universally quantified.
  for (unsigned I = 0; I < PickWidths.size(); ++I) {
    unsigned Width = integer(PickWidths[I]);
    if (IndexPicks.count(I)) {
      PickWitnesses.push_back(A{"lit", Width, std::string(Width / 4, 'f')});
      continue;
    }
    // Legalization widens a pick. The low bits of the wider coin are also an
    // arbitrary word. Lean checks each use of this candidate witness.
    unsigned Coin = CoinWidths.empty() ? 0 : I % CoinWidths.size();
    if (CoinWidths.empty() || integer(CoinWidths[Coin]) < Width)
      return fail("incompatible choice sites");
    PickWitnesses.push_back(A{"in", inputs.size() + Coin, CoinWidths[Coin]});
  }
  return true;
}

bool Scalar::freezeWitnesses(V &Binding, const A &Widths,
                             std::map<unsigned, V> &Witnesses) {
  // Each source freeze chooses one matching target coin for all uses.
  // Target instruction order can differ from source order.
  A Sites;
  for (const auto &Arg : SourceFreezes) {
    auto It = llvm::find_if(
        FrozenOperands, [&](const auto &Site) { return Site.second == Arg; });
    if (It == FrozenOperands.end())
      return fail("unmatched source freeze");
    unsigned Mask = 1u << std::distance(FrozenOperands.begin(), It);
    Sites.push_back(A{It->first, Mask, Arg});
    Witnesses.emplace(inputs.size() + Witnesses.size(),
                      A{"in", It->first, Widths[It->first]});
  }
  if (!Sites.empty())
    (*Binding.getAsObject())["sourceFreezes"] = std::move(Sites);
  if (!FrozenOperands.empty() &&
      obj(Binding).getString("fixExtensions") == "return") {
    A FreezeInputs;
    for (const auto &[Coin, Arg] : FrozenOperands) {
      if (arr(Arg)[0] != "in" || integer(arr(Arg)[1]) >= inputs.size())
        return fail("expected a frozen input lane");
      FreezeInputs.push_back(A{Coin, arr(Arg)[1]});
    }
    (*Binding.getAsObject())["freezeInputs"] = std::move(FreezeInputs);
  }
  return true;
}
} // namespace mir
