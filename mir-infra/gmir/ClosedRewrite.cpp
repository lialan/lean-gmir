//===- ClosedRewrite.cpp - Quantified standalone rewrites -----------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "Driver.h"
#include "Projection.h"
#include "llvm/ADT/APInt.h"
#include "llvm/Support/FormatVariadic.h"

namespace mir {
// Check the whole canonical graph, including the use of the same input
// in both halves of each duplicated word. The count fill is universal.
// Only the source result fill can be chosen after observing the target.
static std::string rotateTerm(const O &Dag) {
  bool Widen = Dag.getString("model") == "widenRotate";
  auto Literal = [](unsigned Width, unsigned N) {
    return A{"lit", Width, hexBits(APInt(Width, N))};
  };
  for (unsigned W : {8u, 16u}) {
    for (bool Left : {false, true}) {
      A Nodes;
      auto Op = [&](StringRef Code, unsigned Width, A Args) {
        return appendScalar(Nodes, Code, A{Width}, Args);
      };
      V X = A{"in", 0, 32}, Count = A{"in", 1, 32};
      auto Value = Op("G_TRUNC", W, A{X});
      auto Amount = Op("G_TRUNC", W, A{Count});
      auto Source = Op(Left ? "G_ROTL" : "G_ROTR", W, A{Value, Amount});
      if (Widen)
        Source = Op("G_ANYEXT", 32, A{Source});
      auto Word = X;
      for (unsigned K = W; K <= 16; K *= 2) {
        auto Low = Op("G_AND", 32, A{Word, Literal(32, (1u << K) - 1)});
        auto High = Op("G_SHL", 32, A{Word, Literal(64, K)});
        Word = Op("G_OR", 32, A{Low, High});
      }
      if (Left)
        Count = Op("G_SUB", 32, A{Literal(32, 0), Count});
      auto Wide = Op("G_ANYEXT", 64, A{Count});
      auto Target = Op("G_ROTR", 32, A{Word, Wide});
      if (!Widen)
        Target = Op("G_TRUNC", W, A{Target});
      auto Expected = Canonical{Nodes}.dag(A{32, 32}, A{V(A{Source, Target})});
      (*Expected.getAsObject())["model"] =
          Widen ? "widenRotate" : "truncateRotate";
      if (Expected == V(O(Dag)))
        return formatv("{0} {1} (by decide) {2}", str(Dag, "model"), W, Left);
    }
  }
  unsupportedRewrite("observable G_ANYEXT");
}

// Reconstruct both sides of HalfPack in little-endian lane order. The
// source ANYEXT takes zero high bits. The target pad remains arbitrary.
static std::string halfPackTerm(const O &Dag) {
  bool Three = Dag.getString("model") == "packThree";
  unsigned Count = Three ? 3 : 5;
  A Nodes, Widths, Halves, Lanes;
  auto Op = [&](StringRef Code, unsigned Width, A Args) {
    return appendScalar(Nodes, Code, A{Width}, Args);
  };
  for (unsigned I = 0; I < Count; ++I) {
    V Lane = A{"in", I, 32};
    Widths.push_back(32);
    Halves.push_back(Op("G_TRUNC", 16, A{Lane}));
    Lanes.push_back(Op("G_AND", 32, A{Lane, A{"lit", 32, "0000ffff"}}));
  }
  auto Packed = Op("G_MERGE_VALUES", 16 * Count, std::move(Halves));
  auto Source = Op("G_ANYEXT", 16 * (Count + 1), A{Packed});
  while (Lanes.size() % 4)
    Lanes.push_back(A{"lit", 32, "00000000"});
  A Words;
  for (unsigned I = 0; I < Lanes.size(); I += 2) {
    auto High = Op("G_SHL", 32, A{Lanes[I + 1], A{"lit", 32, "00000010"}});
    Words.push_back(Op("G_OR", 32, A{Lanes[I], High}));
  }
  auto Target = Op("G_MERGE_VALUES", 64, A{Words[0], Words[1]});
  if (!Three) {
    auto High = Op("G_MERGE_VALUES", 64, A{Words[2], Words[3]});
    auto Pad = Op("G_IMPLICIT_DEF", 64, {});
    auto Wide = Op("G_MERGE_VALUES", 192, A{Target, High, Pad});
    Target = Op("G_TRUNC", 96, A{Wide});
  }
  auto Expected = Canonical{Nodes}.dag(Widths, A{V(A{Source, Target})});
  (*Expected.getAsObject())["model"] = str(Dag, "model");
  if (Expected != V(O(Dag)))
    unsupportedRewrite("unsupported halfword packing");
  return Three ? "HalfPack.three" : "HalfPack.five";
}

std::string closedRewriteTerm(const O &Dag) {
  if (Dag.getString("model") == "packThree" ||
      Dag.getString("model") == "packFive")
    return halfPackTerm(Dag);
  if (Dag.getString("model") == "neonTransfer")
    return transferTerm(Dag);
  if (Dag.get("fixedDivision"))
    return fixedDivisionTerm(Dag);
  if (Dag.get("mir"))
    return policyTerm(Dag);
  return rotateTerm(Dag);
}
} // namespace mir
