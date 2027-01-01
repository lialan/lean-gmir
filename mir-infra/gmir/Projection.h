#pragma once
#include "Binding.h"
namespace mir {
// Mirrors Rule.json. Postorder traversal plus structural interning of the
// pure operations admitted by the scalar profile.
struct Canonical {
  const A &raw;
  A nodes;
  std::map<std::string, unsigned> keys;
  std::map<unsigned, V> seen;
  A FreezeMasks;
  unsigned intern(V Entry) {
    auto [Pos, Fresh] = keys.emplace(bytes(Entry), nodes.size());
    if (Fresh)
      nodes.push_back(std::move(Entry));
    return Pos->second;
  }
  // Explicit postorder stack keeps long single-use chains off the C++
  // call stack. Arguments are still interned left-to-right.
  V visit(const V &Root, const std::map<unsigned, V> &Inputs = {}) {
    auto Leaf = [&](const V &Ref) -> V {
      if (!Inputs.empty() && arr(Ref)[0] == "in") {
        auto It = Inputs.find(integer(arr(Ref)[1]));
        if (It != Inputs.end()) {
          // A wider input replaces a narrow one with its low bits.
          const auto &New = arr(It->second);
          if (New[0] == "in" && New[2] != arr(Ref)[2])
            return A{"n",
                     intern(A{"G_TRUNC", A{arr(Ref)[2]}, A{V(It->second)}}), 0};
          return It->second;
        }
      }
      return Ref;
    };
    if (arr(Root)[0] != "n")
      return Leaf(Root);
    auto id = [](const V &x) { return integer(arr(x)[1]); };
    auto canonical = [&](const V &x) -> V {
      if (arr(x)[0] != "n")
        return Leaf(x);
      return A{"n", arr(seen.at(id(x)))[1], arr(x)[2]};
    };
    std::vector<std::pair<unsigned, unsigned>> Worklist{{id(Root), 0}};
    while (!Worklist.empty()) {
      auto Index = Worklist.back().first;
      if (seen.count(Index)) {
        Worklist.pop_back();
        continue;
      }
      require(Index < raw.size() && Worklist.size() <= raw.size(),
              "malformed DAG");
      auto &Node = arr(raw[Index]);
      auto &Args = arr(Node[2]);
      auto &Next = Worklist.back().second;
      if (Next < Args.size()) {
        auto &Arg = Args[Next++];
        if (arr(Arg)[0] == "n" && !seen.count(id(Arg)))
          Worklist.emplace_back(id(Arg), 0);
        continue;
      }
      A Converted;
      for (auto &Arg : Args)
        Converted.push_back(canonical(Arg));
      V Entry = A{Node[0], Node[1], std::move(Converted)};
      seen.emplace(Index, A{"n", intern(std::move(Entry)), 0});
      Worklist.pop_back();
    }
    return canonical(Root);
  }
  V dag(const A &Inputs, const A &Roots,
        const std::map<unsigned, V> &Frozen = {},
        const std::map<unsigned, V> &Witnesses = {}) {
    A Outputs;
    for (const auto &Root : Roots) {
      const auto &Pair = arr(Root);
      auto Source = visit(Pair[0], Witnesses);
      // Lean numbers tracks by freeze order, skipping all other choices.
      // Use only freezes of the source lane observed by this output.
      std::map<unsigned, V> Follow;
      if (!Frozen.empty()) {
        unsigned Mask = 0, I = 0;
        for (const auto &[Coin, Operand] : Frozen) {
          if (arr(Pair[0])[0] == "in" && Operand == Pair[0]) {
            Mask |= 1u << I;
            Follow.emplace(Coin, Operand);
          }
          ++I;
        }
        FreezeMasks.push_back(Mask);
      }
      // Only structural interning is independent of the substitutions.
      if (!Follow.empty() || !Witnesses.empty())
        seen.clear();
      auto Target = visit(Pair[1], Follow);
      if (!Follow.empty() || !Witnesses.empty())
        seen.clear();
      Outputs.push_back(A{Source, Target});
    }
    return O{{"guard", A{"true"}},
             {"inputs", A(Inputs)},
             {"nodes", std::move(nodes)},
             {"outputs", std::move(Outputs)}};
  }
};
A projectRegions(const Graph &old, const Graph &now, const O &plan,
                 const A &origins, const A &nodes, bool adjust);
A controlRegions(const Graph &, const Graph &, const O &);
} // namespace mir
