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
  V visit(const V &v) {
    const auto &r = arr(v);
    if (r[0] != "n")
      return v;
    unsigned i = integer(r[1]);
    if (auto it = seen.find(i); it != seen.end())
      return A{"n", arr(it->second)[1], r[2]};
    auto &node = arr(raw[i]);
    A args;
    for (auto &arg : arr(node[2]))
      args.push_back(visit(arg));
    V n = A{node[0], node[1], std::move(args)};
    auto [where, fresh] = keys.emplace(bytes(n), nodes.size());
    if (fresh)
      nodes.push_back(std::move(n));
    V ref = A{"n", where->second, 0};
    seen.emplace(i, ref);
    return A{"n", where->second, r[2]};
  }
  V dag(const A &inputs, const A &roots) {
    A outputs;
    for (auto &v : roots) {
      auto &pair = arr(v);
      auto a = visit(pair[0]);
      auto b = visit(pair[1]);
      outputs.push_back(A{a, b});
    }
    return O{{"guard", A{"true"}},
             {"inputs", A(inputs)},
             {"nodes", std::move(nodes)},
             {"outputs", std::move(outputs)}};
  }
};
A projectRegions(const Graph &old, const Graph &now, const O &plan,
                 const A &origins, const A &nodes);
} // namespace mir
