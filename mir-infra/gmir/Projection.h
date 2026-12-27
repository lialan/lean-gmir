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
  // Explicit postorder stack keeps long single-use chains off the C++
  // call stack. Arguments are still interned left-to-right.
  V visit(const V &v) {
    if (arr(v)[0] != "n")
      return v;
    auto id = [](const V &x) { return integer(arr(x)[1]); };
    auto canonical = [&](const V &x) -> V {
      if (arr(x)[0] != "n")
        return x;
      return A{"n", arr(seen.at(id(x)))[1], arr(x)[2]};
    };
    std::vector<std::pair<unsigned, unsigned>> todo{{id(v), 0}};
    while (!todo.empty()) {
      auto i = todo.back().first;
      if (seen.count(i)) {
        todo.pop_back();
        continue;
      }
      require(i < raw.size() && todo.size() <= raw.size(), "malformed DAG");
      auto &node = arr(raw[i]);
      auto &args = arr(node[2]);
      auto &k = todo.back().second;
      if (k < args.size()) {
        auto &a = args[k++];
        if (arr(a)[0] == "n" && !seen.count(id(a)))
          todo.emplace_back(id(a), 0);
        continue;
      }
      A converted;
      for (auto &a : args)
        converted.push_back(canonical(a));
      V n = A{node[0], node[1], std::move(converted)};
      auto [where, fresh] = keys.emplace(bytes(n), nodes.size());
      if (fresh)
        nodes.push_back(std::move(n));
      seen.emplace(i, A{"n", where->second, 0});
      todo.pop_back();
    }
    return canonical(v);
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
                 const A &origins, const A &nodes, bool adjust);
A controlRegions(const Graph &, const Graph &, const O &);
} // namespace mir
