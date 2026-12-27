#include "Projection.h"
namespace mir {
A projectRegions(const Graph &old, const Graph &now, const O &plan,
                 const A &origins, const A &nodes) {
  A records;
  std::map<unsigned, unsigned> counterpart;
  for (auto k : {"context", "joints"})
    for (auto &v : array(plan, k)) {
      auto &a = arr(v);
      counterpart.emplace(integer(a[1]), integer(a[0]));
    }
  for (auto &v : array(plan, "regions")) {
    auto &region = obj(v);
    A local, inputs, outputs, interface;
    std::map<unsigned, unsigned> ports;
    std::map<unsigned, V> values[2];
    bool ok = true;
    auto lookup = [&](unsigned side, unsigned i) -> V {
      auto &src = arr(arr(origins[side])[i])[2];
      if (arr(src)[0] == "lit")
        return src;
      auto &map = values[side];
      if (auto it = map.find(i); it != map.end())
        return it->second;
      if (side && !counterpart.count(i)) {
        ok = false;
        return nullptr;
      }
      unsigned key = side ? counterpart.at(i) : i;
      unsigned width =
          arr(src)[0] == "in"
              ? integer(arr(src)[2])
              : integer(arr(arr(nodes[integer(arr(src)[1])])[1])[0]);
      auto [it, fresh] = ports.emplace(key, inputs.size());
      if (fresh)
        inputs.push_back(width);
      if (integer(inputs[it->second]) != width)
        ok = false;
      interface.push_back(A{side, i, it->second});
      return A{"in", it->second, width};
    };
    for (unsigned side = 0; side < 2; ++side) {
      auto &graph = side ? now : old;
      for (auto &mi : array(region, side ? "new" : "old")) {
        auto i = integer(mi);
        auto &src = arr(arr(arr(origins[side])[i])[2]);
        if (src[0] != "n") {
          ok = false;
          break;
        }
        auto &raw = arr(nodes[integer(src[1])]);
        A args;
        for (auto &r : graph.nodes[i].inputs)
          args.push_back(lookup(side, r.def));
        if (args.size() != arr(raw[2]).size()) {
          ok = false;
          break;
        }
        values[side].emplace(i, A{"n", local.size(), 0});
        local.push_back(A{raw[0], raw[1], std::move(args)});
      }
    }
    for (auto &id : array(region, "ports")) {
      auto &port = obj(array(plan, "ports")[integer(id)]);
      auto l = lookup(0, integer(array(port, "old")[0]));
      auto r = lookup(1, integer(array(port, "new")[0]));
      outputs.push_back(A{l, r});
    }
    O record{{"region", records.size()},
             {"members", v},
             {"interface", std::move(interface)}};
    if (ok && inputs.size() <= 4 && outputs.size() == 1)
      record["dag"] = Canonical{local}.dag(inputs, outputs);
    else
      record["gap"] = "unsupported local interface";
    records.push_back(std::move(record));
  }
  return records;
}
} // namespace mir
