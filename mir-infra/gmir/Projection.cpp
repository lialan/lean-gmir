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
    using Site = std::pair<unsigned, unsigned>;
    std::map<Site, unsigned> ports;
    std::map<Site, V> values[2];
    bool ok = true;
    auto lookup = [&](unsigned side, unsigned i, unsigned slot) -> V {
      auto &row = arr(arr(origins[side])[i]);
      if (slot > 1 || 2 + 2 * slot >= row.size()) {
        ok = false;
        return nullptr;
      }
      auto &src = row[2 + 2 * slot];
      if (arr(src)[0] == "lit")
        return src;
      auto &map = values[side];
      if (auto it = map.find({i, slot}); it != map.end())
        return it->second;
      if (side && !counterpart.count(i)) {
        ok = false;
        return nullptr;
      }
      unsigned key = side ? counterpart.at(i) : i;
      unsigned width =
          arr(src)[0] == "in"
              ? integer(arr(src)[2])
              : integer(arr(arr(nodes[integer(arr(src)[1])])[1])[slot]);
      auto [it, fresh] = ports.emplace(Site{key, slot}, inputs.size());
      if (fresh)
        inputs.push_back(width);
      if (integer(inputs[it->second]) != width)
        ok = false;
      if (slot)
        interface.push_back(A{side, i, it->second, slot});
      else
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
          args.push_back(lookup(side, r.def, r.slot));
        if (!ok || graph.nodes[i].op == "COPY" ||
            args.size() != arr(raw[2]).size()) {
          ok = false;
          break;
        }
        auto id = appendScalar(local, scalarOp(graph, i), arr(raw[1]), args);
        for (unsigned z = 0; z < arr(raw[1]).size(); z++)
          values[side].emplace(Site{i, z}, A{"n", arr(id)[1], z});
      }
    }
    for (auto &id : array(region, "ports")) {
      auto &port = obj(array(plan, "ports")[integer(id)]);
      auto l = lookup(0, integer(array(port, "old")[0]),
                      integer(array(port, "old")[1]));
      auto r = lookup(1, integer(array(port, "new")[0]),
                      integer(array(port, "new")[1]));
      outputs.push_back(A{l, r});
    }
    O record{{"region", records.size()},
             {"members", v},
             {"interface", std::move(interface)}};
    if (ok && inputs.size() <= 4 && !outputs.empty() && outputs.size() <= 4)
      record["dag"] = Canonical{local}.dag(inputs, outputs);
    else
      record["gap"] = "unsupported local interface";
    records.push_back(std::move(record));
  }
  return records;
}
} // namespace mir
