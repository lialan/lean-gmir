#include "Graph.h"
#include "llvm/ADT/BitVector.h"
#include "llvm/ADT/IntEqClasses.h"
namespace mir {
Plan demands(const Graph &g, const Graph &h, Context pairs) {
  Plan p{std::move(pairs), {}};
  std::set<unsigned> taken;
  for (auto [i, j] : p.pairs) {
    require(i < g.nodes.size() && j < h.nodes.size() && taken.insert(j).second,
            "bad correspondence");
    auto &a = g.nodes[i], &b = h.nodes[j];
    require(a.shape == b.shape && a.inputs.size() == b.inputs.size() &&
                !a.uncertain && !b.uncertain,
            "context shape");
    for (unsigned k = 0; k < a.inputs.size(); k++) {
      auto &x = a.inputs[k], &y = b.inputs[k];
      require(x.operand == y.operand && x.location == y.location,
              "context read");
      if (auto it = p.pairs.find(x.def);
          it != p.pairs.end() && it->second == y.def && x.slot == y.slot)
        continue;
      p.ports.push_back({x, y, i, j});
    }
  }
  return p;
}
static A list(const Ids &ids) {
  A a;
  for (unsigned x : ids)
    a.push_back(x);
  return a;
}
struct Component {
  Ids old, now, ports;
};
static A groups(unsigned n, unsigned m,
                const std::vector<std::pair<unsigned, unsigned>> &edges,
                const BitVector &live, bool audit) {
  const unsigned total = live.size();
  Ids root(total, UINT32_MAX);
  if (audit) {
    std::vector<Ids> adjacency(total);
    for (auto [a, b] : edges) {
      adjacency[a].push_back(b);
      adjacency[b].push_back(a);
    }
    for (unsigned i : live.set_bits()) {
      if (root[i] != UINT32_MAX)
        continue;
      root[i] = i;
      Ids work{i};
      while (!work.empty()) {
        auto u = work.back();
        work.pop_back();
        for (auto v : adjacency[u])
          if (root[v] == UINT32_MAX) {
            root[v] = i;
            work.push_back(v);
          }
      }
    }
  } else {
    IntEqClasses uf(total);
    for (auto [a, b] : edges)
      uf.join(a, b);
    uf.compress();
    for (unsigned i : live.set_bits())
      root[i] = uf[i];
  }
  std::map<unsigned, Component> parts;
  for (unsigned i : live.set_bits()) {
    auto &c = parts[root[i]];
    if (i < n)
      c.old.push_back(i);
    else if (i < n + m)
      c.now.push_back(i - n);
    else
      c.ports.push_back(i - n - m);
  }
  A result;
  for (auto &[id, c] : parts) {
    require(!c.ports.empty(), "orphan region");
    result.push_back(O{
        {"old", list(c.old)}, {"new", list(c.now)}, {"ports", list(c.ports)}});
  }
  return result;
}
V summarize(const Graph &g, const Graph &h, const Plan &p, bool audit) {
  unsigned n = g.nodes.size(), m = h.nodes.size();
  require(p.ports.size() < 10000000, "port budget");
  BitVector paired(n + m), live(n + m + p.ports.size());
  A pairs, ports, gaps, renames, placement;
  std::map<unsigned, Ids> byBlock;
  for (auto [i, j] : p.pairs) {
    paired.set(i);
    paired.set(n + j);
    pairs.push_back(A{i, j});
    auto &x = g.nodes[i], &y = h.nodes[j];
    for (unsigned k = 0; k < x.defs.size(); k++)
      if (x.defs[k] != y.defs[k])
        renames.push_back(A{x.defs[k], y.defs[k]});
    if (x.bb != y.bb)
      placement.push_back(A{i, j, "cross-block-candidate"});
    else
      byBlock[x.bb].push_back(i);
  }
  for (auto &[bb, ids] : byBlock) {
    Ids suffix(ids.size() + 1, UINT32_MAX);
    for (unsigned k = ids.size(); k > 0; k--)
      suffix[k - 1] = std::min(suffix[k], p.pairs.at(ids[k - 1]));
    unsigned high = 0;
    for (unsigned k = 0; k < ids.size(); k++) {
      unsigned i = ids[k], j = p.pairs.at(i);
      if (j < high || j > suffix[k + 1])
        placement.push_back(A{i, j, "reordered"});
      else if (g.nodes[i].pos != h.nodes[j].pos)
        placement.push_back(A{i, j, "drift"});
      high = std::max(high, j);
    }
  }
  for (auto &q : p.ports) {
    ports.push_back(O{{"old", A{q.old.def, q.old.slot}},
                      {"new", A{q.now.def, q.now.slot}},
                      {"consumers", A{q.user, q.mate}},
                      {"operand", q.old.operand},
                      {"location", q.old.location}});
    if (!q.old.location.empty())
      gaps.push_back("physical-state");
  }
  std::vector<std::pair<unsigned, unsigned>> edges;
  auto side = [&](const Graph &graph, unsigned base, bool before) {
    Ids work;
    auto link = [&](unsigned a, unsigned d) {
      auto &node = graph.nodes[d];
      if (paired[base + d] || node.constant || node.phi)
        return;
      edges.emplace_back(a, base + d);
      if (!live[base + d]) {
        live.set(base + d);
        work.push_back(d);
      }
    };
    for (unsigned i = 0; i < p.ports.size(); i++) {
      live.set(n + m + i);
      const auto &q = p.ports[i];
      link(n + m + i, before ? q.old.def : q.now.def);
    }
    while (!work.empty()) {
      auto d = work.back();
      work.pop_back();
      for (auto &r : graph.nodes[d].inputs)
        link(base + d, r.def);
    }
    A owner;
    for (unsigned i = 0; i < graph.nodes.size(); ++i) {
      auto &node = graph.nodes[i];
      if (paired[base + i])
        owner.push_back("context");
      else if (live[base + i])
        owner.push_back("region");
      else if (node.constant)
        owner.push_back("constant");
      else {
        owner.push_back("gap");
        gaps.push_back(A{before ? "old" : "new", i,
                         node.event ? "unpaired-event" : "unresolved"});
      }
    }
    return O{{"owner", std::move(owner)},
             {"cfg", O(graph.cfg)},
             {"gaps", A(graph.gaps)}};
  };
  auto old = side(g, 0, true), now = side(h, n, false);
  auto regions = groups(n, m, edges, live, audit);
  return O{{"scope", "structural-candidates"},
           {"context", std::move(pairs)},
           {"ports", std::move(ports)},
           {"placement", std::move(placement)},
           {"registerPairs", std::move(renames)},
           {"old", std::move(old)},
           {"new", std::move(now)},
           {"regions", std::move(regions)},
           {"gaps", std::move(gaps)}};
}
void check(const Pair &p, const O &result) {
  Graph old(p.old), now(p.now);
  Context context;
  for (auto &v : array(result, "context")) {
    auto &a = arr(v);
    require(a.size() == 2 &&
                context.emplace(integer(a[0]), integer(a[1])).second,
            "duplicate pair");
  }
  auto proof = demands(old, now, std::move(context));
  require(bytes(summarize(old, now, proof, true)) == bytes(V(O(result))),
          "region or coverage mismatch");
}
} // namespace mir
