#include "Projection.h"
namespace mir {
// Release non-injective consumers and incompatible anchors before choosing
// proof boundaries. These cuts may differ from the structural diff. Rebuild
// all demands and connected components, including any other live-outs of
// the released producer. This step provides no assumptions to Lean.
static V widen(const Graph &l, const Graph &r, const O &plan) {
  unsigned Work = searchWork(l, r);
  if (!array(plan, "joints").empty() || Work > 2000000)
    return nullptr;
  Context pairs, reverse;
  for (auto &v : array(plan, "context")) {
    unsigned a = integer(arr(v)[0]), b = integer(arr(v)[1]);
    pairs.emplace(a, b);
    reverse.emplace(b, a);
  }
  std::set<unsigned> release;
  for (auto &v : array(plan, "ports")) {
    auto &p = obj(v);
    auto *users = p.getArray("consumers");
    if (!users)
      continue;
    unsigned i = integer((*users)[0]), u = integer(array(p, "old")[0]),
             w = integer(array(p, "new")[0]);
    auto &c = l.nodes[i], &x = l.nodes[u], &y = r.nodes[w];
    if (c.phi || c.event || c.defs.empty() || c.uncertain)
      continue;
    bool mask = c.op == "G_AND" || c.op == "G_OR" || c.op == "G_TRUNC";
    bool permuted = x.op == "COPY" && y.op == "COPY" && x.inputs.empty() &&
                    y.inputs.empty();
    if (mask || permuted || (c.op == "G_ADD" && x.constant != y.constant))
      release.insert(i);
    // Include matching producers that would otherwise be independent
    // inputs, or whose flags can poison an ostensibly masked result.
    if ((mask || y.constant) && pairs.count(u) && !x.phi && !x.inputs.empty() &&
        (x.op == c.op || num(l.mi(u), "flags")))
      release.insert(u);
    if ((mask || x.constant) && reverse.count(w) && !y.phi &&
        !y.inputs.empty() && (y.op == c.op || num(r.mi(w), "flags")))
      release.insert(reverse.at(w));
  }
  // A poison-generating producer cannot be abstracted as an arbitrary
  // defined input when testing a literal-vs-expression port.
  for (auto &region : array(plan, "regions"))
    for (unsigned side : {0u, 1u}) {
      auto &g = side ? r : l;
      for (auto &id : array(obj(region), side ? "new" : "old"))
        for (auto &u : g.nodes[integer(id)].inputs)
          if (num(g.mi(u.def), "flags") && !g.nodes[u.def].phi &&
              (side ? reverse : pairs).count(u.def))
            release.insert(side ? reverse.at(u.def) : u.def);
    }
  // Close holes inside a released chain of matching operations.
  std::set<unsigned> upstream;
  for (auto i : release)
    for (auto &u : l.nodes[i].inputs)
      if (pairs.count(u.def) && l.nodes[u.def].op == l.nodes[i].op)
        upstream.insert(u.def);
  for (auto i : upstream)
    for (auto &u : l.nodes[i].inputs)
      if (release.count(u.def) && l.nodes[u.def].op == l.nodes[i].op)
        release.insert(i);
  if (release.empty())
    return nullptr;
  for (auto i : release)
    pairs.erase(i);
  auto result =
      summarize(l, r, demands(l, r, std::move(pairs), {}, Work), Work, true);
  if (array(obj(result), "regions").empty())
    return nullptr;
  return result;
}
static A project(const Graph &old, const Graph &now, const O &plan,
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
      if (2 + 2 * slot >= row.size()) {
        ok = false;
        return nullptr;
      }
      auto &src = row[2 + 2 * slot];
      if (!src.getAsArray() ||
          (arr(src)[0] != "in" && arr(src)[0] != "lit" && arr(src)[0] != "n")) {
        ok = false;
        return nullptr;
      }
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
              : integer(arr(
                    arr(nodes[integer(arr(src)[1])])[1])[integer(arr(src)[2])]);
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
        auto &source = arr(arr(origins[side])[i])[2];
        if (!source.getAsArray() || graph.nodes[i].uncertain ||
            graph.nodes[i].phi) {
          ok = false;
          break;
        }
        auto &src = arr(source);
        if (src[0] != "n") {
          ok = false;
          break;
        }
        auto &raw = arr(nodes[integer(src[1])]);
        A args;
        for (auto &r : graph.nodes[i].inputs)
          args.push_back(lookup(side, r.def, r.slot));
        auto &Op = graph.nodes[i].op;
        unsigned Arity = isAssertion(Op) ? 1
                         : Op == "G_AMDGPU_SMED3" || Op == "G_AMDGPU_UMED3"
                             ? 3
                             : arr(raw[2]).size();
        if (!ok || Op == "COPY" || args.size() != Arity) {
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
      if (port.getString("kind") == "memory-group") {
        ok = false;
        continue;
      }
      auto l = lookup(0, integer(array(port, "old")[0]),
                      integer(array(port, "old")[1]));
      auto r = lookup(1, integer(array(port, "new")[0]),
                      integer(array(port, "new")[1]));
      outputs.push_back(A{l, r});
    }
    A exits;
    for (auto &id : array(region, "ports"))
      exits.push_back(array(plan, "ports")[integer(id)]);
    O record{{"region", records.size()},
             {"exits", std::move(exits)},
             {"members", v},
             {"interface", std::move(interface)}};
    if (ok && !outputs.empty() && outputs.size() <= 4 &&
        (inputs.size() <= 4 ||
         (outputs.size() == 1 && inputs.size() <= 32 && isModularSum(local))))
      record["dag"] = Canonical{local}.dag(inputs, outputs);
    else
      record["gap"] = "unsupported local interface";
    records.push_back(std::move(record));
  }
  return records;
}
A projectRegions(const Graph &old, const Graph &now, const O &analysis,
                 const A &origins, const A &nodes, bool adjust) {
  auto edited = adjust ? widen(old, now, analysis) : V(nullptr);
  return project(old, now, edited.getAsObject() ? obj(edited) : analysis,
                 origins, nodes);
}
// A validated CFG has no single acyclic whole-function DAG. PHI results
// are typed inputs at these local cuts. The block theorem checks the edge
// substitutions separately, including every loop latch.
A controlRegions(const Graph &old, const Graph &now, const O &plan) {
  A nodes, origins;
  for (auto *g : {&old, &now}) {
    std::map<unsigned, unsigned> widths;
    for (auto &v : array(g->facts, "vregs")) {
      auto &o = obj(v);
      auto t = str(o, "llt");
      widths[num(o, "vreg")] = StringRef(t).drop_front() == "1" ? 1 : 32;
    }
    A source;
    for (unsigned i = 0; i < g->nodes.size(); ++i) {
      auto &n = g->nodes[i];
      V ref = nullptr;
      if (n.defs.size() == 1) {
        unsigned w = widths.at(n.defs[0]);
        if (n.constant) {
          auto bits = str(obj(array(g->mi(i), "operands")[1]), "bits");
          if (bits.size() > (w + 3) / 4)
            return {};
          ref = A{"lit", w, std::string((w + 3) / 4 - bits.size(), '0') + bits};
        } else if (n.phi || n.op == "COPY")
          ref = A{"in", i, w};
        else {
          A args;
          for (auto &u : n.inputs)
            args.push_back(u.def);
          ref = A{"n", nodes.size(), 0};
          nodes.push_back(A{scalarOp(*g, i), A{w}, std::move(args)});
        }
      }
      source.push_back(A{i, i, std::move(ref)});
    }
    origins.push_back(std::move(source));
  }
  return projectRegions(old, now, plan, origins, nodes, true);
}
} // namespace mir
