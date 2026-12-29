#include "Graph.h"
#include "llvm/ADT/BitVector.h"
namespace mir {
// Independent forward use census. Do not rely on which producer a reverse
// traversal reached, or on a connected component number chosen during search.
static void checkSide(const Graph &g, const Graph &other, const O &a,
                      bool before) {
  StringRef key = before ? "old" : "new";
  unsigned side = before ? 0 : 1;
  auto &owners = array(object(a, key), "owner");
  auto &ports = array(a, "ports");
  auto &groups = array(a, "regions");
  require(owners.size() == g.nodes.size(), "owner count");
  Ids peer(g.nodes.size(), UINT32_MAX), part(g.nodes.size(), UINT32_MAX),
      outputs(ports.size(), UINT32_MAX);
  std::set<unsigned> cuts;
  for (auto &v : array(a, "context")) {
    auto &t = arr(v);
    peer[integer(t[side])] = integer(t[1 - side]);
  }
  for (auto &v : array(a, "joints"))
    cuts.insert(integer(arr(v)[side]));
  for (unsigned k = 0; k < groups.size(); k++) {
    auto &o = obj(groups[k]);
    for (auto &v : array(o, key)) {
      unsigned i = integer(v);
      require(i < part.size() && part[i] == UINT32_MAX && owners[i] == "region",
              "overlapping ownership");
      part[i] = k;
    }
    for (auto &v : array(o, "ports")) {
      unsigned i = integer(v);
      require(i < outputs.size() && outputs[i] == UINT32_MAX,
              "overlapping outputs");
      outputs[i] = k;
    }
  }
  // Each read of a cut result needs its own interface, even when the
  // same instruction reads the same result twice.
  std::map<std::pair<unsigned, unsigned>, unsigned> Results;
  for (unsigned K = 0; K < ports.size(); ++K) {
    const auto &P = obj(ports[K]);
    if (P.get("consumers") || P.getString("kind") == "memory-group")
      continue;
    const auto &Src = array(P, key);
    unsigned D = integer(Src[0]), Slot = integer(Src[1]);
    require(cuts.count(D) && Slot < g.nodes[D].results.size() &&
                Results.emplace(std::make_pair(D, Slot), K).second,
            "invalid joint result");
  }
  std::multiset<std::tuple<bool, unsigned, unsigned>> Interfaces;
  for (const auto &Entry : array(object(a, key), "interfaces")) {
    const auto &T = arr(Entry);
    Interfaces.emplace(T[0] == "port", integer(T[1]), integer(T[2]));
  }
  BitVector Used(ports.size());
  auto CheckRead = [&](bool IsPort, unsigned ID, unsigned D, unsigned Slot) {
    auto It = Results.find({D, Slot});
    require(It != Results.end(), "missing joint result");
    auto Use = Interfaces.find({IsPort, ID, It->second});
    require(Use != Interfaces.end(), "missing joint read");
    Interfaces.erase(Use);
    Used.set(It->second);
  };
  using Site = std::tuple<unsigned, unsigned, unsigned, unsigned, std::string>;
  std::multiset<Site> consumed;
  for (unsigned k = 0; k < ports.size(); k++) {
    auto &o = obj(ports[k]);
    auto &src = array(o, key);
    if (o.getString("kind") == "memory-group") {
      require(outputs[k] != UINT32_MAX && !src.empty(), "unowned effect");
      for (const auto &Member : src) {
        unsigned Index = num(obj(Member), "mi");
        require(Index < part.size() && part[Index] == outputs[k] &&
                    g.nodes[Index].event,
                "unconnected effect");
      }
      continue;
    }
    unsigned d = integer(src[0]), slot = integer(src[1]);
    require(d < part.size() && outputs[k] != UINT32_MAX, "unowned output");
    if (auto *consumers = o.getArray("consumers")) {
      unsigned use = integer((*consumers)[side]);
      unsigned Operand =
          num(o, !before && o.get("newOperand") ? "newOperand" : "operand");
      if (g.nodes[use].phi)
        require(num(obj(array(g.mi(use), "operands")[Operand + 1]), "block") ==
                    num(o, "predecessor"),
                "incorrect PHI port");
      StringRef Location =
          !before && o.get("newLocation") ? "newLocation" : "location";
      consumed.emplace(use, Operand, d, slot, str(o, Location));
      if (cuts.count(d))
        CheckRead(true, k, d, slot);
    }
    if (part[d] != UINT32_MAX && (!cuts.count(d) || !o.get("consumers")))
      require(part[d] == outputs[k], "unconnected output");
  }
  for (unsigned i = 0; i < g.nodes.size(); i++) {
    auto &user = g.nodes[i];
    require((owners[i] == "region") == (part[i] != UINT32_MAX) &&
                (owners[i] == "context") == (peer[i] != UINT32_MAX),
            "coverage");
    for (unsigned k = 0; k < user.inputs.size(); k++) {
      auto &r = user.inputs[k];
      if (peer[i] != UINT32_MAX) {
        auto &mate = other.nodes[peer[i]].inputs[k];
        if (peer[r.def] == mate.def && r.slot == mate.slot &&
            !requiresPort(g, i, other, peer[i]))
          continue;
        auto it = consumed.find({i, r.operand, r.def, r.slot, r.location});
        require(it != consumed.end(), "uncertified live-out");
        consumed.erase(it);
      } else if (part[i] != UINT32_MAX && peer[r.def] == UINT32_MAX &&
                 !g.nodes[r.def].constant &&
                 !(g.nodes[r.def].phi && g.nodes[r.def].uncertain)) {
        if (cuts.count(r.def))
          CheckRead(false, i, r.def, r.slot);
        else
          require(part[i] == part[r.def], "edge across regions");
      }
    }
  }
  for (const auto &[Call, Frame] : g.CallFrames)
    if (part[Call] != UINT32_MAX)
      require(part[Frame.first] == part[Call] &&
                  part[Frame.second] == part[Call],
              "split call frame");
  // Check closure independently of the producer worklist, including uses
  // that do not appear in the graph (e.g. undef operands).
  for (const auto &Reg : array(g.facts, "vregs")) {
    const auto &Defs = array(obj(Reg), "defs");
    if (Defs.size() != 1 || owners[integer(arr(Defs[0])[0])] != "unused")
      continue;
    for (const auto &Use : array(obj(Reg), "usesNoDbg"))
      require(owners[integer(arr(Use)[0])] == "unused",
              "live use of unused value");
  }
  require(Interfaces.empty() && Used.count() == Results.size(),
          "unconsumed joint interface");
  require(consumed.empty(), "unnecessary port");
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
  unsigned Budget = num(object(result, "search"), "budget");
  auto plan =
      demands(old, now, std::move(context), array(result, "joints"), Budget);
  require(bytes(summarize(old, now, plan, Budget, true)) == bytes(V(O(result))),
          "region or coverage mismatch");
  checkSide(old, now, result, true);
  checkSide(now, old, result, false);
}

V explain(const V &side, unsigned seed) {
  Graph graph(side);
  auto &nodes = graph.nodes;
  require(seed < nodes.size(), "unknown seed");
  std::vector<Ids> uses(nodes.size());
  for (unsigned i = 0; i < nodes.size(); i++)
    for (auto &r : nodes[i].inputs)
      uses[r.def].push_back(i);
  BitVector live(nodes.size()), affected(nodes.size());
  Ids agenda{seed};
  affected.set(seed);
  for (unsigned k = 0; k < agenda.size(); k++)
    for (auto j : uses[agenda[k]])
      if (!affected[j]) {
        affected.set(j);
        agenda.push_back(j);
      }
  live = affected;
  for (unsigned k = 0; k < agenda.size(); k++)
    for (auto &r : nodes[agenda[k]].inputs)
      if (!live[r.def]) {
        live.set(r.def);
        agenda.push_back(r.def);
      }
  A rows;
  for (unsigned i : live.set_bits()) {
    auto &n = nodes[i];
    A in;
    for (auto &r : n.inputs)
      in.push_back(A{r.operand, r.def, r.slot, r.location});
    rows.push_back(O{{"mi", i},
                     {"op", n.op},
                     {"relation", i == seed     ? "seed"
                                  : affected[i] ? "downstream"
                                                : "prerequisite"},
                     {"effect", n.event},
                     {"inputs", std::move(in)}});
  }
  return O{{"scope", "def-use-diagnostic"},
           {"closure", std::move(rows)},
           {"gaps", std::move(graph.gaps)}};
}
} // namespace mir
