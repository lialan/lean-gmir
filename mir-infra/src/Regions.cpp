#include "Graph.h"
#include "llvm/ADT/BitVector.h"
#include "llvm/ADT/IntEqClasses.h"
#include "llvm/CodeGen/MachineMemOperand.h"
#include "llvm/CodeGen/TargetOpcodes.h"
namespace mir {
// Observations are consumer anchors only. They never acquire a common value
// number, and both effects or choices still need separate evidence.
static bool isObservation(const Graph &G, unsigned I) {
  const auto &N = G.nodes[I];
  const auto &MI = G.mi(I);
  if ((N.op != "G_STORE" && N.op != "S_SETPC_B64_return") ||
      str(G.facts, "format") == "MachineSnapshot/v1" ||
      flag(MI, "bundlePred") || flag(MI, "bundleSucc") || flag(MI, "debug") ||
      flag(MI, "load") || flag(MI, "call") || flag(MI, "sideEffects") ||
      flag(MI, "branch") || flag(MI, "convergent") ||
      flag(MI, "mayRaiseFPException") || num(MI, "flags"))
    return false;
  const auto &Args = array(MI, "operands");
  bool Store = N.op == "G_STORE";
  if (Args.empty() || flag(MI, "store") != Store ||
      flag(MI, "return") == Store || flag(MI, "terminator") == Store ||
      flag(MI, "barrier") == Store || num(MI, "mmoCount") != unsigned(Store) ||
      array(MI, "memory").size() != unsigned(Store))
    return false;
  for (unsigned K = 0; K < Args.size(); ++K) {
    const auto &Op = obj(Args[K]);
    bool Address = !Store && !K;
    if (!Op.get("def") || flag(Op, "def") || flag(Op, "debug") ||
        flag(Op, "internal") || flag(Op, "earlyClobber") || num(Op, "sub") ||
        Op.get("tiedTo") || flag(Op, "implicit") != (!Store && K) ||
        flag(Op, "undef") != Address || flag(Op, "readsReg") == Address ||
        bool(Op.get("vreg")) != Store || bool(Op.get("phys")) == Store)
      return false;
  }
  if (!Store)
    return StringRef(str(obj(Args.front()), "phys")).starts_with("SGPR") &&
           array(obj(Args.front()), "units").size() == 2;
  const auto &Mem = obj(array(MI, "memory").front());
  return num(MI, "opcode") == TargetOpcode::G_STORE && Args.size() == 2 &&
         N.inputs.size() == 2 &&
         num(Mem, "flags") == MachineMemOperand::MOStore &&
         !num(Mem, "success") && !num(Mem, "failure") && flag(Mem, "precise") &&
         Mem.getString("llt") && Mem.getBoolean("scalable") == false &&
         field(Mem, "object") == nullptr;
}

Context observationPairs(const Graph &G, const Graph &H) {
  auto Events = [](const Graph &Side) {
    std::map<unsigned, Ids> Blocks;
    for (unsigned I = 0; I < Side.nodes.size(); ++I)
      if (Side.nodes[I].event || flag(Side.mi(I), "terminator"))
        Blocks[Side.nodes[I].bb].push_back(I);
    return Blocks;
  };
  auto Right = Events(H);
  Context Result;
  for (const auto &[BB, Left] : Events(G)) {
    const auto &Other = Right[BB];
    if (Left.size() != Other.size() ||
        !std::equal(Left.begin(), Left.end(), Other.begin(),
                    [&](unsigned I, unsigned J) {
                      return G.nodes[I].shape == H.nodes[J].shape;
                    }))
      continue;
    for (unsigned K = 0; K < Left.size(); ++K) {
      unsigned I = Left[K], J = Other[K];
      bool Branch = flag(G.mi(I), "branch") && !G.nodes[I].uncertain &&
                    !H.nodes[J].uncertain;
      if ((Branch || (isObservation(G, I) && isObservation(H, J))) &&
          G.nodes[I].inputs.size() == H.nodes[J].inputs.size() &&
          std::equal(
              G.nodes[I].inputs.begin(), G.nodes[I].inputs.end(),
              H.nodes[J].inputs.begin(), [](const Read &A, const Read &B) {
                return A.operand == B.operand && A.location == B.location;
              }))
        Result.emplace(I, J);
    }
  }
  return Result;
}

// Result indices must agree with LLVM definition ordinals. Physical writes
// and partial definitions need a state interface of their own.
static bool canCut(const Graph &G, unsigned I) {
  const auto &N = G.nodes[I];
  if (N.results.empty() || N.phi || N.constant || N.uncertain || N.event)
    return false;
  for (const auto &Arg : array(G.mi(I), "operands")) {
    const auto &Op = obj(Arg);
    if (Op.get("def") && flag(Op, "def") &&
        (!Op.get("vreg") || num(Op, "sub") || flag(Op, "implicit") ||
         Op.get("tiedTo")))
      return false;
  }
  return true;
}

Plan demands(const Graph &g, const Graph &h, Context pairs, const A &joints) {
  if (!pairs.empty() || !joints.empty()) {
    require(flag(g.facts, "ssa") && flag(h.facts, "ssa"), "non SSA context");
    for (auto key : {"triple", "features", "layout", "cpu"})
      require(field(g.facts, key) == field(h.facts, key),
              "incompatible subtarget");
  }
  Plan p{std::move(pairs), {}, A(joints)};
  const auto Observations =
      p.pairs.empty() ? Context() : observationPairs(g, h);
  std::set<unsigned> taken;
  for (auto [i, j] : p.pairs) {
    require(i < g.nodes.size() && j < h.nodes.size() && taken.insert(j).second,
            "bad correspondence");
    auto &a = g.nodes[i], &b = h.nodes[j];
    require(a.shape == b.shape && a.inputs.size() == b.inputs.size() &&
                ((!a.uncertain && !b.uncertain) ||
                 (Observations.count(i) && Observations.at(i) == j)),
            "context shape");
    for (unsigned k = 0; k < a.inputs.size(); k++) {
      auto &x = a.inputs[k], &y = b.inputs[k];
      if (a.phi) {
        const auto &Left = array(g.mi(i), "operands");
        const auto &Right = array(h.mi(j), "operands");
        require(num(obj(Left[x.operand + 1]), "block") ==
                    num(obj(Right[y.operand + 1]), "block"),
                "PHI predecessor");
      } else {
        require(x.operand == y.operand && x.location == y.location,
                "context read");
      }
      if (auto it = p.pairs.find(x.def);
          it != p.pairs.end() && it->second == y.def && x.slot == y.slot)
        continue;
      p.ports.push_back({x, y, i, j});
    }
  }
  std::set<unsigned> lhs, rhs;
  for (auto &v : joints) {
    auto &a = arr(v);
    require(a.size() == 2, "joint pair");
    auto i = integer(a[0]), j = integer(a[1]);
    require(i < g.nodes.size() && j < h.nodes.size() && lhs.insert(i).second &&
                rhs.insert(j).second && !p.pairs.count(i) && !taken.count(j),
            "conflicting joint");
    auto &x = g.nodes[i], &y = h.nodes[j];
    require(canCut(g, i) && canCut(h, j) && x.results == y.results,
            "invalid joint interface");
    for (unsigned Slot = 0; Slot < x.results.size(); ++Slot)
      p.ports.push_back(
          {{0, i, Slot, ""}, {0, j, Slot, ""}, UINT32_MAX, UINT32_MAX});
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
using Edges = std::vector<std::pair<unsigned, unsigned>>;

// Each side can be acyclic while the two proposed sets of assumptions
// form a cycle together. Check the union after grouping shared producers.
static void checkJointOrder(const Ids &Root, const Edges &Interfaces) {
  struct Region {
    unsigned Pending = 0;
    Ids Users;
  };
  std::map<unsigned, Region> Regions;
  for (auto [Producer, User] : Interfaces) {
    Regions[Root[Producer]].Users.push_back(Root[User]);
    ++Regions[Root[User]].Pending;
  }
  Ids Ready;
  for (const auto &[ID, R] : Regions)
    if (!R.Pending)
      Ready.push_back(ID);
  for (unsigned I = 0; I < Ready.size(); ++I)
    for (unsigned User : Regions.at(Ready[I]).Users)
      if (!--Regions.at(User).Pending)
        Ready.push_back(User);
  require(Ready.size() == Regions.size(), "cyclic joint dependencies");
}
static A groups(unsigned n, unsigned m, const Edges &edges,
                const Edges &Interfaces, const BitVector &live, bool audit) {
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
  checkJointOrder(root, Interfaces);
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
// LLVM decides whether an instruction could be removed if all its results
// were dead. Count actual MRI uses of every result, including uses that did
// not resolve to graph edges. Only peel unmatched leaves and their producers.
static BitVector unusedValues(const Graph &G, unsigned Base,
                              const BitVector &Paired, const BitVector &Live) {
  BitVector Unused(G.nodes.size());
  if (str(G.facts, "format") != "MachineSnapshot/v6" || !flag(G.facts, "ssa"))
    return Unused;

  Ids Uses(G.nodes.size()), Work;
  for (const auto &Reg : array(G.facts, "vregs")) {
    const auto &Defs = array(obj(Reg), "defs");
    if (Defs.size() == 1)
      Uses[integer(arr(Defs[0])[0])] += array(obj(Reg), "usesNoDbg").size();
  }
  for (unsigned I = 0; I < G.nodes.size(); ++I)
    if (!Uses[I])
      Work.push_back(I);
  while (!Work.empty()) {
    unsigned I = Work.back();
    Work.pop_back();
    const auto &N = G.nodes[I];
    const auto &MI = G.mi(I);
    if (Paired[Base + I] || Live[Base + I] || N.constant || N.phi ||
        N.uncertain || N.event || N.defs.empty() || num(MI, "mmoCount") ||
        flag(MI, "terminator") || !flag(MI, "wouldBeTriviallyDead"))
      continue;
    const auto &Args = array(MI, "operands");
    bool Copy = num(MI, "opcode") == TargetOpcode::COPY && Args.size() == 2;
    if (llvm::any_of(Args, [Copy](const V &Arg) {
          const auto &Op = obj(Arg);
          if (!Op.get("def"))
            return false;
          if (flag(Op, "implicit") || num(Op, "sub") || Op.get("tiedTo"))
            return true;
          if (Op.get("vreg"))
            return false;
          return !Copy || num(Op, "operand") != 1 || !Op.get("phys") ||
                 flag(Op, "def") || !flag(Op, "readsReg");
        }))
      continue;
    Unused.set(I);
    // MRI counts virtual uses only. A physical source can reach a write
    // that also defines virtual results. Keep their counts intact.
    for (const auto &Read : N.inputs)
      if (Read.location.empty() && Uses[Read.def] && !--Uses[Read.def])
        Work.push_back(Read.def);
  }
  return Unused;
}
unsigned searchWork(const Graph &g, const Graph &h) {
  uint64_t cost = g.nodes.size() + h.nodes.size();
  for (auto *side : {&g, &h})
    for (auto &node : side->nodes)
      cost += node.inputs.size();
  require(cost <= UINT32_MAX, "graph size");
  return cost;
}
V summarize(const Graph &g, const Graph &h, const Plan &p, unsigned budget,
            bool audit) {
  auto work = searchWork(g, h);
  require(budget <= 2000000 && (work <= budget || p.pairs.empty()),
          "search budget");
  uint64_t keyBytes = 0;
  for (auto *side : {&g, &h})
    for (auto &node : side->nodes)
      keyBytes += node.shape.size();
  O stats{{"nodes", g.nodes.size() + h.nodes.size()},
          {"uses", work - g.nodes.size() - h.nodes.size()},
          {"shapeBytes", keyBytes},
          {"budget", budget},
          {"required", work},
          {"exhausted", work > budget}};
  unsigned n = g.nodes.size(), m = h.nodes.size();
  require(p.ports.size() < 10000000, "port budget");
  BitVector paired(n + m), live(n + m + p.ports.size());
  A pairs, ports, gaps, renames, placement;
  if (work > budget)
    gaps.push_back("search-budget");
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
  A obligations;
  if (field(g.facts, "blocks") != field(h.facts, "blocks"))
    obligations.push_back("control-or-live-in-contract");
  for (auto &v : placement) {
    auto &a = arr(v);
    if (a[2] != "drift")
      obligations.push_back(
          O{{"class", "execution-and-effect-order"}, {"pair", v}});
  }
  for (auto &q : p.ports) {
    if (q.user == UINT32_MAX) {
      ports.push_back(O{{"old", A{q.old.def, q.old.slot}},
                        {"new", A{q.now.def, q.now.slot}},
                        {"kind", "joint"}});
      continue;
    }
    O Output{{"old", A{q.old.def, q.old.slot}},
             {"new", A{q.now.def, q.now.slot}},
             {"consumers", A{q.user, q.mate}},
             {"operand", q.old.operand},
             {"location", q.old.location}};
    if (g.nodes[q.user].phi) {
      Output["newOperand"] = q.now.operand;
      Output["predecessor"] = field(
          obj(array(g.mi(q.user), "operands")[q.old.operand + 1]), "block");
    }
    ports.push_back(std::move(Output));
    if (!q.old.location.empty())
      gaps.push_back("physical-state");
  }
  Edges edges, JointUses;
  auto side = [&](const Graph &graph, unsigned base, bool before) {
    Ids work;
    std::map<std::pair<unsigned, unsigned>, unsigned> Cuts;
    BitVector Used(p.ports.size());
    for (unsigned K = 0; K < p.ports.size(); ++K) {
      const auto &Q = p.ports[K];
      if (Q.user == UINT32_MAX) {
        const auto &R = before ? Q.old : Q.now;
        Cuts.emplace(std::make_pair(R.def, R.slot), K);
      }
    }
    A interfaces, events, dependencies;
    auto Link = [&](unsigned User, const Read &R) {
      unsigned Def = R.def;
      if (auto It = Cuts.find({Def, R.slot});
          It != Cuts.end() && User != n + m + It->second) {
        Used.set(It->second);
        JointUses.emplace_back(n + m + It->second, User);
        interfaces.push_back(A{User >= n + m ? "port" : "node",
                               User >= n + m ? User - n - m : User - base,
                               It->second});
        return;
      }
      auto &Producer = graph.nodes[Def];
      if (paired[base + Def] || Producer.constant || Producer.phi)
        return;
      edges.emplace_back(User, base + Def);
      if (!live[base + Def]) {
        live.set(base + Def);
        work.push_back(Def);
      }
    };
    for (unsigned i = 0; i < p.ports.size(); i++) {
      live.set(n + m + i);
      const auto &q = p.ports[i];
      Link(n + m + i, before ? q.old : q.now);
    }
    while (!work.empty()) {
      auto Def = work.back();
      work.pop_back();
      for (auto &r : graph.nodes[Def].inputs)
        Link(base + Def, r);
    }
    BitVector Unused = unusedValues(graph, base, paired, live);
    A owner;
    for (unsigned i = 0; i < graph.nodes.size(); ++i) {
      auto &node = graph.nodes[i];
      for (auto &read : node.inputs)
        dependencies.push_back(
            A{i, read.operand, read.def, read.slot, read.location});
      if (node.event || flag(graph.mi(i), "terminator") || node.uncertain) {
        events.push_back(A{i, node.bb, node.pos, node.op});
        if (paired[base + i] && node.uncertain && !node.event)
          obligations.push_back(
              A{before ? "old" : "new", i, "undef-return-address", 0,
                str(obj(array(graph.mi(i), "operands").front()), "phys")});
        if (node.event)
          obligations.push_back(
              A{before ? "old" : "new", i, "effect-state-and-order"});
      }
      if (paired[base + i])
        owner.push_back("context");
      else if (live[base + i])
        owner.push_back("region");
      else if (node.constant)
        owner.push_back("constant");
      else if (Unused[i])
        owner.push_back("unused");
      else {
        owner.push_back("gap");
        gaps.push_back(A{before ? "old" : "new", i,
                         node.event ? "unpaired-event" : "unresolved"});
      }
    }
    require(Used.count() == Cuts.size(), "unused joint");
    return O{{"owner", std::move(owner)},
             {"interfaces", std::move(interfaces)},
             {"events", std::move(events)},
             {"dependencies", std::move(dependencies)},
             {"cfg", O(graph.cfg)},
             {"gaps", A(graph.gaps)}};
  };
  auto old = side(g, 0, true), now = side(h, n, false);
  auto regions = groups(n, m, edges, JointUses, live, audit);
  return O{{"scope", "structural-candidates"},
           {"search", std::move(stats)},
           {"joints", A(p.joints)},
           {"obligations", std::move(obligations)},
           {"context", std::move(pairs)},
           {"ports", std::move(ports)},
           {"placement", std::move(placement)},
           {"registerPairs", std::move(renames)},
           {"old", std::move(old)},
           {"new", std::move(now)},
           {"regions", std::move(regions)},
           {"gaps", std::move(gaps)}};
}
} // namespace mir
