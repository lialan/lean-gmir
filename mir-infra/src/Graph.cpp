#include "Graph.h"
#include "Diagnostic.h"
#include "llvm/ADT/BitVector.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/GraphTraits.h"
#include "llvm/ADT/IntEqClasses.h"
#include "llvm/ADT/SCCIterator.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/CodeGen/TargetOpcodes.h"
#include "llvm/Support/GenericDomTreeConstruction.h"
#include "llvm/Support/GenericLoopInfoImpl.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/raw_ostream.h"
#include <cstdlib>
#include <fstream>
#include <vector>
using namespace llvm;

struct CFG;
struct Block {
  CFG *Parent = nullptr;
  unsigned ID = 0;
  SmallVector<Block *, 2> Next, Prev;
  CFG *getParent() const { return Parent; }
};
struct CFG {
  std::vector<Block> Storage;
  SmallVector<Block *, 8> Nodes;
  Block &front() { return *Nodes.front(); }
};
namespace llvm {
template <> struct GraphTraits<Block *> {
  using NodeRef = Block *;
  using ChildIteratorType = Block **;
  static unsigned getNumber(NodeRef B) { return B->ID; }
  static NodeRef getEntryNode(NodeRef B) { return B; }
  static ChildIteratorType child_begin(NodeRef B) { return B->Next.begin(); }
  static ChildIteratorType child_end(NodeRef B) { return B->Next.end(); }
};
template <> struct GraphTraits<const Block *> {
  using NodeRef = const Block *;
  static unsigned getNumber(NodeRef B) { return B->ID; }
};
template <> struct GraphTraits<Inverse<Block *>> : GraphTraits<Block *> {
  static ChildIteratorType child_begin(NodeRef B) { return B->Prev.begin(); }
  static ChildIteratorType child_end(NodeRef B) { return B->Prev.end(); }
};
template <> struct GraphTraits<CFG *> : GraphTraits<Block *> {
  using nodes_iterator = Block **;
  static nodes_iterator nodes_begin(CFG *F) { return F->Nodes.begin(); }
  static nodes_iterator nodes_end(CFG *F) { return F->Nodes.end(); }
  static NodeRef getEntryNode(CFG *F) { return &F->front(); }
  static unsigned size(CFG *F) { return F->Nodes.size(); }
  static unsigned getMaxNumber(CFG *F) { return size(F); }
  static unsigned getNumberEpoch(CFG *) { return 0; }
};
} // namespace llvm
namespace mir {
struct NaturalLoop : LoopBase<Block, NaturalLoop> {
  NaturalLoop() = default;
};
Graph::Graph(const V &side) : facts(object(obj(side), "facts")) {
  CFG G;
  auto &blocks = array(facts, "blocks"), &rows = array(facts, "mi");
  require(blocks.size() <= 1000000 && rows.size() <= 1000000, "graph budget");
  G.Storage.resize(blocks.size());
  DenseMap<unsigned, Block *> index;
  for (unsigned i = 0; i < blocks.size(); ++i) {
    auto *b = &G.Storage[i];
    b->Parent = &G;
    b->ID = i;
    require(index.try_emplace(num(obj(blocks[i]), "bb"), b).second,
            "duplicate block");
    G.Nodes.push_back(b);
  }
  auto block = [&](unsigned bb) {
    auto *b = index.lookup(bb);
    require(b, "missing block");
    return b;
  };
  unsigned edges = 0, loops = 0, cycles = 0;
  for (auto &x : blocks) {
    auto &o = obj(x);
    auto *b = block(num(o, "bb"));
    for (auto &y : array(o, "succ")) {
      auto *d = block(integer(y));
      b->Next.push_back(d);
      d->Prev.push_back(b);
      ++edges;
    }
  }
  for (auto &x : blocks) {
    auto &o = obj(x);
    auto *b = block(num(o, "bb"));
    std::multiset<Block *> preds(b->Prev.begin(), b->Prev.end());
    for (auto &y : array(o, "pred")) {
      auto it = preds.find(block(integer(y)));
      require(it != preds.end(), "unexpected predecessor");
      preds.erase(it);
    }
    require(preds.empty(), "missing predecessor");
  }
  if (blocks.empty()) {
    require(rows.empty() && array(facts, "vregs").empty(), "no blocks");
    cfg["blocks"] = 0;
    gaps.push_back("empty-cfg");
    return;
  }
  DomTreeBase<Block> DT;
  DT.recalculate(G);
  PostDomTreeBase<Block> PDT;
  PDT.recalculate(G);
  LoopInfoBase<Block, NaturalLoop> LI;
  LI.analyze(DT);
  auto number = [&](Block *b) { return num(obj(blocks[b->ID]), "bb"); };
  for (auto *loop : LI.getLoopsInPreorder()) {
    SmallVector<Block *> latches;
    loop->getLoopLatches(latches);
    auto ordered = [&](auto collection) {
      Ids list;
      for (auto *v : collection)
        list.push_back(number(v));
      llvm::sort(list);
      A out;
      for (auto id : list)
        out.push_back(id);
      return out;
    };
    naturalLoops.push_back(O{{"header", number(loop->getHeader())},
                             {"depth", loop->getLoopDepth()},
                             {"latches", ordered(latches)},
                             {"blocks", ordered(loop->getBlocks())}});
  }
  BitVector seen(blocks.size());
  for (auto it = scc_begin(&G); !it.isAtEnd(); ++it) {
    cycles += it.hasCycle();
    for (auto *b : *it)
      seen.set(b->ID);
  }
  for (auto *b : G.Nodes) {
    loops += LI.isLoopHeader(b);
    require((DT.getNode(b) != nullptr) == seen.test(b->ID) && PDT.getNode(b),
            "CFG reachability");
  }
  cfg = O{{"blocks", blocks.size()},
          {"edges", edges},
          {"loops", loops},
          {"cyclicSCCs", cycles},
          {"reachable", seen.count()}};
  bool ssa = flag(facts, "ssa");
  if (!ssa)
    gaps.push_back("non-ssa");
  using Site = std::pair<unsigned, unsigned>;
  std::map<unsigned, std::vector<Site>> defs, uses;
  for (auto &v : array(facts, "vregs")) {
    auto &o = obj(v);
    require(RegisterAttrs
                .emplace(num(o, "vreg"), A{field(o, "llt"), field(o, "class"),
                                           field(o, "bank")})
                .second,
            "duplicate register");
  }
  bool HasFrames = facts.getString("format") == "MachineSnapshot/v8" ||
                   facts.getString("format") == "MachineSnapshot/v9";
  unsigned Setup = HasFrames ? num(facts, "callFrameSetup") : UINT32_MAX;
  unsigned Destroy = HasFrames ? num(facts, "callFrameDestroy") : UINT32_MAX;
  unsigned Start = 0, Call = 0, Depth = 0, Calls = 0;
  nodes.resize(rows.size());
  Ids BundleStart(rows.size());
  std::map<unsigned, unsigned> position;
  for (unsigned i = 0; i < rows.size(); ++i) {
    auto &m = mi(i);
    auto &n = nodes[i];
    n.bb = num(m, "bb");
    n.pos = num(m, "pos");
    block(n.bb);
    require(i == num(m, "i") && n.pos == position[n.bb]++, "MI position");
    bool Continues = i && flag(mi(i - 1), "bundleSucc");
    require(flag(m, "bundlePred") == Continues &&
                (!Continues || nodes[i - 1].bb == n.bb) &&
                (!flag(m, "bundleSucc") || i + 1 < rows.size()),
            "broken bundle");
    BundleStart[i] = Continues ? BundleStart[i - 1] : i;
    n.op = str(m, "mnemonic");
    n.constant = n.op == "G_CONSTANT";
    n.phi = flag(m, "phi");
    n.event = flag(m, "load") || flag(m, "store") || flag(m, "sideEffects") ||
              flag(m, "call");
    // A call mask can break physical def-use chains through the stack
    // pointer. Keep a separate relation for a single call in a flat frame.
    unsigned Opcode = num(m, "opcode");
    if (!i || n.bb != nodes[i - 1].bb)
      Depth = 0;
    if (Opcode == Setup && Setup != UINT32_MAX) {
      n.event = true;
      if (!Depth) {
        Start = i;
        Calls = 0;
      } else {
        Calls = 2;
      }
      ++Depth;
    } else if (Opcode == Destroy && Destroy != UINT32_MAX) {
      n.event = true;
      if (Depth && !--Depth && Calls == 1)
        CallFrames.emplace(Call, std::make_pair(Start, i));
    } else if (Depth && flag(m, "call")) {
      Call = i;
      ++Calls;
    }
    // Even output-only assembly needs a relation between the two executions.
    // Never assign equal value numbers from assembly text alone.
    n.event |= Opcode == TargetOpcode::INLINEASM ||
               Opcode == TargetOpcode::INLINEASM_BR;
    n.event |= m.getBoolean("mayRaiseFPException").value_or(false) ||
               m.getBoolean("convergent").value_or(false) || n.op == "G_SDIV" ||
               n.op == "G_UDIV" || n.op == "G_SREM" || n.op == "G_UREM" ||
               n.op == "G_SDIVREM" || n.op == "G_UDIVREM" || n.op == "G_TRAP";
    n.uncertain = n.event || n.op == "G_FREEZE" || n.op == "IMPLICIT_DEF" ||
                  n.op == "G_IMPLICIT_DEF" || flag(m, "bundlePred") ||
                  flag(m, "bundleSucc") || flag(m, "debug");
    // Match an explicit GPU termination as an observation site. Retain
    // its effect and ordering obligation even when its shape is paired.
    if (n.op == "S_ENDPGM" && flag(m, "return") && flag(m, "terminator") &&
        flag(m, "barrier") && !flag(m, "load") && !flag(m, "store") &&
        !flag(m, "call") && !flag(m, "bundlePred") && !flag(m, "bundleSucc") &&
        !flag(m, "debug") && !num(m, "flags") && !num(m, "mmoCount") &&
        !flag(m, "convergent") && !flag(m, "mayRaiseFPException"))
      n.uncertain = false;
    O shape = m;
    for (auto k : {"bb", "pos", "i"})
      shape.erase(k);
    require(shape.getArray("operands"), "operand list");
    auto &ops = *shape.getArray("operands");
    unsigned ordinal = 0;
    for (unsigned k = 0; k < ops.size(); ++k) {
      require(ops[k].getAsObject(), "operand object");
      auto &o = *ops[k].getAsObject();
      require(k == num(o, "operand"), "operand position");
      if (o.get("detail") || o.get("preserved") || o.get("liveOut"))
        n.uncertain = true;
      if (!o.get("def"))
        continue;
      if (flag(o, "def"))
        require(num(o, "defOrdinal") == ordinal++, "definition ordinal");
      if (flag(o, "undef") || flag(o, "internal") || flag(o, "earlyClobber"))
        n.uncertain = true;
      if (o.get("vreg")) {
        unsigned r = num(o, "vreg");
        require(RegisterAttrs.count(r), "unknown vreg");
        o.erase("vreg");
        o["attrs"] = RegisterAttrs.at(r);
        if (flag(o, "def")) {
          defs[r].emplace_back(i, k);
          n.defs.push_back(r);
          n.results.push_back(bytes(RegisterAttrs.at(r)));
        } else if (!flag(o, "debug"))
          uses[r].emplace_back(i, k);
      }
    }
    // A PHI selects by predecessor. Normalize only the matching key and
    // retain both original operand indices for coverage and replay.
    if (ssa && n.phi && !n.uncertain) {
      std::map<unsigned, unsigned> Incoming;
      const auto &Preds = block(n.bb)->Prev;
      if (ops.size() != 1 + 2 * Preds.size() || n.defs.size() != 1 ||
          !flag(obj(ops.front()), "def"))
        n.uncertain = true;
      for (unsigned K = 1; !n.uncertain && K < ops.size(); K += 2) {
        const auto &Value = obj(ops[K]);
        unsigned Pred = num(obj(ops[K + 1]), "block");
        if (!Value.get("attrs") || !flag(Value, "readsReg") ||
            flag(Value, "implicit") || flag(Value, "debug") ||
            Value.get("tiedTo") || !Incoming.emplace(Pred, K).second)
          n.uncertain = true;
      }
      if (!n.uncertain) {
        A Ordered{ops.front()};
        for (const auto &Entry : Incoming)
          for (unsigned K : {Entry.second, Entry.second + 1}) {
            O Arg = obj(ops[K]);
            Arg["operand"] = Ordered.size();
            Ordered.push_back(std::move(Arg));
          }
        ops = std::move(Ordered);
        shape["bb"] = n.bb;
      }
    }
    n.shape = bytes(V(std::move(shape)));
  }
  auto sites = [](const A &a) {
    std::vector<Site> s;
    for (auto &v : a) {
      auto &x = arr(v);
      require(x.size() == 2, "register index");
      s.emplace_back(integer(x[0]), integer(x[1]));
    }
    std::sort(s.begin(), s.end());
    return s;
  };
  for (auto &v : array(facts, "vregs")) {
    auto &o = obj(v);
    auto r = num(o, "vreg");
    require(sites(array(o, "defs")) == defs[r] &&
                sites(array(o, "usesNoDbg")) == uses[r],
            "MRI index mismatch");
    auto &Defs = defs[r];
    if (Defs.size() == 1)
      require(num(o, "uniqueMI") == Defs[0].first, "MRI unique def");
    if (!ssa || Defs.size() <= 1)
      continue;
    // finalizeBundle copies local defs onto the BUNDLE header. Keep the
    // original MRI sites in the snapshot and use the member's result slot.
    auto [Header, Operand] = Defs.front();
    const auto &Summary = obj(array(mi(Header), "operands")[Operand]);
    require(Defs.size() == 2 && nodes[Header].op == "BUNDLE" &&
                num(mi(Header), "opcode") == TargetOpcode::BUNDLE &&
                Header != Defs.back().first &&
                nodes[Defs.back().first].op != "BUNDLE" &&
                BundleStart[Defs.back().first] == Header &&
                flag(Summary, "implicit") && !num(Summary, "sub") &&
                field(o, "uniqueMI") == nullptr,
            "multiple definitions in SSA");
    Defs.erase(Defs.begin());
  }
  std::map<unsigned, std::map<unsigned, Read>> state;
  unsigned reads = 0, phis = 0;
  for (unsigned i = 0; i < nodes.size(); ++i) {
    auto &n = nodes[i];
    auto &ops = array(mi(i), "operands");
    auto &st = state[n.bb];
    Block *use = block(n.bb);
    for (unsigned j = 0; j < ops.size(); j++) {
      auto &o = obj(ops[j]);
      if (!o.get("def") || flag(o, "debug"))
        continue;
      // readsReg excludes values produced within the bundle.
      bool Internal = flag(o, "internal") && !flag(o, "undef") &&
                      !flag(o, "def") && flag(mi(i), "bundlePred");
      if (!flag(o, "readsReg") && !Internal)
        continue;
      if (o.get("phys")) {
        // Local unit reaching writes are diagnostic, not a proof of bit
        // coverage.
        std::set<Site> seenWrites;
        for (auto &u : array(o, "units")) {
          auto p = st.find(integer(u));
          if (Internal)
            require(p != st.end() &&
                        BundleStart[p->second.def] == BundleStart[i],
                    "invalid internal bundle read");
          if (p != st.end() &&
              seenWrites.insert({p->second.def, p->second.slot}).second) {
            n.inputs.push_back(
                {j, p->second.def, p->second.slot, str(o, "phys")});
          }
        }
        continue;
      }
      if (!ssa || !o.get("vreg"))
        continue;
      auto &loc = defs[num(o, "vreg")];
      if (loc.size() != 1 || flag(o, "def")) {
        require(!Internal, "invalid internal bundle read");
        n.uncertain = true;
        gaps.push_back("unresolved-use");
        continue;
      }
      auto [d, k] = loc[0];
      if (Internal)
        require(BundleStart[d] == BundleStart[i] && d < i &&
                    nodes[d].op != "BUNDLE",
                "invalid internal bundle read");
      auto *src = block(nodes[d].bb), *at = use;
      if (n.phi) {
        require(j + 1 < ops.size(), "PHI slot");
        at = block(num(obj(ops[j + 1]), "block"));
        require(is_contained(at->Next, use), "PHI edge");
        ++phis;
      }
      if (seen.test(at->ID) &&
          (!DT.dominates(src, at) ||
           (src == at && !n.phi && nodes[d].pos >= n.pos))) {
        Diagnostic::locateUse(mi(i), j, mi(d), k);
        require(false, "dominance");
      }
      n.inputs.push_back(
          {j, d, num(obj(array(mi(d), "operands")[k]), "defOrdinal"), ""});
      ++reads;
    }
    if (ssa && n.phi && !n.uncertain) {
      auto Predecessor = [&](const Read &R) {
        return num(obj(ops[R.operand + 1]), "block");
      };
      llvm::sort(n.inputs, [&](const Read &L, const Read &R) {
        return Predecessor(L) < Predecessor(R);
      });
    }
    // Summary defs must not clobber the incoming physical units before
    // the members have read them. Record each actual write in program order.
    if (n.op == "BUNDLE" && flag(mi(i), "bundleSucc"))
      continue;
    for (auto &x : ops) {
      auto &o = obj(x);
      if (o.get("preserved"))
        st.clear();
      if (o.get("phys") && flag(o, "def"))
        for (auto &u : array(o, "units"))
          st[integer(u)] = {0, i, num(o, "defOrdinal"), str(o, "phys")};
    }
    if (n.uncertain)
      gaps.push_back(O{{"node", i}, {"kind", n.event ? "effect" : "opaque"}});
  }
  A topology;
  for (auto &v : blocks) {
    auto bb = num(obj(v), "bb");
    Block *b = block(bb);
    auto parent = [&](auto &tree) -> V {
      auto *d = tree.getNode(b);
      auto *idom = d ? d->getIDom() : nullptr;
      return idom && idom->getBlock()
                 ? V(num(obj(blocks[idom->getBlock()->ID]), "bb"))
                 : V(nullptr);
    };
    topology.push_back(O{{"bb", bb},
                         {"reachable", bool(seen.test(b->ID))},
                         {"idom", parent(DT)},
                         {"ipdom", parent(PDT)},
                         {"depth", LI.getLoopDepth(b)},
                         {"succ", field(obj(v), "succ")}});
  }
  cfg["topology"] = std::move(topology);
  cfg["virtualReads"] = reads;
  cfg["phiReads"] = phis;
}
// Read-only export for a single frozen endpoint. No pair, target model,
// matching policy or proof environment is required.
V Graph::flow() const {
  A instructions, dependencies;
  for (unsigned i = 0; i < nodes.size(); i++) {
    auto &n = nodes[i];
    auto &ops = array(mi(i), "operands");
    A defs;
    for (auto &operand : ops) {
      auto &o = obj(operand);
      if (o.getBoolean("def").value_or(false))
        defs.push_back(operand);
    }
    instructions.push_back(O{{"mi", i},
                             {"bb", n.bb},
                             {"pos", n.pos},
                             {"opcode", n.op},
                             {"outputs", std::move(defs)},
                             {"event", n.event},
                             {"opaque", n.uncertain},
                             {"phi", n.phi},
                             {"terminator", flag(mi(i), "terminator")}});
    for (auto &r : n.inputs) {
      O edge{{"consumer", i},
             {"operand", r.operand},
             {"producer", r.def},
             {"slot", r.slot}};
      if (!r.location.empty())
        edge["physical"] = r.location;
      else if (n.phi)
        edge["predecessor"] = num(obj(ops[r.operand + 1]), "block");
      dependencies.push_back(std::move(edge));
    }
  }
  return O{{"format", "FlowGraph/v1"},
           {"snapshot", sha(bytes(V(O(facts))))},
           {"ssa", field(facts, "ssa")},
           {"cfg", O(cfg)},
           {"naturalLoops", A(naturalLoops)},
           {"instructions", std::move(instructions)},
           {"dependencies", std::move(dependencies)},
           {"gaps", A(gaps)}};
}
} // namespace mir
