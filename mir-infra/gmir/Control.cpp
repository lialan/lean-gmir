#include "Control.h"
#include "Projection.h"
#include "llvm/ADT/StringExtras.h"
namespace mir {
namespace {
// A small, explicit CFG contract. Parallel PHIs belong to incoming edges.
// The proof checks the invariant on *every* edge, including backedges.
constexpr unsigned phys = 1u << 20;
struct BlockData {
  A body, copies, phiDefs, literals;
  std::map<unsigned, A> from;
  std::vector<unsigned> targets;
  unsigned cond = UINT32_MAX;
  bool terminal = false;
};
struct Layout {
  const Graph &g;
  std::vector<BlockData> blocks;
  std::map<unsigned, unsigned> id, width;
  std::set<std::string> live;
  std::string bank;
  unsigned reg(const V &operand) const {
    auto *v = obj(operand).get("vreg");
    if (!v || !id.count(integer(*v)))
      return UINT32_MAX;
    return id.at(integer(*v));
  }
  bool build() {
    auto &bbs = array(g.facts, "blocks");
    if (!flag(g.facts, "ssa") || bbs.size() < 2 || bbs.size() > 16 ||
        g.nodes.size() > 120 || !array(obj(bbs[0]), "pred").empty())
      return false;
    blocks.resize(bbs.size());
    for (unsigned b = 0; b < blocks.size(); b++) {
      auto &bb = obj(bbs[b]);
      if (num(bb, "bb") != b || flag(bb, "eh"))
        return false;
      for (auto &v : array(bb, "live")) {
        auto r = str(obj(v), "reg");
        if (bank.empty())
          bank = r.substr(0, 4);
        if ((bank != "SGPR" && bank != "VGPR") || b ||
            str(obj(v), "lanes") != "18446744073709551615" ||
            (r != bank + "0" && r != bank + "1") || !live.insert(r).second)
          return false;
      }
    }
    if (live.empty())
      return false;
    for (auto &v : array(g.facts, "vregs")) {
      auto &o = obj(v);
      auto t = o.getString("llt");
      if (!t || (*t != "s32" && *t != "i32" && *t != "s1" && *t != "i1") ||
          o.getString("class") || o.getString("bank") ||
          !o.getInteger("uniqueMI"))
        return false;
      auto i = num(o, "uniqueMI");
      if (i >= g.nodes.size())
        return false;
      auto &n = g.nodes[i];
      unsigned dst = i;
      if (n.phi) {
        if (n.pos >= 8)
          return false;
        dst = 128 + n.bb * 8 + n.pos;
      }
      if (!width.emplace(dst, t->ends_with("1") ? 1 : 32).second)
        return false;
      id.emplace(num(o, "vreg"), dst);
    }
    width[phys] = width[phys + 1] = 32;
    for (unsigned i = 0; i < g.nodes.size(); i++) {
      auto &mi = g.mi(i);
      auto &n = g.nodes[i];
      auto &block = blocks.at(n.bb);
      auto &a = array(mi, "operands");
      bool end = n.op == "S_ENDPGM", jump = n.op == "G_BR",
           branch = n.op == "G_BRCOND";
      if (a.empty() || num(mi, "flags") || num(mi, "mmoCount") ||
          block.terminal || (block.cond != UINT32_MAX && !jump) ||
          (n.uncertain && !end) ||
          (end && (flag(mi, "load") || flag(mi, "store") || flag(mi, "call") ||
                   flag(mi, "bundlePred") || flag(mi, "bundleSucc"))) ||
          flag(mi, "return") != end || flag(mi, "branch") != (jump || branch) ||
          flag(mi, "terminator") != (end || jump || branch))
        return false;
      for (unsigned k = 0; k < a.size(); k++) {
        auto &o = obj(a[k]);
        if (!o.get("def")) {
          if (num(o, "targetFlags"))
            return false;
          continue;
        }
        bool def = k == 0 && !branch && !end && !jump;
        if (flag(o, "def") != def || flag(o, "readsReg") == def ||
            flag(o, "undef") || flag(o, "implicit") != end || num(o, "sub") ||
            o.get("tiedTo") || flag(o, "debug") || flag(o, "internal") ||
            flag(o, "earlyClobber"))
          return false;
      }
      if (end) {
        if (a.size() != 2 || obj(a[0]).getString("imm") != "0" ||
            obj(a[1]).getString("phys") != bank + "0" || block.body.empty() ||
            integer(arr(block.body.back())[2]) != phys)
          return false;
        block.terminal = true;
        continue;
      }
      if (jump || branch) {
        if (a.size() != (jump ? 1 : 2) || !obj(a.back()).getInteger("block"))
          return false;
        if (branch) {
          block.cond = reg(a[0]);
          if (width[block.cond] != 1)
            return false;
        }
        block.targets.push_back(num(obj(a.back()), "block"));
        block.terminal = jump;
        continue;
      }
      if (a.size() < 2)
        return false;
      auto d = reg(a[0]);
      if (d == UINT32_MAX) {
        if (n.op != "COPY" || a.size() != 2 ||
            obj(a[0]).getString("phys") != bank + "0" ||
            i + 1 >= g.nodes.size() || g.nodes[i + 1].op != "S_ENDPGM" ||
            g.nodes[i + 1].bb != n.bb)
          return false;
        d = phys;
      }
      auto w = width.at(d);
      A args;
      std::string op = n.op;
      if (op == "G_PHI") {
        if (!block.body.empty() || !(a.size() & 1) || w != 32)
          return false;
        // Register enumeration follows first use, which can change when an
        // exit precedes its header. Match definitions in edge transfer order.
        block.phiDefs.push_back(d);
        std::set<unsigned> seen;
        for (unsigned k = 1; k < a.size(); k += 2) {
          unsigned src = reg(a[k]), pred = num(obj(a[k + 1]), "block");
          if (width[src] != w || !seen.insert(pred).second)
            return false;
          block.from[pred].push_back(
              A{i, w, d, "COPY", A{V(A{"read", w, src})}});
        }
        if (seen.size() != array(obj(bbs[n.bb]), "pred").size())
          return false;
        continue;
      }
      if (op == "G_CONSTANT") {
        auto &x = obj(a[1]);
        if (a.size() != 2 || num(x, "kind") != 2 || w != 32 ||
            !x.getString("bits") || num(x, "width") != w)
          return false;
        auto bits = str(x, "bits");
        if (bits.empty() || bits.size() > 8 ||
            !llvm::all_of(bits, [](char c) { return isHexDigit(c); }))
          return false;
        args.push_back(A{"lit", w, bits});
        block.literals.push_back(A{w, d, bits});
      } else if (op == "COPY" && obj(a[1]).getString("phys")) {
        auto r = str(obj(a[1]), "phys");
        if (n.bb || !live.count(r) || a.size() != 2 || w != 32 || d >= phys)
          return false;
        auto src = phys + unsigned(r == bank + "1");
        args.push_back(A{"read", 32, src});
        block.copies.push_back(A{src, d});
      } else {
        bool cmp = op == "G_ICMP";
        if (cmp) {
          op = scalarOp(g, i);
          if (op.empty() || w != 1)
            return false;
        } else if (op == "COPY") {
          if (a.size() != 2 || d != phys)
            return false;
        } else if ((op != "G_ADD" && op != "G_SUB" && op != "G_AND" &&
                    op != "G_XOR" && op != "G_OR") ||
                   a.size() != 3 || w != 32)
          return false;
        for (unsigned k = cmp ? 2 : 1; k < a.size(); k++) {
          auto src = reg(a[k]);
          if (width[src] != 32)
            return false;
          args.push_back(A{"read", 32, src});
        }
      }
      block.body.push_back(A{i, w, d, op, std::move(args)});
    }
    for (unsigned i = 0; i < blocks.size(); i++) {
      auto &b = blocks[i];
      if (!b.terminal)
        return false;
      std::multiset<unsigned> target(b.targets.begin(), b.targets.end());
      for (auto &x : array(obj(bbs[i]), "succ")) {
        auto it = target.find(integer(x));
        if (it == target.end())
          return false;
        target.erase(it);
      }
      if (!target.empty())
        return false;
    }
    return true;
  }
};

A reads(const BlockData &b, unsigned src) {
  auto it = b.from.find(src);
  return it == b.from.end() ? A{} : it->second;
}
A emitEdges(const Layout &l, unsigned i) {
  A edges;
  for (auto t : l.blocks[i].targets)
    edges.push_back(A{t, reads(l.blocks[t], i)});
  return edges;
}
V lit(const V &bits) {
  auto hex = bits.getAsString()->str();
  return A{"lit", 32, std::string(8 - hex.size(), '0') + hex};
}
using Values = std::map<unsigned, V>;
bool lower(Values &env, A &raw, const A &body) {
  for (auto &x : body) {
    auto &mi = arr(x);
    A args;
    for (auto &v : arr(mi[4])) {
      auto &r = arr(v);
      if (r[0] == "lit")
        args.push_back(lit(r[2]));
      else {
        auto src = integer(r[2]);
        if (!env.count(src))
          return false;
        args.push_back(env.at(src));
      }
    }
    unsigned dst = integer(mi[2]);
    if (mi[3] == "COPY" || mi[3] == "G_CONSTANT")
      env.insert_or_assign(dst, args[0]);
    else {
      env.insert_or_assign(dst, A{"n", raw.size(), 0});
      raw.push_back(A{mi[3], A{mi[1]}, std::move(args)});
    }
  }
  return true;
}
} // namespace

// Follow the condition-true and condition-false edges in order, including
// backedges. Two paths to a join must agree in both directions. Keep the
// original block numbers in the binding for execution and strict replay.
static bool matchBlocks(const Layout &Old, const Layout &New,
                        std::vector<unsigned> &Positions, A &Order) {
  unsigned N = Old.blocks.size();
  Positions.assign(N, N);
  std::vector<unsigned> Inverse(N, N);
  std::vector<unsigned> Work{0};
  Positions[0] = Inverse[0] = 0;
  while (!Work.empty()) {
    unsigned I = Work.back();
    Work.pop_back();
    const auto &Left = Old.blocks[I].targets;
    const auto &Right = New.blocks[Positions[I]].targets;
    if (Left.size() != Right.size())
      return false;
    for (auto [L, R] : llvm::zip_equal(Left, Right)) {
      if (L >= N || R >= N)
        return false;
      if (Positions[L] == R)
        continue;
      if (Positions[L] != N || Inverse[R] != N)
        return false;
      Positions[L] = R;
      Inverse[R] = L;
      Work.push_back(L);
    }
  }
  if (is_contained(Inverse, N))
    return false;
  if (!llvm::is_sorted(Inverse))
    for (unsigned I : Inverse)
      Order.push_back(I);
  return true;
}

V controlBinding(const Graph &g, const Graph &h, const O &analysis) {
  Layout x{g}, y{h};
  if (!x.build() || !y.build() || x.live != y.live ||
      x.blocks.size() != y.blocks.size())
    return nullptr;
  std::vector<unsigned> Positions;
  A Order;
  if (!matchBlocks(x, y, Positions, Order))
    return nullptr;
  auto &a = x.blocks[0], &b = y.blocks[0];
  if (a.copies.size() != b.copies.size())
    return nullptr;
  A entry, physical, steps;
  for (unsigned i = 0; i < a.copies.size(); i++) {
    auto &l = arr(a.copies[i]), &r = arr(b.copies[i]);
    if (l[0] != r[0])
      return nullptr;
    entry.push_back(A{32, l[1], r[1]});
    physical.push_back(A{32, l[0], r[0]});
  }
  auto &topology = array(g.cfg, "topology");
  for (unsigned i = 0; i < x.blocks.size(); i++) {
    auto &OldBlock = x.blocks[i], &NewBlock = y.blocks[Positions[i]];
    A ins = i ? entry : physical, outs, carry = i ? entry : A{};
    if (!i)
      outs = entry;
    for (unsigned at = i; at;) {
      const auto &Left = x.blocks[at].phiDefs;
      const auto &Right = y.blocks[Positions[at]].phiDefs;
      if (Left.size() != Right.size())
        return nullptr;
      for (auto [L, R] : llvm::zip_equal(Left, Right)) {
        ins.push_back(A{32, L, R});
        carry.push_back(A{32, L, R});
      }
      auto q = obj(topology[at]).getInteger("idom");
      if (!q || *q < 0 || *q >= x.blocks.size())
        return nullptr;
      at = *q;
    }
    if (OldBlock.cond != UINT32_MAX)
      outs.push_back(A{1, OldBlock.cond, NewBlock.cond});
    if (OldBlock.targets.empty())
      outs.push_back(A{32, phys, phys});
    for (auto Target : OldBlock.targets) {
      auto OldPHIs = reads(x.blocks[Target], i);
      auto NewPHIs = reads(y.blocks[Positions[Target]], Positions[i]);
      if (OldPHIs.size() != NewPHIs.size())
        return nullptr;
      for (unsigned K = 0; K < OldPHIs.size(); K++) {
        auto Source = [&](const A &Copies) {
          return arr(arr(arr(Copies[K])[4])[0])[2];
        };
        A Claim{32, Source(OldPHIs), Source(NewPHIs)};
        if (!is_contained(outs, V(A(Claim))))
          outs.push_back(std::move(Claim));
      }
    }
    if (ins.size() > 4 || outs.empty() || outs.size() > 6)
      return nullptr;
    A widths, raw, roots;
    Values before, after;
    for (auto &v : ins) {
      auto &p = arr(v);
      V ref = A{"in", widths.size(), p[0]};
      widths.push_back(p[0]);
      before.emplace(integer(p[1]), ref);
      after.emplace(integer(p[2]), ref);
    }
    if (i) {
      for (auto &v : a.literals)
        before.emplace(integer(arr(v)[1]), lit(arr(v)[2]));
      for (auto &v : b.literals)
        after.emplace(integer(arr(v)[1]), lit(arr(v)[2]));
    }
    if (!lower(before, raw, OldBlock.body) || !lower(after, raw, NewBlock.body))
      return nullptr;
    for (auto &v : outs) {
      auto &p = arr(v);
      auto old = integer(p[1]), now = integer(p[2]);
      if (!before.count(old) || !after.count(now))
        return nullptr;
      roots.push_back(A{before.at(old), after.at(now)});
    }
    auto dag = Canonical{raw}.dag(widths, roots);
    steps.push_back(O{{"dag", std::move(dag)},
                      {"inputs", std::move(ins)},
                      {"carry", std::move(carry)},
                      {"outputs", std::move(outs)},
                      {"old", A(OldBlock.body)},
                      {"new", A(NewBlock.body)},
                      {"oldEdges", emitEdges(x, i)},
                      {"newEdges", emitEdges(y, Positions[i])},
                      {"oldCondition", OldBlock.cond},
                      {"newCondition", NewBlock.cond}});
  }
  O Binding{
      {"kind", "Control"},          {"profile", "gfx1250-scalar-cfg/v1"},
      {"registerBank", x.bank},     {"direction", "new_refines_old"},
      {"blocks", std::move(steps)}, {"oldConst", A(a.literals)},
      {"newConst", A(b.literals)},  {"coverage", sha(bytes(V(O(analysis))))}};
  if (!Order.empty()) {
    Binding["profile"] = "gfx1250-scalar-cfg/v2";
    Binding["blockOrder"] = std::move(Order);
  }
  return Binding;
}
} // namespace mir
