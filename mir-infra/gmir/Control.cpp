#include "Control.h"
#include "Projection.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/IR/InstrTypes.h"
namespace mir {
static V lit(const V &Width, const V &Bits) {
  auto Hex = Bits.getAsString()->str();
  return A{"lit", Width,
           std::string((integer(Width) + 3) / 4 - Hex.size(), '0') + Hex};
}

namespace {
// A small, explicit CFG contract. Parallel PHIs belong to incoming edges.
// The proof checks the invariant on *every* edge, including backedges.
constexpr unsigned phys = 1u << 20;
struct BlockData {
  A body, copies, phiDefs, literals;
  A Observations;
  std::map<unsigned, A> from;
  std::map<std::string, unsigned> Writebacks;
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
  std::set<unsigned> Writes;
  unsigned reg(const V &operand) const {
    auto *v = obj(operand).get("vreg");
    if (!v || !id.count(integer(*v)))
      return UINT32_MAX;
    return id.at(integer(*v));
  }
  bool build(bool FP) {
    auto &bbs = array(g.facts, "blocks");
    if (!flag(g.facts, "ssa") || bbs.size() < 2 || bbs.size() > 512 ||
        g.nodes.size() > 4096 || !array(obj(bbs[0]), "pred").empty())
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
    // Keep ordinary definitions aligned across a folded conversion.
    // Casts occupy a disjoint range, including when both sides have casts.
    std::vector<unsigned> Locations;
    unsigned Next = 0;
    for (auto [I, N] : enumerate(g.nodes))
      Locations.push_back(
          FP && (N.op == "G_FPEXT" || N.op == "G_FPTRUNC") ? 4096 + I : Next++);
    std::map<unsigned, StringRef> Formats;
    for (auto &v : array(g.facts, "vregs")) {
      auto &o = obj(v);
      auto t = o.getString("llt");
      bool Float = FP && t &&
                   (*t == "f16" || *t == "bf16" || *t == "f32" || *t == "f64");
      if (!t ||
          (!Float && *t != "s32" && *t != "i32" && *t != "s1" && *t != "i1") ||
          o.getString("class") || o.getString("bank") ||
          !o.getInteger("uniqueMI"))
        return false;
      auto i = num(o, "uniqueMI");
      if (i >= g.nodes.size())
        return false;
      // Each instruction defines at most one virtual register. Pair PHIs
      // explicitly across snapshots, just like ordinary definitions.
      i = Locations[i];
      if (Float)
        Formats.emplace(i, *t);
      if (!width.emplace(i, integerShape(*t).Width).second)
        return false;
      id.emplace(num(o, "vreg"), i);
    }
    width[phys] = width[phys + 1] = 32;
    for (unsigned i = 0; i < g.nodes.size(); i++) {
      auto &mi = g.mi(i);
      auto &n = g.nodes[i];
      auto &block = blocks.at(n.bb);
      auto &a = array(mi, "operands");
      bool end = n.op == "S_ENDPGM", jump = n.op == "G_BR",
           branch = n.op == "G_BRCOND";
      bool Division = !FP && isDivision(n.op);
      bool Arithmetic =
          !FP &&
          (n.op == "G_ADD" || n.op == "G_SUB" || n.op == "G_MUL" ||
           n.op == "G_SHL" || n.op == "G_LSHR" || n.op == "G_ASHR" || Division);
      if (a.empty() || (!Arithmetic && num(mi, "flags")) ||
          num(mi, "mmoCount") || block.terminal ||
          (block.cond != UINT32_MAX && !jump) ||
          (n.uncertain && !end && !Division) ||
          (Division && (flag(mi, "sideEffects") || flag(mi, "convergent") ||
                        flag(mi, "mayRaiseFPException") || flag(mi, "debug") ||
                        flag(mi, "barrier"))) ||
          ((end || Division) &&
           (flag(mi, "load") || flag(mi, "store") || flag(mi, "call") ||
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
      if (!FP && !block.Writebacks.empty() && !end &&
          (n.op != "COPY" || !obj(a[0]).getString("phys")))
        return false;
      if (end && !FP) {
        if (obj(a[0]).getString("imm") != "0" || a.size() < 2 ||
            a.size() != block.Writebacks.size() + 1)
          return false;
        // Match every implicit use to a distinct final write. The register
        // identity determines the observation, independently of copy order.
        for (unsigned K = 1; K < a.size(); ++K) {
          auto Name = obj(a[K]).getString("phys");
          if (!Name)
            return false;
          auto It = block.Writebacks.find(Name->str());
          if (It == block.Writebacks.end())
            return false;
          block.Observations.push_back(A{32, It->second});
          block.Writebacks.erase(It);
        }
        block.terminal = true;
        continue;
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
        if (n.op != "COPY" || a.size() != 2 || !obj(a[0]).getString("phys"))
          return false;
        auto Name = str(obj(a[0]), "phys");
        StringRef Number(Name);
        unsigned Index;
        if (!Number.consume_front(bank) || Number.getAsInteger(10, Index) ||
            Index >= 32 || Name != bank + std::to_string(Index))
          return false;
        d = phys + Index;
        if (!FP && (block.Writebacks.size() >= 6 ||
                    !block.Writebacks.emplace(Name, d).second))
          return false;
        width[d] = 32;
        Writes.insert(d);
      }
      auto w = width.at(d);
      A args;
      std::string op = n.op;
      if (op == "G_PHI") {
        if (!block.body.empty() || !(a.size() & 1) || (!FP && w != 32) ||
            block.phiDefs.size() >= 8)
          return false;
        // Register enumeration follows first use, which can change when an
        // exit precedes its header. Match definitions in edge transfer order.
        block.phiDefs.push_back(d);
        std::set<unsigned> seen;
        for (unsigned k = 1; k < a.size(); k += 2) {
          unsigned src = reg(a[k]), pred = num(obj(a[k + 1]), "block");
          if (pred >= blocks.size() || width[src] != w ||
              !seen.insert(pred).second)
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
        if (a.size() != 2 || num(x, "kind") != 2 || (w != 32 && w != 1) ||
            !x.getString("bits") || num(x, "width") != w)
          return false;
        auto bits = str(x, "bits");
        if (bits.empty() || bits.size() > (w + 3) / 4 ||
            (w == 1 && bits != "0" && bits != "1") ||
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
      } else if (FP && (op == "G_TRUNC" || op == "G_ZEXT" || op == "G_FPEXT" ||
                        op == "G_FPTRUNC")) {
        unsigned Src = reg(a[1]);
        bool Cast = op == "G_FPEXT" || op == "G_FPTRUNC";
        bool Ext = op == "G_FPEXT" || op == "G_ZEXT";
        if (a.size() != 2 || !width.count(Src) ||
            (Ext ? width.at(Src) >= w : width.at(Src) <= w) ||
            (Cast && (!Formats.count(Src) || !Formats.count(d))))
          return false;
        args.push_back(A{"read", width.at(Src), Src});
        if (Cast) {
          block.body.push_back(
              A{i, w, d, op, std::move(args), Formats.at(Ext ? Src : d)});
          continue;
        }
      } else {
        bool FCmp = FP && op == "G_FCMP";
        bool Compare = op == "G_ICMP" || FCmp;
        if (Compare) {
          op = scalarOp(g, i);
          if (op.empty() || w != 1)
            return false;
        } else if (op == "COPY") {
          if (a.size() != 2 || (FP && d < phys))
            return false;
        } else if (Arithmetic) {
          op = scalarOp(g, i);
          if (op.empty() || a.size() != 3 || w != 32)
            return false;
        } else if ((op != "G_ADD" && op != "G_SUB" && op != "G_AND" &&
                    op != "G_XOR" && op != "G_OR") ||
                   a.size() != 3 || (w != 32 && !(op == "G_XOR" && w == 1)))
          return false;
        for (unsigned K = Compare ? 2 : 1; K < a.size(); ++K) {
          auto Src = reg(a[K]);
          unsigned InputWidth = Compare ? 32 : w;
          if (width[Src] != InputWidth || (FCmp && Formats[Src] != "f32"))
            return false;
          args.push_back(A{"read", InputWidth, Src});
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
using Values = std::map<unsigned, V>;
} // namespace

static bool lower(Values &Env, A &Raw, const A &Body, DivisionGuards &Guards,
                  bool Old) {
  for (auto &X : Body) {
    auto &MI = arr(X);
    A Args;
    for (auto &V : arr(MI[4])) {
      auto &R = arr(V);
      if (R[0] == "lit")
        Args.push_back(lit(R[1], R[2]));
      else {
        auto Src = integer(R[2]);
        if (!Env.count(Src))
          return false;
        Args.push_back(Env.at(Src));
      }
    }
    auto Op = *MI[3].getAsString();
    if (isDivision(Op.split('!').first))
      Guards.record(Raw, Old, Op, integer(MI[1]), Args);
    unsigned Dst = integer(MI[2]);
    if (MI[3] == "COPY" || MI[3] == "G_CONSTANT")
      Env.insert_or_assign(Dst, Args[0]);
    else
      Env.insert_or_assign(Dst, appendScalar(Raw, Op, A{MI[1]}, Args));
  }
  return true;
}

// Prefer the original destination labels for a reversed pair of jumps with
// complementary comparisons. This only proposes a correspondence. The block
// theorem must prove the complement and check the actual PHIs on both edges.
static bool shouldFlip(const Layout &Old, const Layout &New, unsigned I,
                       unsigned J) {
  const auto &L = Old.blocks[I], &R = New.blocks[J];
  if (L.targets.size() != 2 || L.targets[0] != R.targets[1] ||
      L.targets[1] != R.targets[0])
    return false;
  const auto &A = Old.g.nodes[L.cond], &B = New.g.nodes[R.cond];
  if (A.op == "G_XOR" || B.op == "G_XOR")
    return A.op != B.op;
  if (A.op != "G_ICMP" || B.op != "G_ICMP")
    return false;
  auto Predicate = [](const Layout &Side, unsigned Cond) {
    return static_cast<CmpInst::Predicate>(
        num(obj(array(Side.g.mi(Cond), "operands")[1]), "predicate"));
  };
  auto Pred = Predicate(Old, L.cond);
  return CmpInst::isIntPredicate(Pred) &&
         CmpInst::getInversePredicate(Pred) == Predicate(New, R.cond);
}

// Follow corresponding edges in order, including
// backedges. Two paths to a join must agree in both directions. Keep the
// original block numbers in the binding for execution and strict replay.
static bool matchBlocks(const Layout &Old, const Layout &New,
                        std::vector<unsigned> &Positions, A &Order,
                        std::set<unsigned> &Flips) {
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
    bool Flip = shouldFlip(Old, New, I, Positions[I]);
    if (Flip)
      Flips.insert(I);
    for (auto [K, L] : enumerate(Left)) {
      unsigned R = Right[Flip ? 1 - K : K];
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

namespace {
struct BlockInterface {
  A Inputs, Outputs;
  // The new i1 value is the complement of the old one. Only a branch with
  // exchanged destinations can use such a pair.
  A FlipInputs, FlipOutputs;
  Ids PHIOrder;
};
} // namespace

// For each virtual register collect the blocks that read it. A PHI reads
// its operands at the end of the predecessor, before the parallel copies.
using Readers = std::map<unsigned, std::set<unsigned>>;
static Readers collectReaders(const Layout &Side, bool Conditions = true) {
  Readers Uses;
  auto Collect = [&](unsigned I, const A &Body) {
    for (const auto &Inst : Body)
      for (const auto &Operand : arr(arr(Inst)[4])) {
        const auto &Arg = arr(Operand);
        if (Arg[0] == "read")
          Uses[integer(Arg[2])].insert(I);
      }
  };
  for (unsigned I = 0; I < Side.blocks.size(); ++I) {
    const auto &Block = Side.blocks[I];
    Collect(I, Block.body);
    if (Conditions && Block.cond != UINT32_MAX)
      Uses[Block.cond].insert(I);
    for (const auto &[Pred, Copies] : Block.from)
      Collect(Pred, Copies);
  }
  return Uses;
}

// Entry constants and physical copies already have separate invariants.
static Ids liveResults(const BlockData &Block, unsigned I, Readers &Uses) {
  Ids Results;
  for (const auto &Inst : Block.body) {
    const auto &Op = arr(Inst);
    unsigned Reg = integer(Op[2]);
    bool EntryCopy = Op[3] == "COPY" && integer(arr(arr(Op[4])[0])[2]) >= phys;
    if (Reg >= phys || (!I && (EntryCopy || Op[3] == "G_CONSTANT")))
      continue;
    Uses[Reg].erase(I);
    if (!Uses[Reg].empty())
      Results.push_back(Reg);
  }
  return Results;
}

static unsigned phiSource(const V &Copy) {
  return integer(arr(arr(arr(Copy)[4])[0])[2]);
}

// A preheader or a diamond arm can distinguish PHIs by the entry values
// they read. Only propose a permutation for a bijection. Keep the captured
// transfers in their original order for the kernel check on every edge.
static Ids matchPHIs(const Layout &Old, const Layout &New, const Ids &Positions,
                     unsigned I) {
  const auto &Left = Old.blocks[I], &Right = New.blocks[Positions[I]];
  Ids Order;
  for (unsigned K = 0; K < Left.phiDefs.size(); ++K)
    Order.push_back(K);
  if (Order.size() < 2)
    return Order;
  auto Incoming = [](const BlockData &Entry, const A &Copies) {
    std::map<std::string, unsigned> Index;
    for (auto [K, Copy] : enumerate(Copies)) {
      unsigned Src = phiSource(Copy);
      std::string Key;
      for (const auto &Read : Entry.copies)
        if (integer(arr(Read)[1]) == Src)
          Key = bytes(arr(Read)[0]);
      for (const auto &Lit : Entry.literals)
        if (integer(arr(Lit)[1]) == Src)
          Key = bytes(arr(Lit)[2]);
      if (Key.empty() || !Index.emplace(Key, K).second)
        return decltype(Index){};
    }
    return Index;
  };
  for (const auto &[Pred, Copies] : Left.from) {
    auto It = Right.from.find(Positions[Pred]);
    if (It == Right.from.end())
      continue;
    auto Sources = Incoming(Old.blocks.front(), Copies);
    if (Sources.size() != Order.size())
      continue;
    auto Targets = Incoming(New.blocks.front(), It->second);
    if (!llvm::all_of(Sources, [&](const auto &Item) {
          return Targets.count(Item.first);
        }))
      continue;
    for (const auto &[Key, K] : Sources)
      Order[K] = Targets.at(Key);
    break;
  }
  return Order;
}

// Every use of the pair after its block is the condition of a branch with
// exchanged destinations. Such a branch needs the complement and not equality.
// For another use propose equality, which Lean then accepts or rejects.
static bool isComplement(const Layout &Old, const Layout &New,
                         const Ids &Positions, const std::set<unsigned> &Flips,
                         const Readers &OldData, const Readers &NewData,
                         unsigned I, unsigned L, unsigned R) {
  auto OnlyIn = [](const Readers &Data, unsigned Reg, unsigned Block) {
    auto It = Data.find(Reg);
    return It == Data.end() ||
           llvm::all_of(It->second, [&](unsigned B) { return B == Block; });
  };
  if (!OnlyIn(OldData, L, I) || !OnlyIn(NewData, R, Positions[I]))
    return false;
  bool Used = false;
  for (unsigned B = 0; B < Positions.size(); ++B) {
    unsigned Left = Old.blocks[B].cond, Right = New.blocks[Positions[B]].cond;
    if (B == I || (Left != L && Right != R))
      continue;
    if (Left != L || Right != R || !Flips.count(B))
      return false;
    Used = true;
  }
  return Used;
}

// Pair escaping definitions in producer order. The union of the two live
// ranges determines where a pair is needed, including paths around loops.
// This is a proposal only. Lean checks the assignment at the definition and
// the frame condition on every edge to a block that requires the pair.
static bool buildInterfaces(const Layout &Old, const Layout &New,
                            const Ids &Positions,
                            const std::set<unsigned> &Flips,
                            std::vector<BlockInterface> &Interfaces) {
  auto Left = collectReaders(Old);
  auto Right = collectReaders(New);
  auto OldData = collectReaders(Old, /*Conditions=*/false);
  auto NewData = collectReaders(New, /*Conditions=*/false);
  Ids Inverse(Positions.size());
  for (unsigned I = 0; I < Positions.size(); ++I)
    Inverse[Positions[I]] = I;
  const auto &Blocks = array(Old.g.facts, "blocks");
  for (unsigned I = 0; I < Positions.size(); ++I) {
    unsigned J = Positions[I];
    const auto &Before = Old.blocks[I];
    const auto &After = New.blocks[J];
    auto Carry = [&](unsigned L, unsigned R, bool PHI) {
      unsigned Width = Old.width.at(L);
      if (Width != New.width.at(R))
        return false;
      A Pair{Width, L, R};
      bool Flip = !PHI && isComplement(Old, New, Positions, Flips, OldData,
                                       NewData, I, L, R);
      if (PHI)
        Interfaces[I].Inputs.push_back(A(Pair));
      else if (Flip)
        Interfaces[I].FlipOutputs.push_back(A(Pair));
      else
        Interfaces[I].Outputs.push_back(A(Pair));
      Ids Work(Left[L].begin(), Left[L].end());
      for (unsigned B : Right[R])
        Work.push_back(Inverse[B]);
      std::set<unsigned> Seen{I};
      while (!Work.empty()) {
        unsigned B = Work.back();
        Work.pop_back();
        if (!Seen.insert(B).second)
          continue;
        auto &Inputs = Flip ? Interfaces[B].FlipInputs : Interfaces[B].Inputs;
        if (!B || Inputs.size() >= 16)
          return false;
        Inputs.push_back(A(Pair));
        for (const auto &Pred : array(obj(Blocks[B]), "pred"))
          Work.push_back(integer(Pred));
      }
      return true;
    };
    if (Before.phiDefs.size() != After.phiDefs.size())
      return false;
    auto &Order = Interfaces[I].PHIOrder;
    Order = matchPHIs(Old, New, Positions, I);
    for (auto [K, J] : enumerate(Order))
      if (!Carry(integer(Before.phiDefs[K]), integer(After.phiDefs[J]), true))
        return false;
    auto ADefs = liveResults(Before, I, Left);
    auto BDefs = liveResults(After, J, Right);
    if (ADefs.size() != BDefs.size())
      return false;
    for (auto [L, R] : llvm::zip_equal(ADefs, BDefs))
      if (!Carry(L, R, false))
        return false;
  }
  return true;
}

static V bindFPControl(const Layout &Old, const Layout &New) {
  if (Old.Writes != New.Writes || Old.Writes.empty() || Old.blocks.size() > 64)
    return nullptr;
  A Entry, Effects, Observations;
  std::string Exit;
  for (const auto &Name : Old.live)
    Entry.push_back(A{Name, unsigned(Name == Old.bank + "1")});
  for (unsigned Loc : Old.Writes) {
    if (!Exit.empty())
      Exit += ",";
    Exit += Old.bank + std::to_string(Loc - phys);
    Observations.push_back(A{32, Loc});
  }
  for (const auto *Side : {&Old, &New}) {
    A Blocks;
    for (auto [I, Block] : enumerate(Side->blocks))
      Blocks.push_back(O{{"insts", A(Block.body)},
                         {"edges", emitEdges(*Side, I)},
                         {"condition", Block.cond}});
    Effects.push_back(std::move(Blocks));
  }
  return O{{"kind", "Choice"},
           {"profile", "amdgpu-fp-cfg/v1"},
           {"environment", "ieee-preserve"},
           {"entry", std::move(Entry)},
           {"exit", Exit},
           {"observations", std::move(Observations)},
           {"effects", std::move(Effects)},
           {"regions", A{}}};
}

V controlBinding(const Graph &Old, const Graph &New, const O &Analysis,
                 bool FP) {
  Layout Before{Old}, After{New};
  if (!Before.build(FP) || !After.build(FP) || Before.live != After.live ||
      Before.blocks.size() != After.blocks.size())
    return nullptr;
  if (FP)
    return bindFPControl(Before, After);
  std::vector<unsigned> Positions;
  A Order;
  std::set<unsigned> Flips;
  if (!matchBlocks(Before, After, Positions, Order, Flips))
    return nullptr;
  auto &OldEntry = Before.blocks[0], &NewEntry = After.blocks[0];
  if (OldEntry.copies.size() != NewEntry.copies.size())
    return nullptr;
  A entry, physical, steps;
  for (unsigned I = 0; I < OldEntry.copies.size(); ++I) {
    auto &Left = arr(OldEntry.copies[I]), &Right = arr(NewEntry.copies[I]);
    if (Left[0] != Right[0])
      return nullptr;
    entry.push_back(A{32, Left[1], Right[1]});
    physical.push_back(A{32, Left[0], Right[0]});
  }
  std::vector<BlockInterface> Interfaces(Positions.size());
  if (!buildInterfaces(Before, After, Positions, Flips, Interfaces))
    return nullptr;
  for (unsigned I = 0; I < Before.blocks.size(); ++I) {
    auto &OldBlock = Before.blocks[I], &NewBlock = After.blocks[Positions[I]];
    A Inputs = I ? entry : physical, Outputs;
    if (!I)
      Outputs = entry;
    for (const auto &Pair : Interfaces[I].Inputs)
      Inputs.push_back(Pair);
    for (const auto &Pair : Interfaces[I].Outputs)
      Outputs.push_back(Pair);
    if (OldBlock.cond != UINT32_MAX && !Flips.count(I)) {
      A Condition{1, OldBlock.cond, NewBlock.cond};
      if (!is_contained(Outputs, V(A(Condition))))
        Outputs.push_back(std::move(Condition));
    }
    if (OldBlock.Observations != NewBlock.Observations)
      return nullptr;
    for (const auto &Item : OldBlock.Observations)
      Outputs.push_back(A{32, arr(Item)[1], arr(Item)[1]});
    for (auto Target : OldBlock.targets) {
      auto OldPHIs = reads(Before.blocks[Target], I);
      auto NewPHIs = reads(After.blocks[Positions[Target]], Positions[I]);
      const auto &Order = Interfaces[Target].PHIOrder;
      if (OldPHIs.size() != Order.size() || NewPHIs.size() != Order.size())
        return nullptr;
      for (auto [K, J] : enumerate(Order)) {
        A Claim{32, phiSource(OldPHIs[K]), phiSource(NewPHIs[J])};
        if (!is_contained(Outputs, V(A(Claim))))
          Outputs.push_back(std::move(Claim));
      }
    }
    // Keep a complementary condition separate from any ordinary live-out
    // of the same register, after all edge transfers. A complement that comes
    // from an earlier block needs no statement in this block.
    auto &Complements = Interfaces[I].FlipOutputs;
    if (Flips.count(I)) {
      V Condition = A{1, OldBlock.cond, NewBlock.cond};
      if (is_contained(Interfaces[I].FlipInputs, Condition)) {
        // A local statement has at least one output.
        if (Outputs.empty() && !Inputs.empty())
          Outputs.push_back(Inputs[0]);
      } else if (!is_contained(Complements, Condition))
        Complements.push_back(std::move(Condition));
    }
    for (const auto &Pair : Complements)
      Outputs.push_back(Pair);
    if (Inputs.size() > 16 || Outputs.empty() || Outputs.size() > 6)
      return nullptr;
    A widths, raw, roots;
    Values before, after;
    for (const auto &Input : Inputs) {
      const auto &Pair = arr(Input);
      V Ref = A{"in", widths.size(), Pair[0]};
      widths.push_back(Pair[0]);
      before.emplace(integer(Pair[1]), Ref);
      after.emplace(integer(Pair[2]), Ref);
    }
    if (I) {
      for (auto &Literal : OldEntry.literals)
        before.emplace(integer(arr(Literal)[1]),
                       lit(arr(Literal)[0], arr(Literal)[2]));
      for (auto &Literal : NewEntry.literals)
        after.emplace(integer(arr(Literal)[1]),
                      lit(arr(Literal)[0], arr(Literal)[2]));
    }
    DivisionGuards Guards;
    if (!lower(before, raw, OldBlock.body, Guards, true) ||
        !lower(after, raw, NewBlock.body, Guards, false))
      return nullptr;
    for (const auto &Output : Outputs) {
      const auto &Pair = arr(Output);
      auto L = integer(Pair[1]), R = integer(Pair[2]);
      if (!before.count(L) || !after.count(R))
        return nullptr;
      roots.push_back(A{before.at(L), after.at(R)});
    }
    bool Guarded =
        !Guards.Conditions[0].empty() || !Guards.Conditions[1].empty();
    auto Build = [&](bool Reverse) {
      if (!Guarded)
        return Canonical{raw}.dag(widths, roots);
      A Source, Target;
      for (const auto &Pair : roots) {
        Source.push_back(arr(Pair)[Reverse]);
        Target.push_back(arr(Pair)[!Reverse]);
      }
      // Complement the current source before requiring its trap conditions.
      for (unsigned K = Source.size() - Complements.size(); K < Source.size();
           ++K)
        Source[K] =
            appendScalar(raw, "G_XOR", A{1}, A{Source[K], A{"lit", 1, "1"}});
      auto Checked = Guards.roots(raw, Source, Target, Reverse);
      return Canonical{raw}.dag(widths, Checked);
    };
    auto DAG = Build(false);
    steps.push_back(O{{"dag", std::move(DAG)},
                      {"inputs", std::move(Inputs)},
                      {"outputs", std::move(Outputs)},
                      {"old", A(OldBlock.body)},
                      {"new", A(NewBlock.body)},
                      {"oldEdges", emitEdges(Before, I)},
                      {"newEdges", emitEdges(After, Positions[I])},
                      {"oldCondition", OldBlock.cond},
                      {"newCondition", NewBlock.cond}});
    if (OldBlock.targets.empty())
      (*steps.back().getAsObject())["observations"] = A(OldBlock.Observations);
    if (Guarded)
      (*steps.back().getAsObject())["reverseDag"] = Build(true);
    if (!Complements.empty())
      (*steps.back().getAsObject())["flip"] = true;
    if (Complements.size() > 1)
      (*steps.back().getAsObject())["flipOutputs"] = Complements.size();
    if (!Interfaces[I].FlipInputs.empty())
      (*steps.back().getAsObject())["flipInputs"] =
          std::move(Interfaces[I].FlipInputs);
  }
  O Binding{{"kind", "Control"},
            {"profile", "gfx1250-scalar-cfg/v5"},
            {"registerBank", Before.bank},
            {"direction", "new_refines_old"},
            {"blocks", std::move(steps)},
            {"oldConst", A(OldEntry.literals)},
            {"newConst", A(NewEntry.literals)},
            {"coverage", sha(bytes(V(O(Analysis))))}};
  if (!Order.empty())
    Binding["blockOrder"] = std::move(Order);
  return Binding;
}
} // namespace mir
