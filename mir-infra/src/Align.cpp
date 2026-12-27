#include "Graph.h"
#include "llvm/ADT/StringMap.h"
namespace mir {
namespace {
struct Classes {
  StringMap<unsigned> keys;
  unsigned get(StringRef key) {
    return keys.try_emplace(key, keys.size() + 1).first->second;
  }
  Ids number(const Graph &g, StringRef side) {
    Ids ids(g.nodes.size());
    for (unsigned i = 0; i < ids.size(); ++i) {
      auto &n = g.nodes[i];
      if (n.uncertain || n.phi || n.op == "G_FREEZE" ||
          n.op == "IMPLICIT_DEF" || n.op == "G_IMPLICIT_DEF") {
        ids[i] = get((side + Twine(i)).str());
        continue;
      }
      A args;
      for (const auto &r : n.inputs) {
        if (ids[r.def])
          args.push_back(A{r.operand, ids[r.def], r.slot, r.location});
        else
          args.push_back(A{side.str(), r.def, r.slot});
      }
      ids[i] = get(bytes(A{n.shape, std::move(args)}));
    }
    return ids;
  }
};
} // namespace
V analyze(const Pair &p) {
  Graph old(p.old), now(p.now);
  Context context;
  if (flag(old.facts, "ssa") && flag(now.facts, "ssa") &&
      str(old.facts, "triple") == str(now.facts, "triple")) {
    Classes table;
    auto a = table.number(old, "old"), b = table.number(now, "new");
    std::map<unsigned, Ids> left, right;
    for (unsigned i = 0; i < a.size(); ++i)
      left[a[i]].push_back(i);
    for (unsigned j = 0; j < b.size(); ++j)
      right[b[j]].push_back(j);
    std::set<unsigned> used;
    auto pair = [&](unsigned i, unsigned j) {
      context.emplace(i, j);
      used.insert(j);
    };
    for (auto &[k, rows] : left) {
      auto &rs = right[k];
      if (rows.size() == 1 && rs.size() == 1)
        pair(rows[0], rs[0]);
    }
    // Match consumers with compatible read roles first. Every unresolved read
    // becomes an explicit obligation, never an assumed identity.
    std::map<std::string, Ids> l, r;
    for (unsigned i = 0; i < a.size(); ++i)
      if (!context.count(i))
        l[old.nodes[i].shape].push_back(i);
    for (unsigned i = 0; i < b.size(); ++i)
      if (!used.count(i))
        r[now.nodes[i].shape].push_back(i);
    for (auto &[shape, rows] : l) {
      auto &rs = r[shape];
      if (rows.size() != 1 || rs.size() != 1)
        continue;
      auto i = rows[0], j = rs[0];
      auto &x = old.nodes[i], &y = now.nodes[j];
      if (x.inputs.size() != y.inputs.size() || x.uncertain || y.uncertain)
        continue;
      if (x.inputs.empty() && !x.phi)
        continue;
      bool valid = true;
      for (unsigned k = 0; k < x.inputs.size(); ++k) {
        auto &u = x.inputs[k], &v = y.inputs[k];
        valid &= u.operand == v.operand && u.location == v.location;
      }
      if (valid)
        pair(i, j);
    }
  }
  auto plan = demands(old, now, std::move(context));
  return summarize(old, now, plan, false);
}
} // namespace mir
