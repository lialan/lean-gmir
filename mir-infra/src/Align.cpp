#include "Graph.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringMap.h"
namespace mir {
namespace {
struct Classes {
  bool collide;
  StringMap<unsigned> keys;
  unsigned get(StringRef k) {
    unsigned next = keys.size() + 1;
    return (collide ? keys.try_emplace_with_hash(k, 0, next)
                    : keys.try_emplace(k, next))
        .first->second;
  }
  // Kahn traversal, independent of the order of blocks in the MIR file.
  // A PHI can depend on a later definition without forming a data cycle.
  // Only number it once every incoming value has a class. Cycles stay
  // side-local, as do independent choices.
  Ids number(const Graph &g, StringRef side) {
    unsigned n = g.nodes.size();
    Ids ids(n), pending(n), queue;
    std::vector<Ids> users(n);
    for (unsigned i = 0; i < n; i++) {
      auto &x = g.nodes[i];
      if (!x.uncertain)
        for (auto &r : x.inputs) {
          users[r.def].push_back(i);
          ++pending[i];
        }
      if (!pending[i])
        queue.push_back(i);
    }
    for (unsigned k = 0; k < queue.size(); ++k) {
      auto i = queue[k];
      auto &x = g.nodes[i];
      if (x.uncertain)
        ids[i] = get((side + Twine(i)).str());
      else {
        A args;
        for (const auto &R : x.inputs) {
          unsigned Key = R.operand;
          if (x.phi)
            Key = num(obj(array(g.mi(i), "operands")[Key + 1]), "block");
          args.push_back(A{Key, ids[R.def], R.slot, R.location});
        }
        ids[i] = get(bytes(A{x.shape, std::move(args)}));
      }
      for (auto u : users[i])
        if (!--pending[u])
          queue.push_back(u);
    }
    for (unsigned i = 0; i < n; i++)
      if (!ids[i])
        ids[i] = get((side + Twine(i)).str());
    return ids;
  }
};
bool compatible(const Node &x, const Node &y) {
  if (x.uncertain || y.uncertain || x.shape != y.shape ||
      x.inputs.size() != y.inputs.size() || x.results != y.results)
    return false;
  for (unsigned k = 0; k < x.inputs.size(); k++) {
    auto &u = x.inputs[k], &v = y.inputs[k];
    if ((!x.phi && u.operand != v.operand) || u.location != v.location)
      return false;
  }
  return true;
}
} // namespace
V analyze(const Pair &p, const SearchOptions &options) {
  Graph old(p.old), now(p.now);
  Context context;
  unsigned work = searchWork(old, now);
  bool eligible = flag(old.facts, "ssa") && flag(now.facts, "ssa");
  for (auto key : {"triple", "features", "layout", "cpu"})
    eligible &= field(old.facts, key) == field(now.facts, key);
  if (eligible && work <= options.budget) {
    Classes table{options.collide, {}};
    auto a = table.number(old, "old"), b = table.number(now, "new");
    std::map<unsigned, Ids> left, right;
    for (unsigned i = 0; i < a.size(); ++i)
      left[a[i]].push_back(i);
    for (unsigned j = 0; j < b.size(); ++j)
      right[b[j]].push_back(j);
    std::set<unsigned> used;
    std::vector<std::pair<unsigned, unsigned>> queue;
    for (auto [I, J] : observationPairs(old, now)) {
      context.emplace(I, J);
      used.insert(J);
      queue.emplace_back(I, J);
    }
    auto pair = [&](unsigned i, unsigned j) {
      if (context.count(i) || used.count(j) ||
          !compatible(old.nodes[i], now.nodes[j]))
        return;
      // A literal change belongs inside its consumer. Treating the
      // consumer as context would create a false obligation to relate the
      // two distinct literals in isolation and fragment the real rewrite.
      auto &x = old.nodes[i], &y = now.nodes[j];
      if (!x.phi && !x.defs.empty())
        for (unsigned k = 0; k < x.inputs.size(); k++) {
          auto u = x.inputs[k].def, v = y.inputs[k].def;
          if (old.nodes[u].constant && now.nodes[v].constant && a[u] != b[v])
            return;
        }
      context.emplace(i, j);
      used.insert(j);
      queue.emplace_back(i, j);
    };
    for (auto &[key, is] : left) {
      auto &js = right[key];
      if (is.size() == 1 && js.size() == 1)
        pair(is[0], js[0]);
    }
    // Consumer anchors. Same-shaped arithmetic on unrelated inputs is
    // insufficient. Require a physical/terminal role, a mapped operand or PHI.
    std::map<std::string, Ids> l, r;
    for (unsigned i = 0; i < a.size(); ++i)
      if (!context.count(i))
        l[old.nodes[i].shape].push_back(i);
    for (unsigned j = 0; j < b.size(); ++j)
      if (!used.count(j))
        r[now.nodes[j].shape].push_back(j);
    for (auto &[shape, is] : l) {
      auto &js = r[shape];
      if (is.size() != 1 || js.size() != 1)
        continue;
      unsigned i = is[0], j = js[0];
      auto &x = old.nodes[i], &y = now.nodes[j];
      if (!compatible(x, y) || x.inputs.empty())
        continue;
      bool anchor = x.defs.empty() || x.phi;
      for (unsigned k = 0; k < x.inputs.size(); ++k) {
        auto &u = x.inputs[k], &v = y.inputs[k];
        auto it = context.find(u.def);
        anchor |=
            it != context.end() && it->second == v.def && u.slot == v.slot;
      }
      if (anchor)
        pair(i, j);
    }
    // Synchronize backwards from already aligned consumers. Propose all
    // result slots together. Commit only mutually unique, conflict-free
    // proposals. A repeated computation may remain unpaired (clone/CSE).
    unsigned begin = 0;
    auto synchronize = [&] {
      for (; begin < queue.size();) {
        unsigned end = queue.size();
        std::map<unsigned, std::set<unsigned>> forward, reverse;
        std::set<unsigned> conflict, reverseConflict;
        for (; begin < end; ++begin) {
          auto [i, j] = queue[begin];
          auto &x = old.nodes[i], &y = now.nodes[j];
          for (unsigned k = 0; k < x.inputs.size(); ++k) {
            auto &u = x.inputs[k], &v = y.inputs[k];
            if (u.slot != v.slot) {
              conflict.insert(u.def);
              reverseConflict.insert(v.def);
              continue;
            }
            if (a[u.def] != b[v.def] &&
                !compatible(old.nodes[u.def], now.nodes[v.def]))
              continue;
            forward[u.def].insert(v.def);
            reverse[v.def].insert(u.def);
          }
        }
        for (auto &[i, js] : forward)
          if (js.size() == 1 && !conflict.count(i)) {
            unsigned j = *js.begin();
            if (reverse[j].size() == 1 && !reverseConflict.count(j))
              pair(i, j);
          }
      }
    };
    synchronize();
    // Match repeated consumer chains only when the dataflow orders the
    // occurrences. Each adjacent pair must be connected by a single
    // variable path through the intervening arithmetic. An already
    // matched, non-literal operand anchors each occurrence, and the last
    // pair must be observed by a synchronized consumer. Never zip an
    // unordered set of duplicate expressions by position alone.
    auto chain = [](const Graph &g, unsigned first, unsigned end,
                    unsigned operand) {
      auto at = g.nodes[end].inputs[operand].def;
      while (first < at && at < end) {
        auto &n = g.nodes[at];
        if (n.bb != g.nodes[first].bb || n.phi || n.uncertain ||
            n.defs.size() != 1)
          return false;
        unsigned next = UINT32_MAX;
        for (auto &use : n.inputs) {
          if (g.nodes[use.def].constant)
            continue;
          if (next != UINT32_MAX || use.slot != 0 || use.def >= at)
            return false;
          next = use.def;
        }
        at = next;
      }
      return at == first;
    };
    for (auto &group : l) {
      auto &is = group.second;
      auto &js = r[group.first];
      if (is.size() < 2 || js.size() != is.size() ||
          !context.count(is.back()) || context.at(is.back()) != js.back())
        continue;
      auto valid = [&] {
        for (unsigned idx = 0; idx < is.size(); ++idx) {
          auto i = is[idx], j = js[idx];
          auto &x = old.nodes[i], &y = now.nodes[j];
          if ((context.count(i) ? context.at(i) != j : used.count(j)) ||
              !compatible(x, y) || x.phi || x.inputs.size() != 2 ||
              x.defs.size() != 1 || x.bb != old.nodes[is.front()].bb ||
              y.bb != now.nodes[js.front()].bb)
            return false;
          bool found = false;
          for (unsigned k = 0; k < 2; k++) {
            auto &u = x.inputs[k], &v = y.inputs[k];
            auto anchor = context.find(u.def);
            if (anchor == context.end() || anchor->second != v.def ||
                old.nodes[u.def].constant || u.slot != v.slot ||
                x.inputs[1 - k].slot || y.inputs[1 - k].slot)
              continue;
            if (!idx || (chain(old, is[idx - 1], i, 1 - k) &&
                         chain(now, js[idx - 1], j, 1 - k)))
              found = true;
          }
          if (!found)
            return false;
        }
        return true;
      };
      if (valid())
        for (unsigned k = 0; k < is.size(); k++)
          pair(is[k], js[k]);
    }
    synchronize();
    // A repeated consumer shape may have become unique after the return
    // was aligned. Reconsider remaining pairs once, with a nonliteral
    // operand at the same slot as an anchor. Do not guess between ties.
    // One bounded pass avoids rescanning the whole graph after each pair.
    for (auto &[shape, is] : l) {
      auto &js = r[shape];
      if (is.size() < 2 || is.size() != js.size())
        continue;
      auto remaining = [](const Ids &ids, const auto &mapped) {
        unsigned found = UINT32_MAX;
        for (auto i : ids)
          if (!mapped.count(i)) {
            if (found != UINT32_MAX)
              return UINT32_MAX;
            found = i;
          }
        return found;
      };
      unsigned i = remaining(is, context), j = remaining(js, used);
      if (i == UINT32_MAX || j == UINT32_MAX)
        continue;
      auto &x = old.nodes[i], &y = now.nodes[j];
      if (!compatible(x, y) || x.phi || x.defs.empty())
        continue;
      for (unsigned k = 0; k < x.inputs.size(); ++k) {
        auto &u = x.inputs[k], &v = y.inputs[k];
        auto it = context.find(u.def);
        if (!old.nodes[u.def].constant && it != context.end() &&
            it->second == v.def && u.slot == v.slot) {
          pair(i, j);
          break;
        }
      }
    }
    synchronize();
  }
  auto plan = demands(old, now, std::move(context), options.joints);
  return summarize(old, now, plan, options.budget, false);
}
} // namespace mir
