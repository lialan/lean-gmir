#include "Binding.h"
namespace mir {
// Cut one closed rewrite out of an arbitrarily longer common straight-line
// context. Both the boundary and alpha-renaming are re-derived on replay.
V splicePlan(A &programs, const O &analysis, const A &regions) {
  auto &ports = array(analysis, "ports");
  if (regions.empty() || regions.size() != ports.size() || ports.size() > 512)
    return nullptr;
  for (const auto &Port : ports)
    if (obj(Port).getString("kind") == "memory-group")
      return nullptr;
  auto &record = obj(regions[0]);
  if (!record.get("dag"))
    return nullptr;
  auto &port = obj(array(analysis, "ports")[0]);
  auto &l = array(obj(programs[0]), "insts");
  auto &r = array(obj(programs[1]), "insts");
  auto x = integer(array(port, "old")[0]), y = integer(array(port, "new")[0]);
  if (x >= l.size() || y >= r.size())
    return nullptr;
  unsigned w = integer(arr(l[x])[1]);
  if (w != integer(arr(r[y])[1]))
    return nullptr;
  constexpr unsigned physical = 1 << 20;
  std::map<unsigned, unsigned> rename;
  std::set<unsigned> taken;
  for (auto &v : array(analysis, "context")) {
    auto &a = arr(v);
    auto i = integer(a[0]), j = integer(a[1]);
    if (i >= l.size() || j >= r.size())
      continue;
    if (integer(arr(l[i])[2]) >= physical || integer(arr(r[j])[2]) >= physical)
      continue;
    if (!taken.insert(i).second || !rename.emplace(j, i).second)
      return nullptr;
  }
  for (auto &v : ports) {
    auto &o = obj(v);
    auto a = integer(array(o, "old")[0]), b = integer(array(o, "new")[0]);
    if (a >= l.size() || b >= r.size() || integer(array(o, "old")[1]) ||
        integer(array(o, "new")[1]) || arr(l[a])[1] != arr(r[b])[1] ||
        !taken.insert(a).second || !rename.emplace(b, a).second)
      return nullptr;
  }
  // Unpaired definitions get fresh numbers, never a name already used by
  // the other program. The LLVM snapshots and all their MI IDs are intact.
  A renamed = r;
  for (unsigned j = 0; j < r.size(); ++j) {
    auto &inst = *renamed[j].getAsArray();
    if (integer(inst[2]) < physical) {
      auto it = rename.emplace(j, l.size() + j).first;
      inst[2] = it->second;
    }
    for (auto &v : *inst[4].getAsArray()) {
      auto &op = *v.getAsArray();
      if (op[0] == "read" && integer(op[2]) < physical) {
        auto it = rename.find(integer(op[2]));
        if (it == rename.end())
          return nullptr;
        op[2] = it->second;
      }
    }
  }
  auto same = [&](unsigned i, unsigned j) {
    auto &a = arr(l[i]), &b = arr(renamed[j]);
    return a.size() == b.size() &&
           std::equal(a.begin() + 1, a.end(), b.begin() + 1);
  };
  if (regions.size() > 1) {
    // Partition both actual instruction streams into alternating common
    // segments and closed single-output cuts. Only aligned context is
    // copied. Dead writes remain in each region's frame check.
    unsigned i = 0, j = 0;
    A cuts, kills, carry[2];
    std::set<unsigned> killed;
    std::map<unsigned, std::pair<unsigned, unsigned>> constants[2];
    for (unsigned k = 0; k < regions.size(); ++k) {
      auto &rec = obj(regions[k]);
      auto &member = object(rec, "members");
      auto &ids = array(member, "ports");
      if (!rec.getObject("dag") || ids.size() != 1 || integer(ids[0]) != k ||
          array(object(rec, "dag"), "nodes").size() > 64)
        return nullptr;
      auto &port = obj(ports[k]);
      auto u = integer(array(port, "old")[0]),
           v = integer(array(port, "new")[0]);
      while (i < u && j < v && same(i, j) && arr(l[i])[3] != "G_CONSTANT") {
        ++i;
        ++j;
      }
      if (i > u || j > v)
        return nullptr;
      auto &widths = array(object(rec, "dag"), "inputs");
      Ids names(widths.size(), UINT32_MAX);
      for (auto &entry : array(rec, "interface")) {
        auto &arg = arr(entry);
        unsigned side = integer(arg[0]), src = integer(arg[1]),
                 slot = integer(arg[2]);
        if (src >= (side ? j : i) || slot >= names.size())
          return nullptr;
        auto &def = arr((side ? renamed : l)[src]);
        unsigned loc = integer(def[2]);
        if (def[1] != widths[slot] ||
            (names[slot] != UINT32_MAX && names[slot] != loc))
          return nullptr;
        names[slot] = loc;
      }
      A inputs;
      for (unsigned z = 0; z < names.size(); z++) {
        if (names[z] == UINT32_MAX)
          return nullptr;
        inputs.push_back(A{widths[z], names[z], names[z]});
      }
      for (unsigned side : {0u, 1u}) {
        auto &stream = side ? renamed : l;
        unsigned lo = side ? j : i, hi = side ? v : u;
        if (hi - lo > 127)
          return nullptr;
        for (auto &id : array(member, side ? "new" : "old"))
          if (integer(id) < lo || integer(id) > hi)
            return nullptr;
        for (unsigned t = lo; t <= hi; t++) {
          auto &mi = arr(stream[t]);
          unsigned dst = integer(mi[2]);
          if (dst >= physical)
            return nullptr;
          if (t != hi)
            killed.insert(dst);
          if (mi[3] == "G_CONSTANT")
            constants[side][dst] = {k, t};
          for (auto &arg : arr(mi[4])) {
            auto &a = arr(arg);
            if (a[0] != "read")
              continue;
            auto it = constants[side].find(integer(a[2]));
            if (it == constants[side].end() || it->second.first == k)
              continue;
            // Values carried across cuts must be established by a checked
            // earlier fragment. A later producer needs a new relation.
            if (it->second.first != 0 && it->second.first != UINT32_MAX)
              return nullptr;
            if (it->second.first == 0) {
              auto &c = arr(stream[it->second.second]);
              carry[side].push_back(A{c[1], c[2], arr(arr(c[4])[0])[2]});
              it->second.first = UINT32_MAX;
            }
          }
        }
      }
      cuts.push_back(O{{"old", A{i, u + 1}},
                       {"new", A{j, v + 1}},
                       {"output", A{arr(l[u])[1], u, u}},
                       {"inputs", std::move(inputs)},
                       {"dag", field(rec, "dag")}});
      i = u + 1;
      j = v + 1;
    }
    while (i < l.size() && j < renamed.size() && same(i, j)) {
      ++i;
      ++j;
    }
    if (i != l.size() || j != renamed.size())
      return nullptr;
    for (auto d : killed)
      kills.push_back(d);
    (*programs[1].getAsObject())["insts"] = std::move(renamed);
    return O{{"segments", std::move(cuts)},
             {"kill", std::move(kills)},
             {"oldConstants", std::move(carry[0])},
             {"newConstants", std::move(carry[1])}};
  }
  unsigned start = 0, endL = l.size(), endR = r.size();
  while (start < std::min(x, y) && same(start, start))
    ++start;
  while (endL > x + 1 && endR > y + 1 && same(endL - 1, endR - 1)) {
    --endL;
    --endR;
  }
  if (start == 0 && endL == l.size() && endR == r.size())
    return nullptr;
  // Include every inline literal needed by the local expression.
  for (auto *list : {&l, &r}) {
    unsigned end = list == &l ? endL : endR;
    for (unsigned k = end; k > start; --k)
      for (auto &v : arr(arr((*list)[k - 1])[4])) {
        auto &a = arr(v);
        if (a[0] == "read" && integer(a[2]) < start &&
            arr((*list)[integer(a[2])])[3] == "G_CONSTANT")
          start = integer(a[2]);
      }
  }
  auto &widths = array(object(record, "dag"), "inputs");
  Ids sources(widths.size(), UINT32_MAX);
  for (auto &v : array(record, "interface")) {
    auto &a = arr(v);
    unsigned s = integer(a[0]), i = integer(a[1]), slot = integer(a[2]);
    if (i >= start || slot >= sources.size())
      return nullptr;
    auto &def = arr((s ? renamed : l)[i]);
    if (def[1] != widths[slot])
      return nullptr;
    auto &src = sources[slot];
    if (src != UINT32_MAX && src != integer(def[2]))
      return nullptr;
    src = integer(def[2]);
  }
  A ins;
  for (unsigned i = 0; i < sources.size(); i++) {
    if (sources[i] == UINT32_MAX)
      return nullptr;
    ins.push_back(A{widths[i], sources[i], sources[i]});
  }
  std::set<unsigned> kills;
  for (unsigned side = 0; side < 2; side++) {
    auto &insts = side ? renamed : l;
    for (unsigned i = start; i < (side ? endR : endL); i++) {
      auto dst = integer(arr(insts[i])[2]);
      if (dst >= physical)
        return nullptr;
      kills.insert(dst);
    }
  }
  A mask;
  for (auto i : kills)
    mask.push_back(i);
  (*programs[1].getAsObject())["insts"] = std::move(renamed);
  return O{{"dag", field(record, "dag")}, {"inputs", std::move(ins)},
           {"output", A{w, x, x}},        {"prefix", start},
           {"suffix", l.size() - endL},   {"kill", std::move(mask)}};
}
} // namespace mir
