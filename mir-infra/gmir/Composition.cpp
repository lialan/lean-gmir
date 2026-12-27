#include "Binding.h"
namespace mir {
// Cut one closed rewrite out of an arbitrarily longer common straight-line
// context. Both the boundary and alpha-renaming are re-derived on replay.
V splicePlan(A &programs, const O &analysis, const A &regions) {
  if (regions.size() != 1 || array(analysis, "ports").size() != 1)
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
  if (!taken.insert(x).second || !rename.emplace(y, x).second)
    return nullptr;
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
