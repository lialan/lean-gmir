#include "Infra.h"
namespace mir {
// Stable coordinates: visit common indices first, drop tails in descending
// order.
static void walk(A &edits, A &path, const V *a, const V *b) {
  if (a && b && *a == *b)
    return;
  auto visit = [&](V key, const V *x, const V *y) {
    path.push_back(std::move(key));
    walk(edits, path, x, y);
    path.pop_back();
  };
  if (a && b && a->getAsObject() && b->getAsObject()) {
    std::set<std::string> keys;
    for (auto &p : obj(*a))
      keys.insert(StringRef(p.first).str());
    for (auto &p : obj(*b))
      keys.insert(StringRef(p.first).str());
    for (auto &k : keys)
      visit(k, obj(*a).get(k), obj(*b).get(k));
  } else if (a && b && a->getAsArray() && b->getAsArray()) {
    auto &x = arr(*a), &y = arr(*b);
    for (unsigned i = 0; i < std::min(x.size(), y.size()); i++)
      visit(i, &x[i], &y[i]);
    for (unsigned i = x.size(); i > y.size(); i--)
      visit(i - 1, &x[i - 1], nullptr);
    for (unsigned i = x.size(); i < y.size(); i++)
      visit(i, nullptr, &y[i]);
  } else {
    O edit{{"path", A(path)}, {"op", !a ? "insert" : !b ? "drop" : "replace"}};
    if (a)
      edit["old"] = *a;
    if (b)
      edit["new"] = *b;
    edits.push_back(std::move(edit));
  }
}
V delta(const V &a, const V &b) {
  A edits, path;
  walk(edits, path, &a, &b);
  return O{{"format", "MachineDiff/v1"},
           {"before", sha(bytes(a))},
           {"after", sha(bytes(b))},
           {"edits", std::move(edits)}};
}
V applyDelta(const V &a, const V &deltaDoc) {
  const O &d = obj(deltaDoc);
  require(str(d, "format") == "MachineDiff/v1" &&
              str(d, "before") == sha(bytes(a)),
          "old digest");
  V result = a;
  for (auto &v : array(d, "edits")) {
    auto &e = obj(v);
    auto &path = array(e, "path");
    require(!path.empty(), "empty path");
    V *at = &result;
    for (unsigned i = 0; i + 1 < path.size(); i++) {
      if (auto k = path[i].getAsString()) {
        require(at->getAsObject() && at->getAsObject()->get(*k),
                "missing parent");
        at = at->getAsObject()->get(*k);
      } else {
        auto idx = integer(path[i]);
        require(idx < arr(*at).size(), "index");
        at = &(*at->getAsArray())[idx];
      }
    }
    auto key = path.back();
    auto op = str(e, "op");
    if (auto k = key.getAsString()) {
      auto *o = at->getAsObject();
      require(o, "key on non-object");
      if (op == "insert")
        require(!o->get(*k), "overwrite");
      else
        require(field(*o, *k) == field(e, "old"), "unexpected old value");
      if (op == "drop")
        o->erase(*k);
      else
        (*o)[k->str()] = field(e, "new");
    } else {
      auto i = integer(key);
      auto *x = at->getAsArray();
      require(x, "index on non-array");
      if (op == "insert") {
        require(i == x->size(), "non-tail insert");
        x->push_back(field(e, "new"));
      } else {
        require(i < x->size() && (*x)[i] == field(e, "old"),
                "unexpected array value");
        if (op == "drop") {
          require(i + 1 == x->size(), "non-tail drop");
          x->pop_back();
        } else
          (*x)[i] = field(e, "new");
      }
    }
  }
  require(str(d, "after") == sha(bytes(result)), "reconstruction digest");
  require(bytes(delta(a, result)) == bytes(deltaDoc), "noncanonical delta");
  return result;
}
} // namespace mir
