#include "Diagnostic.h"
#include "Infra.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/STLFunctionalExtras.h"
namespace mir {
// Use the same stable coordinates for edit generation and for locating the
// first mismatch in a rejected subtree. Drop array tails in descending order.
static void
walk(A &Path, const V *Old, const V *New,
     function_ref<void(const A &, const V *, const V *)> Difference) {
  if (Old && New && *Old == *New)
    return;
  auto Visit = [&](V Key, const V *Left, const V *Right) {
    Path.push_back(std::move(Key));
    walk(Path, Left, Right, Difference);
    Path.pop_back();
  };
  if (Old && New && Old->getAsObject() && New->getAsObject()) {
    std::set<std::string> Keys;
    for (const auto &Entry : obj(*Old))
      Keys.insert(StringRef(Entry.first).str());
    for (const auto &Entry : obj(*New))
      Keys.insert(StringRef(Entry.first).str());
    for (const auto &Key : Keys)
      Visit(Key, obj(*Old).get(Key), obj(*New).get(Key));
  } else if (Old && New && Old->getAsArray() && New->getAsArray()) {
    const A &Left = arr(*Old), &Right = arr(*New);
    for (size_t I = 0; I < std::min(Left.size(), Right.size()); ++I)
      Visit(I, &Left[I], &Right[I]);
    for (size_t I = Left.size(); I > Right.size(); --I)
      Visit(I - 1, &Left[I - 1], nullptr);
    for (size_t I = Left.size(); I < Right.size(); ++I)
      Visit(I, nullptr, &Right[I]);
  } else {
    Difference(Path, Old, New);
  }
}

static A collectEdits(const V &Old, const V &New) {
  A Edits, Path;
  walk(Path, &Old, &New, [&](const A &Location, const V *Left, const V *Right) {
    O Edit{{"path", A(Location)},
           {"op", !Left    ? "insert"
                  : !Right ? "drop"
                           : "replace"}};
    if (Left)
      Edit["old"] = *Left;
    if (Right)
      Edit["new"] = *Right;
    Edits.push_back(std::move(Edit));
  });
  return Edits;
}

void requireEqual(const V &Expected, const V &Actual, StringRef Reason) {
  A Path;
  walk(Path, &Expected, &Actual,
       [&](const A &Location, const V *Left, const V *Right) {
         Diagnostic::locateValue(Location, Left, Right);
         require(false, Reason);
       });
}

V delta(const V &a, const V &b) {
  return O{{"format", "MachineDiff/v1"},
           {"before", sha(bytes(a))},
           {"after", sha(bytes(b))},
           {"edits", collectEdits(a, b)}};
}
V applyDelta(const V &a, const V &deltaDoc) {
  require(deltaDoc.getAsObject(), "expected delta object");
  const O &Doc = *deltaDoc.getAsObject();
  require(str(Doc, "format") == "MachineDiff/v1", "unknown delta format");
  Diagnostic::checkDigest(str(Doc, "before"), sha(bytes(a)), "old digest");
  const A &Edits = array(Doc, "edits");
  auto After = str(Doc, "after");
  require(Doc.size() == 4, "unexpected delta field");
  V result = a;
  for (const auto &[Index, Edit] : llvm::enumerate(Edits)) {
    Diagnostic::locateEdit(Index, Edit);
    require(Edit.getAsObject(), "expected edit object");
    const O &Operation = *Edit.getAsObject();
    const A &Path = array(Operation, "path");
    require(!Path.empty(), "empty path");
    V *Parent = &result;
    for (unsigned I = 0; I + 1 < Path.size(); ++I) {
      if (auto Name = Path[I].getAsString()) {
        auto *Object = Parent->getAsObject();
        Parent = Object ? Object->get(*Name) : nullptr;
        require(Parent, "missing parent");
      } else {
        auto Slot = integer(Path[I]);
        auto *Array = Parent->getAsArray();
        require(Array, "index on non-array");
        require(Slot < Array->size(), "parent index out of range");
        Parent = &(*Array)[Slot];
      }
    }
    const V &Key = Path.back();
    auto Op = str(Operation, "op");
    require(Op == "insert" || Op == "drop" || Op == "replace",
            "invalid edit operation");
    if (auto Name = Key.getAsString()) {
      auto *Object = Parent->getAsObject();
      require(Object, "key on non-object");
      if (Op == "insert")
        require(!Object->get(*Name), "overwrite");
      else
        requireEqual(field(Operation, "old"), field(*Object, *Name),
                     "unexpected old value");
      if (Op == "drop")
        Object->erase(*Name);
      else
        (*Object)[Name->str()] = field(Operation, "new");
    } else {
      auto I = integer(Key);
      auto *Array = Parent->getAsArray();
      require(Array, "index on non-array");
      if (Op == "insert") {
        require(I == Array->size(), "non-tail insert");
        Array->push_back(field(Operation, "new"));
      } else {
        require(I < Array->size(), "array index out of range");
        requireEqual(field(Operation, "old"), (*Array)[I],
                     "unexpected array value");
        if (Op == "drop") {
          require(I + 1 == Array->size(), "non-tail drop");
          Array->pop_back();
        } else {
          (*Array)[I] = field(Operation, "new");
        }
      }
    }
  }
  Diagnostic::clearEdit();
  Diagnostic::checkDigest(After, sha(bytes(result)), "reconstruction digest");
  // The header and both digests have already been checked. Compare canonical
  // edit bytes to retain exact JSON number spellings and locate the first gap.
  auto Canonical = collectEdits(a, result);
  for (const auto &[Index, Edit] : llvm::enumerate(Edits)) {
    if (Index < Canonical.size() && bytes(Canonical[Index]) == bytes(Edit))
      continue;
    Diagnostic::locateEdit(Index, Edit);
    require(false, "noncanonical delta");
  }
  require(Edits.size() == Canonical.size(), "incomplete delta");
  return result;
}
} // namespace mir
