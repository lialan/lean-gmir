#include "Diagnostic.h"
#include "Infra.h"
#include "llvm/ADT/ArrayRef.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/STLFunctionalExtras.h"
#include <algorithm>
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

// Application requires the parent of each edit. For an old digest failure
// only inspect paths that still exist, without applying any edits.
template <typename ValueT>
static ValueT *lookup(ValueT &Root, ArrayRef<V> Path, bool Required) {
  auto *Value = &Root;
  for (const auto &Key : Path) {
    if (auto Name = Key.getAsString()) {
      auto *Object = Value->getAsObject();
      Value = Object ? Object->get(*Name) : nullptr;
      if (!Value) {
        require(!Required, "missing parent");
        return nullptr;
      }
      continue;
    }
    uint64_t Slot =
        Required ? integer(Key) : Key.getAsUINT64().value_or(UINT64_MAX);
    auto *Array = Value->getAsArray();
    if (!Array || Slot >= Array->size()) {
      require(!Required,
              Array ? "parent index out of range" : "index on non-array");
      return nullptr;
    }
    Value = &(*Array)[Slot];
  }
  return Value;
}

void Diagnostic::checkDigest(StringRef Expected, const V &Endpoint,
                             const A *Edits, bool Rebuilt) {
  auto Actual = sha(bytes(Endpoint));
  if (Expected == Actual)
    return;
  StringRef Reason = Rebuilt ? "reconstruction digest" : "old digest";
  require(Current, Reason);
  auto &Record = Current->Fields;
  Record["expectedDigest"] = Expected.str();
  Record["actualDigest"] = Actual;
  if (!Rebuilt) {
    // Only a replace or drop records the old value. A different digest
    // alone cannot identify changes outside those edits.
    require(Current->OldMIR && Edits, Reason);
    for (const auto &[Index, Edit] : llvm::enumerate(*Edits)) {
      const auto *Op = Edit.getAsObject();
      if (!Op ||
          (Op->getString("op") != "replace" && Op->getString("op") != "drop"))
        continue;
      const auto *Path = Op->getArray("path");
      const auto *Old = Op->get("old");
      if (!Path || Path->empty() || !Old)
        continue;
      if (const auto *Value = lookup(Endpoint, *Path, /*Required=*/false)) {
        locateEdit(Index, Edit);
        requireEqual(*Old, *Value, Reason);
        clearEdit();
      }
    }
    require(false, Reason);
  }
  // Only check-mir has an independent endpoint. Consult it after a failed
  // reconstruction, and only attribute differences if its digest agrees.
  auto File = Record.getString("newFile");
  require(Edits && File, Reason);
  auto New = loadMIRFile(*File, "new");
  auto Digest = sha(bytes(New));
  if (Digest != Expected) {
    Record["newDigest"] = Digest;
    require(false, Reason);
  }
  A Path;
  walk(Path, &New, &Endpoint,
       [&](const A &Location, const V *Want, const V *Got) {
         locateValue(Location, Want, Got);
         if (Want && Want->getAsString())
           Current->locateFileValue(
               New, "new", Location, *Want->getAsString(),
               Record.getInteger("valueOffset").value_or(0));
         // An omitted edit has no index. For repeated writes use the last one.
         for (size_t I = Edits->size(); I > 0; --I) {
           const V &Edit = (*Edits)[I - 1];
           const A &Key = array(obj(Edit), "path");
           if (Key.size() <= Location.size() &&
               std::equal(Key.begin(), Key.end(), Location.begin())) {
             if (Key != Location)
               Record["valuePath"] = A(Location);
             locateEdit(I - 1, Edit);
             break;
           }
         }
         require(false, Reason);
       });
  require(false, Reason);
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
  Diagnostic::checkDigest(str(Doc, "before"), a, Doc.getArray("edits"),
                          /*Rebuilt=*/false);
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
    V *Parent =
        lookup(result, ArrayRef<V>(Path).drop_back(), /*Required=*/true);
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
  Diagnostic::checkDigest(After, result, &Edits, /*Rebuilt=*/true);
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
