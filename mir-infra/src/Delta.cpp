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

void Diagnostic::checkIndex(bool Valid, size_t PathIndex, size_t ArraySize,
                            StringRef Reason) {
  if (Valid)
    return;
  if (Current) {
    Current->Fields["pathIndex"] = PathIndex;
    Current->Fields["arraySize"] = ArraySize;
  }
  require(false, Reason);
}

// Application requires the parent of each edit. When diagnosing an old
// digest, remember the first absent key or slot without applying edits.
template <typename ValueT>
static ValueT *lookup(ValueT &Root, ArrayRef<V> Path,
                      ArrayRef<V> *Missing = nullptr) {
  auto *Value = &Root;
  for (const auto &[Index, Key] : llvm::enumerate(Path)) {
    if (auto Name = Key.getAsString()) {
      auto *Object = Value->getAsObject();
      Value = Object ? Object->get(*Name) : nullptr;
      require(Missing || Value, "missing parent");
      if (!Object)
        return nullptr;
    } else {
      uint64_t Slot =
          Missing ? Key.getAsUINT64().value_or(UINT64_MAX) : integer(Key);
      auto *Array = Value->getAsArray();
      require(Missing || Array, "index on non-array");
      if (!Array || Slot > UINT32_MAX)
        return nullptr;
      if (!Missing)
        Diagnostic::checkIndex(Slot < Array->size(), Index, Array->size(),
                               "parent index out of range");
      Value = Slot < Array->size() ? &(*Array)[Slot] : nullptr;
    }
    if (!Value) {
      if (Missing && Missing->empty())
        *Missing = Path.take_front(Index + 1);
      return nullptr;
    }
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
    ArrayRef<V> Missing;
    for (const auto &[Index, Edit] : llvm::enumerate(*Edits)) {
      const auto *Op = Edit.getAsObject();
      if (!Op ||
          (Op->getString("op") != "replace" && Op->getString("op") != "drop"))
        continue;
      const auto *Path = Op->getArray("path");
      const auto *Old = Op->get("old");
      if (!Path || Path->empty() || !Old)
        continue;
      if (const auto *Value = lookup(Endpoint, *Path, &Missing)) {
        locateEdit(Index, Edit);
        requireEqual(*Old, *Value, Reason);
        clearEdit();
      }
    }
    // Prefer a conflicting value at an existing path. An absent path
    // alone cannot distinguish a missing line from a malformed edit.
    if (!Missing.empty())
      Record["missingOldPath"] = A(Missing);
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
         if (Want)
           Current->locateFileValue(
               New, "new", Location, Want->getAsString(),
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
    V *Parent = lookup(result, ArrayRef<V>(Path).drop_back());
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
      auto CheckIndex = [&](bool Valid, StringRef Reason) {
        Diagnostic::checkIndex(Valid, Path.size() - 1, Array->size(), Reason);
      };
      if (Op == "insert") {
        CheckIndex(I == Array->size(), "non-tail insert");
        Array->push_back(field(Operation, "new"));
      } else {
        CheckIndex(I < Array->size(), "array index out of range");
        requireEqual(field(Operation, "old"), (*Array)[I],
                     "unexpected array value");
        if (Op == "drop") {
          CheckIndex(I + 1 == Array->size(), "non-tail drop");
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
