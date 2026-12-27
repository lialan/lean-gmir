#include "Diagnostic.h"
#include "Infra.h"
#include "llvm/ADT/ArrayRef.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/STLFunctionalExtras.h"
#include <algorithm>
#include <optional>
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

void Diagnostic::checkPath(bool Valid, size_t PathIndex, const V &Parent,
                           StringRef Reason) {
  if (Valid)
    return;
  if (Current) {
    Current->Fields["pathIndex"] = PathIndex;
    if (auto *Array = Parent.getAsArray())
      Current->Fields["arraySize"] = Array->size();
  }
  require(false, Reason);
}

// Validate the same path components for intermediate and final lookups.
static uint64_t getSlot(const V &Parent, const V &Key, size_t Index,
                        bool Required) {
  auto Slot = Key.getAsUINT64().value_or(UINT64_MAX);
  if (Required) {
    Diagnostic::checkPath(Slot <= UINT32_MAX, Index, Parent, "expected u32");
    Diagnostic::checkPath(Parent.getAsArray(), Index, Parent,
                          "index on non-array");
  }
  return Slot;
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
      if (!Missing)
        Diagnostic::checkPath(Object, Index, *Value, "key on non-object");
      if (!Object)
        return nullptr;
      auto *Child = Object->get(*Name);
      if (!Missing)
        Diagnostic::checkPath(Child, Index, *Value, "missing parent");
      Value = Child;
    } else {
      auto Slot = getSlot(*Value, Key, Index, /*Required=*/!Missing);
      auto *Array = Value->getAsArray();
      if (!Array || Slot > UINT32_MAX)
        return nullptr;
      if (!Missing)
        Diagnostic::checkPath(Slot < Array->size(), Index, *Value,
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
  if (Doc.size() != 4) {
    // Report the first extra key in canonical order, independent of hashing.
    std::optional<StringRef> Extra;
    for (const auto &Entry : Doc) {
      StringRef Key = Entry.first;
      if (Key != "format" && Key != "before" && Key != "after" &&
          Key != "edits" && (!Extra || Key < *Extra))
        Extra = Key;
    }
    Diagnostic::rejectDelta("unexpected delta field", A{*Extra});
  }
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
    auto CheckPath = [&](bool Valid, StringRef Reason) {
      Diagnostic::checkPath(Valid, Path.size() - 1, *Parent, Reason);
    };
    if (auto Name = Key.getAsString()) {
      auto *Object = Parent->getAsObject();
      CheckPath(Object, "key on non-object");
      auto *Old = Object->get(*Name);
      if (Op == "insert") {
        CheckPath(!Old, "overwrite");
      } else {
        CheckPath(Old, "missing key");
        requireEqual(field(Operation, "old"), *Old, "unexpected old value");
      }
      if (Op == "drop")
        Object->erase(*Name);
      else
        (*Object)[Name->str()] = field(Operation, "new");
    } else {
      auto I = getSlot(*Parent, Key, Path.size() - 1, /*Required=*/true);
      auto *Array = Parent->getAsArray();
      if (Op == "insert") {
        CheckPath(I == Array->size(), "non-tail insert");
        Array->push_back(field(Operation, "new"));
      } else {
        CheckPath(I < Array->size(), "array index out of range");
        requireEqual(field(Operation, "old"), (*Array)[I],
                     "unexpected array value");
        if (Op == "drop") {
          CheckPath(I + 1 == Array->size(), "non-tail drop");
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
    A Path{"edits", Index};
    if (Index >= Canonical.size())
      Diagnostic::rejectDelta("noncanonical delta", Path);
    const auto &Expected = obj(Canonical[Index]);
    // A reordered edit usually changes both the path and the payload.
    // Identify the path first so a correct payload is not blamed.
    const V *Left = &Canonical[Index], *Right = &Edit;
    if (field(Expected, "path") != field(obj(Edit), "path")) {
      Path.push_back("path");
      Left = Expected.get("path");
      Right = obj(Edit).get("path");
    }
    walk(Path, Left, Right, [&](const A &Location, const V *, const V *) {
      Diagnostic::rejectDelta("noncanonical delta", Location, &Expected);
    });
    Diagnostic::rejectDelta("noncanonical delta", Path, &Expected);
  }
  if (Edits.size() < Canonical.size())
    Diagnostic::rejectDelta("incomplete delta", A{"edits", Edits.size()},
                            &obj(Canonical[Edits.size()]));
  return result;
}
} // namespace mir
