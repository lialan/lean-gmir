//===- MIRFile.cpp - Lossless LLVM MIR file endpoints ---------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "Diagnostic.h"
#include "Infra.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/STLFunctionalExtras.h"
#include "llvm/ADT/SmallString.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Support/YAMLParser.h"
#include <algorithm>

namespace mir {
// Keep the spelling and terminators of every line. In particular, printing a
// parsed MachineFunction again can renumber registers and metadata.
static A splitLines(StringRef Text) {
  A Result;
  while (!Text.empty()) {
    size_t End = Text.find('\n');
    size_t Size = End == StringRef::npos ? Text.size() : End + 1;
    Result.push_back(Text.take_front(Size).str());
    Text = Text.drop_front(Size);
  }
  return Result;
}

// LLVM may scan a damaged key before returning the previous value. llc
// indents continuations by at least two spaces. At a shallower line, ask
// LLVM if the preceding field was complete. An open list still owns its error.
static bool isFieldCompleteBeforeError(StringRef Text, bool IsName) {
  StringRef Rest = Text;
  while (!Rest.empty()) {
    Rest = Rest.split('\n').second;
    StringRef Line = Rest.split('\n').first.ltrim(" \r");
    if ((!IsName && Rest.starts_with("  ")) || Line.empty() ||
        Line.starts_with("#"))
      continue;
    SourceMgr Sources;
    Sources.setDiagHandler([](const SMDiagnostic &, void *) {});
    return yaml::Stream(Text.drop_back(Rest.size()), Sources).validate();
  }
  return false;
}

static void diagnoseMIR(const SMDiagnostic &Error, void *Data) {
  auto &Context = *static_cast<Diagnostic *>(Data);
  if (Error.getLineNo() > 0) {
    const auto *Sources = Error.getSourceMgr();
    auto *Buffer = Sources->getMemoryBuffer(Sources->getMainFileID());
    size_t ErrorOffset = Error.getLoc().getPointer() - Buffer->getBufferStart();
    Context.Fields["offset"] = ErrorOffset;
    Context.Fields["line"] = Error.getLineNo();
    Context.Fields["column"] = Error.getColumnNo() + 1;
    // A flow collection may stay open until the scanner reaches a later
    // field. Keep both the reported token and the key that owns the value.
    if (auto Offset = Context.Fields.getInteger("fieldOffset")) {
      size_t Start = *Offset;
      auto Loc = SMLoc::getFromPointer(Buffer->getBufferStart() + Start);
      bool IsName = Context.Fields.getString("field") == "name";
      if (isFieldCompleteBeforeError(
              Buffer->getBuffer().slice(Start, ErrorOffset + 1), IsName)) {
        // llc prints the name on one line. YAML may have folded an indented
        // key into the symbol or failed before returning the symbol at all.
        if (IsName) {
          Context.locateSource(Buffer->getBuffer(),
                               Sources->FindLineNumber(Loc),
                               /*IsMIR=*/true);
          Context.Fields.erase("path");
        }
        Context.Fields.erase("field");
        Context.Fields.erase("fieldOffset");
      } else {
        Context.Fields["fieldLine"] = Sources->FindLineNumber(Loc);
        if (auto Name = Context.Fields.getString("function"))
          Context.Fields["path"] =
              A{"functions", Name->str(), str(Context.Fields, "field")};
      }
    }
    // Before YAML decoding or during byte comparison only the raw lines
    // are available. Keep the parser's own field names when present.
    if (!Context.Fields.get("document"))
      Context.locateSource(Buffer->getBuffer(), Error.getLineNo(),
                           /*IsMIR=*/true);
    Context.Fields["sourceLine"] = json::fixUTF8(Error.getLineContents());
  }
  require(false, Error.getMessage());
}

// LLVM prints every unnamed IR function as name: ''. Escape the reserved
// prefix so a literal '#0' remains distinct from the first unnamed function.
std::string getMIRFunctionKey(StringRef Name, unsigned &Anonymous) {
  if (Name.empty())
    return "#" + std::to_string(Anonymous++);
  if (Name.front() == '#')
    return ("#" + Name).str();
  return Name.str();
}

// LLVM's YAML scanner supplies the exact start of each top-level field.
// Retain the bytes between successive keys, including comments and document
// separators. Never interpret the target-specific contents of the body here.
static V readMIRFile(StringRef Text, StringRef File, StringRef Side) {
  Diagnostic Context("mir-file", "INVALID_MIR_FILE", File);
  Context.Fields["side"] = Side.str();
  SourceMgr Sources;
  Sources.setDiagHandler(diagnoseMIR, &Context);
  size_t Offset = 0;
  if (!json::isUTF8(Text, &Offset)) {
    Sources.AddNewSourceBuffer(
        MemoryBuffer::getMemBuffer(Text, File,
                                   /*RequiresNullTerminator=*/false),
        SMLoc());
    Sources.PrintMessage(SMLoc::getFromPointer(Text.begin() + Offset),
                         SourceMgr::DK_Error, "invalid UTF-8");
  }
  yaml::Stream Stream(Text, Sources);
  O Functions;
  A Order;
  std::vector<size_t> Starts;
  unsigned Anonymous = 0;
  auto Check = [&](bool Valid, SMLoc Loc, StringRef Reason) {
    if (!Valid)
      Sources.PrintMessage(Loc, SourceMgr::DK_Error, Reason);
  };
  unsigned Document = 0;
  bool First = true;
  for (auto &Doc : Stream) {
    Context.Fields["document"] = ++Document;
    Context.Fields.erase("function");
    Context.Fields.erase("field");
    yaml::Node *Root = Doc.getRoot();
    // Match yaml::Input::setCurrentDocument. Empty documents do not
    // consume the optional IR module slot. Keep their bytes in the layout.
    if (isa_and_nonnull<yaml::NullNode>(Root))
      continue;
    bool Module = First && isa_and_nonnull<yaml::BlockScalarNode>(Root);
    First = false;
    if (Module)
      continue;
    auto *Mapping = dyn_cast_or_null<yaml::MappingNode>(Root);
    SMLoc StartLoc =
        Root ? Root->getSourceRange().Start : SMLoc::getFromPointer(Text.end());
    Check(Mapping, StartLoc, "expected a machine function mapping");
    O Fields;
    A Keys;
    std::string Name;
    for (auto &Entry : *Mapping) {
      auto *Key = dyn_cast_or_null<yaml::ScalarNode>(Entry.getKey());
      Check(Key, Entry.getSourceRange().Start,
            "expected a scalar MIR field name");
      auto Loc = Key->getSourceRange().Start;
      size_t Start = Loc.getPointer() - Text.begin();
      require(Start >= Offset && Start < Text.size(), "invalid field offset");
      Starts.push_back(Start);
      Offset = Start;
      SmallString<64> Storage;
      std::string Field = Key->getValue(Storage).str();
      Check(json::isUTF8(Field), Loc, "invalid UTF-8 in MIR field name");
      Context.Fields["fieldOffset"] = Start;
      Context.Fields["field"] = Field;
      // A missing colon can turn the next indented key or block label
      // into part of a folded plain scalar. llc prints keys on one line.
      StringRef RawKey = Key->getRawValue();
      auto Tail = Text.drop_front(Start + RawKey.size());
      if (RawKey.contains('\n') || !Tail.ltrim(" \t").starts_with(":")) {
        if (!RawKey.starts_with("'") && !RawKey.starts_with("\""))
          Context.Fields["field"] = RawKey.take_until(llvm::isSpace).str();
        Check(false, Loc, "missing ':' after MIR field name");
      }
      Check(!Fields.get(Field), Loc, "duplicate MIR field");
      Keys.push_back(Field);
      Fields[Field] = nullptr;
      auto *Value = Entry.getValue();
      if (Field == "name") {
        auto *Scalar = dyn_cast_or_null<yaml::ScalarNode>(Value);
        Check(Scalar, Loc, "expected a scalar function name");
        Storage.clear();
        auto Symbol = Scalar->getValue(Storage);
        Check(json::isUTF8(Symbol), Loc, "invalid UTF-8 in function name");
        Name = getMIRFunctionKey(Symbol, Anonymous);
        Context.Fields["function"] = Name;
        Check(!Functions.get(Name), Loc, "duplicate machine function");
      }
      if (Field == "body")
        Check(isa_and_nonnull<yaml::BlockScalarNode, yaml::ScalarNode>(Value),
              Loc, "expected a scalar MIR body");
    }
    Context.Fields.erase("field");
    Context.Fields.erase("fieldOffset");
    Check(Fields.get("name"), StartLoc, "missing machine function name");
    Order.push_back(A{Name, std::move(Keys)});
    Functions[Name] = std::move(Fields);
  }
  require(!Stream.failed() && !First, "empty or invalid MIR stream");
  Starts.push_back(Text.size());
  A Prefix = splitLines(Text.take_front(Starts.front()));
  size_t Index = 0;
  for (auto &Entry : Order) {
    A &Item = *Entry.getAsArray();
    auto &Fields = *Functions.getObject(*Item[0].getAsString());
    const A &Keys = arr(Item[1]);
    StringRef Suffix;
    for (const auto &Key : Keys) {
      StringRef Raw = Text.slice(Starts[Index], Starts[Index + 1]);
      ++Index;
      // Keep LLVM's column-zero document markers separate from the last
      // field, even when -simplify-mir omits an empty body.
      if (&Key == &Keys.back()) {
        auto End = std::min(Raw.find("\n..."), Raw.find("\n---"));
        if (End != StringRef::npos) {
          Suffix = Raw.drop_front(End + 1);
          Raw = Raw.take_front(End + 1);
        }
      }
      Fields[*Key.getAsString()] = splitLines(Raw);
    }
    Item.push_back(Suffix.str());
  }
  return O{{"format", "MIRFile/v1"},
           {"prefix", std::move(Prefix)},
           {"order", std::move(Order)},
           {"functions", std::move(Functions)}};
}

V loadMIRFile(StringRef File, StringRef Side) {
  std::string Text;
  {
    Diagnostic Context("mir-file", "MIR_FILE_IO", File);
    Context.Fields["side"] = Side.str();
    Text = readFile(File);
  }
  return readMIRFile(Text, File, Side);
}

// Rendering and mismatch diagnostics must use the same byte order, including
// the separators stored in the order table instead of the last field.
static void visitMIRFile(const V &Endpoint, StringRef File,
                         function_ref<void(StringRef, const A &)> Visit) {
  Diagnostic Context("render-mir", "INVALID_MIR_LAYOUT", File);
  Context.Fields["side"] = "rebuilt";
  const O &Doc = obj(Endpoint);
  require(str(Doc, "format") == "MIRFile/v1", "expected a MIR file endpoint");
  auto Append = [&](const A &Lines) {
    auto &Path = *Context.Fields.getArray("path");
    for (const auto &[Index, Line] : llvm::enumerate(Lines)) {
      Path.push_back(Index);
      auto S = Line.getAsString();
      require(S.has_value(), "expected MIR line");
      Visit(*S, Path);
      Path.pop_back();
    }
  };
  Context.Fields["path"] = A{"prefix"};
  Append(array(Doc, "prefix"));
  Context.Fields.erase("path");
  const O &Functions = object(Doc, "functions");
  const auto &Order = array(Doc, "order");
  require(Order.size() == Functions.size(), "wrong MIR function count");
  StringSet<> SeenFunctions;
  for (const auto &[Index, Entry] : llvm::enumerate(Order)) {
    Context.Fields["path"] = A{"order", Index};
    const A &Item = arr(Entry);
    require(Item.size() == 3 && Item[0].getAsString() && Item[2].getAsString(),
            "invalid MIR order");
    auto Function = *Item[0].getAsString();
    require(SeenFunctions.insert(Function).second, "repeated MIR function");
    Context.Fields["path"] = A{"functions", Function};
    const O &Fields = object(Functions, Function);
    StringSet<> SeenFields;
    Context.Fields["path"] = A{"order", Index, 1};
    for (const auto &[I, Key] : llvm::enumerate(arr(Item[1]))) {
      Context.Fields["path"] = A{"order", Index, 1, I};
      auto Name = Key.getAsString();
      require(Name.has_value(), "invalid MIR field name");
      require(SeenFields.insert(*Name).second, "repeated MIR field");
      Context.Fields["path"] = A{"functions", Function, *Name};
      Append(array(Fields, *Name));
    }
    Visit(*Item[2].getAsString(), A{"order", Index, 2});
  }
}

// An earlier edit can change the value at the same path. Only attribute
// a mismatch to the old file when the original bytes agree at that path.
void Diagnostic::locateFileValue(const V &Layout, StringRef Side, const A &Path,
                                 std::optional<StringRef> Value,
                                 size_t ValueOffset) {
  size_t Offset = 0, Line = 1, LineStart = 0;
  bool Found = false;
  auto Advance = [&](StringRef Part, const A &Key) {
    if (Found)
      return;
    // A missing field or function starts at its first line in file order.
    Found = Value ? Key == Path && Part == *Value
                  : Key.size() > Path.size() &&
                        std::equal(Path.begin(), Path.end(), Key.begin());
    if (Found)
      Part = Part.take_front(ValueOffset);
    if (auto Last = Part.rfind('\n'); Last != StringRef::npos) {
      LineStart = Offset + Last + 1;
      Line += Part.count('\n');
    }
    Offset += Part.size();
  };
  visitMIRFile(Layout, str(Fields, (Side + "File").str()), Advance);
  if (Found) {
    Fields[(Side + "Offset").str()] = Offset;
    Fields[(Side + "Line").str()] = Line;
    Fields[(Side + "Column").str()] = Offset - LineStart + 1;
  }
}

std::string renderMIRFile(const V &Endpoint, StringRef File) {
  std::string Text;
  visitMIRFile(Endpoint, File,
               [&](StringRef Part, const A &) { Text.append(Part); });
  V Parsed = readMIRFile(Text, File, "rebuilt");
  Diagnostic Context("render-mir", "INVALID_MIR_LAYOUT", File);
  Context.Fields["side"] = "rebuilt";
  requireEqual(Endpoint, Parsed, "inconsistent MIR file layout");
  return Text;
}

// Open the independent endpoint only after applying and rendering the delta.
void checkMIRFile(const V &Endpoint, StringRef File, StringRef Delta) {
  auto Rebuilt = renderMIRFile(Endpoint, Delta);
  Diagnostic Context("check-mir", "MIR_FILE_IO", File);
  Context.Fields["side"] = "new";
  Context.Fields["delta"] = Delta.str();
  std::string Expected = readFile(File);
  if (Expected == Rebuilt)
    return;
  Context.Fields["code"] = "MIR_ENDPOINT_MISMATCH";
  size_t Offset = Context.locateMismatch(Expected, Rebuilt, "rebuiltByte");
  // The independent file may end before a key or contain a damaged name.
  // Keep its source context separate from the known reconstructed path.
  size_t Start = 0;
  Context.Fields["rebuiltPath"] = nullptr;
  if (Offset < Rebuilt.size())
    visitMIRFile(Endpoint, Delta, [&](StringRef Part, const A &Path) {
      if (Start <= Offset && Offset < Start + Part.size())
        Context.Fields["rebuiltPath"] = A(Path);
      Start += Part.size();
    });
  SourceMgr Sources;
  Sources.setDiagHandler(diagnoseMIR, &Context);
  Sources.AddNewSourceBuffer(MemoryBuffer::getMemBuffer(Expected, File),
                             SMLoc());
  Sources.PrintMessage(SMLoc::getFromPointer(Expected.data() + Offset),
                       SourceMgr::DK_Error,
                       "reconstructed MIR differs from new file");
}
} // namespace mir
