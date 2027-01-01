//===- Diagnostic.cpp - Native MIR diagnostics ----------------------------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#include "Diagnostic.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SmallString.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Support/YAMLParser.h"

namespace mir {
thread_local Diagnostic *Diagnostic::Current = nullptr;
void (*Diagnostic::OnFatal)(StringRef Code, StringRef Reason) = nullptr;
thread_local std::string DiagnosticPlace::Text;
thread_local std::string DiagnosticPlace::Opcode;

void DiagnosticPlace::set(StringRef Where, StringRef Code) {
  Text = json::fixUTF8(Where);
  Opcode = Code.str();
}

void DiagnosticPlace::clear() {
  Text.clear();
  Opcode.clear();
}

// The directory as the process names it, and its real path if that differs.
static SmallVector<std::string, 2> ScratchDirectories;

void setScratchDirectory(StringRef Directory) {
  ScratchDirectories = {Directory.str()};
  SmallString<256> Real;
  if (!sys::fs::real_path(Directory, Real) && Real != Directory)
    ScratchDirectories.push_back(Real.str().str());
}

static std::string removePathsBelow(StringRef Directory, StringRef Text) {
  std::string Result;
  while (true) {
    auto [Before, Rest] = Text.split(Directory);
    Result += Before;
    if (Before.size() == Text.size())
      return Result;
    // Keep only the last component of the path.
    auto Path = Rest.take_until(
        [](char C) { return StringRef(" \t\n\"'`()[]<>=,;:").contains(C); });
    auto Name = sys::path::filename(Path);
    Result += Name.empty() || Name == "/" ? "the scratch directory" : Name;
    Text = Rest.drop_front(Path.size());
  }
}

std::string removeScratchPaths(StringRef Text) {
  std::string Result = Text.str();
  for (const auto &Directory : ScratchDirectories)
    Result = removePathsBelow(Directory, Result);
  return Result;
}

// Do not repeat an opcode at the end of the reason.
std::string DiagnosticPlace::describe(StringRef Reason) {
  std::string Result = removeScratchPaths(Reason);
  if (!Opcode.empty() && !Reason.ends_with(Opcode))
    Result += ": " + Opcode;
  return Result + Text;
}

Diagnostic::Diagnostic(StringRef Stage, StringRef Code, StringRef File)
    : Fields{{"format", "MirDiagnostic/v1"},
             {"stage", Stage.str()},
             {"code", Code.str()},
             {"file", File.str()}} {
  Current = this;
}

void Diagnostic::locateUse(const O &User, unsigned Operand, const O &Def,
                           unsigned DefOperand) {
  if (!Current)
    return;
  auto &Record = Current->Fields;
  Record["mi"] = num(User, "i");
  Record["opcode"] = str(User, "mnemonic");
  Record["operand"] = Operand;
  Record["instruction"] = O(User);
  Record["producer"] = num(Def, "i");
  Record["producerOpcode"] = str(Def, "mnemonic");
  Record["producerOperand"] = DefOperand;
}

size_t Diagnostic::locateMismatch(StringRef Expected, StringRef Actual,
                                  StringRef ActualKey) {
  auto [Want, Got] = llvm::mismatch(Expected, Actual);
  auto Byte = [](StringRef::iterator It, StringRef::iterator End) -> V {
    if (It == End)
      return nullptr;
    return static_cast<unsigned char>(*It);
  };
  Fields["expectedByte"] = Byte(Want, Expected.end());
  Fields[ActualKey.str()] = Byte(Got, Actual.end());
  return Want - Expected.begin();
}

void Diagnostic::locateValue(const A &Path, const V *Expected,
                             const V *Actual) {
  if (!Current)
    return;
  // Retain the operation's path when it drops an entire field or function.
  auto &Record = Current->Fields;
  if (!Current->ActiveEdit) {
    Record["path"] = A(Path);
  } else if (!Path.empty()) {
    A FullPath(array(obj(*Current->ActiveEdit), "path"));
    for (const auto &Key : Path)
      FullPath.push_back(Key);
    Record["valuePath"] = std::move(FullPath);
  }
  if (!Expected || !Actual)
    return;
  auto Want = Expected->getAsString();
  auto Got = Actual->getAsString();
  if (!Want || !Got)
    return;
  size_t Offset = Current->locateMismatch(*Want, *Got, "actualByte");
  Record["valueOffset"] = Offset;
  if (Current->OldMIR && Current->ActiveEdit) {
    const auto *Location = Record.getArray("valuePath");
    if (!Location)
      Location = obj(*Current->ActiveEdit).getArray("path");
    Current->locateFileValue(*Current->OldMIR, "old", *Location, *Got, Offset);
  }
}

void Diagnostic::locateJSON(StringRef Input, size_t Offset) {
  // Framed runs already report the start offset of the failing frame.
  if (!Current || Current->Fields.getString("code") != "INVALID_JSON")
    return;
  StringRef Prefix = Input.take_front(Offset);
  Current->Fields["offset"] = Prefix.size();
  Current->Fields["line"] = Prefix.count('\n') + 1;
  auto Last = Prefix.rfind('\n');
  Current->Fields["column"] =
      Last == StringRef::npos ? Prefix.size() + 1 : Prefix.size() - Last;
}

void Diagnostic::rejectDelta(StringRef Reason, const A &Path,
                             const O *Expected) {
  if (Current) {
    Current->Fields["deltaPath"] = A(Path);
    if (Expected) {
      Current->Fields["expectedPath"] = field(*Expected, "path");
      Current->Fields["expectedOp"] = field(*Expected, "op");
    }
  }
  require(false, Reason);
}

void Diagnostic::locateEdit(unsigned Index, const V &Edit) {
  if (!Current)
    return;
  Current->EditIndex = Index;
  Current->ActiveEdit = &Edit;
}

void Diagnostic::clearEdit() {
  if (Current)
    Current->ActiveEdit = nullptr;
}

void Diagnostic::reportError(StringRef What) {
  auto Reason = DiagnosticPlace::describe(What);
  if (OnFatal)
    OnFatal(Current ? Current->Fields.getString("code").value_or("") : "",
            Reason);
  if (Current) {
    if (Current->OnError)
      Current->OnError(Reason);
    Current->emit(Reason);
  } else
    errs() << "mir: " << Reason << '\n';
}

void Diagnostic::emit(StringRef Reason) const {
  O Record = Fields;
  Record["reason"] = Reason.str();
  // Read the path from the original object. Adding context to Record can
  // invalidate pointers into its DenseMap.
  const A *Path = Fields.getArray("path");
  if (ActiveEdit) {
    Record["edit"] = EditIndex;
    if (auto *Object = ActiveEdit->getAsObject()) {
      Path = Object->getArray("path");
      for (const auto *Key : {"path", "op"})
        if (auto *Value = Object->get(Key))
          Record[Key] = *Value;
    }
  }
  if (auto *ValuePath = Fields.getArray("valuePath"))
    Path = ValuePath;
  if (!Path)
    Path = Fields.getArray("missingOldPath");
  if (Path && Path->size() >= 2 && (*Path)[0].getAsString() == "functions") {
    if (auto Name = (*Path)[1].getAsString())
      Record["function"] = Name->str();
    if (Path->size() >= 3 && (*Path)[2].getAsString())
      Record["field"] = (*Path)[2];
  }
  const Diagnostic *Root = this;
  while (Root->Previous)
    Root = Root->Previous;
  if (auto Command = Root->Fields.getString("command")) {
    Record["command"] = Command->str();
    if (*Command == "diff-mir" || *Command == "apply-mir" ||
        *Command == "check-mir")
      for (const char *Key :
           {"side", "function", "field", "offset", "line", "column"})
        Record.try_emplace(Key, nullptr);
  }
  // The independent file can itself be missing or corrupt. Its error
  // explains why we could not localize the original digest mismatch.
  if (Previous && Previous->Fields.get("actualDigest") &&
      Fields.getString("side") == "new") {
    Previous->Fields["newFileError"] = std::move(Record);
    Previous->emit("reconstruction digest");
    return;
  }
  std::string Text;
  raw_string_ostream Out(Text);
  Out << "mir: " << str(Record, "file");
  if (auto Line = Record.getInteger("line"))
    Out << ':' << *Line << ':' << *Record.getInteger("column");
  Out << " [" << str(Record, "code") << ']';
  for (const auto *Key : {"side", "function", "block", "opcode"})
    if (auto Value = Record.getString(Key))
      Out << ' ' << yaml::escape(*Value, /*EscapePrintable=*/false);
  if (auto Index = Record.getInteger("mi"))
    Out << " MI #" << *Index;
  if (auto Field = Record.getString("field"))
    Out << " field " << yaml::escape(*Field, /*EscapePrintable=*/false);
  if (auto Start = Record.getInteger("fieldLine"))
    if (Start != Record.getInteger("line"))
      Out << " starting at line " << *Start;
  if (auto Index = Record.getInteger("edit"))
    Out << " edit #" << *Index;
  if (auto Offset = Record.getInteger("valueOffset"))
    Out << " value byte " << *Offset << " (expected "
        << *Record.get("expectedByte") << ", got " << *Record.get("actualByte")
        << ')';
  for (StringRef Side : {"old", "new"})
    if (auto Line = Record.getInteger((Side + "Line").str()))
      Out << " in " << str(Record, (Side + "File").str()) << ':' << *Line << ':'
          << *Record.getInteger((Side + "Column").str());
  const auto *Location = Record.get("valuePath");
  if (!Location)
    Location = Record.get("path");
  if (Location)
    Out << ' ' << *Location;
  if (auto *DeltaPath = Record.get("deltaPath"))
    Out << " in delta at " << *DeltaPath;
  if (auto *Expected = Record.get("expectedPath"))
    Out << " expected " << str(Record, "expectedOp") << " at " << *Expected;
  if (auto *Missing = Record.get("missingOldPath"))
    Out << " missing in old file at " << *Missing;
  if (auto Index = Record.getInteger("pathIndex"))
    Out << " at path index " << *Index;
  if (auto Size = Record.getInteger("arraySize"))
    Out << " (array size " << *Size << ')';
  if (auto *Rebuilt = Record.get("rebuiltPath"))
    if (*Rebuilt != nullptr && (!Location || *Location != *Rebuilt))
      Out << " rebuilt at " << *Rebuilt;
  Out << ": " << Reason;
  if (auto *Error = Record.getObject("newFileError"))
    Out << " (" << str(*Error, "code") << " in " << str(*Error, "file") << ": "
        << str(*Error, "reason") << ')';
  Out << "\nmir-diagnostic: " << V(std::move(Record)) << '\n';
  errs() << Text;
}

// Decode the same name as the file differ, including YAML escapes in LLVM
// symbols. A damaged name must not replace the original diagnostic.
static std::string decodeFunctionKey(StringRef Scalar, unsigned &Anonymous) {
  SourceMgr Sources;
  Sources.setDiagHandler([](const SMDiagnostic &, void *) {});
  yaml::Stream Stream(Scalar, Sources);
  auto Doc = Stream.begin();
  if (Doc == Stream.end())
    return {};
  auto *Name = dyn_cast_or_null<yaml::ScalarNode>(Doc->getRoot());
  if (!Name || Stream.failed())
    return {};
  SmallString<64> Storage;
  auto Value = Name->getValue(Storage);
  if (Stream.failed() || !json::isUTF8(Value))
    return {};
  return getMIRFunctionKey(Value, Anonymous);
}

// The original bytes are copied unchanged to llc's private input. Only use
// source context for display, never to reconstruct or accept an instruction.
void Diagnostic::locateSource(StringRef Input, unsigned Line, bool IsMIR) {
  std::string Function;
  StringRef Field, Block;
  unsigned Anonymous = 0, FieldLine = 0;
  for (unsigned I = 1; !Input.empty(); ++I) {
    auto [Raw, Rest] = Input.split('\n');
    Input = Rest;
    auto Text = Raw.trim();
    if (IsMIR) {
      // llc prints top-level keys at column zero. Indented module text and
      // block labels also contain colons and must not change the field.
      if (Raw.starts_with("---") || Text == "...") {
        Function.clear();
        Field = Block = {};
      } else if (!Text.empty() && Raw.starts_with(Text) &&
                 !Text.starts_with("#")) {
        // A damaged separator still ends the previous field. Only report
        // a path when the key itself is intact.
        Field = Text.take_until([](char C) { return C == ':' || isSpace(C); });
        if (!isAlpha(Text.front()) ||
            !llvm::all_of(Field, [](char C) { return isAlnum(C) || C == '_'; }))
          Field = {};
        FieldLine = I;
        Block = {};
        if (Field == "name") {
          auto Value = Text.drop_front(Field.size()).ltrim();
          Function = Value.consume_front(":")
                         ? decodeFunctionKey(Value.trim(), Anonymous)
                         : std::string();
        }
      } else if (Field == "body" && Text.starts_with("bb.") &&
                 Text.contains(':')) {
        Block = Text.split(':').first.split(' ').first;
      }
    }
    if (I != Line)
      continue;
    Fields["sourceLine"] = json::fixUTF8(Raw.rtrim("\r"));
    if (!Field.empty())
      Fields["field"] = Field.str();
    if (!Function.empty()) {
      Fields["function"] = Function;
      if (!Field.empty() && Fields.getString("stage") != "llvm-input")
        Fields["path"] =
            A{"functions", Function, Field.str(), Line - FieldLine};
    }
    if (!Block.empty())
      Fields["block"] = json::fixUTF8(Block);
    return;
  }
}

void Diagnostic::locateLLVM(StringRef Input, StringRef Name, StringRef Log) {
  Fields["stderr"] = Log.str();
  while (!Log.empty()) {
    auto [Message, Rest] = Log.split('\n');
    Log = Rest;
    // Some LLVM errors (e.g. target selection) have no source location.
    if (!Fields.get("message") &&
        (Message.starts_with("error:") || Message.contains(": error:")))
      Fields["message"] = Message.str();
    // MIR and IR parsers use different placements for the severity.
    bool Error = Message.consume_front("error: ");
    bool YAML = Error && Message.consume_front("YAML:");
    if (!YAML) {
      auto Start = Message.find(Name);
      if (Start == StringRef::npos ||
          (Start && !Message.take_front(Start).ends_with(": ")))
        continue;
      Message = Message.drop_front(Start + Name.size());
      if (!Message.consume_front(":"))
        continue;
    }
    unsigned Line, Column;
    if (Message.consumeInteger(10, Line) || !Message.consume_front(":") ||
        Message.consumeInteger(10, Column) || !Message.consume_front(": ") ||
        (!Error && !Message.consume_front("error: ")) || !Line || !Column)
      continue;
    Fields["stage"] = "llvm-input";
    Fields["code"] = YAML                     ? "LLVM_YAML_INPUT"
                     : Name.ends_with(".mir") ? "LLVM_MIR_INPUT"
                                              : "LLVM_IR_INPUT";
    Fields["line"] = Line;
    Fields["column"] = Column;
    Fields["message"] = Message.str();
    locateSource(Input, Line, Name.ends_with(".mir"));
    return;
  }
}
} // namespace mir
