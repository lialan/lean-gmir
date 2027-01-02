//===- InputKind.cpp - MIR or LLVM IR, from the content only --------------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//
#include "InputKind.h"
#include "llvm/ADT/SmallString.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/AsmParser/LLLexer.h"
#include "llvm/Bitcode/BitcodeReader.h"
#include "llvm/IR/LLVMContext.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Support/YAMLParser.h"

using namespace llvm;

namespace mir {
namespace {
enum class FirstDocument { None, MIR, Damaged, Other };

// Read the first document as MIRParserImpl::parseIRModule does. It skips empty
// documents. A block scalar is the IR module. Another document is a machine
// function: a mapping that needs the key `name`, and LLVM rejects each key
// that it does not know. All its keys are words. No IR file starts with a word
// and a colon, so a label `name:` in a function does not make a file MIR.
FirstDocument readFirstDocument(StringRef Text, std::string &Reason) {
  SourceMgr Sources;
  Sources.setDiagHandler(
      [](const SMDiagnostic &Error, void *Data) {
        auto &Message = *static_cast<std::string *>(Data);
        if (Message.empty())
          Message = Error.getMessage().str();
      },
      &Reason);
  yaml::Stream Stream(Text, Sources);
  for (yaml::Document &Document : Stream) {
    yaml::Node *Root = Document.getRoot();
    if (isa_and_nonnull<yaml::NullNode>(Root) && !Stream.failed())
      continue;
    if (isa_and_nonnull<yaml::BlockScalarNode>(Root))
      return FirstDocument::MIR;
    auto *Function = dyn_cast_or_null<yaml::MappingNode>(Root);
    if (!Function)
      return FirstDocument::Other;
    bool First = true;
    for (yaml::KeyValueNode &Field : *Function) {
      auto *Key = dyn_cast_or_null<yaml::ScalarNode>(Field.getKey());
      SmallString<32> Storage;
      StringRef Name = Key ? Key->getValue(Storage) : StringRef();
      if (Name.empty() || !all_of(Name, isAlnum))
        return First ? FirstDocument::Other : FirstDocument::Damaged;
      if (Name == "name")
        return FirstDocument::MIR;
      First = false;
    }
    if (Reason.empty())
      Reason = "the first machine function has no name";
    return First ? FirstDocument::Other : FirstDocument::Damaged;
  }
  return Stream.failed() ? FirstDocument::Other : FirstDocument::None;
}

// The first token decides, as in LLParser::parseTopLevelEntities. The lexer
// skips comments. The complete parser can end this process for a wrong
// intrinsic call, so mir-llc reads the rest of the text in its own process.
bool startsEntity(lltok::Kind Token) {
  switch (Token) {
  case lltok::kw_target:
  case lltok::kw_source_filename:
  case lltok::kw_declare:
  case lltok::kw_define:
  case lltok::kw_module:
  case lltok::LocalVarID:
  case lltok::LocalVar:
  case lltok::GlobalID:
  case lltok::GlobalVar:
  case lltok::ComdatVar:
  case lltok::exclaim:
  case lltok::SummaryID:
  case lltok::MetadataVar:
  case lltok::kw_attributes:
  case lltok::kw_uselistorder:
    return true;
  default:
    return false;
  }
}
} // namespace

InputKind readInputKind(StringRef Text) {
  std::string YAMLError;
  switch (readFirstDocument(Text, YAMLError)) {
  case FirstDocument::None:
    return {InputKind::Empty, true, {}};
  case FirstDocument::MIR:
    return {InputKind::MIR, true, {}};
  case FirstDocument::Damaged:
    return {InputKind::Neither, true, std::move(YAMLError)};
  case FirstDocument::Other:
    break;
  }
  if (isBitcode(Text.bytes_begin(), Text.bytes_end()))
    return {InputKind::IR, false, {}};
  LLVMContext Context;
  SourceMgr Sources;
  SMDiagnostic Error;
  Sources.AddNewSourceBuffer(MemoryBuffer::getMemBuffer(Text), SMLoc());
  LLLexer Lexer(Text, Sources, Error, Context);
  auto Token = Lexer.Lex();
  if (Token == lltok::Eof)
    return {InputKind::Empty, false, {}};
  if (startsEntity(Token))
    return {InputKind::IR, false, {}};
  return {InputKind::Neither, true, "no MIR document and no LLVM IR entity"};
}
} // namespace mir
