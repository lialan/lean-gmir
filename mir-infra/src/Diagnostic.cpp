//===- Diagnostic.cpp - Native MIR diagnostics ----------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "Diagnostic.h"

namespace mir {
thread_local Diagnostic *Diagnostic::Current = nullptr;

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

void Diagnostic::reportError(StringRef Reason) {
  if (Current)
    Current->emit(Reason);
  else
    errs() << "mir: " << Reason << '\n';
}

void Diagnostic::emit(StringRef Reason) const {
  O Record = Fields;
  Record["reason"] = Reason.str();
  std::string Text;
  raw_string_ostream Out(Text);
  Out << "mir: " << str(Record, "file");
  if (auto Line = Record.getInteger("line"))
    Out << ':' << *Line << ':' << *Record.getInteger("column");
  Out << " [" << str(Record, "code") << ']';
  for (const auto *Key : {"side", "function", "block", "opcode"})
    if (auto Value = Record.getString(Key))
      Out << ' ' << *Value;
  if (auto Index = Record.getInteger("mi"))
    Out << " MI #" << *Index;
  Out << ": " << Reason << "\nmir-diagnostic: " << V(std::move(Record)) << '\n';
  errs() << Text;
}

// The original bytes are copied unchanged to llc's private input. Only use
// source context for display, never to reconstruct or accept an instruction.
static void addSourceContext(O &Fields, StringRef Input, unsigned Line,
                             bool IsMIR) {
  StringRef Function, Block;
  bool InBody = false;
  for (unsigned I = 1; !Input.empty(); ++I) {
    auto [Raw, Rest] = Input.split('\n');
    Input = Rest;
    auto Text = Raw.trim();
    if (IsMIR) {
      if (Text.starts_with("---") || Text == "...") {
        Function = Block = {};
        InBody = false;
      } else if (Text.consume_front("name:")) {
        Function = Text.trim().trim("'\"");
        Block = {};
        InBody = false;
      } else if (Text.starts_with("body:")) {
        InBody = true;
      } else if (InBody && Text.starts_with("bb.") && Text.contains(':')) {
        Block = Text.split(':').first.split(' ').first;
      }
    }
    if (I != Line)
      continue;
    Fields["sourceLine"] = Raw.rtrim("\r").str();
    if (!Function.empty())
      Fields["function"] = Function.str();
    if (!Block.empty())
      Fields["block"] = Block.str();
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
    addSourceContext(Fields, Input, Line, Name.ends_with(".mir"));
    return;
  }
}
} // namespace mir
