//===- Combine.cpp - Extract Boolean GICombine rules ---------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "Driver.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SmallSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/IR/InstrTypes.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Support/VirtualFileSystem.h"
#include "llvm/TableGen/Parser.h"
#include "llvm/TableGen/Record.h"

namespace mir {

static bool isIdentifier(StringRef Name) {
  return !Name.empty() && !isDigit(Name.front()) &&
         llvm::all_of(Name, [](char C) { return isAlnum(C) || C == '_'; });
}

template <typename T>
static const T *getField(const Record &Rule, StringRef Name) {
  const auto *Field = Rule.getValue(Name);
  return Field ? dyn_cast_or_null<T>(Field->getValue()) : nullptr;
}

static StringRef getDefName(const Init *Value) {
  const auto *Def = dyn_cast<DefInit>(Value);
  return Def ? Def->getDef()->getName() : StringRef();
}

static bool isAction(const DagInit *Action, StringRef Op) {
  return Action && getDefName(Action->getOperator()) == Op &&
         Action->getNumArgs() && !Action->getName() &&
         llvm::none_of(Action->getArgNames(),
                       [](const StringInit *Name) { return Name; });
}

static StringRef getRegister(const DagInit &Node, unsigned Index,
                             bool RequireType = false) {
  const Init *Type = Node.getArg(Index);
  StringRef Name = Node.getArgNameStr(Index);
  if (!isIdentifier(Name) ||
      (getDefName(Type) != "i1" && (RequireType || !isa<UnsetInit>(Type))))
    return {};
  return Name;
}

static std::string getGuard(const Init *Value) {
  const auto *Code = dyn_cast<StringInit>(Value);
  if (!Code)
    return {};
  SmallVector<StringRef> Words;
  SplitString(Code->getValue(), Words);
  return llvm::join(Words, " ");
}

static bool isBitwiseOpcode(StringRef Op) {
  return Op == "G_AND" || Op == "G_OR" || Op == "G_XOR";
}

// Only admit the existing legality checks. The value proof is unconditional
// and makes no claim about whether the combiner can fire on a target.
static bool isLegalityGuard(StringRef Code, StringRef Root) {
  if (!Code.consume_front(
          ("LLT Ty = MRI.getType(${" + Root + "}.getReg());").str()))
    return false;
  Code = Code.ltrim();
  if (!Code.consume_front("return ") || !Code.consume_back(";"))
    return false;
  bool HasOpcode = false;
  for (StringRef Check : llvm::split(Code, "&&")) {
    StringRef Op = Check.trim();
    if (HasOpcode && Op == "Helper.isConstantLegalOrBeforeLegalizer(Ty)")
      continue;
    if (!Op.consume_front("Helper.isLegalOrBeforeLegalizer({TargetOpcode::") ||
        !Op.consume_back(", {Ty}})") || !isBitwiseOpcode(Op))
      return false;
    HasOpcode = true;
  }
  return HasOpcode;
}

static std::string getOperand(const DagInit &Node, unsigned Index,
                              const SmallSet<StringRef, 4> &Defined) {
  if (const auto *Lit = dyn_cast<IntInit>(Node.getArg(Index))) {
    if (Node.getArgName(Index) || Lit->getValue() < -1 || Lit->getValue() > 1)
      return {};
    return "i1 " + std::to_string(Lit->getValue());
  }
  StringRef Name = getRegister(Node, Index);
  return Defined.contains(Name) ? ("%" + Name).str() : std::string();
}

static O extractRule(const Record &Rule) {
  auto Reject = [](StringRef Reason) { return O{{"reason", Reason}}; };
  const auto *Predicates = getField<ListInit>(Rule, "Predicates");
  if (!Rule.isSubClassOf("GICombineRule") || !Predicates ||
      !Predicates->empty())
    return Reject("expected a rule without target predicates");
  const auto *Defs = getField<DagInit>(Rule, "Defs");
  if (!Defs || getDefName(Defs->getOperator()) != "defs" || Defs->getName() ||
      Defs->getNumArgs() != 1 || getDefName(Defs->getArg(0)) != "root" ||
      !isIdentifier(Defs->getArgNameStr(0)))
    return Reject("expected a single root");
  StringRef Root = Defs->getArgNameStr(0);
  const auto *Match = getField<DagInit>(Rule, "Action0");
  if (!isAction(Match, "match") || Match->getNumArgs() < 2 ||
      Match->getNumArgs() > 3)
    return Reject("expected a comparison and one or two guards");
  const auto *Cmp = dyn_cast<DagInit>(Match->getArg(0));
  if (!Cmp || Cmp->getName() || getDefName(Cmp->getOperator()) != "G_ICMP" ||
      Cmp->getNumArgs() != 4 || getRegister(*Cmp, 0, true) != Root ||
      !isa<UnsetInit>(Cmp->getArg(1)))
    return Reject("expected a scalar i1 comparison");
  StringRef CC = Cmp->getArgNameStr(1);
  StringRef LHS = getRegister(*Cmp, 2, true);
  StringRef RHS = getRegister(*Cmp, 3, true);
  if (!isIdentifier(CC) || LHS.empty() || RHS.empty() || LHS == RHS ||
      Root == CC || Root == LHS || Root == RHS || CC == LHS || CC == RHS)
    return Reject("invalid or ambiguous operand binding");

  std::string Test = getGuard(Match->getArg(1));
  StringRef Predicate;
  for (auto P : CmpInst::ICmpPredicates()) {
    StringRef Name = CmpInst::getPredicateName(P);
    if (Test == ("return ${" + CC + "}.getPredicate() == CmpInst::ICMP_" +
                 Name.upper() + ";")
                    .str()) {
      Predicate = Name;
      break;
    }
  }
  if (Predicate.empty())
    return Reject("unsupported comparison guard");
  if (Match->getNumArgs() == 3 &&
      !isLegalityGuard(getGuard(Match->getArg(2)), Root))
    return Reject("unsupported legality guard");

  const auto *Apply = getField<DagInit>(Rule, "Action1");
  if (!isAction(Apply, "apply"))
    return Reject("unsupported apply pattern");
  SmallSet<StringRef, 4> Defined;
  Defined.insert(LHS);
  Defined.insert(RHS);
  std::string Target;
  raw_string_ostream OS(Target);
  for (const Init *Arg : Apply->getArgs()) {
    const auto *Node = dyn_cast<DagInit>(Arg);
    if (!Node || Node->getName() || Node->getNumArgs() != 3)
      return Reject("expected a binary replacement");
    StringRef Op = getDefName(Node->getOperator());
    if (!isBitwiseOpcode(Op))
      return Reject("unsupported replacement opcode");
    StringRef Dst = getRegister(*Node, 0);
    if (Dst.empty() || Dst == CC || Defined.contains(Dst) ||
        Defined.contains(Root))
      return Reject("invalid definition or non-final root");
    auto X = getOperand(*Node, 1, Defined);
    auto Y = getOperand(*Node, 2, Defined);
    if (X.empty() || Y.empty())
      return Reject("unbound operand or unsupported i1 literal");
    OS << '%' << Dst << ":_(i1) = " << Op << ' ' << X << ", " << Y << '\n';
    Defined.insert(Dst);
  }
  if (!Defined.contains(Root))
    return Reject("missing replacement root");
  OS << "ret %" << Root << '\n';
  auto Inputs = ("inputs %" + LHS + ":_(i1), %" + RHS + ":_(i1)\n").str();
  auto Source = ("%" + Root + ":_(i1) = G_ICMP intpred(" + Predicate + "), %" +
                 LHS + ", %" + RHS + "\nret %" + Root + "\n")
                    .str();
  return O{{"forward", Inputs + Source + "=>\n" + Target},
           {"reverse", Inputs + Target + "=>\n" + Source}};
}

A extractCombines(StringRef IncludeDir, StringRef Selector) {
  require(isIdentifier(Selector), "expected a named rule or group");
  // SourceMgr tries the working directory first. Resolve all relative includes
  // in the requested LLVM tree, even when another checkout is the caller's cwd.
  auto FS = vfs::createPhysicalFileSystem();
  require(!FS->setCurrentWorkingDirectory(IncludeDir),
          "invalid LLVM include directory");
  SourceMgr Sources(std::move(FS));
  Sources.AddNewSourceBuffer(
      MemoryBuffer::getMemBuffer(
          "include \"llvm/Target/Target.td\"\n"
          "include \"llvm/Target/GlobalISel/Combine.td\"\n"),
      SMLoc());
  RecordKeeper Records;
  require(!TableGenParseFile(Sources, Records),
          "failed to parse TableGen records");
  const Record *Selected = Records.getDef(Selector);
  require(Selected, "missing TableGen record " + Selector);
  A Rows;
  auto Append = [&](const Record &Rule) {
    auto Row = extractRule(Rule);
    Row["name"] = Rule.getName().str();
    Rows.push_back(std::move(Row));
  };
  if (Selected->isSubClassOf("GICombineRule")) {
    Append(*Selected);
    return Rows;
  }
  const auto *Rules = getField<ListInit>(*Selected, "Rules");
  require(Selected->isSubClassOf("GICombineGroup") && Rules && !Rules->empty(),
          "expected a rule or nonempty combine group");
  SmallSet<StringRef, 8> Seen;
  for (const Init *Value : *Rules) {
    StringRef Name = getDefName(Value);
    require(isIdentifier(Name), "expected a named group member");
    require(Seen.insert(Name).second, "duplicate group member");
    Append(*cast<DefInit>(Value)->getDef());
  }
  return Rows;
}

} // namespace mir
