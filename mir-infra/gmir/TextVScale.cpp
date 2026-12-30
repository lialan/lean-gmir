//===- TextVScale.cpp - Project a shared symbolic vscale ------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "TextMIR.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/AsmParser/LLLexer.h"
#include "llvm/AsmParser/Parser.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Verifier.h"
#include "llvm/Support/MathExtras.h"
#include "llvm/Support/Regex.h"
#include "llvm/Support/SourceMgr.h"
#include <map>

namespace mir {
// The IR parser merges attribute groups. Check their provenance before
// reading the effective range so two declarations cannot hide a conflict.
static bool matchesRangeCount(LLLexer &Lex, StringRef Name, bool HasRange) {
  std::map<unsigned, unsigned> Groups;
  SmallVector<unsigned> Refs;
  unsigned Direct = 0;
  unsigned *Count = nullptr;
  bool Header = false;
  for (;;) {
    auto Kind = Lex.Lex();
    if (Kind == lltok::Eof)
      break;
    if (Kind == lltok::Error)
      return false;
    if (Kind == lltok::kw_define) {
      Header = true;
      Count = nullptr;
    } else if (Header && Kind == lltok::GlobalID) {
      // An unnamed function and a quoted numeric name print alike in MIR.
      if (utostr(Lex.getUIntVal()) == Name)
        return false;
      Header = false;
    } else if (Header && Kind == lltok::GlobalVar) {
      Header = false;
      Count = Lex.getStrVal() == Name ? &Direct : nullptr;
    } else if (Kind == lltok::kw_attributes) {
      if (Lex.Lex() != lltok::AttrGrpID)
        return false;
      auto [It, Inserted] = Groups.try_emplace(Lex.getUIntVal(), 0);
      if (!Inserted)
        return false;
      Count = &It->second;
    } else if (Kind == lltok::rbrace) {
      Count = nullptr;
    } else if (Count && Kind == lltok::kw_vscale_range) {
      if (++*Count > 1)
        return false;
    } else if (Count == &Direct && Kind == lltok::AttrGrpID) {
      Refs.push_back(Lex.getUIntVal());
    }
  }
  for (unsigned ID : Refs) {
    auto It = Groups.find(ID);
    if (It == Groups.end() || (Direct += It->second) > 1)
      return false;
  }
  // LLVM can drop an explicit vscale_range(0) during parsing.
  return Direct == unsigned(HasRange);
}

static O vscaleBound(const A &Modules, StringRef Name) {
  if (Modules.empty())
    return O{{"bound", nullptr}};
  if (Modules.size() != 1 || !Modules.front().getAsString())
    return O{{"error", "ambiguous embedded module"}};
  StringRef Text = *Modules.front().getAsString();
  LLVMContext Context;
  SMDiagnostic Error;
  auto M = parseAssemblyString(Text, Error, Context);
  const Function *F = M ? M->getFunction(Name) : nullptr;
  if (!F || !F->getReturnType()->isVoidTy() || !F->arg_empty() ||
      F->isVarArg() || F->size() != 1 || F->front().size() != 1 ||
      !isa<ReturnInst>(F->front().front()) || verifyModule(*M))
    return O{{"error", "expected embedded void stub"}};
  Attribute Range = F->getFnAttribute(Attribute::VScaleRange);
  SourceMgr SM;
  SM.AddNewSourceBuffer(MemoryBuffer::getMemBuffer(Text), SMLoc());
  LLLexer Lex(Text, SM, Error, Context);
  if (!matchesRangeCount(Lex, Name, Range.isValid()))
    return O{{"error", "ambiguous vscale range"}};
  if (!Range.isValid())
    return O{{"bound", nullptr}};
  auto Max = Range.getVScaleRangeMax();
  if (Range.getVScaleRangeMin() != 1 || !Max || *Max > 9999)
    return O{{"error", "unsupported vscale range"}};
  return O{{"bound", *Max}};
}

O projectVScale(const O &Request, bool BoundOnly) {
  auto Name = Request.getString("name");
  const A *Modules = Request.getArray("modules");
  if (!Name || !Modules)
    return O{{"error", "expected embedded modules and function name"}};
  O Range = vscaleBound(*Modules, *Name);
  if (BoundOnly || Range.get("error"))
    return Range;

  constexpr StringLiteral Key = "$vscale_input";
  Regex Scale(("^" + VReg +
               R"(:_\((i(8|16|32|64))\) = G_VSCALE (i[0-9]+) (-?[0-9]{1,20})$)")
                  .str());
  SmallVector<StringRef> Match;
  std::string Prefix = "%scale";
  StringRef Type;
  unsigned Width = 0;
  for (StringRef Side : {"base", "head"}) {
    const A *Block = Request.getArray(Side);
    if (!Block || Block->empty())
      return O{{"error", "missing vscale block"}};
    for (const V &Item : *Block) {
      auto Line = Item.getAsString();
      if (!Line || Line->contains('\n') || Line->contains(Key))
        return O{{"error", "invalid vscale input"}};
      while (Line->contains(Prefix))
        Prefix += "_";
      if (!Line->contains("G_VSCALE"))
        continue;
      if (!Scale.match(*Line, &Match) || Match[2] != Match[4] ||
          (!Type.empty() && Type != Match[2]) ||
          Match[3].getAsInteger(10, Width))
        return O{{"error", "expected unflagged same-width G_VSCALE"}};
      Type = Match[2];
      StringRef Factor = Match[5];
      bool Negative = Factor.consume_front("-");
      uint64_t Magnitude;
      if (Factor.getAsInteger(10, Magnitude) ||
          (Negative ? Magnitude > (uint64_t(1) << (Width - 1))
                    : !isUIntN(Width, Magnitude)))
        return O{{"error", "vscale multiplier out of range"}};
    }
  }
  unsigned Bound = Range.getInteger("bound").value_or(0);
  if (!Width || !isUIntN(Width, Bound))
    return O{{"error", "unsupported vscale range"}};

  // Use one physical input for both sides. For a power-of-two maximum,
  // masking and adding one reaches exactly the closed interval [1, Max].
  O Pair{{"fixture", true}, {"original", false}};
  std::string Def = (":_(" + Type + ") = ").str();
  for (StringRef Side : {"base", "head"}) {
    const A &Block = array(Request, Side);
    A Lines{Block.front()};
    size_t Start = 1;
    if (Block.size() > 1 && Block[1].getAsString()->starts_with("liveins:"))
      Lines.push_back(Block[Start++]);
    Lines.push_back((Prefix + Def + "COPY " + Key).str());
    std::string Value = Prefix;
    for (size_t I = Start; I < Block.size(); ++I) {
      if (!Scale.match(*Block[I].getAsString(), &Match)) {
        Lines.push_back(Block[I]);
        continue;
      }
      if (Bound && Value == Prefix) {
        Lines.push_back((Prefix + "mask" + Def + "G_AND " + Prefix + ", " +
                         Type + " " + utostr(Bound - 1))
                            .str());
        Value += "val";
        Lines.push_back(
            (Value + Def + "G_ADD " + Prefix + "mask, " + Type + " 1").str());
      }
      Lines.push_back(
          (Match[1] + Def + "G_MUL " + Value + ", " + Type + " " + Match[5])
              .str());
    }
    Pair[Side] = std::move(Lines);
  }
  O Result = projectSlices(Pair);
  if (Result.get("error"))
    return Result;
  auto &Info = *Result.getObject("info");
  const A &Inputs = array(Info, "inputs");
  auto It = llvm::find(Inputs, Key);
  if (!array(Info, "memory").empty() || It == Inputs.end())
    return O{{"error", "expected observable pure vscale arithmetic"}};
  unsigned Index = It - Inputs.begin();
  Info["scope"] = "scalar result with shared symbolic vscale";
  Info["vscaleInput"] = Index;
  Info["vscaleRange"] =
      Bound ? V(A{1, Bound}) : V("all bit patterns, including zero");
  return O{{"rewrite", str(Result, "inputs") + "pre %in" + utostr(Index) +
                           " defined\n" + str(Result, "src") + "=>\n" +
                           str(Result, "dst")},
           {"info", std::move(Info)}};
}
} // namespace mir
