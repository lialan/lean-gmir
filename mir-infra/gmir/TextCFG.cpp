//===- TextCFG.cpp - Project acyclic MIR to guarded values ----------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "TextMIR.h"
#include "llvm/ADT/MapVector.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/Regex.h"
#include <iterator>
#include <set>

namespace mir {
namespace {
struct InstructionText {
  SmallVector<StringRef, 2> Defs;
  StringRef RHS, Phi;
};

struct BlockText {
  SmallVector<StringRef> Body, Destinations;
  std::set<StringRef> Predecessors;
  SmallVector<InstructionText> Code;
  StringRef Condition, Return;
  MapVector<StringRef, StringRef> Outputs;
};

struct ReturnText {
  StringRef Op;
  MapVector<StringRef, std::pair<std::string, StringRef>> Outputs;
};

class CFGProjection {
  MapVector<StringRef, BlockText> Blocks;
  DenseMap<StringRef, StringRef> Types;
  std::set<StringRef> Visited, Path;
  unsigned Visits = 0;
  Regex Phi{("^" + VReg + R"(:_\()" + RegType + R"(\) = G_PHI (.+)$)").str()};
  Regex Incoming{
      ("^" + VReg + R"((\()" + RegType + R"(\))?, %bb\.([0-9]+)$)").str()};
  Regex Physical{R"(^COPY \$[a-zA-Z_0-9]+$)"};
  Regex Register{VReg};
  using Environment = DenseMap<StringRef, std::string>;
  A Lines{"bb.0:"};

  std::string parse(ArrayRef<StringRef> Input);
  std::string walk(StringRef Key, StringRef From, Environment Env,
                   ReturnText &Result);

public:
  O flatten(ArrayRef<StringRef> Input);
};
} // namespace

std::string CFGProjection::parse(ArrayRef<StringRef> Input) {
  Regex Label(R"(^bb\.([0-9]+)[^:]*:$)");
  Regex Successor(R"(^%bb\.([0-9]+)(\(0x[0-9a-fA-F]+\))?$)");
  Regex Return(
      R"(^(RET_ReallyLR|PseudoRET|RetRA|SI_RETURN|SI_RETURN_TO_EPILOG)( implicit \$[a-zA-Z_0-9]+(, implicit \$[a-zA-Z_0-9]+)*)?$)");
  Regex Branch(R"(^G_BR %bb\.([0-9]+)$)");
  Regex Cond(("^G_BRCOND " + VReg + R"((\([is]1\))?, %bb\.([0-9]+)$)").str());
  Regex Output(
      (R"(^(\$[a-zA-Z_0-9]+) = COPY )" + VReg + R"(\()" + RegType + R"(\)$)")
          .str());
  Regex Def(("^" + VReg + R"(:_\()" + RegType + R"(\)$)").str());
  Regex Trap(R"(::|(^|[^A-Za-z_0-9])G_([SU](DIV|REM)|BR))");
  SmallVector<StringRef> M;
  for (StringRef Line : Input) {
    if (Label.match(Line, &M)) {
      if (!Blocks.try_emplace(M[1]).second)
        return "duplicate block";
      if (Blocks.size() > 64)
        return "CFG block limit";
    } else {
      if (Blocks.empty())
        return "expected machine block";
      Blocks.back().second.Body.push_back(Line);
    }
  }
  if (Blocks.empty())
    return "CFG block limit";

  for (auto *It = Blocks.begin(); It != Blocks.end(); ++It) {
    auto &[Key, Block] = *It;
    ArrayRef<StringRef> Body = Block.Body;
    std::set<StringRef> Declared;
    if (!Body.empty() && Body.front().starts_with("successors:")) {
      SmallVector<StringRef> Items;
      Body.front().split(':').second.split(Items, ',');
      for (StringRef Item : Items) {
        if (!Successor.match(Item.trim(), &M))
          return "bad successor";
        Declared.insert(M[1]);
      }
      Body = Body.drop_front();
    }
    if (!Body.empty() && Body.front().starts_with("liveins:")) {
      if (It != Blocks.begin())
        return "non-entry physical live-in";
      Body = Body.drop_front();
    }
    auto &Dests = Block.Destinations;
    if (!Body.empty() && Return.match(Body.back())) {
      Block.Return = Body.back();
      Body = Body.drop_back();
    } else {
      StringRef Target;
      if (!Body.empty() && Branch.match(Body.back(), &M)) {
        Target = M[1];
        Body = Body.drop_back();
      } else if (std::next(It) != Blocks.end()) {
        Target = std::next(It)->first;
      }
      if (!Body.empty() && Cond.match(Body.back(), &M)) {
        Block.Condition = M[1];
        Dests.push_back(M[3]);
        Body = Body.drop_back();
      }
      Dests.push_back(Target);
    }
    if (!Declared.empty() &&
        Declared != std::set<StringRef>(Dests.begin(), Dests.end()))
      return "inconsistent CFG successors";
    for (StringRef Dest : Dests) {
      auto *Found = Blocks.find(Dest);
      if (Found == Blocks.end())
        return "unknown CFG destination";
      Found->second.Predecessors.insert(Key);
    }
    bool SeenNonPhi = false;
    std::set<StringRef> Copied;
    for (StringRef Line : Body) {
      InstructionText Inst;
      if (Phi.match(Line, &M)) {
        if (SeenNonPhi)
          return "PHI after non-PHI";
        Inst.Phi = M[3];
      } else {
        SeenNonPhi = true;
      }
      if (!Block.Return.empty() && Output.match(Line, &M)) {
        if (!Block.Outputs.try_emplace(M[1], M[2]).second)
          return "duplicate return copy";
        Copied.insert(M[2]);
        continue;
      }
      if (!Block.Outputs.empty() && Line.contains('$'))
        return "physical use after return copy";
      auto [LHS, RHS] = Line.split(" = ");
      if (RHS.empty() || Trap.match(Line))
        return "CFG needs pure, non-trapping instructions";
      Inst.RHS = RHS;
      SmallVector<StringRef> Bindings;
      LHS.split(Bindings, ',');
      for (StringRef Binding : Bindings) {
        if (!Def.match(Binding.trim(), &M))
          return "expected typed register, got " + Binding.trim().str();
        if (!Types.try_emplace(M[1], M[2]).second)
          return "multiple SSA definitions";
        if (Copied.count(M[1]))
          return "return copy before definition";
        Inst.Defs.push_back(M[1]);
      }
      Block.Code.push_back(std::move(Inst));
    }
  }
  return {};
}

// Each path gets fresh SSA definitions. Read PHIs in the predecessor's
// environment, then guard the returned values so only the selected path
// can contribute poison. Do not speculate memory operations or division.
std::string CFGProjection::walk(StringRef Key, StringRef From, Environment Env,
                                ReturnText &Result) {
  if (!Path.insert(Key).second)
    return "cyclic CFG";
  if (++Visits > 128)
    return "CFG path expansion limit";
  Visited.insert(Key);
  const auto &Block = Blocks.find(Key)->second;
  const auto Entry = Env;
  SmallVector<StringRef> M;
  for (const auto &Inst : Block.Code) {
    std::string RHS;
    if (!Inst.Phi.empty()) {
      StringRef Type = Types.lookup(Inst.Defs.front());
      DenseMap<StringRef, StringRef> Values;
      SmallVector<StringRef> Parts;
      Inst.Phi.split(Parts, ", ");
      if (Parts.size() % 2)
        return "invalid PHI incoming value";
      for (size_t I = 0; I < Parts.size(); I += 2) {
        auto Pair =
            StringRef(Parts[I].begin(), Parts[I + 1].end() - Parts[I].begin());
        if (!Incoming.match(Pair, &M) || Types.lookup(M[1]) != Type ||
            (!M[3].empty() && M[3] != Type) ||
            !Values.try_emplace(M[4], M[1]).second)
          return "invalid PHI incoming value";
      }
      if (From.empty() || Values.size() != Block.Predecessors.size() ||
          !llvm::all_of(Block.Predecessors,
                        [&](StringRef P) { return Values.contains(P); }))
        return "incomplete PHI predecessors";
      StringRef Reg = Values.lookup(From);
      if (!Entry.contains(Reg))
        return "non-dominating definition " + Reg.str();
      RHS = ("COPY " + Entry.lookup(Reg) + "(" + Type + ")").str();
    } else {
      StringRef Rest = Inst.RHS;
      if (Rest.contains('$') && (!From.empty() || !Physical.match(Rest)))
        return "physical register inside CFG";
      while (Register.match(Rest, &M)) {
        if (!Env.contains(M[0]))
          return "non-dominating definition " + M[0].str();
        RHS += Rest.take_front(M[0].begin() - Rest.begin());
        RHS += Env.lookup(M[0]);
        Rest = Rest.drop_front(M[0].end() - Rest.begin());
      }
      RHS += Rest;
    }
    Strings LHS;
    for (auto [I, Reg] : enumerate(Inst.Defs)) {
      auto Name = "%p" + utostr(Lines.size()) + "_" + utostr(I);
      Env[Reg] = Name;
      LHS.push_back((Name + ":_(" + Types.lookup(Reg) + ")").str());
    }
    Lines.push_back(join(LHS, ", ") + " = " + RHS);
  }
  if (!Block.Return.empty()) {
    if (Block.Outputs.empty())
      return "missing CFG return value";
    Result.Op = Block.Return;
    for (auto [Phys, Reg] : Block.Outputs) {
      if (!Env.contains(Reg))
        return "non-dominating definition " + Reg.str();
      Result.Outputs[Phys] = {Env.lookup(Reg), Types.lookup(Reg)};
    }
  } else {
    if (auto Error = walk(Block.Destinations.front(), Key, Env, Result);
        !Error.empty())
      return Error;
    StringRef Cond = Block.Condition;
    if (!Cond.empty()) {
      StringRef Type = Types.lookup(Cond);
      if (Type != "i1" && Type != "s1")
        return "invalid branch condition type";
      if (!Env.contains(Cond))
        return "non-dominating definition " + Cond.str();
      ReturnText Other;
      if (auto Error = walk(Block.Destinations.back(), Key, Env, Other);
          !Error.empty())
        return Error;
      if (Result.Op != Other.Op ||
          Result.Outputs.size() != Other.Outputs.size())
        return "different CFG return boundaries";
      for (auto &[Phys, Port] : Result.Outputs) {
        auto *Found = Other.Outputs.find(Phys);
        if (Found == Other.Outputs.end())
          return "different CFG return boundaries";
        auto &[Name, Ty] = Port;
        auto &[Value, OtherTy] = Found->second;
        if (Ty != OtherTy)
          return "different CFG return types";
        std::string Select = "%select" + utostr(Lines.size());
        Lines.push_back((Select + ":_(" + Ty + ") = G_SELECT " +
                         Env.lookup(Cond) + "(" + Type + "), " + Name + ", " +
                         Value)
                            .str());
        Name = std::move(Select);
      }
    }
  }
  Path.erase(Key);
  return {};
}

O CFGProjection::flatten(ArrayRef<StringRef> Input) {
  if (auto Error = parse(Input); !Error.empty())
    return O{{"error", std::move(Error)}};
  // Check even dead operand types before erasing them for fixture comparison.
  Regex Use((VReg + R"(\()" + RegType + R"(\))").str());
  SmallVector<StringRef> M;
  A Printed;
  for (StringRef Rest : Input) {
    if (Rest.starts_with("successors:"))
      continue;
    std::string Line;
    while (Use.match(Rest, &M)) {
      if (Types.lookup(M[1]) != M[2])
        return O{{"error", "inconsistent CFG operand type " + M[1].str()}};
      Line += Rest.take_front(M[1].end() - Rest.begin());
      Rest = Rest.drop_front(M[0].end() - Rest.begin());
    }
    Line += Rest;
    Printed.push_back(std::move(Line));
  }
  ReturnText Result;
  if (auto Error = walk(Blocks.front().first, {}, {}, Result); !Error.empty())
    return O{{"error", std::move(Error)}};
  if (Visited.size() != Blocks.size())
    return O{{"error", "unreachable blocks"}};
  for (const auto &[Phys, Port] : Result.Outputs)
    Lines.push_back(
        (Phys + " = COPY " + Port.first + "(" + Port.second + ")").str());
  Lines.push_back(Result.Op.str());
  return O{{"lines", std::move(Lines)}, {"printed", std::move(Printed)}};
}

O flattenMIR(ArrayRef<StringRef> Input) {
  return CFGProjection().flatten(Input);
}
} // namespace mir
