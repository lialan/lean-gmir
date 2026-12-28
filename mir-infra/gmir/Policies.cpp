//===- Policies.cpp - Explicit target policy projections ------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "Driver.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/FormatVariadic.h"
#include "llvm/Support/Regex.h"
#include <numeric>

namespace mir {
namespace {
// These inputs describe policy decisions, not LLVM MachineFunctions. Only
// decoded numbers, booleans and fixed constructors may enter a Lean term.
using Lines = ArrayRef<StringRef>;
using Fields = SmallVector<StringRef>;
struct Policy {
  StringRef Model;
  std::string Term;
};

} // namespace

[[noreturn]] static void mismatch() {
  unsupportedRewrite("unsupported or mismatched policy projection");
}

static unsigned number(StringRef Field) {
  unsigned Value;
  if (Field.getAsInteger(10, Value))
    mismatch();
  return Value;
}

static bool reg(StringRef Name) {
  static const Regex Register("^%([a-zA-Z_][a-zA-Z_0-9]*|0|[1-9][0-9]*)$");
  return Register.match(Name);
}

static Policy splat(Lines L) {
  Fields F;
  if (L.size() != 2 ||
      !Regex("^policy splat i([1-9][0-9]{0,3}) (-?[0-9]+) == (-?[0-9]{1,20})$")
           .match(L[0], &F))
    mismatch();
  unsigned W = number(F[1]);
  int64_t K;
  if (W > 1024 || F[3].getAsInteger(10, K))
    mismatch();
  auto Digits = F[2];
  bool Negative = Digits.consume_front("-");
  APInt Bits;
  if (Digits.size() > 310 || Digits.getAsInteger(10, Bits))
    mismatch();
  if (Bits.getActiveBits() > W ||
      (Negative && Bits.getActiveBits() == W && !Bits.isPowerOf2()))
    mismatch();
  Bits = Bits.zextOrTrunc(W);
  if (Negative)
    Bits.negate();
  bool Hit = Bits.isSignedIntN(64) && Bits.getSExtValue() == K;
  if (L[1] != (Hit ? "=> true" : "=> false"))
    mismatch();
  return {"splat",
          formatv("Policies.splat {0} {1} ({2}) {3} (by decide) (by decide)", W,
                  toString(Bits, 10, false), K, Hit)};
}

static Policy stack(Lines L) {
  Fields F;
  if (L.size() != 2 ||
      !Regex("^policy stack ([iv])[1-9][0-9]{0,5}:([0-9]{1,8}):([0-9]{1,8}) "
             "stack ([0-9]{1,8}) min ([0-9]{1,8}) stride ([0-9]{1,8})$")
           .match(L[0], &F))
    mismatch();
  bool Vector = F[1] == "v";
  unsigned ABI = number(F[2]), Pref = number(F[3]), Cap = number(F[4]);
  unsigned Minimum = number(F[5]), Stride = number(F[6]);
  if (ABI < 8 || Pref < ABI || !Stride || !isPowerOf2_32(ABI) ||
      !isPowerOf2_32(Pref) || !isPowerOf2_32(Cap) || !isPowerOf2_32(Minimum))
    mismatch();
  Pref /= 8;
  unsigned Chosen = std::max(Minimum, Vector ? std::min(Pref, Cap) : Pref);
  unsigned Access = std::gcd(Chosen, Stride);
  if (L[1] != formatv("=> align {0} access {1}", Chosen, Access).str())
    mismatch();
  return {"stack",
          formatv("Policies.stack {0} {1} {2} {3} {4} {5} {6} (by decide)",
                  Vector, Pref, Cap, Minimum, Stride, Chosen, Access)};
}

static Policy fragments(Lines L) {
  Fields H, Merge, Debug;
  if (L.size() < 5 || L.size() > 68 || L[3] != "=>" ||
      !Regex("^policy debug (LE|BE) piece ([1-9][0-9]{0,3})$")
           .match(L[0], &H) ||
      !Regex("^([^ ]+) = G_(MERGE_VALUES|BUILD_VECTOR|CONCAT_VECTORS) (.+)$")
           .match(L[1], &Merge) ||
      !Regex("^DBG_VALUE ([^,]+), (![0-9]+), fragment ([0-9]{1,9}), "
             "([1-9][0-9]{0,8})$")
           .match(L[2], &Debug) ||
      !reg(Merge[1]) || Merge[1] != Debug[1])
    mismatch();
  Fields Sources;
  Merge[3].split(Sources, ", ");
  unsigned Count = Sources.size(), Size = number(H[2]);
  unsigned Base = number(Debug[3]), Length = number(Debug[4]);
  bool Mirror = H[1] == "BE" && Merge[2] == "MERGE_VALUES";
  if (Count < 2 || Count > 64 || Length > Count * Size ||
      (H[1] == "BE" && Length != Count * Size))
    mismatch();
  Strings Parts;
  for (unsigned I = 0; I < Count; ++I) {
    if (!reg(Sources[I]) || Sources[I] == Merge[1])
      mismatch();
    if (I * Size >= Length)
      continue;
    unsigned Off = Base + (Mirror ? Count - 1 - I : I) * Size;
    unsigned N = std::min(Size, Length - I * Size);
    if (I + 4 >= L.size() ||
        L[I + 4] != formatv("DBG_VALUE {0}, {1}, fragment {2}, {3}", Sources[I],
                            Debug[2], Off, N)
                        .str())
      mismatch();
    Parts.push_back(formatv("({0}, {1}, {2})", I, Off, N));
  }
  if (Parts.size() + 4 != L.size())
    mismatch();
  return {"salvage",
          formatv("Policies.salvage {0} {1} {2} {3} {4} [{5}] (by decide)",
                  Mirror, Count, Size, Base, Length, join(Parts, ", "))};
}

static Policy splitLoad(Lines L) {
  Fields F;
  if (L.size() < 4 || L[1] != "=>" ||
      !Regex("^policy volatile scalarize <([1-9][0-9]?) x i(8|16|32|64)>$")
           .match(L[0], &F))
    mismatch();
  unsigned N = number(F[1]), Size = number(F[2]) / 8;
  if (L.size() != N + 2)
    mismatch();
  Strings Events;
  for (unsigned I = 0; I < N; ++I) {
    if (L[I + 2] != formatv("volatile load {0} at {1}", Size, I * Size).str())
      mismatch();
    Events.push_back(formatv("({0}, {1})", I * Size, Size));
  }
  return {"splitLoad", formatv("Policies.splitLoad {0} {1} [{2}] (by decide)",
                               N, Size, join(Events, ", "))};
}

static Policy shuffle(Lines L) {
  Fields F, Mask;
  if (L.size() != 2 ||
      !Regex("^policy st([234]) <([24]) x i32> shufflemask\\((.+)\\)$")
           .match(L[0], &F))
    mismatch();
  unsigned Count = number(F[1]), N = number(F[2]);
  F[3].split(Mask, ", ");
  if (Mask.size() != Count * N)
    mismatch();
  Strings Parts, Lanes;
  for (unsigned I = 0; I < Count; ++I)
    Parts.push_back(utostr(I));
  std::string Witness;
  for (unsigned I = 0; I < Mask.size(); ++I) {
    if (Mask[I] == "undef") {
      Lanes.emplace_back("none");
      continue;
    }
    unsigned Src = number(Mask[I]), Dst = (I % Count) * N + I / Count;
    if (Src >= Mask.size() || Mask[I] != utostr(Src))
      mismatch();
    Lanes.push_back("some " + utostr(Src));
    if (Src != Dst && Witness.empty())
      Witness = formatv(" {0} {1} {2}", I, Src, Dst);
  }
  if (L[1] != (Witness.empty() ? "=> compatible" : "=> reject"))
    mismatch();
  StringRef Name = Witness.empty() ? "shuffle" : "shuffleMismatch";
  return {Name, formatv("Selection.{0} {1} [{2}] [{3}]{4} (by decide)", Name, N,
                        join(Parts, ", "), join(Lanes, ", "), Witness)};
}

static Policy mipsBank(Lines L) {
  Fields H;
  if (L.size() < 3 || L.size() > 66 ||
      !Regex("^policy mips (load|store) s(8|16|32|64) (.+)$").match(L[0], &H) ||
      !reg(H[3]))
    mismatch();
  unsigned Mem = number(H[2]), W = std::max(32u, Mem);
  StringRef Root = H[3], Start;
  if (H[1] == "load")
    Start = Root;
  std::map<StringRef, StringRef> Parents;
  SmallVector<std::pair<StringRef, bool>> Ends;
  Regex Hint(
      "^([^ ]+) = G_ASSERT_(ZEXT|SEXT|ALIGN) ([^,]+), ([1-9][0-9]{0,8})$");
  Regex Copy("^([^ ]+) = COPY ([^ ]+)$");
  Regex End("^(def|use) ([^ ]+) (fpr|gpr|G_UNMERGE_VALUES)$");
  for (auto Line : L.drop_front().drop_back()) {
    Fields F;
    StringRef Src;
    if (Hint.match(Line, &F)) {
      unsigned N = number(F[4]);
      if (F[2] == "ALIGN" ? !isPowerOf2_32(N) : N >= W)
        mismatch();
      Src = F[3];
    } else if (Copy.match(Line, &F)) {
      Src = F[2];
    } else if (End.match(Line, &F)) {
      bool Def = F[1] == "def";
      if (!reg(F[2]) || (F[3] == "G_UNMERGE_VALUES" && (Def || W != 64)))
        mismatch();
      if (Def) {
        if (!Start.empty())
          mismatch();
        Start = F[2];
      }
      Ends.emplace_back(Def ? Root : F[2], F[3] == "fpr");
      continue;
    } else {
      mismatch();
    }
    if (!reg(F[1]) || !reg(Src) || !Parents.emplace(F[1], Src).second)
      mismatch();
  }
  if (Start.empty() || Parents.count(Start) || Ends.empty())
    mismatch();
  // Every hint must lie on a path from the unique definition to an
  // endpoint. Neither an unrelated copy chain nor a cycle is evidence.
  std::set<StringRef> Visited;
  Strings Paths;
  bool FP = Mem >= 32 && Ends.front().second;
  for (auto [Name, IsFP] : Ends) {
    unsigned Depth = 0;
    while (Name != Start) {
      auto It = Parents.find(Name);
      if (It == Parents.end() || Depth >= Parents.size())
        mismatch();
      Visited.insert(Name);
      Name = It->second;
      ++Depth;
    }
    if (Mem >= 32 && FP != IsFP)
      mismatch();
    Paths.push_back(formatv("({0}, {1})", Depth, IsFP));
  }
  if (Visited.size() != Parents.size() ||
      L.back() != (FP ? "=> fpr" : "=> gpr"))
    mismatch();
  return {"mipsBank", formatv("Policies.mipsBank {0} {1} [{2}] {3} (by decide)",
                              W, Mem, join(Paths, ", "), FP)};
}

static Policy maskPhi(Lines L) {
  Fields H;
  if (L.size() < 4 || L.size() > 66 ||
      !Regex("^policy wave (32|64)$").match(L[0], &H))
    mismatch();
  auto Width = H[1];
  Regex Def(("^(bb\\.[0-9]+) ([^:]+):i" + Width +
             " = (SI_IF|SI_ELSE|IF_BREAK|COPY (.+))$")
                .str());
  Regex Loop("^(bb\\.[0-9]+) SI_LOOP (.+)$");
  Regex Edge("^([^ ]+) %(bb\\.[0-9]+)$");
  struct Origin {
    StringRef Block, Name, Op;
  };
  std::map<StringRef, Origin> Origins;
  std::map<StringRef, StringRef> Loops;
  for (auto Line : L.drop_front().drop_back(2)) {
    Fields F;
    if (Loop.match(Line, &F)) {
      auto It = Origins.find(F[2]);
      if (It == Origins.end() || !Loops.emplace(F[1], It->second.Name).second)
        mismatch();
      continue;
    }
    if (!Def.match(Line, &F) || !reg(F[2]) || Loops.count(F[1]))
      mismatch();
    Origin Value{F[1], F[2], F[3]};
    if (!F[4].empty()) {
      auto It = Origins.find(F[4]);
      if (It == Origins.end() || It->second.Block != F[1])
        mismatch();
      Value = It->second;
    }
    if (!Origins.emplace(F[2], Value).second)
      mismatch();
  }
  auto [Dst, Args] = L[L.size() - 2].split((":i" + Width + " = G_PHI ").str());
  if (!reg(Dst) || Origins.count(Dst) ||
      L.back() != ("=> uniform " + Dst).str())
    mismatch();
  Fields Incoming;
  Args.split(Incoming, ", ");
  std::set<StringRef> Blocks;
  Strings Masks;
  for (auto Pair : Incoming) {
    Fields F;
    if (!Edge.match(Pair, &F) || !Blocks.insert(F[2]).second)
      mismatch();
    auto It = Origins.find(F[1]);
    if (It == Origins.end() || It->second.Block != F[2])
      mismatch();
    const auto &Source = It->second;
    if (Source.Op == "IF_BREAK") {
      if (Loops[F[2]] != Source.Name)
        mismatch();
      Masks.emplace_back(".loop");
    } else {
      Masks.emplace_back(Source.Op == "SI_IF" ? ".savedIf" : ".savedElse");
    }
  }
  return {"maskPhi", formatv("Policies.maskPhi {0} [{1}] (by decide)", Width,
                             join(Masks, ", "))};
}

static Policy project(const A &Source) {
  Fields L;
  for (const auto &Line : Source)
    L.push_back(*Line.getAsString());
  if (L.empty())
    mismatch();
  auto Kind = L[0].split(' ').second.split(' ').first;
  if (Kind == "splat")
    return splat(L);
  if (Kind == "stack")
    return stack(L);
  if (Kind == "debug")
    return fragments(L);
  if (Kind == "volatile")
    return splitLoad(L);
  if (Kind == "mips")
    return mipsBank(L);
  if (Kind == "wave")
    return maskPhi(L);
  return shuffle(L);
}

O bindPolicy(StringRef Text) {
  Fields Raw;
  Text.split(Raw, '\n');
  A Source;
  for (auto Line : Raw)
    if (!Line.trim().empty())
      Source.push_back(Line.trim().str());
  auto P = project(Source);
  return O{{"dag",
            O{{"model", P.Model}, {"mir", O{{"policy", std::move(Source)}}}}}};
}

std::string policyTerm(const O &Dag) {
  auto P = project(array(object(Dag, "mir"), "policy"));
  require(Dag.getString("model") == P.Model, "policy model mismatch");
  return P.Term;
}
} // namespace mir
