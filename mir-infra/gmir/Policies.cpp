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
#include <algorithm>
#include <numeric>
#include <set>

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

static Policy constantBank(Lines L) {
  Fields F;
  if (L.size() != 4 || L[0] != "banks amdgpu ordinary" ||
      !Regex(
           R"(^([^:]+):_\(s(16|32|64)\) = (G_F?CONSTANT) (bits|i)(16|32|64) (-?[0-9]{1,20})$)")
           .match(L[1], &F) ||
      !reg(F[1]) || F[2] != F[5] || (F[3] == "G_FCONSTANT") != (F[4] == "bits"))
    mismatch();
  unsigned Width = number(F[2]);
  auto Digits = F[6];
  bool Negative = Digits.consume_front("-");
  uint64_t Magnitude;
  if (Digits.getAsInteger(10, Magnitude) || !isUIntN(Width, Magnitude) ||
      (Negative && Magnitude > (uint64_t(1) << (Width - 1))))
    mismatch();
  auto Uses = L[2];
  if (!Uses.consume_front(("uses " + F[1] + " = ").str()))
    mismatch();
  Fields Users;
  if (Uses != "none")
    Uses.split(Users, ", ");
  if (Users.size() > 64)
    mismatch();
  Strings Kinds;
  for (auto User : Users) {
    if (User == "divergent G_PHI")
      Kinds.emplace_back(".divergentPhi");
    else if (User == "uniform G_PHI")
      Kinds.emplace_back(".uniformPhi");
    else if (User == "other")
      Kinds.emplace_back(".other");
    else
      mismatch();
  }
  bool Vector = !Users.empty() && llvm::all_of(Users, [](StringRef User) {
    return User == "divergent G_PHI";
  });
  if (L[3] != formatv("=> {0} {1}", Vector ? "vgpr" : "sgpr", F[1]).str())
    mismatch();
  return {"constantBank",
          formatv("Legalizer.constantBank {0} [{1}] {2} (by decide)", Width,
                  join(Kinds, ", "), Vector)};
}

static Policy x86Vector(Lines L) {
  Fields F;
  if (L.size() != 4 || L[2] != "=>" ||
      !Regex("^x86 (sse2|ssse3|avx|avx2|avx512f|avx512vl|avx512bw)$")
           .match(L[0]) ||
      !Regex("^G_(ABS|SMULH|UMULH) <([1-9][0-9]{0,3}) x s(8|16|32|64)>$")
           .match(L[1], &F))
    mismatch();
  auto CPU = L[0].drop_front(4);
  unsigned N = number(F[2]), W = number(F[3]);
  bool AVX512 = CPU.starts_with("avx512");
  bool AVX2 = AVX512 || CPU == "avx2";
  if (F[1] == "ABS" ? CPU == "sse2" || (W == 64 && !AVX512) : W != 16)
    mismatch();
  bool Wide = W >= 32 ? AVX512 : CPU == "avx512bw";
  unsigned Bits = Wide ? 512 : AVX2 ? 256 : 128;
  unsigned Size = std::clamp(N, 128 / W, Bits / W);
  if (!isPowerOf2_32(Size) || (W == 64 && Size < 8 && CPU != "avx512vl"))
    mismatch();
  StringRef Action = N == Size ? "legal" : N < Size ? "pad" : "split";
  if (L[3] != formatv("{0} G_{1} <{2} x s{3}>", Action, F[1], Size, W).str())
    mismatch();
  return {"x86Vector",
          formatv("X86.vector .{0} .{1} {2} {3} {4} (by decide) (by decide)",
                  CPU, F[1].lower(), W, N, Size)};
}

static Policy buildBytes(Lines L) {
  if (L.size() < 5 || L.size() > 20 || L[0] != "select x86 sse4.1 v16i8" ||
      L[2] != "=>")
    mismatch();
  auto Source = L[1], Base = L[3];
  if (!Source.consume_front("G_BUILD_VECTOR ") || !Base.consume_front("base "))
    mismatch();
  Fields Lanes, Initial;
  Source.split(Lanes, ", ");
  if (Base == "undef")
    Initial.assign(16, Base);
  else
    Base.split(Initial, ", ");
  if (Lanes.size() != 16 || Initial.size() != 16)
    mismatch();

  // Quantify over a byte for every distinct input or literal. Keep undef
  // as a wildcard only on the source side of the coverage check.
  std::map<StringRef, unsigned> IDs;
  auto Encode = [&](Lines Values, bool Pool) {
    Strings Terms;
    for (auto Value : Values) {
      if (Value == "undef") {
        Terms.emplace_back("none");
        continue;
      }
      if ((Pool || !reg(Value)) && (Value.size() > 3 || number(Value) > 255))
        mismatch();
      unsigned ID = IDs.try_emplace(Value, IDs.size()).first->second;
      Terms.push_back("some " + utostr(ID));
    }
    return join(Terms, ", ");
  };
  auto Inputs = Encode(Lanes, false);
  auto Constants = Encode(Initial, true);
  Regex Insert("^(G_PINSR|PINSRB) anyext ([^,]+), ([0-9]|1[0-5])$");
  Strings Writes;
  for (auto Line : L.drop_front(4)) {
    Fields F;
    if (!Insert.match(Line, &F))
      mismatch();
    unsigned Index = number(F[3]);
    if (F[2] == "undef" || Lanes[Index] != F[2])
      mismatch();
    Initial[Index] = F[2];
    Writes.push_back(formatv("({0}, {1})", Index, IDs.at(F[2])));
  }
  for (auto [Old, New] : llvm::zip_equal(Lanes, Initial))
    if (Old != "undef" && Old != New)
      mismatch();
  return {"buildBytes",
          formatv("Selection.buildBytes [{0}] [{1}] [{2}] (by decide)", Inputs,
                  Constants, join(Writes, ", "))};
}

// Project one opaque DS event. M0 and SCC are dead after selection.
static Policy dsEvent(Lines L) {
  Fields F;
  if (L.size() < 4 || L[2] != "=>" ||
      !Regex("^([^:]+):vgpr\\(s32\\) = G_INTRINSIC_W_SIDE_EFFECTS "
             "intrinsic\\(@llvm\\.amdgcn\\.ds\\.(append|consume)\\), "
             "p([23]) ([0-9]{1,5}|%[^:]+:sgpr\\(aligned-u16\\))$")
           .match(L[1], &F) ||
      !reg(F[1]))
    mismatch();
  bool Append = F[2] == "append";
  auto Op = formatv("{0}:vgpr_32 = DS_{1} ", F[1], F[2].upper()).str();
  bool Dynamic = F[4].starts_with("%");
  unsigned Address = Dynamic ? 0 : number(F[4]);
  if (Address >= 65536 || Address % 4)
    mismatch();
  if (F[3] == "3") {
    bool Init = L[0] == "ds lds init-m0";
    if (Dynamic || (!Init && L[0] != "ds lds") || L.size() != 4u + Init ||
        (Init && L[3] != "$m0 = S_MOV_B32 -1") ||
        L.back() != Op + utostr(Address) + ", 0")
      mismatch();
    return {"lds", formatv("AMDGPU.lds {0} {1} {2} {2} (by decide)", Append,
                           Init, Address)};
  }
  Fields Header;
  if (!Regex("^ds gds size ([0-9]{1,5})$").match(L[0], &Header) ||
      L.back() != Op + "0, 1")
    mismatch();
  unsigned Size = number(Header[1]);
  if (!Size || Size >= 65536)
    mismatch();
  if (!Dynamic) {
    unsigned Packed = (Address << 16) | Size;
    if (L.size() != 5 || L[3] != "$m0 = S_MOV_B32 " + utostr(Packed))
      mismatch();
    return {"constantGDS", formatv("AMDGPU.constantGDS {0} {1} {2} {3} "
                                   "(by decide)",
                                   Append, Size, Address, Packed)};
  }
  if (L.size() != 7)
    mismatch();
  auto Addr = F[4].split(':').first;
  auto High = L[3].split(':').first;
  auto M0 = L[4].split(':').first;
  if (!reg(Addr) || !reg(High) || !reg(M0) ||
      std::set<StringRef>{Addr, High, M0, F[1]}.size() != 4 ||
      L[3] != formatv("{0}:sreg_32 = S_LSHL_B32 {1}, 16", High, Addr).str() ||
      L[4] !=
          formatv("{0}:sreg_32 = S_OR_B32 {1}, {2}", M0, High, Size).str() ||
      L[5] != formatv("$m0 = COPY {0}", M0).str())
    mismatch();
  return {"gds", formatv("AMDGPU.gds {0} {1}", Append, Size)};
}

// Names are local to a side. Duplicate definitions would make matching the
// partial load and its passthrough value ambiguous.
static Fields definitions(Lines Code) {
  Fields Names;
  for (auto Line : Code) {
    auto Name = Line.split(':').first;
    if (!reg(Name) || llvm::is_contained(Names, Name))
      mismatch();
    Names.push_back(Name);
  }
  return Names;
}

// Check a single ordinary, non-wrapping word access. Both displacements
// must fit the selected encoding, including the high byte of the word.
static Policy mipsWord(Lines L) {
  Fields Header, Constant;
  if (L.size() < 17 || !Regex("^mips (micro )?(LE|BE)$").match(L[0], &Header) ||
      L[1] != "bb.0:" || L[9] != "=>" || L[10] != L[1] || L[11] != L[2] ||
      !Regex("^([^:]+):gprb\\(s32\\) = G_CONSTANT i32 (-?[0-9]{1,5})$")
           .match(L[4], &Constant))
    mismatch();
  bool Little = Header[2] == "LE", Load = L[2] == "liveins: $r4";
  unsigned Bits = Header[1].empty() ? 16 : 12;
  int Limit = 1 << (Bits - 1);
  int Offset;
  if (Constant[2].getAsInteger(10, Offset))
    mismatch();
  bool Fold = Offset >= -Limit && Offset + 3 < Limit;
  if ((!Fold && (Offset < 0 || Offset > 65535)) ||
      (!Load && L[2] != "liveins: $r4, $r5") ||
      L.size() != 17u + Load + 2 * !Fold)
    mismatch();
  auto Src = definitions(L.slice(3, 4));
  auto Dst = definitions(L.slice(12, 2 + 2 * Load + 2 * !Fold));
  if (L[3] != formatv("{0}:gprb(p0) = COPY $r4", Src[0]).str() ||
      L[5] !=
          formatv("{0}:gprb(p0) = G_PTR_ADD {1}, {2}", Src[2], Src[0], Src[1])
              .str() ||
      L[12] != formatv("{0}:gpr32 = COPY $r4", Dst[0]).str())
    mismatch();
  auto Base = Dst[0];
  if (!Fold) {
    Base = Dst[2];
    if (L[13] != formatv("{0}:gpr32 = ORi $r0, {1}", Dst[1], Offset).str() ||
        L[14] !=
            formatv("{0}:gpr32 = ADDu {1}, {2}", Base, Dst[0], Dst[1]).str())
      mismatch();
  }
  int Delta = Fold ? 0 : Offset;
  int Left = Offset - Delta + (Little ? 3 : 0);
  int Right = Offset - Delta + (Little ? 0 : 3);
  auto Tail = L.take_back(Load ? 5 : 4);
  if (Load) {
    auto Undef = Dst[Dst.size() - 3], Partial = Dst[Dst.size() - 2];
    if (L[6] != formatv("{0}:gprb(s32) = G_LOAD {1} :: (load (s32), align 1)",
                        Src[3], Src[2])
                    .str() ||
        L[7] != formatv("$r2 = COPY {0}", Src[3]).str() ||
        L[8] != "RetRA implicit $r2" || Tail[4] != L[8] ||
        Tail[0] != formatv("{0}:gpr32 = IMPLICIT_DEF", Undef).str() ||
        Tail[1] !=
            formatv("{0}:gpr32 = LWL {1}, {2}, {3} :: (load (s32), align 1)",
                    Partial, Base, Left, Undef)
                .str() ||
        Tail[2] !=
            formatv("{0}:gpr32 = LWR {1}, {2}, {3} :: (load (s32), align 1)",
                    Dst.back(), Base, Right, Partial)
                .str() ||
        Tail[3] != formatv("$r2 = COPY {0}", Dst.back()).str())
      mismatch();
  } else if (L[6] != formatv("{0}:gprb(s32) = COPY $r5", Src[3]).str() ||
             L[7] != formatv("G_STORE {0}, {1} :: (store (s32), align 1)",
                             Src[3], Src[2])
                         .str() ||
             L[8] != "RetRA" || Tail[3] != L[8] ||
             Tail[0] != formatv("{0}:gpr32 = COPY $r5", Dst.back()).str() ||
             Tail[1] != formatv("SWL {0}, {1}, {2} :: (store (s32), align 1)",
                                Dst.back(), Base, Left)
                            .str() ||
             Tail[2] != formatv("SWR {0}, {1}, {2} :: (store (s32), align 1)",
                                Dst.back(), Base, Right)
                            .str()) {
    mismatch();
  }
  return {"mipsWord", formatv("Mips.word {0} {1} ({2}) {3} ({4}) ({5}) "
                              "(by decide) (by decide) (by decide)",
                              Bits, Little, Offset, Delta, Left, Right)};
}

bool isPolicyRewrite(StringRef Text) {
  Text = Text.ltrim();
  return Text.starts_with("policy ") || Text.starts_with("banks amdgpu ") ||
         Text.starts_with("mips ") || Text.starts_with("ds ") ||
         Text.starts_with("x86 ") || Text.starts_with("select x86 ");
}

static Policy project(const A &Source) {
  Fields L;
  for (const auto &Line : Source)
    L.push_back(*Line.getAsString());
  if (L.empty())
    mismatch();
  if (L[0].starts_with("mips "))
    return mipsWord(L);
  if (L[0].starts_with("ds "))
    return dsEvent(L);
  if (L[0].starts_with("banks "))
    return constantBank(L);
  if (L[0].starts_with("x86 "))
    return x86Vector(L);
  if (L[0].starts_with("select "))
    return buildBytes(L);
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
  auto Kind = Text.ltrim().split(' ').first.str();
  return O{
      {"dag", O{{"model", P.Model}, {"mir", O{{Kind, std::move(Source)}}}}}};
}

std::string policyTerm(const O &Dag) {
  const auto &Input = object(Dag, "mir");
  require(Input.size() == 1, "expected a single policy");
  auto P = project(arr(Input.begin()->second));
  require(Dag.getString("model") == P.Model, "policy model mismatch");
  return P.Term;
}
} // namespace mir
