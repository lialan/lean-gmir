//===- UndefinedUses.cpp - Track shared undefined values ------------------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//
#include "UndefinedUses.h"
#include "Binding.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/IR/IntrinsicsAMDGPU.h"
#include "llvm/IR/IntrinsicsRISCV.h"

namespace mir {
// LangRef "Undefined Values": 'an `undef` "variable" can arbitrarily change its
// value over its "live range"', and the result of an operation on such a value
// can also be undefined ("%A = add %X, undef ... Safe: %A = undef"). The models
// give one value to all uses of a register. The two readings agree if each
// value that depends on an undefined one is read one time, and no instruction
// copies a part of it, so refuse any other function. G_FREEZE gives one value
// to all uses (LangRef, `freeze`). Expander::splitUndefined has both readings
// for the virtual registers that depend on a G_IMPLICIT_DEF or on the high bits
// of a G_ANYEXT. The rest is here:
// IMPLICIT_DEF, an operand with the flag `undef`, a function without SSA form,
// a physical register and a rewrite.

std::set<unsigned> UndefinedUses::after(unsigned Block,
                                        const std::set<unsigned> &Stop) const {
  std::set<unsigned> Seen;
  SmallVector<unsigned> Work{Block};
  while (!Work.empty()) {
    auto It = Next.find(Work.pop_back_val());
    if (It == Next.end())
      continue;
    for (unsigned To : It->second)
      if (Seen.insert(To).second && !Stop.count(To))
        Work.push_back(To);
  }
  return Seen;
}

void UndefinedUses::findConstants() {
  for (const auto &R : Rows) {
    if (R.Defs.size() != 1 || !shape(R.Defs[0]).known())
      continue;
    auto Result = shape(R.Defs[0]);
    APInt Value = Result.none();
    if (R.Constant) {
      Value = R.Constant->zextOrTrunc(Result.size());
    } else if ((R.Op == "G_BUILD_VECTOR" || R.Op == "COPY") &&
               !R.Uses.empty()) {
      unsigned At = 0;
      for (const auto &Use : R.Uses) {
        auto It = Constants.find(Use.front());
        if (It == Constants.end() ||
            At + It->second.getBitWidth() > Result.size())
          break;
        Value.insertBits(It->second, At);
        At += It->second.getBitWidth();
      }
      if (At != Result.size())
        continue;
    } else if ((R.Op == "G_ZEXT" || R.Op == "G_SEXT" || R.Op == "G_TRUNC") &&
               !R.Flags && R.Uses.size() == 1) {
      // AMDGPU has no 16-bit SGPR shift, so it extends the amount.
      const APInt *From = constant(R, 0);
      auto Source = shape(R.Uses[0]);
      if (!From || Source.Count != Result.Count ||
          From->getBitWidth() != Source.size())
        continue;
      for (unsigned K = 0; K < Result.Count; ++K) {
        auto Part = lane(*From, Source.Width, K);
        Value.insertBits(R.Op == "G_SEXT" ? Part.sextOrTrunc(Result.Width)
                                          : Part.zextOrTrunc(Result.Width),
                         K * Result.Width);
      }
    } else {
      continue;
    }
    Constants.emplace(R.Defs[0].front(), std::move(Value));
  }
}

const APInt *UndefinedUses::constant(const Row &R, unsigned Use) const {
  auto It = Use < R.Uses.size() ? Constants.find(R.Uses[Use].front())
                                : Constants.end();
  return It == Constants.end() ? nullptr : &It->second;
}

std::optional<unsigned> UndefinedUses::position(const Row &R,
                                                unsigned Use) const {
  const auto *Value = constant(R, Use);
  if (!Value || Value->getActiveBits() > 31)
    return std::nullopt;
  return Value->getZExtValue();
}

bool UndefinedUses::joins(const Row &R) const {
  if (R.Op != "G_BUILD_VECTOR" && R.Op != "G_CONCAT_VECTORS" &&
      R.Op != "G_MERGE_VALUES")
    return false;
  unsigned Size = 0;
  for (const auto &Use : R.Uses) {
    if (!shape(Use).known())
      return false;
    Size += shape(Use).size();
  }
  return Size == shape(R.Defs[0]).size();
}

bool UndefinedUses::keepsBits(const Row &R) const {
  return (R.Op == "COPY" || R.Phi || R.Op == "G_BITCAST" ||
          R.Op == "G_PTRTOINT" || R.Op == "G_INTTOPTR") &&
         shape(R.Defs[0]).known() && !R.Flags &&
         llvm::all_of(R.Uses, [&](const auto &Use) {
           return shape(Use).known() &&
                  shape(Use).size() == shape(R.Defs[0]).size();
         });
}

// LLVM replaces llvm.amdgcn.readfirstlane and llvm.amdgcn.readlane by their
// operand if it is uniform (AMDGPUInstCombineIntrinsic.cpp). A claim is about
// one active lane, so the other lanes that get the same value do not count. An
// undefined selector gives an undefined result.
bool UndefinedUses::readsLane(const Row &R, const BitSets &Sets) const {
  bool First = R.Op == "G_AMDGPU_READANYLANE" ||
               (R.Op == "G_INTRINSIC_CONVERGENT" &&
                R.Intrinsic == Intrinsic::amdgcn_readfirstlane);
  bool Indexed = R.Op == "G_INTRINSIC_CONVERGENT" &&
                 R.Intrinsic == Intrinsic::amdgcn_readlane;
  if ((!First && !Indexed) || R.Defs.size() != 1 ||
      R.Uses.size() > (Indexed ? 2 : 1) || R.Uses.empty() || R.Flags)
    return false;
  auto Result = shape(R.Defs[0]), Source = shape(R.Uses[0]);
  return Result.known() && Source.known() && Result.size() == Source.size() &&
         (R.Uses.size() == 1 || bits(Sets, R.Uses[1]).isZero());
}

// The first operands are the passthru, the source and, for slide1down, the
// scalar. An undefined offset or length changes many lanes together, so no
// other operand can depend.
bool UndefinedUses::slides(const Row &R, const BitSets &Sets) const {
  bool Up = R.Op == "G_VSLIDEUP_VL";
  if (!Up && R.Op != "G_VSLIDE1DOWN_VL" &&
      (R.Op != "G_INTRINSIC" ||
       R.Intrinsic != Intrinsic::riscv_vslide1down_mask))
    return false;
  unsigned Moved = Up ? 2 : 3;
  unsigned Element = R.Defs.empty() ? 0 : shape(R.Defs[0]).Width;
  return R.Uses.size() > Moved &&
         llvm::all_of(llvm::drop_begin(R.Uses, Moved), [&](const auto &Use) {
           return bits(Sets, Use).isZero();
         }) &&
         // A smaller scalar is sign-extended, which copies its sign bit.
         (Up || (Element && shape(R.Uses[2]).Width >= Element));
}

bool UndefinedUses::sameLanes(const Row &R) const {
  auto Result = shape(R.Defs[0]);
  return Result.known() && llvm::all_of(R.Uses, [&](const auto &Use) {
           auto Source = shape(Use);
           return Source.known() && Source.Lanes == Result.Lanes;
         });
}

std::optional<unsigned> UndefinedUses::shiftAmount(const Row &R,
                                                   unsigned K) const {
  const auto *Value = constant(R, 1);
  unsigned Width = shape(R.Defs[0]).Width;
  if (!Value || R.Uses.size() != 2)
    return std::nullopt;
  auto Amount = lane(*Value, shape(R.Uses[1]).Width, K);
  if (Amount.uge(Width))
    return std::nullopt;
  return Amount.getZExtValue();
}

bool UndefinedUses::isScalarMad(const Row &R) const {
  if (!isWideMad(R.Op) || R.Defs.size() != 2 || R.Uses.size() != 3)
    return false;
  auto Is = [&](const std::vector<std::string> &Values, unsigned Width) {
    auto S = shape(Values);
    return S.known() && S.Count == 1 && S.Width == Width;
  };
  return Is(R.Defs[0], 64) && Is(R.Defs[1], 1) && Is(R.Uses[0], 32) &&
         Is(R.Uses[1], 32) && Is(R.Uses[2], 64);
}

APInt UndefinedUses::dependentBits(const Row &R, unsigned D,
                                   const BitSets &Sets) const {
  auto Result = shape(R.Defs[D]);
  if (R.Undefined)
    return Result.all();
  std::vector<APInt> In;
  bool Any = false;
  for (const auto &Use : R.Uses) {
    In.push_back(bits(Sets, Use));
    Any |= !In.back().isZero();
  }
  bool Low = R.Low && !D;
  auto Whole = Any || Low ? Result.all() : Result.none();
  if (!Result.known())
    return Whole;
  unsigned Width = Result.Width, Size = Result.size();
  auto High = [&](unsigned From) {
    return APInt::getHighBitsSet(Width, From < Width ? Width - From : 0);
  };
  if (Low && R.Op != "G_ANYEXT")
    return Any ? Whole : APInt::getSplat(Size, High(*R.Low));
  if (!Any && !Low)
    return Whole;
  auto Bits = Result.none();
  if (joins(R)) {
    unsigned At = 0;
    for (const auto &Part : In) {
      Bits.insertBits(Part, At);
      At += Part.getBitWidth();
    }
    return Bits;
  }
  if (keepsBits(R)) {
    for (const auto &Part : In)
      Bits |= Part;
    return Bits;
  }
  if (readsLane(R, Sets))
    return In[0];
  auto Source = shape(R.Uses[0]);
  if (R.Op == "G_UNMERGE_VALUES" && Source.known() &&
      Source.size() == Size * R.Defs.size())
    return In[0].extractBits(Size, D * Size);
  if (R.Op == "G_BUILD_VECTOR_TRUNC" && R.Uses.size() == Result.Count &&
      Source.known() && Source.Width >= Width) {
    for (auto [K, Part] : llvm::enumerate(In))
      Bits.insertBits(Part.trunc(Width), K * Width);
    return Bits;
  }
  if (R.Op == "G_INSERT_VECTOR_ELT" && R.Uses.size() == 3)
    if (auto Lane = position(R, 2); Lane && *Lane < Result.Count &&
                                    In[0].getBitWidth() == Size &&
                                    In[1].getBitWidth() == Width) {
      Bits = In[0];
      Bits.insertBits(In[1], *Lane * Width);
      return Bits;
    }
  if (R.Op == "G_EXTRACT_VECTOR_ELT" && R.Uses.size() == 2)
    if (auto Lane = position(R, 1);
        Lane && *Lane < Source.Count && Source.Width == Width)
      return lane(In[0], Width, *Lane);
  if (R.Op == "G_SHUFFLE_VECTOR" && R.Uses.size() == 2 &&
      R.Mask.size() == Result.Count && Source.Width == Width &&
      Source.known()) {
    for (auto [K, Lane] : llvm::enumerate(R.Mask))
      if (Lane >= 0)
        Bits.insertBits(
            lane(In[Lane >= Source.Count], Width, Lane % Source.Count),
            K * Width);
    return Bits;
  }
  // A bit of the sum depends on the same bit and the lower bits of each
  // operand. The carry depends on all bits.
  if (isScalarMad(R) && !R.Flags) {
    unsigned First = Size;
    for (const auto &Part : In)
      if (!Part.isZero())
        First = std::min(First, Part.countr_zero());
    return D ? Whole : APInt::getBitsSetFrom(Size, First);
  }
  if (!sameLanes(R) || !isLaneWise(R.Op)) {
    // One condition selects all lanes.
    if (R.Op == "G_SELECT" && In.size() == 3 && In[0].isZero() && !R.Flags &&
        In[1].getBitWidth() == Size && In[2].getBitWidth() == Size)
      return In[1] | In[2];
    return Whole;
  }
  for (unsigned K = 0; K < Result.Count; ++K) {
    std::vector<APInt> Part;
    bool Reads = false;
    for (auto [J, Use] : llvm::enumerate(R.Uses)) {
      Part.push_back(lane(In[J], shape(Use).Width, K));
      Reads |= !Part.back().isZero();
    }
    if (Reads || R.Low)
      Bits.insertBits(dependentLane(R, K, Width, Part), K * Width);
  }
  return Bits;
}

APInt UndefinedUses::dependentLane(const Row &R, unsigned K, unsigned Width,
                                   ArrayRef<APInt> In) const {
  auto All = APInt::getAllOnes(Width);
  unsigned From = In[0].getBitWidth();
  // The high bits are a copy of the sign bit.
  auto Extend = [&](APInt Bits, unsigned Sign) {
    if (Bits[Sign])
      Bits.setBitsFrom(Sign);
    return Bits;
  };
  // A flag can make the complete lane poison.
  if (R.Flags)
    return All;
  if (R.Op == "G_TRUNC" && From >= Width)
    return In[0].trunc(Width);
  if (R.Op == "G_ZEXT" && From <= Width)
    return In[0].zext(Width);
  if (R.Op == "G_ANYEXT" && From <= Width)
    return R.Low
               ? In[0].zext(Width) | APInt::getHighBitsSet(Width, Width - From)
               : All;
  if (R.Op == "G_SEXT" && From <= Width)
    return Extend(In[0].zext(Width), From - 1);
  if (R.Op == "G_SEXT_INREG" && R.Immediate && *R.Immediate &&
      *R.Immediate <= Width)
    return Extend(In[0] & APInt::getLowBitsSet(Width, *R.Immediate),
                  *R.Immediate - 1);
  // The sign bit of a G_FABS is always 0. LLVM does not replace a G_FABS of
  // an undefined value by an undefined value (Combine.td,
  // unary_undef_to_undef).
  if (R.Op == "G_FNEG" || R.Op == "G_FABS")
    return R.Op == "G_FNEG" ? In[0]
                            : In[0] & APInt::getLowBitsSet(Width, Width - 1);
  bool Shift = R.Op == "G_SHL" || R.Op == "G_LSHR" || R.Op == "G_ASHR";
  if (Shift) {
    auto Amount = shiftAmount(R, K);
    if (!Amount)
      return All;
    if (R.Op == "G_SHL")
      return In[0].shl(*Amount);
    return R.Op == "G_LSHR" ? In[0].lshr(*Amount) : In[0].ashr(*Amount);
  }
  if (In.size() == 3 && R.Op == "G_SELECT" && In[0].isZero())
    return In[1] | In[2];
  if (In.size() != 2 || In[1].getBitWidth() != Width)
    return All;
  if (R.Op == "G_AND" || R.Op == "G_OR" || R.Op == "G_XOR")
    return (In[0] | In[1]) & freeBits(R, K, Width);
  if (R.Op == "G_ADD" || R.Op == "G_SUB" || R.Op == "G_MUL")
    return APInt::getBitsSetFrom(Width, (In[0] | In[1]).countr_zero());
  return All;
}

APInt UndefinedUses::freeBits(const Row &R, unsigned K, unsigned Width) const {
  auto Free = APInt::getAllOnes(Width);
  for (unsigned Use : {0u, 1u})
    if (const auto *Value = constant(R, Use)) {
      if (R.Op == "G_AND")
        Free &= lane(*Value, Width, K);
      else if (R.Op == "G_OR")
        Free &= ~lane(*Value, Width, K);
    }
  return Free;
}

APInt UndefinedUses::readBits(const Row &R, unsigned U,
                              ArrayRef<APInt> Out) const {
  auto Source = shape(R.Uses[U]);
  auto All = Source.all();
  if (!Source.known())
    return All;
  if (R.Defs.empty()) {
    if (R.Op == "G_STORE" && !U && R.Stored && Source.Count == 1 &&
        *R.Stored < Source.Width)
      return APInt::getLowBitsSet(Source.Width, *R.Stored);
    return All;
  }
  auto Result = shape(R.Defs[0]);
  if (!Result.known() || R.Flags)
    return All;
  unsigned Width = Result.Width, Size = Source.size();
  if (joins(R)) {
    unsigned At = 0;
    for (unsigned K = 0; K < U; ++K)
      At += shape(R.Uses[K]).size();
    return Out[0].extractBits(Size, At);
  }
  if (keepsBits(R) || (R.Op == "G_FREEZE" && Size == Result.size()))
    return Out[0];
  if (!U && readsLane(R, {}))
    return Out[0];
  auto Bits = Source.none();
  if (R.Op == "G_UNMERGE_VALUES" && Size == Result.size() * R.Defs.size()) {
    for (auto [K, Part] : llvm::enumerate(Out))
      Bits.insertBits(Part, K * Result.size());
    return Bits;
  }
  if (R.Op == "G_BUILD_VECTOR_TRUNC" && R.Uses.size() == Result.Count &&
      Source.Width >= Width)
    return lane(Out[0], Width, U).zext(Source.Width);
  if (R.Op == "G_INSERT_VECTOR_ELT" && R.Uses.size() == 3 && U < 2)
    if (auto Lane = position(R, 2);
        Lane && *Lane < Result.Count && Size == (U ? Width : Result.size())) {
      if (U)
        return lane(Out[0], Width, *Lane);
      Bits = Out[0];
      Bits.clearBits(*Lane * Width, (*Lane + 1) * Width);
      return Bits;
    }
  if (R.Op == "G_EXTRACT_VECTOR_ELT" && R.Uses.size() == 2 && !U)
    if (auto Lane = position(R, 1);
        Lane && *Lane < Source.Count && Source.Width == Width) {
      Bits.insertBits(Out[0], *Lane * Width);
      return Bits;
    }
  if (R.Op == "G_SHUFFLE_VECTOR" && R.Uses.size() == 2 &&
      R.Mask.size() == Result.Count && Source.Width == Width) {
    for (auto [K, Lane] : llvm::enumerate(R.Mask))
      if (Lane >= 0 && (Lane >= Source.Count) == (U == 1))
        Bits |=
            lane(Out[0], Width, K).zext(Size).shl(Lane % Source.Count * Width);
    return Bits;
  }
  if (R.Op == "G_SELECT" && R.Uses.size() == 3 && U && Size == Result.size())
    return Out[0];
  if (isScalarMad(R))
    return Out[1].isZero()
               ? APInt::getLowBitsSet(Size,
                                      std::min(Size, Out[0].getActiveBits()))
               : All;
  if (!sameLanes(R))
    return All;
  for (unsigned K = 0; K < Source.Count; ++K)
    Bits.insertBits(readLane(R, U, K, Source.Width, lane(Out[0], Width, K)),
                    K * Source.Width);
  return Bits;
}

APInt UndefinedUses::readLane(const Row &R, unsigned U, unsigned K,
                              unsigned From, const APInt &Out) const {
  auto All = APInt::getAllOnes(From);
  unsigned Width = Out.getBitWidth();
  // The sign bit goes to each bit from `Sign`.
  auto Extend = [&](unsigned Sign) {
    auto Bits = (Out & APInt::getLowBitsSet(Width, Sign + 1)).zextOrTrunc(From);
    if (Out.getActiveBits() > Sign)
      Bits.setBit(Sign);
    return Bits;
  };
  if (R.Op == "G_TRUNC" && From >= Width)
    return Out.zext(From);
  if ((R.Op == "G_ZEXT" || R.Op == "G_ANYEXT") && From <= Width)
    return Out.trunc(From);
  if (R.Op == "G_SEXT" && From <= Width)
    return Extend(From - 1);
  if (From != Width)
    return All;
  if (R.Op == "G_SEXT_INREG" && R.Immediate && *R.Immediate &&
      *R.Immediate <= Width)
    return Extend(*R.Immediate - 1);
  if (R.Op == "G_FNEG" || R.Op == "G_FABS")
    return R.Op == "G_FNEG" ? Out
                            : Out & APInt::getLowBitsSet(Width, Width - 1);
  if (R.Op == "G_SHL" || R.Op == "G_LSHR" || R.Op == "G_ASHR") {
    auto Amount = shiftAmount(R, K);
    if (U || !Amount)
      return All;
    if (R.Op == "G_SHL")
      return Out.lshr(*Amount);
    auto Bits = Out.shl(*Amount);
    if (R.Op == "G_ASHR" && Out.getActiveBits() + *Amount > Width)
      Bits.setSignBit();
    return Bits;
  }
  if (R.Uses.size() != 2)
    return All;
  if (R.Op == "G_AND" || R.Op == "G_OR" || R.Op == "G_XOR")
    return Out & freeBits(R, K, Width);
  if (R.Op == "G_ADD" || R.Op == "G_SUB" || R.Op == "G_MUL")
    return APInt::getLowBitsSet(Width, Out.getActiveBits());
  return All;
}

UndefinedUses::BitSets UndefinedUses::findRead() const {
  BitSets Read;
  for (bool Changed = true; Changed;) {
    Changed = false;
    for (const auto &R : llvm::reverse(Rows)) {
      std::vector<APInt> Out;
      for (const auto &Def : R.Defs)
        Out.push_back(bits(Read, Def));
      for (unsigned U = 0; U < R.Uses.size(); ++U) {
        auto Bits = readBits(R, U, Out);
        for (const auto &Value : R.Uses[U]) {
          auto [It, Fresh] = Read.try_emplace(Value, shape(R.Uses[U]).none());
          auto New = It->second | Bits;
          Changed |= New != It->second;
          It->second = std::move(New);
        }
      }
    }
  }
  return Read;
}

bool UndefinedUses::isLaneWise(StringRef Op) {
  static const StringSet<> Names = {"G_ABDS",
                                    "G_ABDU",
                                    "G_ABS",
                                    "G_ADD",
                                    "G_AMDGPU_CLAMP",
                                    "G_AMDGPU_FMED3",
                                    "G_AND",
                                    "G_ANYEXT",
                                    "G_ASHR",
                                    "G_ASSERT_ALIGN",
                                    "G_ASSERT_SEXT",
                                    "G_ASSERT_ZEXT",
                                    "G_BITREVERSE",
                                    "G_BSWAP",
                                    "G_CLMUL",
                                    "G_CLMULH",
                                    "G_CLMULR",
                                    "G_CTLS",
                                    "G_CTLZ",
                                    "G_CTLZ_ZERO_POISON",
                                    "G_CTPOP",
                                    "G_CTTZ",
                                    "G_CTTZ_ZERO_POISON",
                                    "G_FABS",
                                    "G_FACOS",
                                    "G_FADD",
                                    "G_FASIN",
                                    "G_FATAN",
                                    "G_FATAN2",
                                    "G_FCANONICALIZE",
                                    "G_FCEIL",
                                    "G_FCMEQ",
                                    "G_FCMGE",
                                    "G_FCMGT",
                                    "G_FCMP",
                                    "G_FCOPYSIGN",
                                    "G_FCOS",
                                    "G_FCOSH",
                                    "G_FDIV",
                                    "G_FEXP",
                                    "G_FEXP10",
                                    "G_FEXP2",
                                    "G_FFLOOR",
                                    "G_FFREXP",
                                    "G_FLDEXP",
                                    "G_FLOG",
                                    "G_FLOG10",
                                    "G_FLOG2",
                                    "G_FMA",
                                    "G_FMAD",
                                    "G_FMAXIMUM",
                                    "G_FMAXIMUMNUM",
                                    "G_FMAXNUM",
                                    "G_FMAXNUM_IEEE",
                                    "G_FMINIMUM",
                                    "G_FMINIMUMNUM",
                                    "G_FMINNUM",
                                    "G_FMINNUM_IEEE",
                                    "G_FMODF",
                                    "G_FMUL",
                                    "G_FNEARBYINT",
                                    "G_FNEG",
                                    "G_FPEXT",
                                    "G_FPOW",
                                    "G_FPOWI",
                                    "G_FPTOSI",
                                    "G_FPTOSI_SAT",
                                    "G_FPTOUI",
                                    "G_FPTOUI_SAT",
                                    "G_FPTRUNC",
                                    "G_FREM",
                                    "G_FRINT",
                                    "G_FSHL",
                                    "G_FSHR",
                                    "G_FSIN",
                                    "G_FSINCOS",
                                    "G_FSINH",
                                    "G_FSQRT",
                                    "G_FSUB",
                                    "G_FTAN",
                                    "G_FTANH",
                                    "G_ICMP",
                                    "G_INTRINSIC_ROUND",
                                    "G_INTRINSIC_ROUNDEVEN",
                                    "G_INTRINSIC_TRUNC",
                                    "G_INTTOPTR",
                                    "G_IS_FPCLASS",
                                    "G_LSHR",
                                    "G_MUL",
                                    "G_OR",
                                    "G_ORC_B",
                                    "G_PDEP",
                                    "G_PEXT",
                                    "G_PTRMASK",
                                    "G_PTRTOINT",
                                    "G_PTR_ADD",
                                    "G_ROTL",
                                    "G_ROTR",
                                    "G_SADDE",
                                    "G_SADDO",
                                    "G_SADDSAT",
                                    "G_SAVGCEIL",
                                    "G_SAVGFLOOR",
                                    "G_SBFX",
                                    "G_SCMP",
                                    "G_SDIV",
                                    "G_SDIVFIX",
                                    "G_SDIVFIXSAT",
                                    "G_SDIVREM",
                                    "G_SELECT",
                                    "G_SEXT",
                                    "G_SEXT_INREG",
                                    "G_SHL",
                                    "G_SITOFP",
                                    "G_SMAX",
                                    "G_SMIN",
                                    "G_SMULFIX",
                                    "G_SMULFIXSAT",
                                    "G_SMULH",
                                    "G_SMULL",
                                    "G_SMULO",
                                    "G_SREM",
                                    "G_SSHLSAT",
                                    "G_SSUBE",
                                    "G_SSUBO",
                                    "G_SSUBSAT",
                                    "G_STRICT_FADD",
                                    "G_STRICT_FDIV",
                                    "G_STRICT_FLDEXP",
                                    "G_STRICT_FMA",
                                    "G_STRICT_FMUL",
                                    "G_STRICT_FREM",
                                    "G_STRICT_FSQRT",
                                    "G_STRICT_FSUB",
                                    "G_SUB",
                                    "G_TRUNC",
                                    "G_TRUNC_SSAT_S",
                                    "G_TRUNC_SSAT_U",
                                    "G_TRUNC_USAT_U",
                                    "G_UADDE",
                                    "G_UADDO",
                                    "G_UADDSAT",
                                    "G_UAVGCEIL",
                                    "G_UAVGFLOOR",
                                    "G_UBFX",
                                    "G_UCMP",
                                    "G_UDIV",
                                    "G_UDIVFIX",
                                    "G_UDIVFIXSAT",
                                    "G_UDIVREM",
                                    "G_UITOFP",
                                    "G_UMAX",
                                    "G_UMIN",
                                    "G_UMULFIX",
                                    "G_UMULFIXSAT",
                                    "G_UMULH",
                                    "G_UMULL",
                                    "G_UMULO",
                                    "G_UREM",
                                    "G_USHLSAT",
                                    "G_USUBE",
                                    "G_USUBO",
                                    "G_USUBSAT",
                                    "G_XOR",
                                    "G_ZEXT"};
  return Names.count(Op);
}

bool UndefinedUses::movesOnce(StringRef Op) {
  static const StringSet<> Names = {"COPY",
                                    "PHI",
                                    "REG_SEQUENCE",
                                    "INSERT_SUBREG",
                                    "EXTRACT_SUBREG",
                                    "SUBREG_TO_REG",
                                    "G_PHI",
                                    "G_BITCAST",
                                    "G_BUILD_VECTOR",
                                    "G_BUILD_VECTOR_TRUNC",
                                    "G_CONCAT_VECTORS",
                                    "G_MERGE_VALUES",
                                    "G_UNMERGE_VALUES",
                                    "G_EXTRACT",
                                    "G_INSERT",
                                    "G_EXTRACT_SUBVECTOR",
                                    "G_INSERT_SUBVECTOR",
                                    "G_EXTRACT_VECTOR_ELT",
                                    "G_INSERT_VECTOR_ELT",
                                    "G_EXT",
                                    "G_REV32",
                                    "G_REV64",
                                    "G_TRN1",
                                    "G_TRN2",
                                    "G_UZP1",
                                    "G_UZP2",
                                    "G_ZIP1",
                                    "G_ZIP2",
                                    "G_SADDLP",
                                    "G_UADDLP"};
  return Names.count(Op);
}

StringRef UndefinedUses::oneUseDiffers(const Row &R,
                                       const BitSets &Sets) const {
  constexpr StringLiteral Copies =
      "the instruction copies a part of it to more than one place";
  constexpr StringLiteral Limited =
      "LLVM can give the result a value that the operation cannot give";
  // A byte that is written to many places.
  if (R.Defs.empty() && StringRef(R.Op).starts_with("G_MEMSET") &&
      R.Uses.size() > 1 && !bits(Sets, R.Uses[1]).isZero())
    return Copies;
  // An undefined address does not go into the value of a load.
  StringRef Op = R.Op;
  if (R.Defs.empty() || Op == "G_IMPLICIT_DEF" || Op == "IMPLICIT_DEF" ||
      (Op.starts_with("G_") &&
       (Op.ends_with("LOAD") || Op.starts_with("G_ATOMIC"))))
    return {};
  auto Result = shape(R.Defs[0]);
  auto Affects = [&](unsigned Use) {
    return Use < R.Uses.size() && !bits(Sets, R.Uses[Use]).isZero();
  };
  // Combine.td unary_undef_to_undef, binop_right_undef_to_undef and
  // extract_vector_element_undef give G_IMPLICIT_DEF. The result of the
  // operation has each value (or poison) only under these conditions.
  if (R.Op == "G_FPTOSI" || R.Op == "G_FPTOUI")
    return Limited;
  if (R.Op == "G_PTRTOINT" || R.Op == "G_INTTOPTR") {
    auto Source = shape(R.Uses[0]);
    if (!Source.Width || !Result.Width || Result.Width > Source.Width)
      return Limited;
  }
  bool Shift = R.Op == "G_SHL" || R.Op == "G_LSHR" || R.Op == "G_ASHR";
  if ((Shift || R.Op == "G_EXTRACT_VECTOR_ELT") && Affects(1)) {
    unsigned Bits = shape(R.Uses[1]).Width;
    unsigned Limit = Shift ? Result.Width : shape(R.Uses[0]).Count;
    if (!Bits || !Limit || (Bits < 32 && (uint64_t(1) << Bits) <= Limit))
      return Limited;
  }

  if (movesOnce(R.Op) || readsLane(R, Sets) || slides(R, Sets))
    return {};
  auto Source = R.Uses.empty() ? LaneShape() : shape(R.Uses[0]);
  auto DependentLane = [&](unsigned Use, unsigned Lane) {
    return !lane(bits(Sets, R.Uses[Use]), Source.Width, Lane).isZero();
  };
  if (R.Op == "G_SHUFFLE_VECTOR") {
    if (R.Uses.size() != 2 || !Source.known())
      return Copies;
    std::set<int64_t> Seen;
    for (int64_t Lane : R.Mask)
      if (Lane >= 0 &&
          DependentLane(Lane >= Source.Count, Lane % Source.Count) &&
          !Seen.insert(Lane).second)
        return Copies;
    return {};
  }
  if (Op.starts_with("G_DUPLANE")) {
    auto Lane = position(R, 1);
    return !Lane || !Source.known() || *Lane >= Source.Count ||
                   DependentLane(0, *Lane)
               ? StringRef(Copies)
               : StringRef();
  }
  // The high bits of the result are copies of a sign bit.
  if ((Op == "G_SEXT" || Op == "G_SEXT_INREG" || Op == "G_ASHR") &&
      sameLanes(R)) {
    unsigned Sign = Source.Width;
    if (Op == "G_SEXT_INREG")
      Sign = std::min(Sign, R.Immediate.value_or(Sign));
    for (unsigned K = 0; Sign && K < Source.Count; ++K)
      if (lane(bits(Sets, R.Uses[0]), Source.Width, K)[Sign - 1])
        return Copies;
  }
  // The parts of the result of an unknown instruction can be copies, and the
  // parts of a result without a type too. A generic operation with one lane
  // has one part.
  if (!Op.starts_with("G_") || (!Result.Count && Result.Lanes.empty()) ||
      Op == "G_INTRINSIC" || Op.starts_with("G_INTRINSIC_W_") ||
      Op.starts_with("G_INTRINSIC_CONVERGENT"))
    return Copies;
  if (llvm::all_of(R.Defs, [&](const std::vector<std::string> &Def) {
        return shape(Def).Count == 1;
      }))
    return {};
  // A scalar operand of a vector operation goes to each lane.
  for (const auto &Use : R.Uses)
    if (!bits(Sets, Use).isZero() &&
        (!isLaneWise(Op) || shape(Use).Lanes != Result.Lanes))
      return Copies;
  return {};
}

std::map<unsigned, StringRef> UndefinedUses::copies(const BitSets &Sets) const {
  std::map<unsigned, StringRef> Result;
  for (auto [I, R] : llvm::enumerate(Rows)) {
    if (R.Op == "G_FREEZE" ||
        (!R.Undefined && llvm::none_of(R.Uses, [&](const auto &Use) {
          return !bits(Sets, Use).isZero();
        })))
      continue;
    if (auto Why = oneUseDiffers(R, Sets); !Why.empty())
      Result.emplace(I, Why);
  }
  return Result;
}

std::optional<std::pair<unsigned, std::string>>
UndefinedUses::findCopy(const std::vector<bool> &Depends,
                        const std::set<std::string> &Read) const {
  BitSets Sets;
  for (bool Changed = true; Changed;) {
    Changed = false;
    for (auto [I, R] : llvm::enumerate(Rows)) {
      if (!Depends[I])
        continue;
      for (unsigned D = 0; D < R.Defs.size(); ++D) {
        auto Bits = dependentBits(R, D, Sets);
        for (const auto &Value : R.Defs[D]) {
          auto [It, Fresh] = Sets.try_emplace(Value, Bits);
          Changed |= Fresh || (It->second | Bits) != It->second;
          It->second |= Bits;
        }
      }
    }
  }
  for (auto [I, Why] : copies(Sets)) {
    const auto &R = Rows[I];
    const auto *Value = R.Defs.empty() ? &R.Uses[1] : nullptr;
    for (const auto &Def : R.Defs)
      if (llvm::any_of(Def, [&](auto &Name) { return Read.count(Name); }))
        Value = &Def;
    if (Value)
      return std::make_pair(
          I, StringRef(Value->front()).split('@').first.str() +
                 " depends on a register without a value, and " + Why.str());
  }
  return std::nullopt;
}

std::optional<std::pair<unsigned, std::string>>
UndefinedUses::find(bool Physical) const {
  std::set<std::string> Tainted;
  std::vector<bool> Depends(Rows.size());
  for (bool Changed = true; Changed;) {
    Changed = false;
    for (auto [I, R] : llvm::enumerate(Rows)) {
      if (Depends[I] || R.Op == "G_FREEZE")
        continue;
      auto IsTainted = [&](const std::vector<std::string> &Values) {
        return llvm::any_of(Values, [&](const std::string &Value) {
          return Tainted.count(Value) != 0;
        });
      };
      if (!R.Undefined && !llvm::any_of(R.Uses, IsTainted))
        continue;
      Changed = Depends[I] = true;
      for (const auto &Def : R.Defs)
        Tainted.insert(Def.begin(), Def.end());
    }
  }
  if (Tainted.empty() && Flagged.empty())
    return std::nullopt;
  std::map<std::string, std::set<unsigned>> DefinedIn;
  // The operands of one G_PHI are one read for each execution.
  std::map<std::string, std::set<std::pair<unsigned, unsigned>>> Reads;
  std::map<std::string, std::set<unsigned>> ReadIn;
  for (auto [I, R] : llvm::enumerate(Rows)) {
    for (const auto &Def : R.Defs)
      for (const auto &Value : Def)
        DefinedIn[Value].insert(R.Block);
    for (auto [K, Use] : llvm::enumerate(R.Uses))
      for (const auto &Value : Use) {
        Reads[Value].insert({I, R.Phi ? 0 : K});
        ReadIn[Value].insert(R.From[K]);
      }
  }
  auto Name = [](StringRef Value) { return Value.split('@').first.str(); };
  const std::string Source = " depends on a register without a value, and ";
  if (Physical) {
    for (auto [I, R] : llvm::enumerate(Rows)) {
      auto Held = [&](const std::string &Value) {
        return Value[0] == '$' && Tainted.count(Value);
      };
      auto IsRegister = [](const std::vector<std::string> &Values) {
        return StringRef(Values.front()).starts_with("%");
      };
      for (const auto &Use : R.Uses)
        for (const auto &Value : Use)
          if (Held(Value) &&
              (Reads[Value].size() > 1 || llvm::any_of(R.Defs, IsRegister)))
            return std::make_pair(unsigned(I),
                                  Name(Value) + Source + "it is read again");
      for (const auto &Def : R.Defs)
        for (const auto &Value : Def)
          if (Held(Value) && Escapes.count(Value))
            return std::make_pair(unsigned(I), Name(Value) + Source +
                                                   "another block can read "
                                                   "it");
    }
    return std::nullopt;
  }
  for (const auto &Value : Flagged)
    if (const auto &Uses = Reads.at(Value); Uses.size() > 1)
      return std::make_pair(Uses.begin()->first,
                            Value + " has a use with the flag undef, and it "
                                    "has more than one use");
  for (auto [I, R] : llvm::enumerate(Rows)) {
    if (!Depends[I])
      continue;
    unsigned Read = 0;
    for (const auto &Def : R.Defs) {
      Read += llvm::any_of(Def, [&](const std::string &Value) {
        return Reads.count(Value) != 0;
      });
      for (const auto &Value : Def) {
        if (Escapes.count(Value))
          return std::make_pair(unsigned(I), Name(Value) + Source +
                                                 "another block can read it");
        auto Uses = Reads.find(Value);
        if (Uses == Reads.end())
          continue;
        if (Uses->second.size() > 1 && !Separate.count(Value))
          return std::make_pair(unsigned(I), Name(Value) + Source +
                                                 "it has more than one use");
        const auto &Blocks = DefinedIn[Value];
        for (unsigned Block : ReadIn[Value])
          if (!Blocks.count(Block) && after(Block, Blocks).count(Block))
            return std::make_pair(unsigned(I),
                                  Name(Value) + Source +
                                      "its use can execute more than one "
                                      "time");
      }
    }
    // The results of G_UNMERGE_VALUES are different parts of one value. They
    // are independent, because findCopy refuses each instruction that puts
    // one undefined part into two places. The same is true for a scalar: LLVM
    // replaces each part by an undefined value (unmerge_undef). Other
    // results depend on the same parts.
    if (Read > 1 && R.Op != "G_UNMERGE_VALUES")
      return std::make_pair(unsigned(I),
                            Name(R.Defs.front().front()) + Source +
                                "the instruction has another result with a "
                                "use");
    if (!R.Writes)
      continue;
    auto Later = after(R.Block);
    for (auto [J, Other] : llvm::enumerate(Rows))
      if (Other.Reads &&
          (Later.count(Other.Block) || (Other.Block == R.Block && J > I)))
        return std::make_pair(unsigned(I), "a stored value" + Source +
                                               "a later " + Other.Op +
                                               " can read it");
  }
  std::set<std::string> Read;
  for (const auto &Item : Reads)
    Read.insert(Item.first);
  return findCopy(Depends, Read);
}

UndefinedUses readUses(const O &Facts, bool Generic) {
  UndefinedUses Values;
  for (const auto &Item : array(Facts, "blocks"))
    for (const auto &To : array(obj(Item), "succ"))
      Values.Next[num(obj(Item), "bb")].push_back(integer(To));
  // The current value of each register unit in the block, the values at the end
  // of each block, and the units that a block reads before it writes them.
  std::map<unsigned, std::string> Unit;
  std::map<unsigned, std::map<unsigned, std::string>> AtEnd;
  std::map<unsigned, std::set<unsigned>> Exposed;
  const auto &Code = array(Facts, "mi");
  for (const auto &Item : array(Facts, "vregs")) {
    const auto &Reg = obj(Item);
    const auto *Pointer = Reg.getObject("pointer");
    Values.Shapes.emplace(UndefinedUses::name(num(Reg, "vreg")),
                          LaneShape(Reg.getString("llt").value_or(""),
                                    Pointer ? num(*Pointer, "width") : 0));
  }
  for (auto [I, Item] : llvm::enumerate(Code)) {
    const auto &MI = obj(Item);
    UndefinedUses::Row R;
    R.Op = str(MI, "mnemonic");
    R.Block = num(MI, "bb");
    if (I && num(obj(Code[I - 1]), "bb") != R.Block)
      AtEnd[num(obj(Code[I - 1]), "bb")] = std::exchange(Unit, {});
    R.Reads = flag(MI, "load") || flag(MI, "call");
    R.Writes = flag(MI, "store") || flag(MI, "call");
    R.Phi = R.Op == "G_PHI" || R.Op == "PHI";
    R.Undefined =
        (Generic && R.Op == "G_IMPLICIT_DEF") || R.Op == "IMPLICIT_DEF";
    const auto &Args = array(MI, "operands");
    std::vector<std::pair<unsigned, std::string>> Written;
    R.Flags = num(MI, "flags");
    R.setConstants(Args);
    if (const auto &Memory = array(MI, "memory");
        R.Op == "G_STORE" && Memory.size() == 1)
      if (auto Type =
              integerShape(obj(Memory[0]).getString("llt").value_or(""), 1024);
          Type.Width && Type.Count == 1)
        R.Stored = Type.Width;
    for (auto [K, Arg] : llvm::enumerate(Args)) {
      const auto &Op = obj(Arg);
      if (!Op.get("def") || Op.get("noreg") || flag(Op, "debug"))
        continue;
      R.Undefined |= flag(Op, "undef");
      bool Def = flag(Op, "def");
      bool NoValue = !Def && flag(Op, "undef");
      if (!Def && !NoValue && !flag(Op, "readsReg"))
        continue;
      std::vector<std::string> Keys;
      if (auto Reg = Op.getInteger("vreg")) {
        Keys.push_back(UndefinedUses::name(*Reg));
        if (NoValue)
          Values.Flagged.insert(Keys.back());
      } else if (!NoValue) {
        for (const auto &U : array(Op, "units")) {
          unsigned ID = integer(U);
          std::string Name;
          if (Def) {
            Name = "$" + str(Op, "phys") + "@" + utostr(ID) + "." + utostr(I);
            Written.emplace_back(ID, Name);
          } else if (auto It = Unit.find(ID); It != Unit.end()) {
            Name = It->second;
          } else {
            Exposed[ID].insert(R.Block);
            continue;
          }
          Keys.push_back(std::move(Name));
        }
      }
      if (Keys.empty())
        continue;
      if (Def) {
        R.Defs.push_back(std::move(Keys));
      } else {
        R.From.push_back(R.Phi ? num(obj(Args[K + 1]), "block") : R.Block);
        R.At.push_back(K);
        R.Uses.push_back(std::move(Keys));
      }
    }
    for (auto &[U, Name] : Written)
      Unit[U] = std::move(Name);
    Values.Rows.push_back(std::move(R));
  }
  if (!Code.empty())
    AtEnd[num(obj(Code.back()), "bb")] = std::move(Unit);
  for (const auto &[Block, Units] : AtEnd) {
    auto Later = Values.after(Block);
    for (const auto &[ID, Value] : Units)
      if (auto It = Exposed.find(ID);
          It != Exposed.end() && llvm::any_of(It->second, [&](unsigned At) {
            return Later.count(At) != 0;
          }))
        Values.Escapes.insert(Value);
  }
  Values.findConstants();
  return Values;
}

std::optional<std::pair<unsigned, std::string>>
sharedUndefined(const O &Facts) {
  if (!flag(Facts, "ssa"))
    return readUses(Facts, /*Generic=*/true).find();
  if (auto Shared = readUses(Facts, /*Generic=*/false).find())
    return Shared;
  return readUses(Facts, /*Generic=*/true).find(/*Physical=*/true);
}

// The same for one side of a rewrite. The first rows are its inputs, and an
// input is a register with a value.
std::optional<std::pair<unsigned, std::string>>
sharedUndefined(const O &Function, unsigned Inputs, ArrayRef<StringRef> Returns,
                bool EachUse) {
  UndefinedUses Values;
  for (auto [I, Item] : llvm::enumerate(array(Function, "body"))) {
    const auto &MI = obj(Item);
    UndefinedUses::Row R;
    R.Op = str(MI, "opcode");
    R.Undefined = I >= Inputs && R.Op == "G_IMPLICIT_DEF";
    for (const auto &Def : array(MI, "defs"))
      R.Defs.push_back({Def.getAsString()->str()});
    for (const auto &Arg : array(MI, "operands"))
      if (auto Name = obj(Arg).getString("register");
          Name && !flag(obj(Arg), "def"))
        R.Uses.push_back({Name->str()});
    R.From.resize(R.Uses.size());
    R.Flags = num(MI, "flags");
    R.setConstants(array(MI, "operands"));
    // The theorem has a value for each use of the register itself.
    if (EachUse && R.Undefined)
      for (const auto &Def : R.Defs)
        Values.Separate.insert(Def.begin(), Def.end());
    Values.Rows.push_back(std::move(R));
  }
  for (const auto &[Name, Item] : object(Function, "registers")) {
    const auto &Reg = obj(Item);
    const auto *Pointer = Reg.getObject("pointer");
    Values.Shapes.emplace(Name.str(),
                          LaneShape(Reg.getString("type").value_or(""),
                                    Pointer ? num(*Pointer, "width") : 0));
  }
  UndefinedUses::Row Return;
  Return.Op = "ret";
  for (StringRef Name : Returns)
    Return.Uses.push_back({Name.str()});
  Return.From.resize(Return.Uses.size());
  Values.Rows.push_back(std::move(Return));
  Values.findConstants();
  return Values.find();
}
} // namespace mir
