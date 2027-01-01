#include "Control.h"
#include "UndefinedUses.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/CodeGen/MachineInstr.h"
#include "llvm/CodeGen/MachineMemOperand.h"
#include "llvm/CodeGen/TargetOpcodes.h"
#include "llvm/IR/InstrTypes.h"
#include "llvm/IR/IntrinsicsAMDGPU.h"
#include "llvm/MC/LaneBitmask.h"
#include "llvm/Support/AtomicOrdering.h"
#include "llvm/Support/MathExtras.h"
#include "llvm/TargetParser/Triple.h"
#include <array>
#include <utility>
// Instructions that LLVM defines by other generic instructions. Replace each
// one with these instructions in the facts, before the binding reads them. So
// the independent program, the proof and the search for a counterexample use
// the semantics that the Lean library has for the steps. This file is trusted
// for the replacement. Each function names its source in LLVM.
namespace mir {
// LegalizerHelper and LangRef give each step of a reduction the operation of
// the matching scalar opcode.
static StringRef reductionStep(StringRef Op) {
  return llvm::StringSwitch<StringRef>(Op)
      .Case("G_VECREDUCE_SEQ_FADD", "G_FADD")
      .Case("G_VECREDUCE_SEQ_FMUL", "G_FMUL")
      .Case("G_VECREDUCE_FMAX", "G_FMAXNUM")
      .Case("G_VECREDUCE_FMIN", "G_FMINNUM")
      .Case("G_VECREDUCE_FMAXIMUM", "G_FMAXIMUM")
      .Case("G_VECREDUCE_FMINIMUM", "G_FMINIMUM")
      .Case("G_VECREDUCE_FMAXIMUMNUM", "G_FMAXIMUMNUM")
      .Case("G_VECREDUCE_FMINIMUMNUM", "G_FMINIMUMNUM")
      .Default({});
}
// An intrinsic of AMDGPU with a floating-point result that depends only on the
// bits of its operands, or 0.
static unsigned exactIntrinsic(const O &MI) {
  if (str(MI, "mnemonic") != "G_INTRINSIC")
    return 0;
  for (const auto &Arg : array(MI, "operands"))
    if (auto ID = obj(Arg).getInteger("intrinsicID"))
      return llvm::is_contained(
                 {Intrinsic::amdgcn_fract, Intrinsic::amdgcn_fmul_legacy,
                  Intrinsic::amdgcn_div_scale, Intrinsic::amdgcn_div_fmas,
                  Intrinsic::amdgcn_div_fixup},
                 *ID)
                 ? *ID
                 : 0;
  return 0;
}
static bool isSequential(StringRef Op) {
  return Op.starts_with("G_VECREDUCE_SEQ_");
}
// The order of the steps is free. G_VECREDUCE_FADD and G_VECREDUCE_FMUL are not
// here. Their result depends on the order for ordinary numbers.
static bool isUnorderedExtreme(StringRef Op) {
  return !reductionStep(Op).empty() && !isSequential(Op);
}
static bool isIndexed(StringRef Op) {
  return Op == "G_INDEXED_LOAD" || Op == "G_INDEXED_SEXTLOAD" ||
         Op == "G_INDEXED_ZEXTLOAD" || Op == "G_INDEXED_STORE";
}

static bool isCopyBlock(StringRef Op) {
  return Op == "G_MEMCPY" || Op == "G_MEMCPY_INLINE";
}
bool isBlock(StringRef Op) {
  return isCopyBlock(Op) || Op == "G_MEMMOVE" || Op == "G_MEMSET" ||
         Op == "G_MEMSET_INLINE" || Op == "G_BZERO";
}

static bool isAtomicUpdate(StringRef Op) {
  return Op.starts_with("G_ATOMICRMW_") || Op.starts_with("G_ATOMIC_CMPXCHG") ||
         Op == "G_AMDGPU_ATOMIC_CMPXCHG";
}
static bool isAtomic(const O &MI) {
  return isAtomicUpdate(str(MI, "mnemonic")) ||
         llvm::any_of(array(MI, "memory"),
                      [](const V &Mem) { return num(obj(Mem), "success"); });
}
// The first opcode with an atomic access.
StringRef atomicUse(const V &Endpoint) {
  for (const auto &Row : array(object(obj(Endpoint), "facts"), "mi"))
    if (isAtomic(obj(Row)))
      return *obj(Row).getString("mnemonic");
  return {};
}

namespace {
struct Expander {
  const O &Facts;
  const O *Other = nullptr;
  A Rows, Regs;
  // The original number of each row, and the new number of each original row.
  std::vector<unsigned> Origin;
  std::map<unsigned, unsigned> Moved;
  std::map<unsigned, O> Types;
  unsigned NextReg = 0, Current = 0;
  std::string Error;
  // The accesses of the other side that already selected a division into parts.
  unsigned OtherLoads = 0, OtherStores = 0;
  // Keep each G_MEMCPY_INLINE.
  bool KeepInline = false;
  // A write is before the current row. A part of a copy has several bytes.
  bool Wrote = false, WideCopy = false;
  // For a function with an atomic access: the name of each access in program
  // order, the opcodes with a written value that is not known, and the widths
  // of the entry values that this side adds.
  bool Atomic = false;
  A Accesses, Open, Slots;
  // The part of a wide result that comes from the memory.
  std::map<unsigned, unsigned> Narrow;
  // The first register that the expansion adds.
  unsigned FirstNew = 0;

  explicit Expander(const O &Facts) : Facts(Facts) {
    for (const auto &Reg : array(Facts, "vregs")) {
      unsigned ID = num(obj(Reg), "vreg");
      Types.emplace(ID, obj(Reg));
      NextReg = std::max(NextReg, ID + 1);
    }
    FirstNew = NextReg;
  }
  bool fail(const Twine &Why) {
    Error = Why.str();
    return false;
  }
  StringRef type(unsigned Reg) const {
    return Types.at(Reg).getString("llt").value_or("");
  }
  // A new register with the type and the bank of another one.
  unsigned clone(unsigned Reg) {
    O Copy = Types.at(Reg);
    Copy["vreg"] = NextReg;
    Types.emplace(NextReg, std::move(Copy));
    return NextReg++;
  }
  static O reg(unsigned Reg, bool Def) {
    O Op{{"kind", 0},
         {"vreg", Reg},
         {"def", Def},
         {"readsReg", !Def},
         {"sub", 0}};
    for (const auto *Key : {"implicit", "undef", "internal", "kill", "dead",
                            "debug", "earlyClobber"})
      Op[Key] = false;
    return Op;
  }
  void push(O MI) {
    MI["i"] = Rows.size();
    Origin.push_back(Current);
    Rows.push_back(std::move(MI));
  }
  // An instruction without an effect.
  void emit(unsigned Opcode, StringRef Name, unsigned Flags,
            ArrayRef<unsigned> Defs, ArrayRef<unsigned> Uses) {
    const auto &From = obj(array(Facts, "mi")[Current]);
    O MI{{"opcode", Opcode},
         {"mnemonic", Name.str()},
         {"bb", num(From, "bb")},
         {"domain", "pre-isel-generic"},
         {"flags", Flags},
         {"mmoCount", 0},
         {"memory", A{}},
         {"descriptorFlags", field(From, "descriptorFlags")},
         {"targetBits", field(From, "targetBits")},
         {"wouldBeTriviallyDead", true}};
    for (const auto *Key :
         {"phi", "call", "load", "store", "sideEffects", "terminator", "debug",
          "return", "branch", "barrier", "mayRaiseFPException", "convergent",
          "notDuplicable", "bundlePred", "bundleSucc"})
      MI[Key] = false;
    MI["pseudo"] = true;
    A Ops;
    for (unsigned Reg : Defs) {
      auto Op = reg(Reg, true);
      Op["defOrdinal"] = Ops.size();
      Op["operand"] = Ops.size();
      Ops.push_back(std::move(Op));
    }
    for (unsigned Reg : Uses) {
      auto Op = reg(Reg, false);
      Op["operand"] = Ops.size();
      Ops.push_back(std::move(Op));
    }
    MI["operands"] = std::move(Ops);
    push(std::move(MI));
  }
  std::optional<std::vector<unsigned>> registers(const O &MI,
                                                 unsigned Defs) const {
    std::vector<unsigned> Regs;
    for (auto [I, Arg] : llvm::enumerate(array(MI, "operands"))) {
      const auto &Op = obj(Arg);
      auto Reg = Op.getInteger("vreg");
      if (!Reg || flag(Op, "implicit") || flag(Op, "undef") || num(Op, "sub") ||
          Op.get("tiedTo") || flag(Op, "def") != (I < Defs))
        return std::nullopt;
      Regs.push_back(*Reg);
    }
    return Regs;
  }

  // GenericOpcode.md "G_INDEXED_LOAD": "Combines a GEP with a load. $newaddr is
  // set to $base + $offset. If $am is 0 (post-indexed), then the value is
  // loaded from $base; if $am is 1 (pre-indexed) then the value is loaded from
  // $newaddr." The other loads extend as G_SEXTLOAD and G_ZEXTLOAD do, and
  // G_INDEXED_STORE has the same indexing. The address has no flag, so it wraps
  // as G_PTR_ADD without a flag does. The memory operand stays with the access.
  bool indexed(const O &MI, bool Store) {
    auto Name = str(MI, "mnemonic");
    const auto &Args = array(MI, "operands");
    auto Mode = Args.empty() ? std::optional<StringRef>()
                             : obj(Args.back()).getString("imm");
    A Kept(Args);
    if (Mode)
      Kept.pop_back();
    auto Regs = registers(O{{"operands", std::move(Kept)}}, Store ? 1 : 2);
    if (!Regs || Regs->size() != 4 || !Mode || (*Mode != "0" && *Mode != "1"))
      return fail("unsupported operands");
    unsigned Next = (*Regs)[!Store], Base = (*Regs)[2], Offset = (*Regs)[3];
    emit(TargetOpcode::G_PTR_ADD, "G_PTR_ADD", 0, Next, {Base, Offset});
    unsigned Address = *Mode == "1" ? Next : Base;
    std::string Plain = "G_" + Name.substr(StringRef("G_INDEXED_").size());
    unsigned Opcode = llvm::StringSwitch<unsigned>(Plain)
                          .Case("G_LOAD", TargetOpcode::G_LOAD)
                          .Case("G_SEXTLOAD", TargetOpcode::G_SEXTLOAD)
                          .Case("G_ZEXTLOAD", TargetOpcode::G_ZEXTLOAD)
                          .Case("G_STORE", TargetOpcode::G_STORE);
    if (Store)
      emit(Opcode, Plain, num(MI, "flags"), {}, {(*Regs)[1], Address});
    else
      emit(Opcode, Plain, num(MI, "flags"), (*Regs)[0], Address);
    auto &Access = *Rows.back().getAsObject();
    for (const auto *Key :
         {"mmoCount", "memory", "load", "store", "wouldBeTriviallyDead"})
      Access[Key] = field(MI, Key);
    return true;
  }

  // The flags of a reduction or of G_FMODF go to each step, as in
  // fewerElementsVectorSeqReductions and lowerFMODF of LegalizerHelper. With
  // nsz, each step can change the sign of its zero.
  // LangRef "llvm.modf.*": two results. GMIR/FPIntegral.lean has one
  // operation for each result, with the name after the colon.
  bool modf(const O &MI) {
    auto Regs = registers(MI, 2);
    if (!Regs || Regs->size() != 3)
      return fail("unsupported operands");
    for (unsigned I : {0u, 1u})
      emit(TargetOpcode::G_FMODF, I ? "G_FMODF:integer" : "G_FMODF:fraction",
           num(MI, "flags"), (*Regs)[I], (*Regs)[2]);
    return true;
  }

  // The exact intrinsics of AMDGPU. Each expansion has the value of the
  // rocjitsu model of the instruction that AMDGPUInstructionSelector.cpp
  // selects. tests/machine/DivisionBridge.lean compares the two.
  //
  // A NaN result is a NaN of the rule in LangRef, "Behavior of Floating-Point
  // NaN values". The NaN of the instruction is one of this set.
  //
  // f16 has no expansion. The result of V_DIV_FIXUP_F16 depends on the mode bit
  // FP16_OVFL, and the facts do not have this bit.
  struct Format {
    unsigned Width, Fraction, Bias;
    const char *Name;
  };
  std::optional<Format> format(unsigned Reg) const {
    return llvm::StringSwitch<std::optional<Format>>(type(Reg))
        .Case("f32", Format{32, 23, 127, "float"})
        .Case("f64", Format{64, 52, 1023, "double"})
        .Default(std::nullopt);
  }
  // A floating-point constant with the type of `Reg`.
  unsigned constantLike(unsigned Reg, const Format &F, const APInt &Bits) {
    unsigned Dst = clone(Reg);
    SmallString<32> Text;
    Bits.toString(Text, 16, false);
    emit(TargetOpcode::G_FCONSTANT, "G_FCONSTANT", 0, Dst, {});
    auto &Args = *Rows.back().getAsObject()->getArray("operands");
    Args.push_back(O{{"kind", unsigned(MachineOperand::MO_FPImmediate)},
                     {"operand", 1},
                     {"targetFlags", 0},
                     {"width", F.Width},
                     {"fpFormat", F.Name},
                     {"bits", Text.str().lower()}});
    return Dst;
  }
  unsigned number(unsigned Width, uint64_t Value) {
    return literal(APInt(Width, Value, /*isSigned=*/false,
                         /*implicitTrunc=*/true));
  }
  unsigned binary(unsigned Opcode, StringRef Name, StringRef Type, unsigned X,
                  unsigned Y) {
    unsigned Dst = value(Type);
    emit(Opcode, Name, 0, Dst, {X, Y});
    return Dst;
  }
  unsigned test(CmpInst::Predicate Code, StringRef Name, unsigned X,
                unsigned Y) {
    return compare(Name, Code, value("i1"), X, Y);
  }
  unsigned floatTest(CmpInst::Predicate Code, unsigned Flags, unsigned X,
                     unsigned Y) {
    unsigned Dst = value("i1");
    emit(TargetOpcode::G_FCMP, "G_FCMP", Flags, Dst, {X, Y});
    auto &Args = *Rows.back().getAsObject()->getArray("operands");
    Args.insert(Args.begin() + 1,
                O{{"kind", unsigned(MachineOperand::MO_Predicate)},
                  {"targetFlags", 0},
                  {"predicate", unsigned(Code)}});
    for (auto [I, Arg] : llvm::enumerate(Args))
      (*Arg.getAsObject())["operand"] = I;
    return Dst;
  }
  unsigned select(unsigned Flags, unsigned Like, unsigned Test, unsigned X,
                  unsigned Y) {
    unsigned Dst = clone(Like);
    emit(TargetOpcode::G_SELECT, "G_SELECT", Flags, Dst, {Test, X, Y});
    return Dst;
  }
  // The bits of a number, and its exponent field.
  unsigned pattern(unsigned Reg, const Format &F) {
    unsigned Dst = value("i" + std::to_string(F.Width));
    emit(TargetOpcode::G_BITCAST, "G_BITCAST", 0, Dst, Reg);
    return Dst;
  }
  unsigned exponent(unsigned Bits, const Format &F) {
    auto Type = "i" + std::to_string(F.Width);
    unsigned High = binary(TargetOpcode::G_LSHR, "G_LSHR", Type, Bits,
                           number(F.Width, F.Fraction));
    return binary(TargetOpcode::G_AND, "G_AND", Type, High,
                  number(F.Width, 2 * F.Bias + 1));
  }

  // Each NaN that LangRef permits for an operation with the operands `X`:
  // "Behavior of Floating-Point NaN values". The sign is free, and the payload
  // is zero, that of an operand that is a NaN, or one that the target adds. So
  // a constant is wrong here. This sum is a NaN for all operands: a number is
  // replaced by an infinity, and the sum of the two infinities is invalid.
  // `NoNumber` has the test of each operand.
  unsigned eachNaN(const Format &F, std::array<unsigned, 2> X,
                   ArrayRef<unsigned> NoNumber) {
    APInt Infinity(F.Width, uint64_t(2 * F.Bias + 1) << F.Fraction);
    unsigned Sum = clone(X[0]);
    unsigned Left =
        select(0, Sum, NoNumber[0], X[0], constantLike(Sum, F, Infinity));
    unsigned Right =
        select(0, Sum, NoNumber[1], X[1],
               constantLike(Sum, F, Infinity | APInt::getSignMask(F.Width)));
    emit(TargetOpcode::G_FADD, "G_FADD", 0, Sum, {Left, Right});
    return Sum;
  }

  // V_FRACT, `looseValue .fract` and `F64.fract`: x - floor(x) with one
  // rounding, and at most the largest number below 1. An infinity gives a NaN,
  // because the difference of two equal infinities is invalid. The flags apply
  // to the operand and the result of the difference. Its operand x is an
  // infinity or a NaN if and only if the floor is one.
  bool fraction(const Format &F, unsigned Flags, ArrayRef<unsigned> Regs) {
    unsigned Dst = Regs[0], X = Regs[1];
    unsigned Floor = clone(Dst), Rest = clone(Dst);
    emit(TargetOpcode::G_FFLOOR, "G_FFLOOR", 0, Floor, X);
    emit(TargetOpcode::G_FSUB, "G_FSUB", Flags, Rest, {X, Floor});
    unsigned Limit = constantLike(
        Dst, F, APInt(F.Width, (uint64_t(F.Bias) << F.Fraction) - 1));
    unsigned Above = floatTest(CmpInst::FCMP_OGT, 0, Rest, Limit);
    emit(TargetOpcode::G_SELECT, "G_SELECT", 0, Dst, {Above, Limit, Rest});
    return true;
  }

  // V_MUL_LEGACY_F32 and V_MUL_DX9_ZERO_F32, `legacyMulValue`: +0 if an operand
  // is a zero, and the product if not. The comparisons have the promises about
  // the operands, because the select does not read each product.
  bool legacyProduct(const Format &F, unsigned Flags, ArrayRef<unsigned> Regs) {
    unsigned Dst = Regs[0], X = Regs[1], Y = Regs[2];
    unsigned Promise =
        Flags & (MachineInstr::FmNoNans | MachineInstr::FmNoInfs);
    unsigned Zero = constantLike(Dst, F, APInt(F.Width, 0));
    unsigned Either = binary(TargetOpcode::G_OR, "G_OR", "i1",
                             floatTest(CmpInst::FCMP_OEQ, Promise, X, Zero),
                             floatTest(CmpInst::FCMP_OEQ, Promise, Y, Zero));
    unsigned Product = clone(Dst);
    emit(TargetOpcode::G_FMUL, "G_FMUL", Flags, Product, {X, Y});
    emit(TargetOpcode::G_SELECT, "G_SELECT", Flags & MachineInstr::FmNsz, Dst,
         {Either, Zero, Product});
    return true;
  }

  // V_DIV_SCALE, `divisionScale`. selectDivScale of AMDGPUInstructionSelector
  // gives the instruction the selected operand, the denominator and the
  // numerator. The value is the selected operand times 1, 2 ^ K or 2 ^ -K. The
  // exponent fields of the two operands select the factor. So the one rounding
  // is that of the product. The model compares the selected operand with the
  // denominator. Only a difference of at least `Far` uses this result, and
  // equal operands have the difference 0. So the immediate decides it.
  //
  // RDNA has an overflow for a factor 2 ^ -K and a small operand. This cannot
  // occur here: the factor needs a denominator with a large exponent, and a
  // selected numerator that is not more than `Far` below it.
  bool divisionScale(const Format &F, bool Numerator, ArrayRef<unsigned> Regs) {
    unsigned Dst = Regs[0], Flag = Regs[1], N = Regs[2], D = Regs[3];
    unsigned Far = F.Width == 32 ? 96 : 768, K = F.Width == 32 ? 64 : 128;
    auto Type = "i" + std::to_string(F.Width);
    unsigned NE = exponent(pattern(N, F), F), DE = exponent(pattern(D, F), F);
    unsigned Delta = binary(TargetOpcode::G_SUB, "G_SUB", Type, NE, DE);
    unsigned Above =
        test(CmpInst::ICMP_SGE, "sge", Delta, number(F.Width, uint64_t(Far)));
    unsigned Below =
        test(CmpInst::ICMP_SLE, "sle", Delta, number(F.Width, -uint64_t(Far)));
    emit(TargetOpcode::G_OR, "G_OR", 0, Flag, {Above, Below});
    auto Power = [&](int Exponent) {
      return constantLike(
          Dst, F, APInt(F.Width, uint64_t(F.Bias + Exponent) << F.Fraction));
    };
    unsigned One = Power(0), Up = Power(K), Down = Power(-int(K));
    // The cases of the model, from the last one to the first one.
    unsigned Factor = select(
        0, Dst,
        test(CmpInst::ICMP_ULE, "ule", NE, number(F.Width, F.Fraction + 1)), Up,
        One);
    Factor = select(0, Dst, Below, Numerator ? Up : One, Factor);
    unsigned Large =
        test(CmpInst::ICMP_UGE, "uge", DE, number(F.Width, 2 * F.Bias - 1));
    Factor =
        select(0, Dst, Large,
               Numerator ? select(0, Dst, Below, One, Down) : Down, Factor);
    Factor =
        select(0, Dst, test(CmpInst::ICMP_EQ, "eq", DE, number(F.Width, 0)), Up,
               Factor);
    Factor = select(0, Dst, Above, Numerator ? One : Up, Factor);
    unsigned Product = clone(Dst);
    emit(TargetOpcode::G_FMUL, "G_FMUL", 0, Product,
         {Numerator ? N : D, Factor});
    // A zero operand or a NaN in the selected operand gives a NaN. The product
    // of a number and a factor is not a NaN.
    unsigned Zero = constantLike(Dst, F, APInt(F.Width, 0));
    unsigned Either = binary(TargetOpcode::G_OR, "G_OR", "i1",
                             floatTest(CmpInst::FCMP_OEQ, 0, N, Zero),
                             floatTest(CmpInst::FCMP_OEQ, 0, D, Zero));
    unsigned NoNumber[] = {floatTest(CmpInst::FCMP_UNO, 0, N, N),
                           floatTest(CmpInst::FCMP_UNO, 0, D, D)};
    Either =
        binary(TargetOpcode::G_OR, "G_OR", "i1", Either, NoNumber[!Numerator]);
    emit(TargetOpcode::G_SELECT, "G_SELECT", 0, Dst,
         {Either, eachNaN(F, {N, D}, NoNumber), Product});
    return true;
  }

  // The sources for two values of the division steps disagree, and there is no
  // evidence of the hardware. So no verdict can depend on these values: the
  // function gets no exact meaning, and the preservation tier can compare it.
  //
  // The condition bit of V_DIV_SCALE. The AMD manuals (RDNA3, MI300, CDNA4)
  // give 0 if an operand is a zero, and also if the denominator is an infinity
  // or a NaN, because then no case of their list applies. rocjitsu decides the
  // bit from the two exponent fields and can give 1. For a numerator that is an
  // infinity or a NaN, the two sources agree.
  //
  // V_DIV_FIXUP with a NaN as the quotient, if the two other operands are
  // numbers that are not zero. The manuals give the NaN with the sign of the
  // division, and rocjitsu gives an infinity or a zero.
  enum : unsigned { IsZero = 1, IsInfinity = 2, IsNaN = 4, IsOther = 8 };
  // The classes that the value of `Reg` can have.
  unsigned classes(const Format &F, unsigned Reg) const {
    auto Bits = constant(Reg, /*Float=*/true);
    if (!Bits)
      return IsZero | IsInfinity | IsNaN | IsOther;
    uint64_t Magnitude = Bits->getLoBits(F.Width - 1).getLimitedValue();
    uint64_t Infinity = uint64_t(2 * F.Bias + 1) << F.Fraction;
    return !Magnitude              ? IsZero
           : Magnitude == Infinity ? IsInfinity
           : Magnitude > Infinity  ? IsNaN
                                   : IsOther;
  }
  bool hasOpenBit(const Format &F, ArrayRef<unsigned> Regs) const {
    return !array(Types.at(Regs[1]), "usesNoDbg").empty() &&
           ((classes(F, Regs[2]) & IsZero) ||
            (classes(F, Regs[3]) & (IsZero | IsInfinity | IsNaN)));
  }
  bool hasOpenQuotient(const Format &F, ArrayRef<unsigned> Regs) const {
    return (classes(F, Regs[1]) & IsNaN) && (classes(F, Regs[2]) & IsOther) &&
           (classes(F, Regs[3]) & IsOther);
  }

  // V_DIV_FMAS, `divisionFmas`. The name after the colon is the operation
  // FPModed.divFmas of GMIR/FPModed.lean.
  bool divisionSum(ArrayRef<unsigned> Regs) {
    unsigned Dst = Regs[0], Plain = clone(Dst), Scaled = clone(Dst);
    emit(TargetOpcode::G_FMA, "G_FMA", 0, Plain, Regs.slice(1, 3));
    emit(TargetOpcode::G_FMA, DivFmas, 0, Scaled, Regs.slice(1, 3));
    emit(TargetOpcode::G_SELECT, "G_SELECT", 0, Dst, {Regs[4], Scaled, Plain});
    return true;
  }

  // V_DIV_FIXUP, `fixupValue`. If an operand of the division is a NaN, an
  // infinity or a zero, the result is that of the division C / B. If not, the
  // result has the sign of the division, and the magnitude of the quotient P. A
  // magnitude above the one of infinity becomes infinity. A division far below
  // the least subnormal number gives a zero.
  bool divisionFixup(const Format &F, ArrayRef<unsigned> Regs) {
    unsigned Dst = Regs[0], P = Regs[1], B = Regs[2], C = Regs[3];
    auto Type = "i" + std::to_string(F.Width);
    auto Special = [&](unsigned Reg) {
      unsigned Result = value("i1");
      emit(TargetOpcode::G_IS_FPCLASS, "G_IS_FPCLASS", 0, Result, Reg);
      auto &Args = *Rows.back().getAsObject()->getArray("operands");
      Args.push_back(O{{"kind", unsigned(MachineOperand::MO_Immediate)},
                       {"operand", 2},
                       {"targetFlags", 0},
                       {"imm", std::to_string(fcNan | fcInf | fcZero)}});
      return Result;
    };
    unsigned Exact =
        binary(TargetOpcode::G_OR, "G_OR", "i1", Special(B), Special(C));
    unsigned Ratio = clone(Dst);
    emit(TargetOpcode::G_FDIV, "G_FDIV", 0, Ratio, {C, B});
    unsigned PB = pattern(P, F), BB = pattern(B, F), CB = pattern(C, F);
    // The select does not read P if it takes the division. A poison P must also
    // give a poison result there. So the condition has a test of P, which is
    // false for each number.
    Exact = binary(TargetOpcode::G_OR, "G_OR", "i1", Exact,
                   test(CmpInst::ICMP_ULT, "ult", PB, number(F.Width, 0)));
    auto Mask = [&](unsigned Reg, const APInt &Bits) {
      return binary(TargetOpcode::G_AND, "G_AND", Type, Reg, literal(Bits));
    };
    unsigned Sign = Mask(binary(TargetOpcode::G_XOR, "G_XOR", Type, BB, CB),
                         APInt::getSignMask(F.Width));
    unsigned Magnitude =
        binary(TargetOpcode::G_SMIN, "G_SMIN", Type,
               Mask(PB, APInt::getSignedMaxValue(F.Width)),
               number(F.Width, uint64_t(2 * F.Bias + 1) << F.Fraction));
    unsigned Delta = binary(TargetOpcode::G_SUB, "G_SUB", Type, exponent(CB, F),
                            exponent(BB, F));
    unsigned Tiny = test(CmpInst::ICMP_SLT, "slt", Delta,
                         number(F.Width, -uint64_t(F.Bias + F.Fraction)));
    unsigned Kept = value(Type);
    emit(TargetOpcode::G_SELECT, "G_SELECT", 0, Kept,
         {Tiny, number(F.Width, 0), Magnitude});
    unsigned Joined = binary(TargetOpcode::G_OR, "G_OR", Type, Sign, Kept);
    unsigned Fixed = clone(Dst);
    emit(TargetOpcode::G_BITCAST, "G_BITCAST", 0, Fixed, Joined);
    emit(TargetOpcode::G_SELECT, "G_SELECT", 0, Dst, {Exact, Ratio, Fixed});
    return true;
  }

  // llvm.amdgcn.workitem.id.*: the steps of legalizeWorkitemIDIntrinsic in
  // AMDGPULegalizerInfo.cpp. A packed field has no G_ASSERT_ZEXT there, and a
  // complete register has one. A launch gives no number above `max`, so the
  // steps are exact for each word that a launch can give. `launch` of the
  // binding has these words: another word is not a counterexample. The register
  // has its entry value only at the start of the function.
  static unsigned workitemDimension(const O &MI) {
    if (str(MI, "mnemonic") != "G_INTRINSIC")
      return 3;
    for (const auto &Arg : array(MI, "operands"))
      if (auto ID = obj(Arg).getInteger("intrinsicID"))
        return *ID == Intrinsic::amdgcn_workitem_id_x   ? 0
               : *ID == Intrinsic::amdgcn_workitem_id_y ? 1
               : *ID == Intrinsic::amdgcn_workitem_id_z ? 2
                                                        : 3;
    return 3;
  }
  const O *workitemField(unsigned Dim) const {
    const auto *GPU = Facts.getObject("amdgpu");
    const auto *IDs = GPU ? GPU->getArray("workitemIDs") : nullptr;
    return IDs && IDs->size() == 3 ? (*IDs)[Dim].getAsObject() : nullptr;
  }
  // The binding has a rule for the complete field of the dimension x.
  static bool isWorkitem(const O &Facts, const O &MI) {
    unsigned Dim = workitemDimension(MI);
    if (Dim)
      return Dim < 3;
    const auto *GPU = Facts.getObject("amdgpu");
    const auto *X = GPU ? GPU->getObject("workitemX") : nullptr;
    return X && (num(*X, "mask") != 1023 || num(*X, "max") != 1023);
  }
  void readWorkitems() {
    for (const auto &Row : array(Facts, "mi")) {
      if (!isWorkitem(Facts, obj(Row)))
        continue;
      const auto *Field = workitemField(workitemDimension(obj(Row)));
      if (!Field || InputWords.count(str(*Field, "reg")))
        continue;
      unsigned Word = value("i32");
      InputWords.emplace(str(*Field, "reg"), Word);
      emit(TargetOpcode::COPY, "COPY", 0, Word, {});
      auto Op = reg(Word, false);
      Op.erase("vreg");
      Op["phys"] = str(*Field, "reg");
      Op["units"] = A(array(*Field, "units"));
      Op["operand"] = 1;
      Rows.back().getAsObject()->getArray("operands")->push_back(std::move(Op));
    }
  }
  bool workitem(const O &MI) {
    const auto *Field = workitemField(workitemDimension(MI));
    if (!Field)
      return fail("no input register for the number of the workitem");
    // The launch facts give the number its range.
    if (field(Facts, "amdgpu") != field(*Other, "amdgpu"))
      return fail("different launch facts for the number of the workitem");
    A Kept(array(MI, "operands"));
    Kept.erase(Kept.begin() + 1);
    auto Regs = registers(O{{"operands", std::move(Kept)}}, 1);
    unsigned Mask = num(*Field, "mask"), Max = num(*Field, "max");
    if (!Regs || Regs->size() != 1 || bits(type(Regs->front())) != 32 ||
        num(MI, "flags"))
      return fail("unsupported read of the number of the workitem");
    unsigned Shift, Width;
    if (!llvm::isShiftedMask_32(Mask, Shift, Width) ||
        (Mask != ~0u && Width != 10) || !llvm::isMask_32(Max))
      return fail("unsupported range of the number of the workitem");
    unsigned Word = InputWords.at(str(*Field, "reg"));
    if (Shift)
      Word = binary(TargetOpcode::G_LSHR, "G_LSHR", "i32", Word,
                    number(32, Shift));
    if (Mask != ~0u)
      Word =
          binary(TargetOpcode::G_AND, "G_AND", "i32", Word, number(32, 1023));
    unsigned Dst = Regs->front(), Bound = llvm::bit_width(Max);
    if (!Max)
      Word = number(32, 0);
    if (!Max || Mask != ~0u || Bound == 32) {
      emit(TargetOpcode::COPY, "COPY", 0, Dst, Word);
      return true;
    }
    emit(TargetOpcode::G_ASSERT_ZEXT, "G_ASSERT_ZEXT", 0, Dst, Word);
    Rows.back()
        .getAsObject()
        ->getArray("operands")
        ->push_back(O{{"kind", unsigned(MachineOperand::MO_Immediate)},
                      {"operand", 2},
                      {"targetFlags", 0},
                      {"imm", std::to_string(Bound)}});
    return true;
  }

  // The words that a launch can give to the input registers of the numbers: for
  // each register, its fields with their largest numbers. The other bits of a
  // packed register are 0 (packWorkitemId of lean-rj-isa).
  A launch() const {
    std::map<std::string, A> Fields;
    for (unsigned Dim = 0; Dim < 3; ++Dim)
      if (const auto *Field = workitemField(Dim))
        Fields[str(*Field, "reg")].push_back(
            A{num(*Field, "mask"), num(*Field, "max")});
    A Result;
    if (!InputWords.empty())
      for (auto &[Name, Word] : Fields)
        Result.push_back(O{{"reg", Name}, {"fields", std::move(Word)}});
    return Result;
  }

  // llvm.amdgcn.wavefrontsize: legalizeIntrinsic of AMDGPULegalizerInfo.cpp
  // gives the constant of the subtarget, and the facts have the same one.
  static bool isWaveSize(const O &MI) {
    if (str(MI, "mnemonic") != "G_INTRINSIC")
      return false;
    return llvm::any_of(array(MI, "operands"), [](const V &Arg) {
      return obj(Arg).getInteger("intrinsicID") ==
             Intrinsic::amdgcn_wavefrontsize;
    });
  }
  bool waveSize(const O &MI) {
    const auto *GPU = Facts.getObject("amdgpu");
    unsigned Size = GPU ? num(*GPU, "waveSize") : 0;
    A Kept(array(MI, "operands"));
    Kept.erase(Kept.begin() + 1);
    auto Regs = registers(O{{"operands", std::move(Kept)}}, 1);
    if (!Regs || Regs->size() != 1 || bits(type(Regs->front())) != 32 ||
        num(MI, "flags") || (Size != 32 && Size != 64) ||
        field(Facts, "amdgpu") != field(*Other, "amdgpu"))
      return fail("unsupported read of the wave size");
    emit(TargetOpcode::COPY, "COPY", 0, Regs->front(), number(32, Size));
    return true;
  }

  // The generations whose instruction has a model in rocjitsu. The
  // instructions of older ones are different. For example V_FRACT of SI and CI
  // "mishandles infinities, may return 1.0" (IntrinsicsAMDGPU.td).
  static bool hasModel(StringRef CPU, unsigned ID) {
    if (llvm::is_contained({"gfx1100", "gfx1101", "gfx1102", "gfx1103",
                            "gfx1200", "gfx1201", "gfx1250"},
                           CPU))
      return true;
    return CPU == "gfx942" || CPU == "gfx950" ||
           (CPU == "gfx908" && ID == Intrinsic::amdgcn_fract);
  }
  bool intrinsic(const O &MI) {
    unsigned ID = exactIntrinsic(MI), Flags = num(MI, "flags");
    A Kept(array(MI, "operands"));
    unsigned Defs = ID == Intrinsic::amdgcn_div_scale ? 2 : 1;
    auto Name = str(obj(Kept[Defs]), "intrinsic");
    Kept.erase(Kept.begin() + Defs);
    std::optional<StringRef> Choice;
    if (Defs == 2) {
      Choice = obj(Kept.back()).getString("imm");
      Kept.pop_back();
    }
    auto Regs = registers(O{{"operands", std::move(Kept)}}, Defs);
    unsigned Uses = ID == Intrinsic::amdgcn_fract       ? 1
                    : ID == Intrinsic::amdgcn_div_fmas  ? 4
                    : ID == Intrinsic::amdgcn_div_fixup ? 3
                                                        : 2;
    if (!Regs || Regs->size() != Defs + Uses ||
        (Defs == 2 && (!Choice || (*Choice != "0" && *Choice != "1"))))
      return fail(Name + ": unsupported operands");
    auto F = format(Regs->front());
    for (auto [I, Reg] : llvm::enumerate(*Regs)) {
      bool Flag =
          (Defs == 2 && I == 1) || (ID == Intrinsic::amdgcn_div_fmas && I == 4);
      if (Flag ? type(Reg) != "i1" && type(Reg) != "s1"
               : type(Reg) != type(Regs->front()))
        F.reset();
    }
    if (!F || (F->Width != 32 && ID == Intrinsic::amdgcn_fmul_legacy))
      return fail(Name + ": unsupported type " + type(Regs->front()));
    if (!hasModel(str(Facts, "cpu"), ID))
      return fail(Name + ": no model for the CPU " + str(Facts, "cpu"));
    if (!preservesIEEE(Facts, F->Width))
      return fail(Name + ": requires IEEE mode with preserved denormals");
    bool Division =
        ID != Intrinsic::amdgcn_fract && ID != Intrinsic::amdgcn_fmul_legacy;
    if (Flags &
        ~(Division ? 0u
                   : unsigned(MachineInstr::FmNoNans | MachineInstr::FmNoInfs |
                              MachineInstr::FmNsz)))
      return fail(Name + ": instruction flags");
    switch (ID) {
    case Intrinsic::amdgcn_fract:
      return fraction(*F, Flags, *Regs);
    case Intrinsic::amdgcn_fmul_legacy:
      return legacyProduct(*F, Flags, *Regs);
    case Intrinsic::amdgcn_div_scale:
      if (hasOpenBit(*F, *Regs))
        return fail(Name + ": the condition bit for an operand that can be a "
                           "zero, or a denominator that can be an infinity or "
                           "a NaN");
      return divisionScale(*F, *Choice == "1", *Regs);
    case Intrinsic::amdgcn_div_fmas:
      return divisionSum(*Regs);
    default:
      if (hasOpenQuotient(*F, *Regs))
        return fail(Name + ": a quotient that can be a NaN");
      return divisionFixup(*F, *Regs);
    }
  }

  // Does the other side join two results of `Step`, and with which lanes does
  // it apply `Step` to a vector? Both answers only select an order.
  std::pair<bool, unsigned> shapeOf(StringRef Step) const {
    std::map<unsigned, bool> Results;
    std::map<unsigned, StringRef> Seen;
    for (const auto &Reg : array(*Other, "vregs"))
      Seen.emplace(num(obj(Reg), "vreg"),
                   obj(Reg).getString("llt").value_or(""));
    bool Tree = false;
    unsigned Lanes = 0;
    for (const auto &Row : array(*Other, "mi")) {
      if (str(obj(Row), "mnemonic") != Step)
        continue;
      unsigned Joined = 0;
      for (const auto &Arg : array(obj(Row), "operands"))
        if (auto Reg = obj(Arg).getInteger("vreg")) {
          if (flag(obj(Arg), "def")) {
            Results[*Reg] = true;
            if (unsigned Count = integerShape(Seen[*Reg]).Count; Count > 1)
              Lanes = Lanes ? std::min(Lanes, Count) : Count;
          } else {
            Joined += Results.count(*Reg);
          }
        }
      Tree |= Joined > 1;
    }
    return {Tree, Lanes};
  }

  // GenericOpcode.md: "The SEQ variants perform reductions in sequential
  // order", from the start value and the first lane. LangRef
  // "llvm.vector.reduce.fadd.*" and "llvm.vector.reduce.fmul.*" give the loop.
  // LangRef "llvm.vector.reduce.fmax.*" and the related intrinsics: the steps
  // have the semantics of the scalar intrinsic, and their order is not
  // deterministic. So each order gives a permitted result, but a result of
  // one order is not each permitted result. The caller uses such an expansion
  // only for the old side of a refinement.
  bool reduce(const O &MI) {
    auto Name = str(MI, "mnemonic");
    bool Sequential = isSequential(Name);
    auto Regs = registers(MI, 1);
    if (!Regs || Regs->size() != (Sequential ? 3u : 2u))
      return fail("unsupported operands");
    unsigned Dst = Regs->front(), Vector = Regs->back();
    StringRef Element = type(Dst), Source = type(Vector);
    unsigned Count = integerShape(Source).Count;
    if (Count < 2 || !Element.contains("f") ||
        Source != ("<" + Twine(Count) + " x " + Element + ">").str())
      return fail("unsupported vector type " + Source);
    if (Sequential && type((*Regs)[1]) != Element)
      return fail("unsupported operands");
    unsigned Flags = num(MI, "flags");
    // The promise of a flag is about the operands and the result. A NaN of one
    // step is a NaN of the result. An infinity of one step is an infinity or a
    // NaN of the result only if no operand is a NaN.
    if (Sequential && (Flags & MachineInstr::FmNoInfs) &&
        !(Flags & MachineInstr::FmNoNans))
      return fail("the flag ninf without nnan");
    auto StepName = reductionStep(Name);
    unsigned Step = llvm::StringSwitch<unsigned>(StepName)
                        .Case("G_FADD", TargetOpcode::G_FADD)
                        .Case("G_FMUL", TargetOpcode::G_FMUL)
                        .Case("G_FMAXNUM", TargetOpcode::G_FMAXNUM)
                        .Case("G_FMINNUM", TargetOpcode::G_FMINNUM)
                        .Case("G_FMAXIMUM", TargetOpcode::G_FMAXIMUM)
                        .Case("G_FMINIMUM", TargetOpcode::G_FMINIMUM)
                        .Case("G_FMAXIMUMNUM", TargetOpcode::G_FMAXIMUMNUM)
                        .Case("G_FMINIMUMNUM", TargetOpcode::G_FMINIMUMNUM);
    std::vector<unsigned> Lanes;
    for (unsigned K = 0; K < Count; ++K)
      Lanes.push_back(clone(Dst));
    emit(TargetOpcode::G_UNMERGE_VALUES, "G_UNMERGE_VALUES", 0, Lanes, Vector);
    unsigned Left = Count - !Sequential;
    auto Join = [&](unsigned X, unsigned Y) {
      unsigned Result = --Left ? clone(Dst) : Dst;
      emit(Step, StepName, Flags, Result, {X, Y});
      return Result;
    };
    if (Sequential) {
      unsigned Result = (*Regs)[1];
      for (unsigned Lane : Lanes)
        Result = Join(Result, Lane);
      return true;
    }
    auto [Tree, Part] = shapeOf(StepName);
    // Join neighbors, each with `Size` lanes, until one part is left.
    auto Halve = [&](unsigned Size) {
      while (Lanes.size() > Size) {
        std::vector<unsigned> Next;
        for (unsigned First = 0; First < Lanes.size(); First += 2 * Size)
          for (unsigned K = 0; K < Size; ++K)
            Next.push_back(Join(Lanes[First + K], Lanes[First + K + Size]));
        Lanes = std::move(Next);
      }
    };
    if (isPowerOf2_32(Count)) {
      if (Part > 1 && Part < Count && isPowerOf2_32(Part))
        Halve(Part);
      if (Tree)
        Halve(1);
    }
    unsigned Result = Lanes.front();
    for (unsigned Lane : llvm::drop_begin(Lanes))
      Result = Join(Result, Lane);
    return true;
  }

  // The value of a constant, also through a copy or a zero extension. With
  // `Float`, also the bits of a floating-point constant.
  std::optional<APInt> constant(unsigned Reg, bool Float = false) const {
    for (unsigned Depth = 0; Depth < 8; ++Depth) {
      const O *Def = nullptr;
      for (const auto &Row : array(Facts, "mi")) {
        const auto &Args = array(obj(Row), "operands");
        if (!Args.empty() && obj(Args[0]).getInteger("vreg") == int64_t(Reg) &&
            flag(obj(Args[0]), "def")) {
          if (Def)
            return std::nullopt;
          Def = &obj(Row);
        }
      }
      if (!Def || array(*Def, "operands").size() != 2)
        return std::nullopt;
      const auto &Arg = obj(array(*Def, "operands")[1]);
      auto Name = str(*Def, "mnemonic");
      if (Name == "G_CONSTANT" || (Float && Name == "G_FCONSTANT")) {
        unsigned Width = num(Arg, "width");
        APInt Value;
        if (!Width || StringRef(str(Arg, "bits")).getAsInteger(16, Value))
          return std::nullopt;
        return Value.zextOrTrunc(std::max(Width, 64u));
      }
      auto Next = Arg.getInteger("vreg");
      if (!Next || num(Arg, "sub") ||
          (Name != "COPY" && Name != "G_ZEXT" &&
           !(Float && Name == "G_BITCAST")) ||
          num(*Def, "flags"))
        return std::nullopt;
      Reg = *Next;
    }
    return std::nullopt;
  }
  // A new integer register, or a new vector of integers.
  unsigned value(StringRef Type) {
    O Info{{"vreg", NextReg},  {"llt", Type.str()},   {"bank", nullptr},
           {"class", nullptr}, {"uniqueMI", nullptr}, {"defs", A{}},
           {"usesNoDbg", A{}}};
    Types.emplace(NextReg, std::move(Info));
    return NextReg++;
  }
  unsigned literal(const APInt &Value) {
    unsigned Width = Value.getBitWidth();
    unsigned Reg = value("i" + std::to_string(Width));
    SmallString<32> Text;
    Value.toString(Text, 16, false);
    emit(TargetOpcode::G_CONSTANT, "G_CONSTANT", 0, Reg, {});
    auto &Args = *Rows.back().getAsObject()->getArray("operands");
    Args.push_back(O{{"kind", unsigned(MachineOperand::MO_CImmediate)},
                     {"operand", 1},
                     {"targetFlags", 0},
                     {"width", Width},
                     {"bits", Text.str().lower()}});
    return Reg;
  }
  void access(bool Store, unsigned Reg, unsigned Address, O Memory) {
    if (Store)
      emit(TargetOpcode::G_STORE, "G_STORE", 0, {}, {Reg, Address});
    else
      emit(TargetOpcode::G_LOAD, "G_LOAD", 0, Reg, Address);
    auto &Row = *Rows.back().getAsObject();
    Row["mmoCount"] = 1;
    Row["memory"] = A{std::move(Memory)};
    Row[Store ? "store" : "load"] = true;
    Row["wouldBeTriviallyDead"] = !Store;
  }

  struct Parts {
    std::vector<std::string> Types;
    // Each store comes directly after its load.
    bool Interleaved = true;
  };
  // Divide `Size` bytes as the accesses of the other side do. The division
  // selects only which bytes one access joins.
  Parts divide(unsigned Size, bool Stores) {
    unsigned Seen = 0, Total = 0, Used = 0;
    unsigned &Cursor = Stores ? OtherStores : OtherLoads;
    Parts Found;
    bool Between = false, Waiting = false;
    for (const auto &Row : array(*Other, "mi")) {
      auto Name = str(obj(Row), "mnemonic");
      if (Total && Total < Size && Name == "G_STORE")
        Waiting = true;
      if (Name != (Stores ? "G_STORE" : "G_LOAD") || Total >= Size ||
          Seen++ < Cursor)
        continue;
      const auto &Memory = array(obj(Row), "memory");
      auto Type = Memory.size() == 1
                      ? obj(Memory[0]).getString("llt").value_or("")
                      : StringRef();
      auto Shape = integerShape(Type, 128);
      if (!Shape.Width || Shape.Width % 8)
        break;
      Between |= Waiting;
      Total += Shape.Width / 8 * Shape.Count;
      Found.Types.push_back(Type.str());
      ++Used;
    }
    if (Total == Size) {
      Cursor += Used;
      Found.Interleaved = Between;
      return Found;
    }
    Found = {};
    // G_MEMMOVE reads all bytes before the first store. With permitted ranges
    // this order is also correct for a copy.
    Found.Interleaved =
        !llvm::any_of(std::array{Other, &Facts}, [](const O *Side) {
          return llvm::any_of(array(*Side, "mi"), [](const V &Row) {
            return str(obj(Row), "mnemonic") == "G_MEMMOVE";
          });
        });
    for (unsigned Bytes = 8; Bytes; Bytes /= 2)
      for (; Size >= Bytes; Size -= Bytes)
        Found.Types.push_back("i" + std::to_string(8 * Bytes));
    return Found;
  }

  // LangRef "llvm.memcpy", "llvm.memmove" and "llvm.memset.*", and
  // GenericOpcode.md "G_BZERO". The meaning in Lean is in
  // GMIR/MemoryBulkSpec.lean: `moved` for a copy, `filled` for a fill.
  // - A length of 0 does nothing, also with an undefined pointer.
  // - The ranges of G_MEMCPY "must either be equal or non-overlapping". The row
  //   G_MEMCPY:ranges is undefined for other ranges. With permitted ranges, a
  //   store can come before the next load. G_MEMMOVE reads all bytes first.
  // - A range does not go around the end of the address space.
  // - The last operand permits a tail call. It has no effect on the memory.
  bool block(const O &MI) {
    auto Name = str(MI, "mnemonic");
    bool Copy = isCopyBlock(Name), Move = Name == "G_MEMMOVE";
    bool Reads = Copy || Move, Zero = Name == "G_BZERO";
    A Args(array(MI, "operands"));
    if (!StringRef(Name).ends_with("_INLINE")) {
      auto Tail =
          Args.empty() ? std::nullopt : obj(Args.back()).getString("imm");
      if (!Tail || (*Tail != "0" && *Tail != "1"))
        return fail("unsupported operands");
      Args.pop_back();
    }
    auto Regs = registers(O{{"operands", std::move(Args)}}, 0);
    const auto &Memory = array(MI, "memory");
    if (!Regs || Regs->size() != (Zero ? 2u : 3u) ||
        Memory.size() != (Reads ? 2u : 1u))
      return fail("unsupported operands");
    // The loads and stores have no place for the metadata of this operation. An
    // object without a name is not a promise about the bytes.
    if (const auto *Extra = MI.getObject("extra");
        Extra && Name == "G_MEMCPY_INLINE")
      if (const auto *Rest = Extra->getArray("other"))
        for (const auto &Item : *Rest)
          if (Item != "memory operand without a name")
            return fail("unsupported attribute " + *Item.getAsString());
    auto Length = constant(Regs->back());
    if (!Length)
      return fail("the length is not a constant");
    if (Length->ugt(128))
      return fail("a length of more than 128 bytes");
    unsigned Size = Length->getZExtValue();
    if (!Size)
      return true;
    std::vector<unsigned> Pointers{(*Regs)[0]};
    if (Reads)
      Pointers.push_back((*Regs)[1]);
    std::vector<unsigned> Spaces, Widths, Aligns;
    for (auto [K, Reg] : llvm::enumerate(Pointers)) {
      const auto &Mem = obj(Memory[K]);
      const auto *Info = Types.at(Reg).getObject("pointer");
      unsigned Align;
      if (num(Mem, "flags") & MachineMemOperand::MOVolatile)
        return fail("a volatile access");
      if (!Info || Info->get("lanes") ||
          num(Mem, "flags") !=
              (K ? MachineMemOperand::MOLoad : MachineMemOperand::MOStore) ||
          num(Mem, "success") || num(Mem, "failure") ||
          num(Mem, "addressSpace") != num(*Info, "addressSpace") ||
          StringRef(str(Mem, "align")).getAsInteger(10, Align))
        return fail("unsupported memory operand");
      Spaces.push_back(num(*Info, "addressSpace"));
      Widths.push_back(num(*Info, "indexWidth"));
      Aligns.push_back(Align);
    }
    auto Division = divide(Size, !Reads);
    bool Many = Division.Types.size() > 1, Overlap = false;
    if (Copy) {
      // Flat, global and constant pointers name the same bytes.
      auto IsGlobal = [](unsigned Space) {
        return !Space || Space == 1 || Space == 4;
      };
      Overlap = Spaces[0] == Spaces[1] ||
                (IsGlobal(Spaces[0]) && IsGlobal(Spaces[1]));
      if (!Overlap && (!Spaces[0] || !Spaces[1]))
        return fail("a flat pointer can name the bytes of the other pointer");
      if (Overlap && Widths[0] != Widths[1])
        return fail("different pointer widths");
    }
    if (Many || Overlap) {
      emit(TargetOpcode::COPY, "G_MEMCPY:ranges", 0, {}, Pointers);
      (*Rows.back().getAsObject())["ranges"] =
          O{{"size", Size}, {"overlap", Overlap}, {"wrap", Many}};
    }
    auto Address = [&](unsigned K, unsigned Offset) {
      if (!Offset)
        return Pointers[K];
      unsigned Distance = literal(APInt(Widths[K], Offset));
      unsigned Reg = clone(Pointers[K]);
      emit(TargetOpcode::G_PTR_ADD, "G_PTR_ADD", 0, Reg,
           {Pointers[K], Distance});
      return Reg;
    };
    auto Part = [&](unsigned K, unsigned Offset, StringRef Type) {
      auto Shape = integerShape(Type, 128);
      O Mem = obj(Memory[K]);
      Mem["llt"] = Type.str();
      Mem["bytes"] = std::to_string(Shape.Width / 8 * Shape.Count);
      Mem["align"] = std::to_string(MinAlign(Aligns[K], Offset));
      Mem["precise"] = true;
      Mem["scalable"] = false;
      return Mem;
    };
    auto Bytes = [](StringRef Type) {
      auto Shape = integerShape(Type, 128);
      return Shape.Width / 8 * Shape.Count;
    };
    unsigned Offset = 0;
    if (!Reads) {
      auto Byte =
          Zero ? std::optional<APInt>(APInt(64, 0)) : constant((*Regs)[1]);
      if (!Zero && integerShape(type((*Regs)[1])).Width != 8)
        return fail("unsupported operands");
      std::map<std::string, unsigned> Values;
      for (const auto &Type : Division.Types) {
        auto [It, New] = Values.try_emplace(Type, 0);
        if (New) {
          auto Shape = integerShape(Type, 128);
          unsigned Lane;
          if (Byte) {
            Lane = literal(APInt::getSplat(Shape.Width, Byte->trunc(8)));
          } else if (Shape.Width == 8) {
            Lane = (*Regs)[1];
          } else {
            auto Wide = "i" + std::to_string(Shape.Width);
            unsigned Low = value(Wide);
            emit(TargetOpcode::G_ZEXT, "G_ZEXT", 0, Low, (*Regs)[1]);
            unsigned Ones = literal(APInt::getSplat(Shape.Width, APInt(8, 1)));
            Lane = value(Wide);
            emit(TargetOpcode::G_MUL, "G_MUL", 0, Lane, {Low, Ones});
          }
          It->second = Lane;
          if (Shape.Count > 1) {
            It->second = value(Type);
            emit(TargetOpcode::G_BUILD_VECTOR, "G_BUILD_VECTOR", 0, It->second,
                 std::vector<unsigned>(Shape.Count, Lane));
          }
        }
        access(true, It->second, Address(0, Offset), Part(0, Offset, Type));
        Offset += Bytes(Type);
      }
      return true;
    }
    WideCopy |= llvm::any_of(Division.Types, [&](const std::string &Type) {
      return Bytes(Type) > 1;
    });
    if (Wrote && WideCopy)
      return fail("a write before the copy can leave a part of the source "
                  "undefined");
    std::vector<std::pair<unsigned, unsigned>> Waiting;
    auto Store = [&](unsigned K, unsigned At) {
      const auto &Type = Division.Types[K];
      access(true, Waiting[K].first, Address(0, At), Part(0, At, Type));
    };
    for (auto [K, Type] : llvm::enumerate(Division.Types)) {
      unsigned Reg = value(Type);
      access(false, Reg, Address(1, Offset), Part(1, Offset, Type));
      Waiting.emplace_back(Reg, Offset);
      if (Copy && Division.Interleaved)
        Store(K, Offset);
      Offset += Bytes(Type);
    }
    if (!Copy || !Division.Interleaved)
      for (unsigned K = 0; K < Waiting.size(); ++K)
        Store(K, Waiting[K].second);
    return true;
  }

  static unsigned bits(StringRef Type) {
    auto Shape = integerShape(Type, 128);
    return Shape.Count == 1 ? Shape.Width : 0;
  }
  // A register with the type of `Reg`, or an integer of the other width.
  unsigned like(unsigned Reg, unsigned Width) {
    return bits(type(Reg)) == Width ? clone(Reg)
                                    : value("i" + std::to_string(Width));
  }
  // An entry value that no instruction defines. The claim holds for each value.
  unsigned any(unsigned Reg) {
    unsigned Width = bits(type(Reg)), Fresh = clone(Reg);
    emit(TargetOpcode::COPY, "memory value", 0, Fresh, {});
    (*Rows.back().getAsObject())["opaque"] = A{O{{"event", false},
                                                 {"name", "memory value"},
                                                 {"slot", Slots.size()},
                                                 {"args", A{}},
                                                 {"dsts", A{V(A{Fresh, 0})}},
                                                 {"widths", A{Width}}}};
    Slots.push_back(Width);
    return Fresh;
  }
  void moveSlots(unsigned By) {
    for (auto &Row : Rows)
      if (auto *Values = Row.getAsObject()->getArray("opaque"))
        for (auto &Value : *Values) {
          auto &Slot = (*Value.getAsObject())["slot"];
          Slot = integer(Slot) + By;
        }
  }
  // The low bits that an access writes or compares.
  unsigned low(unsigned Reg, unsigned Width) {
    if (bits(type(Reg)) == Width)
      return Reg;
    if (auto Source = extended(Reg); Source && bits(type(*Source)) == Width)
      return *Source; // Each extension keeps the low bits.
    unsigned Part = value("i" + std::to_string(Width));
    emit(TargetOpcode::G_TRUNC, "G_TRUNC", 0, Part, Reg);
    return Part;
  }
  // The operand of the extension that defines the register.
  std::optional<unsigned> extended(unsigned Reg) const {
    const auto &Defs = array(Types.at(Reg), "defs");
    if (Defs.size() != 1)
      return std::nullopt;
    const auto &MI =
        obj(array(Facts, "mi")[integer(arr(Defs.front()).front())]);
    auto Name = str(MI, "mnemonic");
    if ((Name != "G_ANYEXT" && Name != "G_ZEXT" && Name != "G_SEXT") ||
        num(MI, "flags"))
      return std::nullopt;
    auto Regs = registers(MI, 1);
    return Regs && Regs->size() == 2 ? std::optional<unsigned>((*Regs)[1])
                                     : std::nullopt;
  }
  // The legalizer extends the operand of an atomic access with G_ANYEXT. The
  // access does not use the high bits, so the extension has no effect.
  bool isUnusedExtension(const O &MI) const {
    auto Regs = registers(MI, 1);
    if (!Regs || Regs->size() != 2)
      return false;
    const auto &Uses = array(Types.at(Regs->front()), "usesNoDbg");
    return !Uses.empty() && llvm::all_of(Uses, [&](const V &Use) {
      const auto &User = obj(array(Facts, "mi")[integer(arr(Use)[0])]);
      const auto &Memory = array(User, "memory");
      return isAtomicUpdate(str(User, "mnemonic")) && Memory.size() == 1 &&
             bits(obj(Memory[0]).getString("llt").value_or("")) ==
                 bits(type((*Regs)[1]));
    });
  }
  // Does the instruction read only the low bits of the register?
  bool readsLow(const O &MI, unsigned Reg, unsigned Width) const {
    auto Name = str(MI, "mnemonic");
    const auto &Args = array(MI, "operands");
    if (num(MI, "flags"))
      return false;
    if (Name == "G_SEXT_INREG") {
      unsigned Bits;
      return Args.size() == 3 &&
             !StringRef(str(obj(Args[2]), "imm")).getAsInteger(10, Bits) &&
             Bits <= Width;
    }
    auto Regs = registers(MI, 1);
    if (!Regs)
      return false;
    if (Name == "G_AND" && Regs->size() == 3) {
      auto Mask = constant((*Regs)[1] == Reg ? (*Regs)[2] : (*Regs)[1]);
      return Mask && Mask->getActiveBits() <= Width;
    }
    return isTrunc(MI) && bits(type(Regs->front())) &&
           bits(type(Regs->front())) <= Width;
  }
  static bool isTrunc(const O &MI) { return str(MI, "mnemonic") == "G_TRUNC"; }
  static bool isWord(StringRef Text) {
    return llvm::all_of(Text, [](char C) {
      return isAlnum(C) || StringRef("_-:.").contains(C);
    });
  }
  // Keep each attribute that both sides must have.
  bool record(const O &MI, const O &Mem, const Twine &Kind,
              ArrayRef<unsigned> Compared) {
    std::string Name;
    raw_string_ostream OS(Name);
    OS << Kind << " align " << str(Mem, "align") << " addrspace "
       << num(Mem, "addressSpace");
    // Write an ordinary name as text, and each other name as its bytes.
    if (auto Hex = Mem.getString("objectName")) {
      auto Text = fromHex(*Hex);
      if (StringRef(Text).starts_with("%") &&
          isWord(StringRef(Text).drop_front()))
        OS << " object " << Text;
      else
        OS << " object bytes " << *Hex;
    }
    if (str(Mem, "offset") != "0")
      OS << " offset " << str(Mem, "offset");
    if (unsigned Success = num(Mem, "success")) {
      auto Scope = Mem.getString("scope");
      if (!Scope || !isWord(*Scope))
        return fail("the synchronization scope is not known");
      OS << " syncscope(" << *Scope << ") "
         << toIRString(AtomicOrdering(Success));
      if (unsigned Failure = num(Mem, "failure"))
        OS << " " << toIRString(AtomicOrdering(Failure));
    }
    if (const auto *Extra = MI.getObject("extra")) {
      if (const auto *Rest = Extra->getArray("other"))
        return fail("unsupported attribute " + *Rest->front().getAsString());
      if (const auto *Tags = Extra->getArray("mmra"))
        for (const auto &Tag : *Tags) {
          if (!isWord(*Tag.getAsString()))
            return fail("unsupported attribute mmra");
          OS << " mmra " << *Tag.getAsString();
        }
    }
    Accesses.push_back(Name);
    emit(TargetOpcode::COPY, "memory access", 0, {}, Compared);
    (*Rows.back().getAsObject())["access"] = true;
    return true;
  }
  // The memory operand without the ordering.
  std::optional<O> sequential(const O &MI, unsigned Flags) {
    const auto &Memory = array(MI, "memory");
    if (Memory.size() != 1) {
      fail("unsupported memory operand");
      return std::nullopt;
    }
    O Mem = obj(Memory[0]);
    if (num(Mem, "flags") & MachineMemOperand::MOVolatile) {
      fail("a volatile atomic access");
      return std::nullopt;
    }
    if (num(Mem, "flags") != Flags || !num(Mem, "success") ||
        num(MI, "flags")) {
      fail("unsupported memory operand");
      return std::nullopt;
    }
    if (snapshotVersion(Facts) < 18) {
      fail("a snapshot without the attributes of the access");
      return std::nullopt;
    }
    Mem["success"] = Mem["failure"] = 0;
    return Mem;
  }
  // Compare the address and the written value of an access. An atomic load or
  // store is the same access without the ordering.
  bool plain(O MI) {
    auto Name = str(MI, "mnemonic");
    bool Store = Name == "G_STORE";
    auto Regs = registers(MI, !Store);
    if (!Regs || Regs->size() != 2 || array(MI, "memory").size() != 1)
      return fail("unsupported operands");
    O Mem = obj(array(MI, "memory")[0]);
    auto Type = Mem.getString("llt").value_or("").str();
    bool Ordered = num(Mem, "success");
    if (Ordered) {
      auto Plain = sequential(MI, Store ? MachineMemOperand::MOStore
                                        : MachineMemOperand::MOLoad);
      if (!Plain)
        return false;
      if (!bits(Type))
        return fail("an atomic access to a vector or a pointer value");
      MI["memory"] = A{std::move(*Plain)};
    }
    std::vector<unsigned> Compared{(*Regs)[1]};
    if (Store)
      Compared.push_back(bits(Type) ? low((*Regs)[0], bits(Type)) : (*Regs)[0]);
    push(MI);
    return record(MI, Mem,
                  Twine(Ordered ? "atomic " : "") +
                      (Store ? "store " : "load ") + Type,
                  Compared);
  }

  // LangRef "atomicrmw". `Old` is the value in memory. Each formula is the text
  // of LangRef. The steps have the semantics of the scalar opcodes.
  std::optional<unsigned> update(StringRef Op, unsigned Old, unsigned Arg) {
    unsigned Width = bits(type(Arg));
    auto Step = [&](unsigned Opcode, StringRef Name, unsigned X, unsigned Y) {
      unsigned Reg = clone(Arg);
      emit(Opcode, Name, 0, Reg, {X, Y});
      return Reg;
    };
    auto Compare = [&](StringRef Predicate, unsigned Code, unsigned X,
                       unsigned Y) {
      return compare(Predicate, Code, value("i1"), X, Y);
    };
    auto Select = [&](unsigned Test, unsigned X, unsigned Y) {
      unsigned Reg = clone(Arg);
      emit(TargetOpcode::G_SELECT, "G_SELECT", 0, Reg, {Test, X, Y});
      return Reg;
    };
    if (Op == "XCHG")
      return Arg;
    struct Direct {
      StringRef Name, Scalar;
      unsigned Opcode;
    };
    static const Direct Table[] = {
        {"ADD", "G_ADD", TargetOpcode::G_ADD},
        {"SUB", "G_SUB", TargetOpcode::G_SUB},
        {"AND", "G_AND", TargetOpcode::G_AND},
        {"OR", "G_OR", TargetOpcode::G_OR},
        {"XOR", "G_XOR", TargetOpcode::G_XOR},
        {"MAX", "G_SMAX", TargetOpcode::G_SMAX},
        {"MIN", "G_SMIN", TargetOpcode::G_SMIN},
        {"UMAX", "G_UMAX", TargetOpcode::G_UMAX},
        {"UMIN", "G_UMIN", TargetOpcode::G_UMIN},
        // "(*ptr u>= val) ? *ptr - val : 0"
        {"USUB_SAT", "G_USUBSAT", TargetOpcode::G_USUBSAT}};
    if (const auto *It = llvm::find_if(
            Table, [&](const Direct &Row) { return Row.Name == Op; });
        It != std::end(Table))
      return Step(It->Opcode, It->Scalar, Old, Arg);
    // "~(*ptr & val)"
    if (Op == "NAND")
      return Step(TargetOpcode::G_XOR, "G_XOR",
                  Step(TargetOpcode::G_AND, "G_AND", Old, Arg),
                  literal(APInt::getAllOnes(Width)));
    // "(*ptr u>= val) ? 0 : (*ptr + 1)"
    if (Op == "UINC_WRAP") {
      unsigned Next =
          Step(TargetOpcode::G_ADD, "G_ADD", Old, literal(APInt(Width, 1)));
      return Select(Compare("uge", CmpInst::ICMP_UGE, Old, Arg),
                    literal(APInt(Width, 0)), Next);
    }
    // "((*ptr == 0) || (*ptr u> val)) ? val : (*ptr - 1)"
    if (Op == "UDEC_WRAP") {
      unsigned Next =
          Step(TargetOpcode::G_SUB, "G_SUB", Old, literal(APInt(Width, 1)));
      unsigned Zero =
          Compare("eq", CmpInst::ICMP_EQ, Old, literal(APInt(Width, 0)));
      unsigned Above = Compare("ugt", CmpInst::ICMP_UGT, Old, Arg);
      unsigned Wraps = value("i1");
      emit(TargetOpcode::G_OR, "G_OR", 0, Wraps, {Zero, Above});
      return Select(Wraps, Arg, Next);
    }
    // "(*ptr u>= val) ? *ptr - val : *ptr"
    if (Op == "USUB_COND") {
      unsigned Less = Step(TargetOpcode::G_SUB, "G_SUB", Old, Arg);
      return Select(Compare("uge", CmpInst::ICMP_UGE, Old, Arg), Less, Old);
    }
    return std::nullopt;
  }
  unsigned compare(StringRef Predicate, unsigned Code, unsigned Dst, unsigned X,
                   unsigned Y) {
    emit(TargetOpcode::G_ICMP, "G_ICMP", 0, Dst, {});
    auto &Args = *Rows.back().getAsObject()->getArray("operands");
    Args.push_back(O{{"kind", unsigned(MachineOperand::MO_Predicate)},
                     {"operand", 1},
                     {"targetFlags", 0},
                     {"predicate", Code},
                     {"integerPredicate", Predicate.str()}});
    for (unsigned Reg : {X, Y}) {
      auto Op = reg(Reg, false);
      Op["operand"] = Args.size();
      Args.push_back(std::move(Op));
    }
    return Dst;
  }

  // docs/Atomics.md, "Atomic instructions": "cmpxchg and atomicrmw are
  // essentially like an atomic load followed by an atomic store (where the
  // store is conditional for cmpxchg), but no other memory operation can happen
  // on any thread between the load and store." This is the sequential reading
  // of one thread. A failed cmpxchg writes the old value again, which is the
  // same memory. IRTranslator drops `weak`, and the opcode has no place for it.
  // So the comparison is exact: LangRef, "If the cmpxchg operation is strong".
  // G_AMDGPU_ATOMIC_CMPXCHG has the same meaning. Its last operand is a vector
  // with the new value in lane 0 and the compared value in lane 1:
  // AMDGPULegalizerInfo::legalizeAtomicCmpXChg and SIInstructions.td.
  bool atomic(const O &MI) {
    StringRef Op = *MI.getString("mnemonic");
    bool Packed = Op == "G_AMDGPU_ATOMIC_CMPXCHG";
    bool Exchange = Packed || Op.starts_with("G_ATOMIC_CMPXCHG");
    unsigned Defs = Op == "G_ATOMIC_CMPXCHG_WITH_SUCCESS" ? 2 : 1;
    auto Regs = registers(MI, Defs);
    if (Packed && Regs && Regs->size() == 3) {
      auto Lanes = integerShape(type(Regs->back()), 128);
      if (Lanes.Count != 2 || Lanes.Width != bits(type(Regs->front())) ||
          Types.at(Regs->back()).getObject("pointer"))
        return fail("unsupported operands");
      unsigned New = clone(Regs->front()), Expected = clone(Regs->front());
      emit(TargetOpcode::G_UNMERGE_VALUES, "G_UNMERGE_VALUES", 0,
           {New, Expected}, Regs->back());
      Regs->back() = Expected;
      Regs->push_back(New);
    }
    if (!Regs || Regs->size() != Defs + (Exchange ? 3 : 2))
      return fail("unsupported operands");
    auto Mem =
        sequential(MI, MachineMemOperand::MOLoad | MachineMemOperand::MOStore);
    if (!Mem)
      return false;
    const auto &Original = obj(array(MI, "memory")[0]);
    unsigned Dst = Regs->front(), Pointer = (*Regs)[Defs];
    auto Type = Mem->getString("llt").value_or("").str();
    unsigned Width = bits(Type), Wide = bits(type(Dst));
    if (!Width || Types.at(Dst).getObject("pointer"))
      return fail("an atomic access to a vector or a pointer value");
    if (Width < 8 || !isPowerOf2_32(Width) || Wide < Width)
      return fail("unsupported access width");
    std::vector<unsigned> Args;
    for (unsigned Reg : ArrayRef(*Regs).drop_front(Defs + 1)) {
      if (Types.at(Reg).getObject("pointer") || bits(type(Reg)) < Width)
        return fail("unsupported operands");
      Args.push_back(low(Reg, Width));
    }
    unsigned Old = Dst;
    bool Masked = false;
    if (Wide != Width) {
      // GenericOpcode.md gives the high bits of the result no meaning.
      for (const auto &Use : array(Types.at(Dst), "usesNoDbg")) {
        const auto &User = obj(array(Facts, "mi")[integer(arr(Use)[0])]);
        // The flags nuw and nsw are statements about the high bits.
        if (unsigned Flags = num(User, "flags"); Flags && isTrunc(User))
          return fail(Twine("the flag ") +
                      (Flags & MachineInstr::NoUWrap ? "nuw" : "nsw") +
                      " of a G_TRUNC of the undefined high bits of the result");
        if (!readsLow(User, Dst, Width))
          return fail("a use of the undefined high bits of the result");
        Masked |= !isTrunc(User);
      }
      Old = like(Args.back(), Width);
      Narrow.emplace(Dst, Old);
    }
    O Load = *Mem, Store = *Mem;
    Load["flags"] = unsigned(MachineMemOperand::MOLoad);
    Store["flags"] = unsigned(MachineMemOperand::MOStore);
    access(false, Old, Pointer, std::move(Load));
    // No use reads the high bits, so each value of them is correct.
    if (Masked)
      emit(TargetOpcode::G_ZEXT, "G_ZEXT", 0, Dst, Old);
    std::string Kind;
    std::vector<unsigned> Compared{Pointer};
    unsigned Next;
    if (Exchange) {
      unsigned Success = Defs == 2 ? (*Regs)[1] : value("i1");
      if (bits(type(Success)) != 1)
        return fail("unsupported type of the success flag");
      compare("eq", CmpInst::ICMP_EQ, Success, Old, Args[0]);
      Next = clone(Args[1]);
      emit(TargetOpcode::G_SELECT, "G_SELECT", 0, Next,
           {Success, Args[1], Old});
      Kind = "cmpxchg " + std::to_string(Width) + " bits";
      Compared.insert(Compared.end(), Args.begin(), Args.end());
    } else {
      Op.consume_front("G_ATOMICRMW_");
      auto Result = update(Op, Old, Args[0]);
      if (Result) {
        Next = *Result;
        // Each value can be in memory if there are more threads. Each operation
        // takes one entry value, so equal lists of accesses have equal values.
        Kind = "atomicrmw " + std::to_string(Width) + " bits";
        Compared.push_back(*update(Op, any(Args[0]), Args[0]));
      } else if (Op.starts_with("F")) {
        // LangRef permits several results: the payload of a NaN, and the sign
        // of a zero for some operations. So the written value is one unknown
        // value for equal operations on both sides. The type of the register
        // selects the operation: the memory type is s16 for f16 and for bf16.
        auto Format = type(Regs->back());
        if (Wide != Width || Format != type(Dst) || bits(Format) != Width)
          return fail("unsupported operands");
        Next = any(Args[0]);
        Kind = ("atomicrmw " + Op + " " + Format + " " + Type).str();
        Open.push_back(str(MI, "mnemonic"));
        Compared.push_back(Args[0]);
      } else {
        return fail("unsupported operation");
      }
    }
    access(true, Next, Pointer, std::move(Store));
    return record(MI, Original, Kind, Compared);
  }

  // The entry registers of a pointer that only copies, additions and masks
  // change. The object of such a pointer is the same on both sides. LangRef,
  // llvm.ptrmask: the result and the argument have the same underlying object.
  std::optional<std::string> origin(unsigned Reg) const {
    const auto &Defs = array(Types.at(Reg), "defs");
    if (Defs.size() != 1)
      return std::nullopt;
    const auto &MI = obj(array(Facts, "mi")[integer(arr(Defs.front())[0])]);
    auto Op = str(MI, "mnemonic");
    const auto &Args = array(MI, "operands");
    if (Op == "COPY" && Args.size() == 2)
      if (auto Phys = obj(Args[1]).getString("phys"))
        return Phys->str();
    auto Sources = registers(MI, 1);
    if (!Sources || Sources->size() < 2)
      return std::nullopt;
    if (Op == "COPY" || Op == "G_PTR_ADD" || Op == "G_PTRMASK")
      return origin((*Sources)[1]);
    if (Op != "G_MERGE_VALUES")
      return std::nullopt;
    std::string Names;
    for (unsigned Part : ArrayRef(*Sources).drop_front()) {
      auto Name = origin(Part);
      if (!Name)
        return std::nullopt;
      Names += (Names.empty() ? "" : "+") + *Name;
    }
    return Names;
  }

  // G_PTR_ADD with nusw or inbounds, for one pointer. LangRef, getelementptr:
  // - nusw: the unsigned address plus the signed offset does not wrap. These
  //   are the instructions of nusw_rows in GMIR/Pointer.lean.
  // - inbounds: nusw, and the base and the result are in one object. The model
  //   has no objects. So one bit of an operation without a known meaning says
  //   that this condition does not hold. Lean compares its two operands.
  bool pointerAdd(const O &MI) {
    unsigned Flags = num(MI, "flags");
    auto Regs = registers(MI, 1);
    if (!Regs || Regs->size() != 3)
      return fail("unsupported operands");
    unsigned Dst = (*Regs)[0], Base = (*Regs)[1], Offset = (*Regs)[2];
    const auto *Pointer = Types.at(Base).getObject("pointer");
    if (!Pointer || Pointer->get("lanes") || !flag(*Pointer, "integral"))
      return fail("flags on a vector of pointers or a non-integral pointer");
    unsigned Width = num(*Pointer, "width");
    if (bits(type(Offset)) != Width)
      return fail("unsupported operands");
    auto Integer = "i" + std::to_string(Width);
    unsigned Sum = clone(Dst), Address = value(Integer), Total = value(Integer);
    emit(TargetOpcode::G_PTR_ADD, "G_PTR_ADD", Flags & MachineInstr::NoUWrap,
         Sum, {Base, Offset});
    emit(TargetOpcode::G_PTRTOINT, "G_PTRTOINT", 0, Address, Base);
    emit(TargetOpcode::G_PTRTOINT, "G_PTRTOINT", 0, Total, Sum);
    unsigned Zero = literal(APInt(Width, 0));
    unsigned Negative = value("i1"), Less = value("i1"), Bad = value("i1");
    compare("slt", CmpInst::ICMP_SLT, Negative, Offset, Zero);
    compare("ult", CmpInst::ICMP_ULT, Less, Total, Address);
    emit(TargetOpcode::G_XOR, "G_XOR", 0, Bad, {Negative, Less});
    if (Flags & MachineInstr::InBounds) {
      auto Object = origin(Base);
      if (!Object)
        return fail("inbounds on a pointer that is not from the entry");
      unsigned Outside = value("i1"), Either = value("i1");
      emit(TargetOpcode::G_PTR_ADD, InBoundsCheck, 0, Outside, {Base, Offset});
      (*Rows.back().getAsObject())["origin"] = *Object;
      emit(TargetOpcode::G_OR, "G_OR", 0, Either, {Bad, Outside});
      Bad = Either;
    }
    // Poison if the bit is 1, and otherwise 0.
    unsigned Poison = value("i1"), Wide = value(Integer),
             Joined = value(Integer);
    emit(TargetOpcode::G_ADD, "G_ADD", MachineInstr::NoUWrap, Poison,
         {Bad, Bad});
    emit(TargetOpcode::G_ZEXT, "G_ZEXT", 0, Wide, Poison);
    emit(TargetOpcode::G_OR, "G_OR", 0, Joined, {Total, Wide});
    emit(TargetOpcode::G_INTTOPTR, "G_INTTOPTR", 0, Dst, Joined);
    return true;
  }

  std::map<std::string, unsigned> InputWords;
  bool Exact = true;
  bool run(bool Unordered) {
    if (Exact)
      readWorkitems();
    for (const auto &Row : array(Facts, "mi")) {
      const auto &MI = obj(Row);
      auto Name = str(MI, "mnemonic");
      Moved[Current] = Rows.size();
      bool Done = true;
      const O *Wide = nullptr;
      unsigned Source = 0;
      if (Atomic && Name == "G_TRUNC")
        if (auto Regs = registers(MI, 1);
            Regs && Regs->size() == 2 && Narrow.count((*Regs)[1])) {
          Wide = &MI;
          Source = Narrow.at((*Regs)[1]);
        }
      if (Name == "G_FMODF")
        Done = modf(MI);
      else if (Exact && exactIntrinsic(MI))
        Done = intrinsic(MI);
      else if (Exact && isWorkitem(Facts, MI))
        Done = workitem(MI);
      else if (Exact && isWaveSize(MI))
        Done = waveSize(MI);
      else if (Wide) {
        unsigned Dst = registers(MI, 1)->front();
        bool Same = bits(type(Dst)) == bits(type(Source));
        emit(Same ? TargetOpcode::COPY : TargetOpcode::G_TRUNC,
             Same ? "COPY" : "G_TRUNC", 0, Dst, Source);
      } else if (Atomic && isAtomicUpdate(Name))
        Done = atomic(MI);
      else if (Atomic && Name == "G_ANYEXT" && isUnusedExtension(MI))
        Done = true;
      else if (Atomic && (Name == "G_LOAD" || Name == "G_SEXTLOAD" ||
                          Name == "G_ZEXTLOAD" || Name == "G_STORE"))
        Done = plain(MI);
      else if (Atomic && (isIndexed(Name) || isBlock(Name)))
        Done = fail("together with an atomic access");
      else if (isIndexed(Name))
        Done = indexed(MI, Name == "G_INDEXED_STORE");
      else if (isBlock(Name) && !(KeepInline && Name == "G_MEMCPY_INLINE"))
        Done = block(MI);
      else if (isSequential(Name) || (Unordered && isUnorderedExtreme(Name)))
        Done = reduce(MI);
      else
        push(MI);
      if (!Done)
        return false;
      Wrote |= flag(MI, "store");
      if (Rows.size() > 4096)
        return fail("too many steps");
      ++Current;
    }
    return true;
  }

  // LangRef permits the flags on a phi and on a select, and gives one rule for
  // both. A phi gives the value of one edge, and the flags are about this
  // value. The flagged G_SELECT has the same meaning if its two values are the
  // result of the phi.
  void splitPhis() {
    struct Copy {
      unsigned Row, To, From;
    };
    SmallVector<Copy> Copies;
    auto Flush = [&] {
      unsigned Saved = Current;
      for (const auto &C : Copies) {
        Current = C.Row;
        unsigned Test = literal(APInt(1, 1));
        emit(TargetOpcode::G_SELECT, "G_SELECT",
             num(obj(array(Facts, "mi")[C.Row]), "flags"), C.To,
             {Test, C.From, C.From});
        Rows.back().getAsObject()->insert({"phiValue", true});
      }
      Copies.clear();
      Current = Saved;
    };
    for (const auto &Row : array(Facts, "mi")) {
      const auto &MI = obj(Row);
      bool Phi = str(MI, "mnemonic") == "G_PHI";
      if (!Phi ||
          (!Copies.empty() &&
           num(MI, "bb") != num(obj(array(Facts, "mi")[Copies[0].Row]), "bb")))
        Flush();
      std::optional<int64_t> Dst;
      if (Phi && !array(MI, "operands").empty())
        Dst = obj(array(MI, "operands")[0]).getInteger("vreg");
      if (Dst && type(*Dst).contains('f')) {
        O Plain = MI;
        Plain["flags"] = 0;
        unsigned From = clone(*Dst);
        (*(*Plain.getArray("operands"))[0].getAsObject())["vreg"] = From;
        push(std::move(Plain));
        Copies.push_back({Current, unsigned(*Dst), From});
      } else {
        push(MI);
      }
      ++Current;
    }
    Flush();
  }

  // Two readings of LangRef "Undefined Values". In the first one only a
  // register without a value changes, and the result of an instruction is one
  // value: the combine same_val_zero replaces `%a ^ %a` by zero for each %a. In
  // the second one the result of an instruction with an undefined operand is
  // itself undefined ("%A = add %X, undef ... Safe: %A = undef"), and a load
  // after `store undef` gives undef. `Every` selects an upper bound of both:
  // each use of a value that depends on an undefined one reads its own
  // arbitrary value. A poison value stays poison, because poison permits more
  // than any other value on the old side and less on the new side.
  UndefinedReading Reading;
  // The bits of each register that depend on an undefined value, and the ones
  // for which the model has one value (a register without a value has none).
  std::map<unsigned, APInt> Tainted, Derived;
  // The registers whose uses read other values with `Every`.
  std::set<unsigned> Varies;
  // The loads that can read a stored value with such bits.
  std::set<unsigned> Reloads;

  // Find `Tainted` and `Derived`, and the uses that have undefined behavior.
  bool findDependent(const UndefinedUses &Table, UndefinedUses::BitSets &Sets,
                     function_ref<APInt(unsigned, unsigned)> Reads,
                     const std::map<unsigned, unsigned> &Def,
                     std::map<unsigned, std::vector<unsigned>> &Next,
                     const std::set<unsigned> &Undefined, StringRef Unknown,
                     function_ref<bool(unsigned)> Passes) {
    const auto &All = array(Facts, "mi");
    std::map<unsigned, std::set<unsigned>> Later;
    for (const auto &Item : array(Facts, "blocks")) {
      unsigned Block = num(obj(Item), "bb");
      auto &Seen = Later[Block];
      SmallVector<unsigned> Work{Block};
      while (!Work.empty())
        for (unsigned To : Next[Work.pop_back_val()])
          if (Seen.insert(To).second)
            Work.push_back(To);
    }
    auto Follows = [&](unsigned I, unsigned J) {
      unsigned From = num(obj(All[I]), "bb"), To = num(obj(All[J]), "bb");
      return (From == To && J > I) || Later[From].count(To);
    };
    // Does the instruction read a bit of the operand that depends?
    auto Of = [&](unsigned K, unsigned Row) {
      auto Reg = obj(array(obj(All[Row]), "operands")[K]).getInteger("vreg");
      auto It = Reg ? Tainted.find(*Reg) : Tainted.end();
      return It != Tainted.end() &&
             !flag(obj(array(obj(All[Row]), "operands")[K]), "def") &&
             It->second.intersects(Reads(Row, K));
    };
    auto AllBits = [&](unsigned Reg) {
      return Table.shape({UndefinedUses::name(Reg)}).all();
    };
    auto Mark = [&](unsigned Reg, const APInt &Bits) {
      auto [It, Fresh] = Tainted.try_emplace(Reg, APInt(Bits.getBitWidth(), 0));
      auto New = It->second | Bits;
      bool Changed = New != It->second;
      It->second = New;
      Sets.insert_or_assign(UndefinedUses::name(Reg), std::move(New));
      return Changed;
    };
    for (unsigned Reg : Undefined)
      Mark(Reg, AllBits(Reg));
    std::set<unsigned> Stores;
    for (bool Changed = true; Changed;) {
      Changed = false;
      for (unsigned I = 0; I < All.size(); ++I) {
        const auto &MI = obj(All[I]);
        auto Op = str(MI, "mnemonic");
        const auto &Args = array(MI, "operands");
        if (flag(MI, "debug") || Op == "G_FREEZE" || Op == "G_IMPLICIT_DEF")
          continue;
        const auto &Row = Table.Rows[I];
        bool Any = false;
        for (unsigned K = 0; K < Args.size(); ++K)
          Any |= Of(K, I);
        bool Reload = flag(MI, "load") && llvm::any_of(Stores, [&](unsigned S) {
                        return Follows(S, I);
                      });
        if (Reload)
          Reloads.insert(I);
        // An address is not a stored value.
        if (flag(MI, "store") && (Op == "G_STORE" ? Of(0, I) : Any))
          Changed |= Stores.insert(I).second;
        if (!Any && !Reload && !Row.Low)
          continue;
        for (const auto &Arg : Args) {
          auto Reg = obj(Arg).getInteger("vreg");
          if (!Reg || !flag(obj(Arg), "def"))
            continue;
          auto Slot = llvm::find(
              Row.Defs, std::vector<std::string>{UndefinedUses::name(*Reg)});
          Changed |= Mark(*Reg, Reload || Slot == Row.Defs.end()
                                    ? AllBits(*Reg)
                                    : Table.dependentBits(
                                          Row, Slot - Row.Defs.begin(), Sets));
        }
      }
    }
    // A COPY and a G_PHI pass on that a register has no value, and
    // splitUndefined gives each use of the result its own value.
    for (bool Changed = true; Changed;) {
      Changed = false;
      for (const auto &[Reg, Bits] : Tainted) {
        auto Row = Def.find(Reg);
        if (Undefined.count(Reg) || Row == Def.end())
          continue;
        APInt New(Bits.getBitWidth(), 0);
        if (Passes(Row->second)) {
          const auto &Args = array(obj(All[Row->second]), "operands");
          for (unsigned K = 1; K < Args.size(); ++K)
            if (auto From = obj(Args[K]).getInteger("vreg"))
              if (auto It = Derived.find(*From); It != Derived.end())
                New |= It->second;
        } else {
          New = Bits;
        }
        auto &Old = Derived.try_emplace(Reg, APInt(Bits.getBitWidth(), 0))
                        .first->second;
        Changed |= (Old | New) != Old;
        Old |= New;
      }
    }
    for (unsigned I = 0; I < All.size(); ++I) {
      const auto &MI = obj(All[I]);
      auto Op = str(MI, "mnemonic");
      const auto &Args = array(MI, "operands");
      auto Volatile = [](const V &Mem) {
        return num(obj(Mem), "success") ||
               (num(obj(Mem), "flags") & MachineMemOperand::MOVolatile);
      };
      bool Ordered = llvm::any_of(array(MI, "memory"), Volatile);
      bool Access = flag(MI, "load") || flag(MI, "store");
      for (unsigned K = 0; K < Args.size(); ++K) {
        if (!Of(K, I))
          continue;
        unsigned Reg = num(obj(Args[K]), "vreg");
        // LangRef: "Branching on an undefined value is undefined behavior."
        // The other operands of S_SETPC_B64 are outputs, as for S_ENDPGM.
        bool Branch = flag(MI, "branch") && !(Op == "S_SETPC_B64" && K);
        // LangRef "Pointer Aliasing Rules": an undefined pointer "is associated
        // with no address". A volatile access has the same address on both
        // sides in the two forms that the binding permits. A register without a
        // type can have an address.
        StringRef Type = type(Reg);
        bool Address = Access && (Type.empty() || Type.contains('p')) &&
                       !(Op == "G_STORE" && K == 0) &&
                       !(Undefined.count(Reg) && Ordered);
        if (!Branch && !Address)
          continue;
        Reading.Trap = true;
        if (!Reading.Reason.empty())
          continue;
        Reading.Row = I;
        Reading.Reason = (Twine(Op) + ": %" + Twine(Reg & 0x7fffffff) +
                          " depends on " + Unknown + ", and it is " +
                          (Branch ? "the condition of a branch"
                                  : "the address of an access"))
                             .str();
      }
      // An observer of the bytes that has no register for the value.
      bool Load = Op == "G_LOAD" || Op == "G_SEXTLOAD" || Op == "G_ZEXTLOAD";
      if (((flag(MI, "load") && (!Load || Ordered)) || flag(MI, "call")) &&
          llvm::any_of(Stores, [&](unsigned S) { return Follows(S, I); })) {
        Current = I;
        return fail("a stored value depends on " + Unknown +
                    ", and this instruction can read it");
      }
    }
    return true;
  }

  // LangRef "Undefined Values": 'an `undef` "variable" can arbitrarily change
  // its value over its "live range"'. The combiner uses this for
  // G_IMPLICIT_DEF: propagate_undef_any_op replaces a G_XOR of one such
  // register with itself by G_IMPLICIT_DEF, and same_val_zero replaces it by
  // zero. So each operand that reads the register gets a definition of its
  // own, directly before the instruction. In a loop, each execution reads
  // another value.
  //
  // A COPY and a G_PHI do not read the value: they give a register without a
  // value. If only some edges of a G_PHI have no value, a second G_PHI has the
  // flag of the edge, and each use selects its own value or the value of the
  // G_PHI (`ChoiceInst.use` has the same meaning). A register with only one
  // read for each execution of its definition needs no change.
  bool splitUndefined(bool Every) {
    enum State { Defined, Partial, Undefined };
    struct Use {
      unsigned Row, Operand, Block;
    };
    const auto &All = array(Facts, "mi"), &Blocks = array(Facts, "blocks");
    std::map<unsigned, unsigned> Def;
    std::map<unsigned, std::vector<Use>> Uses;
    std::map<unsigned, std::vector<unsigned>> Next;
    std::map<unsigned, State> States;
    std::set<unsigned> Fully;
    // The position of the first terminator of each block.
    std::map<unsigned, unsigned> End;
    for (const auto &Item : Blocks)
      for (const auto &To : array(obj(Item), "succ"))
        Next[num(obj(Item), "bb")].push_back(integer(To));
    auto Is = [&](unsigned Row, StringRef Name) {
      return str(obj(All[Row]), "mnemonic") == Name;
    };
    auto Operand = [&](unsigned Row, unsigned K) -> const O & {
      return obj(array(obj(All[Row]), "operands")[K]);
    };
    auto Plain = [&](unsigned Row, unsigned K) {
      const auto &Op = Operand(Row, K);
      return Op.getInteger("vreg") && !num(Op, "sub") &&
             !flag(Op, "implicit") && !flag(Op, "undef") && !Op.get("tiedTo");
    };
    // The definitions that give a register without a value.
    auto Passes = [&](unsigned Row) {
      const auto &Args = array(obj(All[Row]), "operands");
      if (Args.size() < 2 || !Plain(Row, 0))
        return false;
      if (Is(Row, "G_PHI"))
        return true;
      return Is(Row, "COPY") && Args.size() == 2 && Plain(Row, 1) &&
             !num(obj(All[Row]), "flags") &&
             !type(num(Operand(Row, 0), "vreg")).empty() &&
             type(num(Operand(Row, 0), "vreg")) ==
                 type(num(Operand(Row, 1), "vreg"));
    };
    for (unsigned I = 0; I < All.size(); ++I) {
      const auto &MI = obj(All[I]);
      const auto &Args = array(MI, "operands");
      bool Phi = Is(I, "G_PHI");
      if (!flag(MI, "terminator"))
        End[num(MI, "bb")] = I + 1;
      else
        End.try_emplace(num(MI, "bb"), I);
      for (unsigned K = 0; K < Args.size(); ++K) {
        const auto &Op = obj(Args[K]);
        auto Reg = Op.getInteger("vreg");
        if (!Reg || flag(Op, "debug"))
          continue;
        if (flag(Op, "def"))
          Def[*Reg] = I;
        else
          Uses[*Reg].push_back(
              {I, K, Phi ? num(obj(Args[K + 1]), "block") : num(MI, "bb")});
      }
      if (Is(I, "G_IMPLICIT_DEF") && Args.size() == 1 && Plain(I, 0))
        Fully.insert(num(obj(Args[0]), "vreg"));
    }
    auto Table = readUses(Facts, /*Generic=*/true);
    bool Extends = false;
    for (unsigned I = 0; I < All.size(); ++I) {
      auto &Row = Table.Rows[I];
      // The operands of a G_INDEXED_LOAD are the base and the offset.
      unsigned Count = Is(I, "G_INDEXED_LOAD") ? 2 : 1;
      if (Row.Defs.size() != Count || Row.Uses.size() != Count)
        continue;
      auto Result = Table.shape(Row.Defs[0]);
      if (Is(I, "G_ANYEXT")) {
        Row.Low = Table.shape(Row.Uses[0]).Width;
      } else if ((Is(I, "G_LOAD") || Count == 2) && Result.known()) {
        const auto &Memory = array(obj(All[I]), "memory");
        IntegerShape Type;
        if (Memory.size() == 1)
          Type =
              integerShape(obj(Memory[0]).getString("llt").value_or(""), 1024);
        // The type of a pointer in memory has no width here. Its load has the
        // same type.
        if (Type.Width && Type.Count * Type.Width < Result.size())
          Row.Low = Type.Count == Result.Count ? Type.Width : 0;
      }
      Extends |= Row.Low.has_value();
    }
    if (Fully.empty() && !Extends)
      return true;
    auto StateOf = [&](unsigned Reg) {
      auto It = States.find(Reg);
      return It == States.end() ? Defined : It->second;
    };
    auto Sources = [&](unsigned Row) {
      std::vector<unsigned> Regs;
      for (unsigned K = 1; K < array(obj(All[Row]), "operands").size(); K += 2)
        Regs.push_back(num(Operand(Row, K), "vreg"));
      return Regs;
    };
    // Assume that no COPY and no G_PHI gives a value, and remove each
    // assumption that an operand contradicts.
    for (const auto &[Reg, Row] : Def)
      if (Passes(Row))
        Fully.insert(Reg);
    for (bool Changed = true; Changed;) {
      Changed = false;
      for (const auto &[Reg, Row] : Def)
        if (Fully.count(Reg) && Passes(Row) &&
            llvm::any_of(Sources(Row),
                         [&](unsigned From) { return !Fully.count(From); }))
          Changed |= Fully.erase(Reg) != 0;
    }
    // A partial register has an undefined register on some path.
    std::set<unsigned> Some = Fully;
    for (bool Changed = true; Changed;) {
      Changed = false;
      for (const auto &[Reg, Row] : Def)
        if (!Some.count(Reg) && Passes(Row) &&
            llvm::any_of(Sources(Row),
                         [&](unsigned From) { return Some.count(From); }))
          Changed |= Some.insert(Reg).second;
    }
    for (unsigned Reg : Some)
      States[Reg] = Fully.count(Reg) ? Undefined : Partial;
    // Can a use execute again before its definition does?
    auto Repeats = [&](unsigned From, unsigned At) {
      if (From == At)
        return false;
      std::set<unsigned> Seen;
      SmallVector<unsigned> Work(Next[At].begin(), Next[At].end());
      while (!Work.empty()) {
        unsigned Block = Work.pop_back_val();
        if (Block == At)
          return true;
        if (Block != From && Seen.insert(Block).second)
          Work.append(Next[Block].begin(), Next[Block].end());
      }
      return false;
    };
    // The bits that an operand reads.
    auto Read = Table.findRead();
    auto Reads = [&](unsigned Row, unsigned K) {
      const auto &R = Table.Rows[Row];
      auto Slot = llvm::find(R.At, K);
      if (Slot == R.At.end())
        return Table.shape({UndefinedUses::name(num(Operand(Row, K), "vreg"))})
            .all();
      std::vector<APInt> Out;
      for (const auto &D : R.Defs)
        Out.push_back(Table.bits(Read, D));
      return Table.readBits(R, Slot - R.At.begin(), Out);
    };
    UndefinedUses::BitSets Sets;
    StringRef Unknown = Fully.empty() ? "high bits without a value"
                                      : "a register without a value";
    if (!findDependent(Table, Sets, Reads, Def, Next, Fully, Unknown,
                       [&](unsigned Row) { return Passes(Row); }))
      return false;
    auto Report = [&](unsigned Row, unsigned Reg, StringRef Why) {
      if (!Reading.Reason.empty())
        return;
      Reading.Row = Row;
      Reading.Reason =
          (Twine(str(obj(All[Row]), "mnemonic")) + ": %" +
           Twine(Reg & 0x7fffffff) + " depends on " + Unknown + ", and " + Why)
              .str();
    };
    auto Copies = Table.copies(Sets);
    for (const auto &[Row, Why] : Copies)
      if (Table.Rows[Row].Defs.empty()) {
        Current = Row;
        return fail(
            ("an operand depends on " + Unknown + ", and " + Why).str());
      }
    // A use that reads none of the bits has the same effect in both readings.
    auto Counts = [&](unsigned Reg, const Use &U) {
      return Derived.at(Reg).intersects(Reads(U.Row, U.Operand));
    };
    for (const auto &[Reg, Bits] : Derived) {
      if (Bits.isZero())
        continue;
      unsigned Row = Def.at(Reg);
      const auto &MI = obj(All[Row]);
      SmallVector<Use> Counted;
      for (const auto &U : Uses[Reg])
        if (Counts(Reg, U))
          Counted.push_back(U);
      if (Counted.empty())
        continue;
      unsigned Results = 0;
      for (const auto &Arg : array(MI, "operands"))
        if (auto Other = obj(Arg).getInteger("vreg");
            Other && flag(obj(Arg), "def"))
          Results += !Uses[*Other].empty() && Tainted.count(*Other) &&
                     !Tainted.at(*Other).isZero();
      if (Counted.size() > 1)
        Report(Row, Reg, "it has more than one use");
      else if (Reloads.count(Row))
        Report(Row, Reg, "a load does not give it one value");
      else if (Repeats(num(MI, "bb"), Counted[0].Block))
        Report(Row, Reg, "its use can execute more than one time");
      else if (Results > 1 && !Is(Row, "G_UNMERGE_VALUES"))
        Report(Row, Reg, "the instruction has another result with a use");
      else if (auto It = Copies.find(Row); It != Copies.end())
        Report(Row, Reg, It->second);
      else
        continue;
      Varies.insert(Reg);
    }
    Reading.Every = !Varies.empty();
    if (!Every)
      Varies.clear();
    std::set<unsigned> Split;
    for (const auto &[Reg, State] : States) {
      const auto &Reads = Uses[Reg];
      if (Reads.size() > 1 ||
          (Reads.size() == 1 &&
           Repeats(num(obj(All[Def.at(Reg)]), "bb"), Reads[0].Block)))
        Split.insert(Reg);
    }
    // The register that a COPY or a G_PHI reads passes the property on.
    for (bool Changed = true; Changed;) {
      Changed = false;
      for (const auto &[Reg, State] : States)
        if (!Split.count(Reg) && llvm::any_of(Uses[Reg], [&](const Use &U) {
              return Passes(U.Row) &&
                     Split.count(num(Operand(U.Row, 0), "vreg"));
            }))
          Changed |= Split.insert(Reg).second;
    }
    if (Split.empty() && Varies.empty())
      return true;

    for (unsigned Reg : Varies) {
      Current = Def.at(Reg);
      auto Shape = integerShape(type(Reg), 1024);
      if (!Shape.Width)
        return fail(
            ("a use of an undefined value with the type " + type(Reg)).str());
      for (const auto &U : Uses[Reg]) {
        if (!Counts(Reg, U))
          continue;
        const auto &Op = Operand(U.Row, U.Operand);
        if (!End.count(U.Block) || num(Op, "sub") || flag(Op, "undef") ||
            Op.get("tiedTo"))
          return fail("an unsupported use of an undefined value");
      }
    }
    std::map<unsigned, unsigned> Flags;
    for (unsigned Reg : Split) {
      Current = Def.at(Reg);
      // A flag makes the value of one use poison, and not the other one.
      if (num(obj(All[Current]), "flags"))
        return fail("a flag on a value that comes from G_IMPLICIT_DEF and "
                    "that has more than one use");
      for (const auto &U : Uses[Reg])
        if (!End.count(U.Block))
          return fail("a G_IMPLICIT_DEF with more than one use, and a block "
                      "without an instruction");
      if (StateOf(Reg) == Partial)
        Flags[Reg] = value("i1");
    }
    auto Pick = [&](unsigned Like, unsigned Block) {
      unsigned Reg = clone(Like);
      emit(TargetOpcode::G_IMPLICIT_DEF, "G_IMPLICIT_DEF", 0, Reg, {});
      (*Rows.back().getAsObject())["bb"] = Block;
      return Reg;
    };
    auto Emit = [&](unsigned Opcode, StringRef Name, unsigned Like,
                    StringRef Type, ArrayRef<unsigned> Operands,
                    unsigned Block) {
      unsigned Result = clone(Like);
      Types.at(Result)["llt"] = Type.str();
      emit(Opcode, Name, 0, Result, Operands);
      (*Rows.back().getAsObject())["bb"] = Block;
      return Result;
    };
    // %a ^ %any is poison if %a is poison, and an arbitrary value if not.
    // `From` has the value and `Reg` the bits that depend.
    auto Vary = [&](unsigned From, unsigned Reg, unsigned Block) {
      auto Type = type(Reg).str();
      const auto &Bits = Derived.at(Reg);
      // A G_ANYEXT of a value without such bits: do the same extension again.
      if (unsigned Row = Def.at(Reg); From == Reg && Is(Row, "G_ANYEXT") &&
                                      Plain(Row, 1) &&
                                      !num(obj(All[Row]), "flags"))
        if (unsigned Source = num(Operand(Row, 1), "vreg");
            Table.bits(Sets, {UndefinedUses::name(Source)}).isZero())
          return Emit(TargetOpcode::G_ANYEXT, "G_ANYEXT", Reg, Type, Source,
                      Block);
      auto Shape = integerShape(Type, 1024);
      // Keep one memory access. Each use can choose fresh high bits while
      // preserving the loaded bits and propagating poison.
      if (From == Reg && Is(Def.at(Reg), "G_LOAD") && Shape.Count == 1 &&
          StringRef(Type).starts_with("i") && Bits.isShiftedMask() &&
          Bits.isNegative() && !Bits.isAllOnes()) {
        auto Low = "i" + std::to_string(Bits.countr_zero());
        unsigned Raw =
            Emit(TargetOpcode::G_TRUNC, "G_TRUNC", Reg, Low, From, Block);
        return Emit(TargetOpcode::G_ANYEXT, "G_ANYEXT", Reg, Type, Raw, Block);
      }
      auto Lane = "i" + std::to_string(Shape.Width);
      auto Word = Shape.Count == 1
                      ? Lane
                      : "<" + std::to_string(Shape.Count) + " x " + Lane + ">";
      bool Float = StringRef(Type).contains('f');
      if (Float)
        From =
            Emit(TargetOpcode::G_BITCAST, "G_BITCAST", Reg, Word, From, Block);
      unsigned Any;
      if (Bits.isAllOnes()) {
        Any = Emit(TargetOpcode::G_IMPLICIT_DEF, "G_IMPLICIT_DEF", Reg, Word,
                   {}, Block);
      } else {
        std::vector<unsigned> Lanes;
        unsigned Zero = 0;
        for (unsigned K = 0; K < Shape.Count; ++K) {
          auto Part = UndefinedUses::lane(Bits, Shape.Width, K);
          if (Part.isZero()) {
            if (!Zero) {
              Zero = literal(Part);
              (*Rows.back().getAsObject())["bb"] = Block;
            }
            Lanes.push_back(Zero);
            continue;
          }
          Lanes.push_back(Emit(TargetOpcode::G_IMPLICIT_DEF, "G_IMPLICIT_DEF",
                               Reg, Lane, {}, Block));
          if (Part.isAllOnes())
            continue;
          unsigned Mask = literal(Part);
          (*Rows.back().getAsObject())["bb"] = Block;
          Lanes.back() = Emit(TargetOpcode::G_AND, "G_AND", Reg, Lane,
                              {Lanes.back(), Mask}, Block);
        }
        Any = Shape.Count == 1
                  ? Lanes[0]
                  : Emit(TargetOpcode::G_BUILD_VECTOR, "G_BUILD_VECTOR", Reg,
                         Word, Lanes, Block);
      }
      From = Emit(TargetOpcode::G_XOR, "G_XOR", Reg, Word, {From, Any}, Block);
      return Float ? Emit(TargetOpcode::G_BITCAST, "G_BITCAST", Reg, Type, From,
                          Block)
                   : From;
    };
    // The register that one use reads.
    auto Value = [&](unsigned Reg, unsigned Block) {
      if (!Split.count(Reg))
        return Vary(Reg, Reg, Block);
      unsigned Any = Pick(Reg, Block);
      if (StateOf(Reg) == Undefined)
        return Any;
      unsigned Result = clone(Reg);
      emit(TargetOpcode::G_SELECT, "G_SELECT", 0, Result,
           {Flags.at(Reg), Any, Reg});
      (*Rows.back().getAsObject())["bb"] = Block;
      return Varies.count(Reg) ? Vary(Result, Reg, Block) : Result;
    };
    std::set<unsigned> Changes = Split;
    Changes.insert(Varies.begin(), Varies.end());
    std::map<std::pair<unsigned, unsigned>, unsigned> Changed;
    unsigned Constant[2] = {0, 0};
    auto Arrive = [&](unsigned Block) {
      if (!Flags.empty() && Block == num(obj(Blocks[0]), "bb"))
        for (unsigned Bit : {0u, 1u}) {
          Constant[Bit] = literal(APInt(1, Bit));
          (*Rows.back().getAsObject())["bb"] = Block;
        }
      // The end of a block is the place where a G_PHI reads its operand. A
      // G_PHI with a flag does not need a value for a register without one,
      // but its operand must have a definition.
      for (unsigned Reg : Changes)
        for (const auto &U : Uses[Reg])
          if (Is(U.Row, "G_PHI") && U.Block == Block &&
              (Split.count(Reg) || Counts(Reg, U))) {
            unsigned To = num(Operand(U.Row, 0), "vreg");
            bool Marked = Flags.count(To);
            if (Split.count(To) && !Marked)
              continue;
            if (Marked && StateOf(Reg) == Partial) {
              if (Varies.count(Reg))
                Changed[{U.Row, U.Operand}] = Vary(Reg, Reg, Block);
              continue;
            }
            Changed[{U.Row, U.Operand}] = Value(Reg, Block);
          }
    };
    std::set<unsigned> Dropped;
    for (unsigned Reg : Split)
      if (StateOf(Reg) == Undefined)
        Dropped.insert(Def.at(Reg));
    // A G_PHI of a loop reads its operand at the end of a later block, so its
    // row gets the new operands after all blocks are complete.
    std::map<unsigned, unsigned> FlagAt;
    // Emit the values that the operands of `Row` read.
    auto Prepare = [&](unsigned Row) {
      unsigned Block = num(obj(All[Row]), "bb");
      for (unsigned K = 0; K < array(obj(All[Row]), "operands").size(); ++K) {
        const auto &Op = Operand(Row, K);
        auto Reg = Op.getInteger("vreg");
        if (!Reg || flag(Op, "def") || flag(Op, "debug") ||
            !Changes.count(*Reg) ||
            (!Split.count(*Reg) && !Counts(*Reg, {Row, K, Block})))
          continue;
        // The COPY keeps the value, and its flag is the flag of the source.
        if (Passes(Row) && Flags.count(num(Operand(Row, 0), "vreg"))) {
          if (Varies.count(*Reg))
            Changed[{Row, K}] = Vary(*Reg, *Reg, Block);
          continue;
        }
        if (Op.get("tiedTo"))
          return fail("a tied use of a G_IMPLICIT_DEF with more than one use");
        Changed[{Row, K}] = Value(*Reg, Block);
      }
      return true;
    };
    auto IsResult = [&](unsigned Row) {
      return Is(Row, "COPY") && Operand(Row, 0).get("phys");
    };
    // The first row without its values.
    unsigned Ready = 0;
    for (Current = 0; Current < All.size(); ++Current) {
      const auto &MI = obj(All[Current]);
      unsigned Block = num(MI, "bb");
      if (End.at(Block) == Current && flag(MI, "terminator"))
        Arrive(Block);
      bool Debug = llvm::any_of(array(MI, "operands"), [&](const V &Arg) {
        auto Reg = obj(Arg).getInteger("vreg");
        return Reg && flag(obj(Arg), "debug") && Split.count(*Reg) &&
               StateOf(*Reg) == Undefined;
      });
      if (Dropped.count(Current) || Debug) {
        if (End.at(Block) == Current + 1 &&
            (Current + 1 == All.size() ||
             num(obj(All[Current + 1]), "bb") != Block))
          Arrive(Block);
        continue;
      }
      bool Phi = Is(Current, "G_PHI");
      // The models accept no such definition after a physical register has its
      // result, so the copies at the end of a block get their values together.
      for (unsigned Row = std::max(Current, Ready);
           Row == Current ||
           (IsResult(Current) && Row < All.size() &&
            num(obj(All[Row]), "bb") == Block && IsResult(Row));
           Ready = ++Row)
        if (!Is(Row, "G_PHI") && !Prepare(Row))
          return false;
      Moved[Current] = Rows.size();
      push(MI);
      if (Passes(Current))
        if (auto It = Flags.find(num(Operand(Current, 0), "vreg"));
            It != Flags.end()) {
          FlagAt[Current] = Rows.size();
          if (Phi) {
            // The operands follow after all blocks are complete.
            O Row = MI;
            push(std::move(Row));
          } else {
            emit(TargetOpcode::COPY, "COPY", 0, It->second,
                 Flags.at(num(Operand(Current, 1), "vreg")));
          }
        }
      if (End.at(Block) == Current + 1 &&
          (Current + 1 == All.size() ||
           num(obj(All[Current + 1]), "bb") != Block))
        Arrive(Block);
    }
    for (const auto &[Row, At] : FlagAt) {
      if (!Is(Row, "G_PHI"))
        continue;
      auto &Args = *Rows[At].getAsObject()->getArray("operands");
      for (unsigned K = 0; K < Args.size(); ++K) {
        auto &Op = *Args[K].getAsObject();
        if (!Op.getInteger("vreg"))
          continue;
        unsigned Reg = num(Op, "vreg"), New;
        if (!K)
          New = Flags.at(Reg);
        else if (auto It = Flags.find(Reg); It != Flags.end())
          New = It->second;
        else
          New = Constant[StateOf(Reg) == Undefined];
        auto Fresh = reg(New, !K);
        Fresh["operand"] = K;
        if (!K)
          Fresh["defOrdinal"] = 0;
        Op = std::move(Fresh);
      }
    }
    for (const auto &[Place, Reg] : Changed) {
      auto &MI = *Rows[Moved.at(Place.first)].getAsObject();
      auto &Op = *(*MI.getArray("operands"))[Place.second].getAsObject();
      Op["vreg"] = Reg;
      Op["kill"] = false;
    }
    for (unsigned Reg : Split)
      if (StateOf(Reg) == Undefined)
        Types.erase(Reg);
    return true;
  }

  // If each register of an AMDGPU function has a bank, give each new one a bank
  // that its definition needs: SGPR if all operands have one value for the
  // wave, and a bank for one value for each lane otherwise. An access and a
  // value from the memory are different in each lane. bindGMIR checks the banks
  // of the input itself, so this step cannot hide an error. If only some of the
  // registers have a bank, a new bank would add a condition for all of them.
  void addBanks() {
    if (!Triple(str(Facts, "triple")).isAMDGCN() ||
        llvm::any_of(array(Facts, "vregs"),
                     [](const V &Reg) { return !obj(Reg).getString("bank"); }))
      return;
    std::map<unsigned, unsigned> Whole;
    for (auto [Wide, Low] : Narrow)
      Whole.emplace(Low, Wide);
    for (const auto &Row : Rows) {
      const auto &MI = obj(Row);
      bool Varies = flag(MI, "load") || MI.getArray("opaque");
      for (const auto &Arg : array(MI, "operands")) {
        const auto &Op = obj(Arg);
        if (!Op.get("def") || flag(Op, "def"))
          continue;
        auto Reg = Op.getInteger("vreg");
        auto Bank = Reg ? Types.at(*Reg).getString("bank").value_or("")
                        : Op.getString("phys").value_or("");
        Varies |= !Bank.starts_with("SGPR");
      }
      for (const auto &Arg : array(MI, "operands")) {
        auto Reg = obj(Arg).getInteger("vreg");
        if (!Reg || !flag(obj(Arg), "def") || *Reg < FirstNew)
          continue;
        // The low part of a wide result has the bank of this result.
        if (auto It = Whole.find(*Reg); It != Whole.end())
          Types.at(*Reg)["bank"] = field(Types.at(It->second), "bank");
        else
          Types.at(*Reg)["bank"] = !Varies              ? "SGPR"
                                   : type(*Reg) == "i1" ? "VCC"
                                                        : "VGPR";
      }
    }
  }

  // Number the rows and make the register index of the snapshot again.
  O finish() {
    std::map<unsigned, unsigned> Position;
    std::map<unsigned, A> Defs, Uses;
    std::map<unsigned, unsigned> Unique;
    for (auto [I, Row] : llvm::enumerate(Rows)) {
      auto &MI = *Row.getAsObject();
      MI["pos"] = Position[num(MI, "bb")]++;
      for (auto [K, Arg] : llvm::enumerate(array(MI, "operands"))) {
        const auto &Op = obj(Arg);
        auto Reg = Op.getInteger("vreg");
        if (!Reg)
          continue;
        if (flag(Op, "def")) {
          Defs[*Reg].push_back(A{I, K});
          Unique[*Reg] = I;
        } else if (!flag(Op, "debug"))
          Uses[*Reg].push_back(A{I, K});
      }
    }
    for (auto &[ID, Reg] : Types) {
      // A widened result of an atomic access has no definition now.
      if (Defs[ID].empty())
        Reg["uniqueMI"] = nullptr;
      else if (field(Reg, "uniqueMI") != V(nullptr) || Defs[ID].size() == 1)
        Reg["uniqueMI"] = Unique.at(ID);
      Reg["defs"] = std::move(Defs[ID]);
      Reg["usesNoDbg"] = std::move(Uses[ID]);
      Regs.push_back(std::move(Reg));
    }
    O Result = Facts;
    Result["mi"] = std::move(Rows);
    Result["vregs"] = std::move(Regs);
    // The function information names these inputs. The list of the live-ins has
    // such a register only after the legalizer reads it.
    if (!InputWords.empty()) {
      auto &Live =
          *(*Result.getArray("blocks"))[0].getAsObject()->getArray("live");
      for (const auto &[Name, Word] : InputWords)
        if (llvm::none_of(Live, [&, &Name = Name](const V &Input) {
              return str(obj(Input), "reg") == Name;
            }))
          Live.push_back(
              O{{"reg", Name},
                {"lanes", utostr(LaneBitmask::getAll().getAsInteger())}});
    }
    return Result;
  }
};
} // namespace

static O place(unsigned Side, unsigned Row, const O &MI) {
  return O{{"side", Side ? "new" : "old"},
           {"mi", Row},
           {"block", "bb." + std::to_string(num(MI, "bb"))},
           {"opcode", str(MI, "mnemonic")},
           {"instruction", O(MI)}};
}

std::optional<uint64_t> blockLength(const O &Facts, const O &MI) {
  const auto &All = array(MI, "operands");
  ArrayRef<V> Args(All);
  if (!StringRef(str(MI, "mnemonic")).ends_with("_INLINE")) {
    if (Args.empty() || !obj(Args.back()).get("imm"))
      return std::nullopt;
    Args = Args.drop_back();
  }
  auto Reg = Args.empty() ? std::nullopt : obj(Args.back()).getInteger("vreg");
  auto Length = Reg ? Expander(Facts).constant(*Reg) : std::nullopt;
  if (!Length || !Length->isIntN(63))
    return std::nullopt;
  return Length->getZExtValue();
}

V splitPhis(const O &Facts, std::vector<unsigned> &Origin) {
  Expander E(Facts);
  E.splitPhis();
  Origin = std::move(E.Origin);
  return O{{"facts", E.finish()}};
}

// A gap of the structural analysis stays, except for an instruction that is not
// there now.
static void moveGaps(const O &Analysis, const Expander &E, bool New, A &Gaps) {
  for (const auto &Gap : array(Analysis, "gaps")) {
    const auto *Item = Gap.getAsArray();
    if (!Item || Item->size() != 3) {
      if (!New)
        Gaps.push_back(Gap);
      continue;
    }
    if ((*Item)[0] != (New ? "new" : "old"))
      continue;
    unsigned I = integer((*Item)[1]), J = E.Moved.at(I);
    if (field(obj(array(E.Facts, "mi")[I]), "mnemonic") ==
        field(obj(E.Rows[J]), "mnemonic"))
      Gaps.push_back(A{(*Item)[0], J, (*Item)[2]});
  }
}

static bool hasPointerFlags(const O &MI) {
  return str(MI, "mnemonic") == "G_PTR_ADD" &&
         (num(MI, "flags") & (unsigned(MachineInstr::NoUSWrap) |
                              unsigned(MachineInstr::InBounds)));
}

std::optional<ExpandedPair> expandPointerFlags(const Pair &P,
                                               const O &Analysis) {
  const V *Endpoints[] = {&P.old, &P.now};
  bool Any = false;
  for (const V *Endpoint : Endpoints) {
    const auto &Facts = object(obj(*Endpoint), "facts");
    if (Facts.get("interface") || array(Facts, "blocks").size() != 1)
      return std::nullopt;
    for (const auto &Row : array(Facts, "mi")) {
      const auto &MI = obj(Row);
      auto Name = str(MI, "mnemonic");
      // The binding of an access takes its address from other instructions, and
      // the expansion reads an undefined operand more than one time.
      if (flag(MI, "load") || flag(MI, "store") || flag(MI, "call") ||
          flag(MI, "bundlePred") || Name == "IMPLICIT_DEF" ||
          Name == "G_IMPLICIT_DEF" || Name == "G_FREEZE")
        return std::nullopt;
      Any |= hasPointerFlags(MI);
    }
  }
  if (!Any)
    return std::nullopt;
  ExpandedPair Result{P, {}, {}, {}, {}, {}};
  A Gaps;
  for (unsigned Side : {0u, 1u}) {
    Expander E(object(obj(*Endpoints[Side]), "facts"));
    for (const auto &Row : array(E.Facts, "mi")) {
      const auto &MI = obj(Row);
      E.Moved[E.Current] = E.Rows.size();
      if (!hasPointerFlags(MI))
        E.push(MI);
      else if (!E.pointerAdd(MI)) {
        Result.Unsupported = "unsupported G_PTR_ADD: " + E.Error;
        return Result;
      }
      ++E.Current;
    }
    moveGaps(Analysis, E, Side, Gaps);
    Result.Origin[Side] = E.Origin;
    V &Endpoint = Side ? Result.Pairing.now : Result.Pairing.old;
    (*Endpoint.getAsObject())["facts"] = E.finish();
  }
  Result.Analysis = O{{"context", A{}},
                      {"joints", A{}},
                      {"ports", A{}},
                      {"regions", A{}},
                      {"gaps", std::move(Gaps)}};
  return Result;
}

// The size of each access and its address: the first register that is not a
// copy or a sum with a constant, and the sum of the constants.
struct PlainAccess {
  bool Store;
  uint64_t Bytes, Offset;
  unsigned Root;
  // The size with the aligned block that AMDGPU code can read. On other targets
  // it is the size.
  uint64_t Block;
};

namespace {
class PlainAddresses {
  // The number of the instruction that defines a register.
  std::map<unsigned, unsigned> Defs;
  const A &Rows;

public:
  explicit PlainAddresses(const O &Facts) : Rows(array(Facts, "mi")) {
    for (auto [I, Row] : llvm::enumerate(Rows)) {
      const auto &Args = array(obj(Row), "operands");
      // An immediate has no field `def`.
      if (Args.empty() || !obj(Args[0]).getBoolean("def").value_or(false))
        continue;
      if (auto Reg = obj(Args[0]).getInteger("vreg"))
        Defs[*Reg] = I;
    }
  }
  static std::optional<unsigned> source(const O &MI, unsigned I) {
    const auto &Args = array(MI, "operands");
    if (Args.size() <= I)
      return std::nullopt;
    return obj(Args[I]).getInteger("vreg");
  }
  std::optional<unsigned> definition(unsigned Reg) const {
    auto It = Defs.find(Reg);
    return It == Defs.end() ? std::nullopt : std::optional(It->second);
  }
  // Does an instruction read the register that the instruction `I` defines?
  bool isUsed(unsigned I) const {
    auto Reg = source(obj(Rows[I]), 0);
    return !Reg || llvm::any_of(llvm::enumerate(Rows), [&](const auto &Row) {
      return Row.index() != I &&
             llvm::any_of(array(obj(Row.value()), "operands"),
                          [&](const V &Arg) {
                            return obj(Arg).getInteger("vreg") == *Reg;
                          });
    });
  }
  // The root of an address and the sum of the constants.
  std::pair<unsigned, uint64_t> place(unsigned Reg) const {
    uint64_t Sum = 0;
    while (auto I = definition(Reg)) {
      const O &Def = obj(Rows[*I]);
      auto Op = str(Def, "mnemonic");
      auto Next = source(Def, 1);
      if (!Next || (Op != "COPY" && Op != "G_PTR_ADD"))
        break;
      if (Op == "G_PTR_ADD") {
        auto Offset = source(Def, 2);
        auto Constant = Offset ? definition(*Offset) : std::nullopt;
        APInt Value;
        if (!Constant ||
            str(obj(Rows[*Constant]), "mnemonic") != "G_CONSTANT" ||
            obj(array(obj(Rows[*Constant]), "operands")[1])
                .getString("bits")
                .value_or("")
                .getAsInteger(16, Value) ||
            Value.getActiveBits() > 64)
          break;
        Sum += Value.getZExtValue();
      }
      Reg = *Next;
    }
    return {Reg, Sum};
  }
};
} // namespace

// The same size as MemoryEffect.block (GMIR/MemoryRefute.lean). Only the text
// of a reason uses it. The kernel uses the Lean definition.
static uint64_t alignedBlock(uint64_t Bytes, const O &Mem) {
  unsigned Space = num(Mem, "addressSpace");
  bool Wide = Space == 1 || Space == 4;
  uint64_t Align, Block = Wide && Bytes <= 2 ? 4 : PowerOf2Ceil(Bytes);
  if (Bytes >= (Wide ? 64 : 16) || (Bytes == 12 && !Wide) ||
      StringRef(str(Mem, "align")).getAsInteger(10, Align) || Block > Align)
    return Bytes;
  return Block;
}

static std::optional<std::vector<PlainAccess>> plainAccesses(const O &Facts) {
  const auto &Rows = array(Facts, "mi");
  PlainAddresses Addresses(Facts);
  bool ReadsBlocks = Triple(str(Facts, "triple")).isAMDGCN();
  std::vector<PlainAccess> Result;
  for (const auto &Row : Rows) {
    const auto &MI = obj(Row);
    if (!flag(MI, "load") && !flag(MI, "store"))
      continue;
    auto Name = str(MI, "mnemonic");
    auto Reg = PlainAddresses::source(MI, 1);
    PlainAccess Access{Name == "G_STORE", 0, 0, 0, 0};
    if ((!Access.Store && !isPlainLoad(Name)) || !Reg ||
        array(MI, "memory").size() != 1 ||
        obj(array(MI, "memory")[0])
            .getString("bytes")
            .value_or("")
            .getAsInteger(10, Access.Bytes))
      return std::nullopt;
    Access.Block =
        ReadsBlocks && !Access.Store
            ? alignedBlock(Access.Bytes, obj(array(MI, "memory")[0]))
            : Access.Bytes;
    std::tie(Access.Root, Access.Offset) = Addresses.place(*Reg);
    Result.push_back(Access);
  }
  return Result;
}

// Take `inbounds` from each sum of `Facts`. There is no result if a sum does
// not start at `Root`: the claim has one object.
static std::optional<ExpandedPair::ObjectRows> takeInBounds(O &Facts,
                                                            unsigned Root) {
  PlainAddresses Addresses(Facts);
  auto Define = Addresses.definition(Root);
  if (!Define)
    return std::nullopt;
  ExpandedPair::ObjectRows Result{*Define, {}, {}, {}, {}, {}};
  for (auto [I, Row] : llvm::enumerate(*Facts.getArray("mi"))) {
    auto &MI = *Row.getAsObject();
    if (str(MI, "mnemonic") != "G_PTR_ADD" || !num(MI, "flags"))
      continue;
    unsigned Flags = num(MI, "flags");
    // Without a use, a poison result has no effect.
    bool Used = Addresses.isUsed(I);
    if (Used)
      Result.Kept.push_back(I);
    if (!(Flags & MachineInstr::InBounds))
      continue;
    auto Base = PlainAddresses::source(MI, 1);
    if (!Base || Addresses.place(*Base).first != Root)
      return std::nullopt;
    if (Used) {
      Result.InBounds.push_back(I);
      // An offset of 0 has no condition.
      auto Sum = PlainAddresses::source(MI, 0);
      auto End = Sum ? Addresses.place(*Sum) : std::pair(Root, uint64_t(0));
      auto Start = Addresses.place(*Base);
      if (Sum && End.first == Root && End != Start)
        for (uint64_t Offset : {Start.second, End.second})
          Result.Ends.emplace_back(Offset, 0);
    }
    // LangRef, getelementptr: inbounds implies nusw.
    MI["flags"] = Flags & ~(unsigned(MachineInstr::InBounds) |
                            unsigned(MachineInstr::NoUSWrap));
  }
  return Result;
}

// One access, and two or more smaller accesses of the same kind.
static bool isDivided(ArrayRef<PlainAccess> Old, ArrayRef<PlainAccess> New) {
  bool Merge = New.size() == 1;
  ArrayRef<PlainAccess> Whole = Merge ? New : Old, Parts = Merge ? Old : New;
  return Whole.size() == 1 && Parts.size() >= 2 &&
         llvm::all_of(Parts,
                      [&](const PlainAccess &A) {
                        return A.Store == Whole[0].Store &&
                               A.Bytes < Whole[0].Bytes &&
                               A.Root == Parts[0].Root;
                      }) &&
         llvm::any_of(Parts, [&](const PlainAccess &A) {
           return A.Offset != Parts[0].Offset;
         });
}

// One load with other lanes or another size. The new load can read only the
// bytes that the old load makes readable.
static bool isReshaped(ArrayRef<PlainAccess> Old, ArrayRef<PlainAccess> New) {
  return Old.size() == 1 && New.size() == 1 && !Old[0].Store && !New[0].Store &&
         Old[0].Offset == New[0].Offset && New[0].Bytes <= Old[0].Block;
}

// The number of lanes of the first store, as text. Empty for a scalar.
static std::string storedLanes(const V &Endpoint) {
  for (const auto &Row : array(object(obj(Endpoint), "facts"), "mi"))
    if (str(obj(Row), "mnemonic") == "G_STORE") {
      auto Type = str(obj(array(obj(Row), "memory")[0]), "llt");
      auto [Lanes, Element] = StringRef(Type).split(" x ");
      return Element.empty() ? std::string() : Lanes.str();
    }
  return {};
}

// One store of an arbitrary value, and a store to the same bytes. The value of
// G_IMPLICIT_DEF is a choice, and only the divided programs have a choice
// together with a memory access.
static bool isArbitraryStore(ArrayRef<PlainAccess> Old,
                             ArrayRef<PlainAccess> New, const O &Facts) {
  return Old.size() == 1 && New.size() == 1 && Old[0].Store && New[0].Store &&
         Old[0].Offset == New[0].Offset && Old[0].Bytes == New[0].Bytes &&
         llvm::any_of(array(Facts, "mi"), [](const V &Row) {
           return str(obj(Row), "mnemonic") == "G_IMPLICIT_DEF";
         });
}

ObjectAccesses objectAccesses(const O &Facts) {
  struct Access {
    unsigned Row, Bytes;
    bool Store;
    std::pair<unsigned, uint64_t> Place;
    // The index width of the captured pointer, if the address has another one.
    std::optional<unsigned> Width;
  };
  Expander Pointers(Facts);
  PlainAddresses Addresses(Facts);
  std::map<std::pair<std::string, unsigned>, std::vector<Access>> Groups;
  for (auto [I, Row] : llvm::enumerate(array(Facts, "mi"))) {
    const auto &MI = obj(Row);
    bool Store = flag(MI, "store");
    unsigned Bytes;
    if ((!Store && !flag(MI, "load")) || array(MI, "memory").size() != 1)
      continue;
    const auto &Mem = obj(array(MI, "memory")[0]);
    auto Reg = PlainAddresses::source(MI, 1);
    if (!Reg || !Pointers.Types.count(*Reg) ||
        !Pointers.Types.at(*Reg).getObject("pointer") ||
        Mem.getString("bytes").value_or("").getAsInteger(10, Bytes))
      continue;
    // LangRef, "Volatile Memory Accesses": a volatile access does not prove
    // that another access to this address is defined.
    if ((num(Mem, "flags") & MachineMemOperand::MOVolatile) ||
        num(Mem, "success"))
      continue;
    auto Place = Addresses.place(*Reg);
    auto Origin = Pointers.origin(*Reg);
    std::optional<unsigned> Width;
    if (const auto *Short = Pointers.Types.at(*Reg).getObject("shortOrigin")) {
      Origin = str(*Short, "origin");
      Place.first = num(*Short, "root");
      StringRef(str(*Short, "offset")).getAsInteger(10, Place.second);
      Width = num(*Short, "width");
    }
    if (Origin)
      Groups[{*Origin, num(Mem, "addressSpace")}].push_back(
          {unsigned(I), Bytes, Store, Place, Width});
  }
  ObjectAccesses Result;
  unsigned Group = 0;
  for (auto &Entry : Groups) {
    auto &Accesses = Entry.second;
    unsigned Stores =
        llvm::count_if(Accesses, [](const Access &A) { return A.Store; });
    // The distance of two addresses is known only from one root.
    bool Hole = llvm::any_of(Accesses, [&](const Access &A) {
      return A.Place.first != Accesses[0].Place.first;
    });
    llvm::sort(Accesses, [](const Access &A, const Access &B) {
      return A.Place.second < B.Place.second;
    });
    uint64_t End = Accesses[0].Place.second;
    for (const auto &A : Accesses) {
      Hole |= A.Place.second > End;
      End = std::max(End, A.Place.second + A.Bytes);
    }
    // An index width limits the addresses of the group, also without a hole:
    // the object does not go around the end of its address space.
    bool Short =
        llvm::any_of(Accesses, [](const Access &A) { return bool(A.Width); });
    if (Accesses.size() < 2 ||
        (!Hole && !Short && (!Stores || Stores == Accesses.size())))
      continue;
    Result.Hole |= Hole;
    for (const auto &A : Accesses) {
      json::Array Row{A.Row, Group};
      if (A.Width)
        Row.push_back(*A.Width);
      Result.Groups.push_back(V(std::move(Row)));
    }
    ++Group;
  }
  return Result;
}

std::optional<ExpandedPair> selectDivided(const Pair &P, const O &Analysis) {
  std::optional<std::vector<PlainAccess>> Sides[2];
  for (unsigned Side : {0u, 1u}) {
    const auto &Facts = object(obj(Side ? P.now : P.old), "facts");
    if (Facts.get("interface") || !flag(Facts, "ssa") ||
        array(Facts, "blocks").size() != 1)
      return std::nullopt;
    Sides[Side] = plainAccesses(Facts);
    if (!Sides[Side])
      return std::nullopt;
  }
  // One store of the same bytes, where the two values have other lanes. The
  // claim compares the bytes in memory and not the lanes.
  const auto &Old = *Sides[0], &New = *Sides[1];
  bool Regrouped = Old.size() == 1 && New.size() == 1 && Old[0].Store &&
                   New[0].Store && Old[0].Bytes == New[0].Bytes &&
                   Old[0].Offset == New[0].Offset &&
                   storedLanes(P.old) != storedLanes(P.now);
  if (!isDivided(Old, New) && !isReshaped(Old, New) && !Regrouped &&
      !isArbitraryStore(Old, New, object(obj(P.old), "facts")))
    return std::nullopt;
  ExpandedPair Result{P, {}, {}, {}, {}, {}};
  bool InBounds = false;
  for (V *Endpoint : {&Result.Pairing.old, &Result.Pairing.now}) {
    auto &Facts = *Endpoint->getAsObject()->getObject("facts");
    Facts["straightMemory"] = true;
    Facts["straightCause"] = "an access that one side divides into parts";
    Facts["divided"] = true;
    InBounds |= llvm::any_of(array(Facts, "mi"), [](const V &Row) {
      return str(obj(Row), "mnemonic") == "G_PTR_ADD" &&
             (num(obj(Row), "flags") & MachineInstr::InBounds);
    });
  }
  if (InBounds) {
    Result.Object.emplace();
    for (unsigned Side : {0u, 1u}) {
      V &Endpoint = Side ? Result.Pairing.now : Result.Pairing.old;
      auto Rows = takeInBounds(*Endpoint.getAsObject()->getObject("facts"),
                               Sides[Side]->front().Root);
      if (!Rows)
        return std::nullopt;
      for (const auto &Access : *Sides[Side])
        for (auto [Ranges, Bytes] : {std::pair(&Rows->Accesses, Access.Bytes),
                                     std::pair(&Rows->Blocks, Access.Block)})
          Ranges->emplace_back(Access.Offset, Bytes);
      (*Result.Object)[Side] = std::move(*Rows);
    }
  }
  Result.Analysis = O{{"context", A{}},
                      {"joints", A{}},
                      {"ports", A{}},
                      {"regions", A{}},
                      {"gaps", A(array(Analysis, "gaps"))}};
  return Result;
}

// A pointer in address space 6 has the low 32 bits of an address in address
// space 4. The function gives the high bits. AMDGPULegalizerInfo::legalizeLoad
// changes a load through such a pointer to a load through the cast of the
// pointer, and AMDGPULegalizerInfo::legalizeAddrSpaceCast joins the two parts.
// This expansion does the same with both sides, so the Lean program has the
// complete address and no access in address space 6.
// AMDGPUAS has no memory of its own for address space 6: addrspacesMayAlias
// gives it the same aliases as address space 4.
namespace {
class ShortPointers {
  static constexpr unsigned Short = 6, Constant = 4;
  Expander &E;
  PlainAddresses Addresses;
  unsigned High;

  std::optional<unsigned> space(unsigned Reg) const {
    const auto *Pointer = E.Types.at(Reg).getObject("pointer");
    if (!Pointer || Pointer->get("lanes"))
      return std::nullopt;
    return num(*Pointer, "addressSpace");
  }
  // The instruction that defines the register, and its registers.
  std::optional<std::pair<const O *, std::vector<unsigned>>>
  definition(unsigned Reg) const {
    const auto &Defs = array(E.Types.at(Reg), "defs");
    if (Defs.size() != 1)
      return std::nullopt;
    const auto &MI =
        obj(array(E.Facts, "mi")[integer(arr(Defs.front()).front())]);
    auto Regs = E.registers(MI, 1);
    if (!Regs || Regs->size() < 2)
      return std::nullopt;
    return std::pair(&MI, std::move(*Regs));
  }
  // Is the address the cast of a pointer in address space 6, or a sum of it?
  // After legalizeLoad the memory operand still has address space 6, and
  // instruction selection takes the address of such an access as uniform.
  bool isCast(unsigned Reg) const {
    while (auto Def = definition(Reg)) {
      auto Op = str(*Def->first, "mnemonic");
      unsigned Source = Def->second[1];
      if (Op == "G_PTRTOINT" || Op == "G_ADDRSPACE_CAST")
        return space(Source) == Short;
      if (Op != "COPY" && Op != "G_PTR_ADD" && Op != "G_INTTOPTR" &&
          Op != "G_ZEXT" && Op != "G_MERGE_VALUES")
        return false;
      Reg = Source;
    }
    return false;
  }
  unsigned complete(unsigned Reg) {
    unsigned Address = E.value("i64");
    if (High)
      E.emit(TargetOpcode::G_MERGE_VALUES, "G_MERGE_VALUES", 0, Address,
             {Reg, E.literal(APInt(32, High))});
    else
      E.emit(TargetOpcode::G_ZEXT, "G_ZEXT", 0, Address, Reg);
    return Address;
  }
  // The pointer in address space 4 with the facts of LLVM.
  unsigned pointer() {
    unsigned Reg = E.value("p4");
    E.Types.at(Reg)["pointer"] = O{{"addressSpace", Constant},
                                   {"width", 64},
                                   {"layoutWidth", 64},
                                   {"indexWidth", 64},
                                   {"integral", true}};
    return Reg;
  }
  bool load(O MI) {
    auto Regs = E.registers(MI, 1);
    if (!Regs || Regs->size() != 2 || array(MI, "memory").size() != 1)
      return false;
    unsigned Address = (*Regs)[1];
    auto &Mem = *MI.getArray("memory")->front().getAsObject();
    if (num(Mem, "addressSpace") != Short ||
        num(Mem, "flags") != MachineMemOperand::MOLoad || num(Mem, "success"))
      return false;
    Mem["addressSpace"] = Constant;
    if (space(Address) == Short) {
      // No object goes around the end of its address space. An aligned access
      // of its own size does not reach the end.
      unsigned Bytes, Align;
      if (Mem.getString("bytes").value_or("").getAsInteger(10, Bytes) ||
          Mem.getString("align").value_or("").getAsInteger(10, Align) ||
          !Bytes || !Align)
        return false;
      if (Align % Bytes) {
        // A model without this row gives the name in its reason.
        E.emit(TargetOpcode::COPY,
               "load from address space 6 with an alignment that is smaller "
               "than its size",
               0, {}, Address);
        auto &Row = *E.Rows.back().getAsObject();
        Row["ranges"] = O{{"size", Bytes}, {"overlap", false}, {"wrap", true}};
        Row["shortPointer"] = true;
      }
      unsigned Full = pointer();
      // objectAccesses cannot follow the address through G_INTTOPTR. So keep
      // the entry register of the captured pointer. The name with the space is
      // not equal to the origin of another pointer.
      if (auto Origin = E.origin(Address)) {
        auto [Root, Offset] = Addresses.place(Address);
        E.Types.at(Full)["shortOrigin"] =
            O{{"origin", "addrspace 6 " + *Origin},
              {"root", Root},
              {"offset", std::to_string(Offset)},
              {"width", 32}};
      }
      E.emit(TargetOpcode::G_INTTOPTR, "G_INTTOPTR", 0, Full,
             complete(Address));
      (*(*MI.getArray("operands"))[1].getAsObject())["vreg"] = Full;
    } else if (space(Address) != Constant || !isCast(Address)) {
      return false;
    }
    E.push(std::move(MI));
    return true;
  }

public:
  ShortPointers(Expander &E, unsigned High)
      : E(E), Addresses(E.Facts), High(High) {}

  static bool isAccess(const O &MI) {
    return llvm::any_of(array(MI, "memory"), [](const V &Mem) {
      return num(obj(Mem), "addressSpace") == Short;
    });
  }
  bool row(const O &MI) {
    if (isAccess(MI))
      return isPlainLoad(str(MI, "mnemonic")) && load(MI);
    bool Uses = false;
    for (const auto &Arg : array(MI, "operands"))
      if (auto Reg = obj(Arg).getInteger("vreg"))
        Uses |= space(*Reg) == Short;
    if (!Uses) {
      E.push(MI);
      return true;
    }
    auto Op = str(MI, "mnemonic");
    if (Op == "COPY" && array(MI, "operands").size() == 2 &&
        !obj(array(MI, "operands")[0]).get("phys")) {
      E.push(MI);
      return true;
    }
    auto Regs = E.registers(MI, 1);
    unsigned Flags = num(MI, "flags");
    if (!Regs || Regs->size() < 2)
      return false;
    unsigned Dst = (*Regs)[0], Source = (*Regs)[1];
    auto IsWord = [&](unsigned Reg) {
      return space(Reg) == Short ||
             (!space(Reg) && Expander::bits(E.type(Reg)) == 32);
    };
    if (Op == "G_PTR_ADD" && Regs->size() == 3 && IsWord(Dst) &&
        IsWord(Source) && IsWord((*Regs)[2]) &&
        !(Flags & ~unsigned(MachineInstr::NoUWrap))) {
      E.emit(TargetOpcode::G_ADD, "G_ADD", Flags, Dst, {Source, (*Regs)[2]});
      return true;
    }
    if (Flags || Regs->size() != 2)
      return false;
    if ((Op == "G_PTRTOINT" || Op == "G_INTTOPTR") && IsWord(Dst) &&
        IsWord(Source)) {
      E.emit(TargetOpcode::COPY, "COPY", 0, Dst, Source);
      return true;
    }
    if (Op == "G_ADDRSPACE_CAST" && space(Source) == Short &&
        space(Dst) == Constant) {
      E.emit(TargetOpcode::G_INTTOPTR, "G_INTTOPTR", 0, Dst, complete(Source));
      return true;
    }
    return false;
  }
  // The pointers are integers in the expanded function.
  void finish() {
    for (auto &[Reg, Info] : E.Types)
      if (space(Reg) == Short) {
        Info["llt"] = "i32";
        Info.erase("pointer");
      }
  }
};
} // namespace

std::optional<ExpandedPair> expandShortPointers(const Pair &P,
                                                const O &Analysis) {
  const V *Endpoints[] = {&P.old, &P.now};
  if (llvm::none_of(Endpoints, [](const V *Endpoint) {
        return llvm::any_of(
            array(object(obj(*Endpoint), "facts"), "mi"),
            [](const V &Row) { return ShortPointers::isAccess(obj(Row)); });
      }))
    return std::nullopt;
  ExpandedPair Result{P, {}, {}, {}, {}, {}};
  A Gaps;
  for (unsigned Side : {0u, 1u}) {
    const auto &Facts = object(obj(*Endpoints[Side]), "facts");
    const auto *GPU = Facts.getObject("amdgpu");
    if (snapshotVersion(Facts) < 22 || !GPU || Facts.get("interface") ||
        !flag(Facts, "ssa") || array(Facts, "blocks").size() != 1)
      return std::nullopt;
    Expander E(Facts);
    ShortPointers Pointers(E, num(*GPU, "constant32High"));
    for (const auto &Row : array(Facts, "mi")) {
      E.Moved[E.Current] = E.Rows.size();
      if (!Pointers.row(obj(Row)))
        return std::nullopt;
      ++E.Current;
    }
    Pointers.finish();
    moveGaps(Analysis, E, Side, Gaps);
    Result.Origin[Side] = E.Origin;
    V &Endpoint = Side ? Result.Pairing.now : Result.Pairing.old;
    // The model of a load accepts a pointer in a VGPR only after the bank
    // selection. Before it, a bank for the new pointer would refuse the pair.
    auto Properties = str(Facts, "properties");
    if (StringRef(Properties).contains("Legalized") &&
        StringRef(Properties).contains("RegBankSelected"))
      E.addBanks();
    auto Steps = E.finish();
    // The address is a computed value.
    Steps["straightMemory"] = true;
    Steps["straightCause"] = "a load from address space 6";
    (*Endpoint.getAsObject())["facts"] = std::move(Steps);
  }
  Result.Analysis = O{{"context", A{}},
                      {"joints", A{}},
                      {"ports", A{}},
                      {"regions", A{}},
                      {"gaps", std::move(Gaps)}};
  return Result;
}

// Make the analysis of a pair again from pairs of its context. The pairs that
// do not fit are left out, and the checker makes the rest.
static O remakeAnalysis(const Pair &P,
                        ArrayRef<std::pair<unsigned, unsigned>> Aligned) {
  Graph Old(P.old), New(P.now);
  unsigned Work = searchWork(Old, New);
  if (Work > SearchOptions().budget)
    return O{{"context", A{}},
             {"joints", A{}},
             {"ports", A{}},
             {"regions", A{}},
             {"gaps", A{"search-budget"}}};
  auto Observed =
      canAlign(Old, New, Work) ? observationPairs(Old, New) : Context();
  Context Pairs;
  for (auto [I, J] : Aligned) {
    const auto &X = Old.nodes[I], &Y = New.nodes[J];
    auto Event = Observed.find(I);
    if ((Event != Observed.end() && Event->second == J) ||
        (X.shape == Y.shape && !X.uncertain && !Y.uncertain))
      Pairs.emplace(I, J);
  }
  auto Plan = demands(Old, New, std::move(Pairs), {}, Work);
  return obj(summarize(Old, New, Plan, Work, /*audit=*/true));
}

// The analysis of the same functions after splitUndefined. The pairs of the
// context keep their instructions.
static O moveAnalysis(const O &Analysis, const Pair &P,
                      const std::map<unsigned, unsigned> (&Moved)[2]) {
  // An interface has no analysis.
  if (!Analysis.get("search"))
    return Analysis;
  SmallVector<std::pair<unsigned, unsigned>> Pairs;
  for (const auto &Item : array(Analysis, "context")) {
    auto I = Moved[0].find(integer(arr(Item)[0]));
    auto J = Moved[1].find(integer(arr(Item)[1]));
    if (I != Moved[0].end() && J != Moved[1].end())
      Pairs.emplace_back(I->second, J->second);
  }
  return remakeAnalysis(P, Pairs);
}

std::pair<Pair, O> reversePair(const Pair &P, const O &Analysis) {
  Pair Result{P.identity, P.now, P.old};
  if (!Analysis.get("search"))
    return {std::move(Result), Analysis};
  // Each number of the analysis names an instruction of one side.
  SmallVector<std::pair<unsigned, unsigned>> Pairs;
  for (const auto &Item : array(Analysis, "context"))
    Pairs.emplace_back(integer(arr(Item)[1]), integer(arr(Item)[0]));
  auto Mirror = remakeAnalysis(Result, Pairs);
  return {std::move(Result), std::move(Mirror)};
}

std::optional<ExpandedPair> splitUndefined(const Pair &P, const O &Analysis,
                                           std::array<bool, 2> Every,
                                           UndefinedReading (&Readings)[2]) {
  std::map<unsigned, unsigned> Moved[2];
  ExpandedPair Result{P, {}, {}, {}, {}, {}};
  bool Any = false;
  for (unsigned Side : {0u, 1u}) {
    V &Endpoint = Side ? Result.Pairing.now : Result.Pairing.old;
    const auto &Facts = object(obj(Endpoint), "facts");
    Expander E(Facts);
    bool Done = !flag(Facts, "ssa") || E.splitUndefined(Every[Side]);
    Readings[Side] = E.Reading;
    if (!Done) {
      const auto &MI = obj(array(Facts, "mi")[E.Current]);
      Result.Unsupported = str(MI, "mnemonic") + ": " + E.Error;
      Result.Location = place(Side, E.Current, MI);
      return Result;
    }
    // No new row: the function stays as it is.
    if (E.Rows.empty()) {
      for (unsigned I = 0; I < array(Facts, "mi").size(); ++I) {
        Result.Origin[Side].push_back(I);
        Moved[Side][I] = I;
      }
      continue;
    }
    Any = true;
    Result.Origin[Side] = E.Origin;
    Moved[Side] = std::move(E.Moved);
    auto Steps = E.finish();
    (*Endpoint.getAsObject())["facts"] = std::move(Steps);
  }
  if (!Any)
    return std::nullopt;
  Result.Analysis = moveAnalysis(Analysis, Result.Pairing, Moved);
  return Result;
}

std::optional<ExpandedPair> expandOperations(const Pair &P, const O &Analysis,
                                             bool Exact) {
  const V *Endpoints[] = {&P.old, &P.now};
  bool Any = false, NewUnordered = false, Straight = false, Intrinsics = false;
  bool Inline[2] = {false, false};
  std::set<std::string> Free;
  // The operation that needs the order of the accesses, for a reason text.
  std::string Cause;
  for (unsigned Side : {0u, 1u})
    for (const auto &Row :
         array(object(obj(*Endpoints[Side]), "facts"), "mi")) {
      auto Name = str(obj(Row), "mnemonic");
      if (Name == "G_MEMCPY_INLINE")
        Inline[Side] = true;
      else if (isIndexed(Name) || isBlock(Name)) {
        Straight = true;
        if (Cause.empty())
          Cause = Name;
      }
      Intrinsics |=
          Exact &&
          (exactIntrinsic(obj(Row)) || Expander::isWaveSize(obj(Row)) ||
           Expander::isWorkitem(object(obj(*Endpoints[Side]), "facts"),
                                obj(Row)));
      Any |= Name == "G_FMODF" || Intrinsics || isSequential(Name) || Straight;
      if (!isUnorderedExtreme(Name))
        continue;
      if (Side)
        NewUnordered = true;
      else
        Free.insert(std::move(Name));
    }
  // LangRef gives two rules for equal ranges of G_MEMCPY_INLINE: "not allowed
  // to overlap", and the behavior of G_MEMCPY. The old side takes the rule
  // with less undefined behavior. For the new side no single rule is safe, so
  // the preservation tier compares the operations.
  bool OpenRanges = Inline[0] && !Inline[1];
  Straight |= OpenRanges;
  if (OpenRanges && Cause.empty())
    Cause = "G_MEMCPY_INLINE";
  Any |= Straight;
  // A function with more than one block has no expansion.
  bool Atomic =
      llvm::any_of(
          Endpoints,
          [](const V *Endpoint) { return !atomicUse(*Endpoint).empty(); }) &&
      llvm::all_of(Endpoints, [](const V *Endpoint) {
        return array(object(obj(*Endpoint), "facts"), "blocks").size() == 1;
      });
  Straight |= Atomic;
  Any |= Atomic;
  if (Atomic)
    Cause = atomicUse(atomicUse(P.old).empty() ? P.now : P.old).str();
  // The new side can use each order. So the old side also keeps the reduction,
  // and the preservation tier compares the two.
  bool Unordered = !Free.empty() && !NewUnordered;
  if (!Any && !Unordered)
    return std::nullopt;
  ExpandedPair Result{P, {}, {}, {}, {}, {}};
  A Accesses[2], Open, Slots;
  Result.OpenRanges = OpenRanges;
  Result.Intrinsics = Intrinsics;
  if (Unordered)
    for (const auto &Name : Free)
      Result.FreeOrder.push_back(Name);
  A Gaps;
  for (unsigned Side : {0u, 1u}) {
    const auto &Facts = object(obj(*Endpoints[Side]), "facts");
    Expander E(Facts);
    E.Other = &object(obj(*Endpoints[!Side]), "facts");
    E.KeepInline = Inline[1];
    E.Exact = Exact;
    E.Atomic = Atomic;
    bool Done = E.run(Unordered && !Side);
    if (Done && Atomic) {
      Accesses[Side] = E.Accesses;
      // Equal accesses share their entry values.
      if (!Side || Accesses[0] != Accesses[1]) {
        E.moveSlots(Slots.size());
        Slots.insert(Slots.end(), E.Slots.begin(), E.Slots.end());
      }
      for (const auto &Name : E.Open)
        if (!llvm::is_contained(Open, Name))
          Open.push_back(Name);
    }
    if (!Done) {
      const auto &MI = obj(array(Facts, "mi")[E.Current]);
      Result.Unsupported = str(MI, "mnemonic") + ": " + E.Error;
      Result.Location = place(Side, E.Current, MI);
      return Result;
    }
    moveGaps(Analysis, E, Side, Gaps);
    Result.WideCopy |= E.WideCopy;
    Result.Origin[Side] = E.Origin;
    // Both sides have equal launch facts, if one has such an intrinsic.
    for (auto &Input : E.launch())
      if (!llvm::is_contained(Result.Launch, Input))
        Result.Launch.push_back(std::move(Input));
    V &Endpoint = Side ? Result.Pairing.now : Result.Pairing.old;
    E.addBanks();
    auto Steps = E.finish();
    if (Straight) {
      Steps["straightMemory"] = true;
      Steps["straightCause"] = Cause;
    }
    (*Endpoint.getAsObject())["facts"] = std::move(Steps);
  }
  if (Atomic) {
    if (Accesses[0] != Accesses[1])
      Result.Unproved = (atomicUse(atomicUse(P.old).empty() ? P.now : P.old) +
                         ": the order, the number or the attributes of the "
                         "memory accesses is different")
                            .str();
    for (V *Endpoint : {&Result.Pairing.old, &Result.Pairing.now})
      if (!Slots.empty())
        (*Endpoint->getAsObject()->getObject("facts"))["opaqueSlots"] =
            A(Slots);
    Result.Atomics = O{{"model", "one thread: load, operation, store"},
                       {"accesses", A(Accesses[0])}};
    if (llvm::any_of(Accesses, [](const A &Names) {
          return llvm::any_of(Names, [](const V &Name) {
            return Name.getAsString()->starts_with("cmpxchg ");
          });
        }))
      (*Result.Atomics)["cmpxchg"] =
          "if a byte that a cmpxchg compares is undefined, the memory after "
          "the operation is undefined";
    for (unsigned Side : {0u, 1u})
      Result.AccessNames[Side] = std::move(Accesses[Side]);
    if (!Open.empty()) {
      // The unknown value can depend on the function attributes. Equal
      // operations write equal values only in equal contexts.
      auto Name = *Open.front().getAsString();
      const auto &Old = obj(P.old), &New = obj(P.now);
      if (field(Old, "module") != field(New, "module"))
        Result.Unsupported = (Name + " in two different modules").str();
      else if (field(object(Old, "facts"), "amdgpu") !=
               field(object(New, "facts"), "amdgpu"))
        Result.Unsupported = (Name + " with two different AMDGPU states").str();
      else if (StringRef(str(Old, "module")).contains("strictfp"))
        Result.Unsupported =
            (Name + " in a module that contains strictfp").str();
      (*Result.Atomics)["open"] = std::move(Open);
    }
  }
  Result.Analysis = O{{"context", A{}},
                      {"joints", A{}},
                      {"ports", A{}},
                      {"regions", A{}},
                      {"gaps", std::move(Gaps)}};
  return Result;
}

} // namespace mir
