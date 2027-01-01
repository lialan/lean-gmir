//===- DivisionProof.cpp - Integer division through a reciprocal ----------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#include "Licence.h"
#include "llvm/ADT/Sequence.h"
#include "llvm/ADT/StringExtras.h"

using namespace llvm;

// AMDGPULegalizerInfo.cpp expands an integer division with an approximate
// reciprocal, two or four words and corrections (legalizeUnsignedDIV_REM32Impl,
// legalizeUnsignedDIV_REM64Impl, legalizeSignedDIV_REM). The theorems of
// GMIR/DivisionEstimate.lean and GMIR/DivisionWords.lean give the value of this
// expansion for each permitted result of the reciprocal, and the theorems of
// GMIR/DeviceDivision.lean give it for the result of a device.
//
// This file writes only the proof steps. It reads the old side and does not
// look at the instructions of the new side. The tactics compute the value of
// each output of the new side, and the kernel accepts the claim only if this is
// the value of the division. A new side with another shape has no proof.

namespace mir {
namespace {
constexpr unsigned FirstInput = 1048576;

// The value of a register of the old side.
struct OldValue {
  enum { Input, Trunc, AnyExt, ZExt, SExt, Division } Kind;
  unsigned Width;
  // The number of the input or the register of the first operand.
  unsigned First, Second = 0;
  bool Signed = false, Rem = false;
  // The instruction.
  unsigned Site = 0;
};

class OldSide {
  std::map<unsigned, OldValue> Values;

public:
  SmallVector<unsigned> Divisions;
  unsigned Size = 0;

  bool read(const A &Code, unsigned Inputs);
  const OldValue *find(unsigned Reg) const {
    auto It = Values.find(Reg);
    return It == Values.end() ? nullptr : &It->second;
  }
  // The term without the choice of a G_ANYEXT.
  std::string term(const OldValue &Value) const;
  std::string term(unsigned Reg) const { return term(Values.at(Reg)); }
};

bool OldSide::read(const A &Code, unsigned Inputs) {
  Size = Code.size();
  for (auto [I, Step] : llvm::enumerate(Code)) {
    const auto &MI = arr(Step);
    unsigned Width = integer(MI[1]), Dst = integer(MI[2]);
    StringRef Op = *MI[3].getAsString();
    const auto &Args = arr(MI[4]);
    SmallVector<unsigned, 2> Regs;
    for (const auto &Arg : Args) {
      if (arr(Arg)[0] != "read")
        return false;
      unsigned Reg = integer(arr(Arg)[2]);
      // A register can have another value only after its last definition.
      if (!Values.count(Reg)) {
        if (Reg < FirstInput || Reg >= FirstInput + Inputs)
          return false;
        Values[Reg] = {OldValue::Input, unsigned(integer(arr(Arg)[1])),
                       Reg - FirstInput};
      }
      if (Values.at(Reg).Width != integer(arr(Arg)[1]))
        return false;
      Regs.push_back(Reg);
    }
    OldValue Value{OldValue::Trunc, Width, 0};
    Value.Site = I;
    if (Op == "COPY" && Regs.size() == 1) {
      Value = Values.at(Regs[0]);
      if (Value.Width != Width)
        return false;
    } else if ((Op == "G_TRUNC" || Op == "G_ANYEXT") && Regs.size() == 1) {
      Value.Kind = Op == "G_TRUNC" ? OldValue::Trunc : OldValue::AnyExt;
      Value.First = Regs[0];
      // Only an output has the choice of an extension.
      if (Values.at(Regs[0]).Kind == OldValue::AnyExt)
        return false;
    } else if ((Op == "G_ZEXT" || Op == "G_SEXT") && Regs.size() == 1 &&
               Values.at(Regs[0]).Kind == OldValue::Division) {
      Value.Kind = Op == "G_ZEXT" ? OldValue::ZExt : OldValue::SExt;
      Value.First = Regs[0];
    } else if (is_contained({"G_UDIV", "G_SDIV", "G_UREM", "G_SREM"}, Op) &&
               Regs.size() == 2) {
      Value.Kind = OldValue::Division;
      Value.First = Regs[0];
      Value.Second = Regs[1];
      Value.Signed = Op.starts_with("G_S");
      Value.Rem = Op.ends_with("REM");
      for (unsigned Reg : Regs)
        if (Values.at(Reg).Kind != OldValue::Input &&
            Values.at(Reg).Kind != OldValue::Trunc)
          return false;
      Divisions.push_back(Dst);
    } else {
      return false;
    }
    // The terms read each register again.
    if (Dst < FirstInput && Values.count(Dst))
      return false;
    Values[Dst] = Value;
  }
  return !Divisions.empty();
}

std::string OldSide::term(const OldValue &Value) const {
  switch (Value.Kind) {
  case OldValue::Input:
    return "x" + std::to_string(Value.First);
  case OldValue::Trunc:
    return "(" + term(Value.First) + ".setWidth " +
           std::to_string(Value.Width) + ")";
  case OldValue::AnyExt:
    return term(Value.First);
  case OldValue::ZExt:
  case OldValue::SExt:
    return "(" + term(Value.First) +
           (Value.Kind == OldValue::ZExt ? ".setWidth " : ".signExtend ") +
           std::to_string(Value.Width) + ")";
  case OldValue::Division: {
    const char *Op = Value.Signed ? (Value.Rem ? ".srem " : ".sdiv ")
                                  : (Value.Rem ? " % " : " / ");
    return "(" + term(Value.First) + Op + term(Value.Second) + ")";
  }
  }
  llvm_unreachable("unknown value");
}

// The lowering of 32 bits is not right for each result within 1 ulp if the
// operation has more than 24 bits. So its proof needs the device model of the
// reciprocal (UseDeviceReciprocal in ScalarOps.cpp).
bool needsDeviceModel(unsigned Width) { return Width > 24 && Width <= 32; }

std::string list(unsigned Size, const std::map<unsigned, std::string> &Coins) {
  std::string Text;
  raw_string_ostream OS(Text);
  OS << "[";
  interleaveComma(seq(0u, Size), OS, [&](unsigned I) {
    auto It = Coins.find(I);
    OS << (It == Coins.end() ? "0" : It->second);
  });
  OS << "]";
  return Text;
}
} // namespace

bool lacksDeviceModel(const O &Binding) {
  const auto *Programs = Binding.getArray("effects");
  return Binding.get("approximate") && Programs &&
         any_of(array(obj((*Programs)[0]), "insts"), [](const V &Step) {
           const auto &MI = arr(Step);
           return is_contained({"G_UDIV", "G_SDIV", "G_UREM", "G_SREM"},
                               *MI[3].getAsString()) &&
                  needsDeviceModel(integer(MI[1]));
         });
}

bool emitDivision(raw_ostream &OS, const O &Binding) {
  // With the results of a device, the 32-bit lowering is right for each
  // divisor. A function with the two kinds of results needs a proof for each.
  bool Device = Binding.get("deviceResult");
  if (Device == (Binding.get("approximate") != nullptr) ||
      Binding.getObject("environment") ||
      Binding.getString("entryPolicy") != EntryPolicy)
    return false;
  const auto &Programs = array(Binding, "effects");
  const auto &Old = obj(Programs[0]);
  const auto &New = obj(Programs[1]);
  if (!isPlainProgram(Old) || !isPlainProgram(New))
    return false;
  const auto &Widths = array(Binding, "widths");
  const auto &Code = array(Old, "insts");
  OldSide Side;
  if (!Side.read(Code, Widths.size()))
    return false;
  // One lowering for the function. From 25 to 32 bits the missing premise is
  // the device model of the reciprocal, and lacksDeviceModel gives the row this
  // reason. An operation of 33 to 64 bits has the lowering of 64 bits.
  const auto &First = *Side.find(Side.Divisions[0]);
  unsigned Narrow = First.Width;
  if ((needsDeviceModel(Narrow) && !Device) || Narrow > (Device ? 32 : 64))
    return false;
  for (unsigned Reg : Side.Divisions)
    if (Side.find(Reg)->Width != Narrow)
      return false;
  unsigned Wide = Narrow <= (Device ? 32 : 24) ? 32 : 64;
  // The outputs.
  A Observed;
  if (const auto *List = Old.getArray("observations"))
    Observed = *List;
  else
    Observed.push_back(A{field(Old, "width"), field(Old, "location")});
  struct Output {
    unsigned Width, Reg;
    const OldValue *Value;
  };
  SmallVector<Output> Outputs;
  std::map<unsigned, std::string> Coins;
  for (const auto &Item : Observed) {
    unsigned Reg = integer(arr(Item)[1]);
    const auto *Value = Side.find(Reg);
    if (!Value)
      return false;
    // One choice has one value, so two outputs cannot both select it.
    if (Value->Kind == OldValue::AnyExt &&
        !Coins
             .emplace(Value->Site,
                      "m" + std::to_string(Outputs.size()) + ".toNat")
             .second)
      return false;
    Outputs.push_back({unsigned(integer(arr(Item)[0])), Reg, Value});
  }

  emitBlock(OS, "before", Old, Code, nullptr);
  emitBlock(OS, "after", New, array(New, "insts"), nullptr);
  OS << "def inputs : GMIR.EntryContract := ⟨[";
  interleaveComma(seq<unsigned>(0, Widths.size()), OS, [&](unsigned I) {
    OS << "(" << Widths[I] << "," << (FirstInput + I) << ")";
  });
  OS << R"(]⟩
theorem programVerified : beforeP.RefinesOn afterP (GMIR.EntryContract.Holds inputs) := by
  unfold beforeP afterP
  apply refines_of_entry_on
  intro env s hs ns
)";
  std::string Inputs;
  for (auto [I, Width] : enumerate(Widths)) {
    auto N = std::to_string(I);
    OS << "  obtain ⟨x" << N << ",hx" << N << "⟩ := hs " << Width << " "
       << (FirstInput + I) << " (by decide)\n";
    Inputs += (I ? ", hx" : "hx") + N;
  }

  // A divisor that is zero and a signed quotient without a result are undefined
  // behavior of the old side.
  std::string Facts = Inputs;
  const std::string V = std::to_string(Narrow), W = std::to_string(Wide);
  const std::string Ones =
      "0x" + llvm::toString(APInt::getAllOnes(Narrow), 16, /*Signed=*/false);
  auto Undefined = [&](const std::string &Name, const Twine &Condition) {
    OS << "  by_cases " << Name << " : " << Condition << "\n  · exact ⟨"
       << list(Side.Size, {}) << ", .inl (by division_runs [beforeA, " << Facts
       << ", " << Name << "])⟩\n";
    Facts += ", " + Name;
  };
  // What the theorems need to know about each divisor of the new side.
  std::string Divisors;
  for (unsigned Reg : Side.Divisions) {
    const auto &Value = *Side.find(Reg);
    auto N = std::to_string(Reg);
    auto X = Side.term(Value.First), Y = Side.term(Value.Second);
    Undefined("z" + N, Y + " = 0#" + V);
    if (Value.Signed)
      Undefined("o" + N, Y + " = " + Ones + "#" + V + " ∧ " + X +
                             " = BitVec.intMin " + V);
    raw_string_ostream Divisor(Divisors);
    std::string Extend = Value.Signed ? "sext" : "wide";
    std::string Term = Y;
    if (Narrow < Wide)
      Term = "(" + Y + (Value.Signed ? ".signExtend " : ".setWidth ") + W + ")";
    if (Value.Signed)
      Term = "DivisionEstimate.mag " + Term;
    Divisor << "  have pos" << N << " : " << Term << " ≠ 0 := ";
    if (Narrow < Wide)
      Divisor << "DivisionEstimate." << Extend << "_zero (by decide) z" << N;
    else if (Value.Signed)
      Divisor << "DivisionEstimate.mag_zero z" << N;
    else
      Divisor << "z" << N;
    Divisor << "\n";
    if (Wide == 32 && !Device)
      Divisor << "  have small" << N << " : (" << Term
              << ").toNat ≤ 2 ^ 24 := DivisionEstimate." << Extend
              << "_small (by decide) (by decide) _\n";
  }
  OS << Divisors;
  std::string Words;
  if (Narrow < Wide) {
    for (StringRef Name :
         {"wide_udiv", "wide_umod", "sext_sdiv", "sext_srem", "narrow_wide"})
      Words += ("DivisionEstimate." + Name + " (v:=" + V + ") (w:=" + W +
                ") (by decide), ")
                   .str();
    Words += "masked";
    OS << "  have masked : ∀ x : BitVec " << W << ", x &&& " << Ones << "#" << W
       << " = (x.setWidth " << V << ").setWidth " << W
       << " := fun x => DivisionEstimate.mask_and " << V
       << " x _ (by decide)\n";
  }

  if (Device)
    Words += (Words.empty() ? "" : ", ") +
             std::string("DeviceReciprocal.approx_site, "
                         "DeviceReciprocal.quotient, DeviceReciprocal.remainder");

  // The value of each output of the new side. An output that the old side
  // extends with a G_ANYEXT has only its low bits fixed.
  std::string Compute =
      (Wide == 32 ? "division_values [" : "division_words [") + Words + "]";
  std::string Names, Claims, Holes, Equations, Extensions;
  for (auto [I, Out] : enumerate(Outputs)) {
    auto N = std::to_string(I), Term = Side.term(*Out.Value);
    auto At = "tn " + std::to_string(Out.Width) + " " + std::to_string(Out.Reg);
    StringRef And = I ? " ∧ " : "", Comma = I ? ", " : "";
    Equations += ", e" + N;
    if (Out.Value->Kind != OldValue::AnyExt) {
      Names += (Comma + "e" + N).str();
      Claims += (And + At + " = .val " + Term).str();
      Holes += (Comma + "?_").str();
      continue;
    }
    Names += (Comma + "⟨m" + N + ", e" + N + ", p" + N + "⟩").str();
    Claims += (And + "(∃ m : BitVec " + Twine(Out.Width) + ", " + At +
               " = .val m ∧ m.setWidth " +
               Twine(Side.find(Out.Value->First)->Width) + " = " + Term + ")")
                  .str();
    Holes += (Comma + "⟨_, (by\n      division_reads [" + Inputs + "]\n      " +
              Compute + "\n      rfl), ?_⟩")
                 .str();
    Extensions += ", DivisionEstimate.anyext_pick p" + N +
                  ", DivisionEstimate.anyext_low p" + N;
  }
  OS << "  obtain ⟨tn, rn, " << Names
     << "⟩ : ∃ tn, fpRun env afterA ns s = some tn ∧ " << Claims
     << " := by\n    refine ⟨_, rfl, " << Holes
     << "⟩\n    all_goals\n      try division_reads [" << Inputs
     << "]\n      try " << Compute << "\n  refine ⟨" << list(Side.Size, Coins)
     << ", .inr ⟨_, tn, by division_runs [beforeA, " << Facts
     << "]; rfl, rn, ?_⟩⟩\n"
     << R"(  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  division_reads [)"
     << Inputs << Equations << R"(]
  simp only [DivisionEstimate.strict_val, divRem, Bool.false_eq_true, ite_true, ite_false, resizeVal)"
     << Extensions << R"(]
  first | exact Refines.refl _ | (repeat' apply And.intro) <;> exact Refines.refl _
)";
  return true;
}
} // namespace mir
