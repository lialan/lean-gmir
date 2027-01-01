//===- ConversionProof.cpp - Conversions of 64-bit integers ---------------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#include "Licence.h"
#include "llvm/ADT/Sequence.h"

using namespace llvm;

// AMDGPULegalizerInfo.cpp expands a conversion between a 64-bit integer and a
// floating-point number with conversions of 32 bits (legalizeITOFP,
// legalizeFPTOI). The theorems of GMIR/WideConvert.lean, GMIR/WideTruncate.lean
// and GMIR/WideSigned.lean give the value of this expansion for each input.
//
// This file writes only the proof steps. It reads the old side. The tactics
// compute the value of each output of the new side, and the kernel accepts the
// claim only if this is a permitted value of the conversion. A new side with
// another shape has no proof.

namespace mir {
namespace {
constexpr unsigned FirstInput = 1048576;

// The value of a register of the old side.
struct OldValue {
  // A Lean term with the type Value Width.
  std::string Term;
  unsigned Width;
  // The input that the value depends on.
  unsigned InputReg, InputWidth;
  // The number of integer bits that a truncation keeps before the conversion.
  unsigned Kept = 0;
  bool Converted = false, Signed = false;
  // The instruction of a G_ANYEXT, and the width of its result. The term is the
  // one of its operand.
  std::optional<unsigned> Site;
};

// The width of the integer of a conversion. 0 for another operation.
unsigned integerWidth(const A &MI) {
  StringRef Op = MI[3].getAsString()->split('!').first;
  if (isFPToInt(Op))
    return integer(MI[1]);
  return isIntToFP(Op) ? integer(arr(arr(MI[4])[0])[1]) : 0;
}

bool readOldSide(const A &Code, unsigned Inputs,
                 std::map<unsigned, OldValue> &Values, bool &FromFP) {
  bool Wide = false, FromInt = false;
  FromFP = false;
  for (auto [I, Step] : enumerate(Code)) {
    const auto &MI = arr(Step);
    unsigned Width = integer(MI[1]), Dst = integer(MI[2]);
    StringRef Op = *MI[3].getAsString();
    const auto &Args = arr(MI[4]);
    if (Args.size() != 1 || arr(Args[0])[0] != "read")
      return false;
    unsigned Reg = integer(arr(Args[0])[2]);
    unsigned From = integer(arr(Args[0])[1]);
    // A register can have another value only after its last definition.
    if (!Values.count(Reg)) {
      if (Reg < FirstInput || Reg >= FirstInput + Inputs)
        return false;
      Values[Reg] = {"(s " + std::to_string(From) + " " + std::to_string(Reg) +
                         ")",
                     From, Reg, From};
    }
    OldValue Value = Values.at(Reg);
    if (Value.Width != From || (Value.Site && Op != "COPY"))
      return false;
    auto Apply = [&](StringRef Function) {
      Value.Term = ("(" + Function + " " + Value.Term + " : Value " +
                    Twine(Width) + ")")
                       .str();
      Value.Width = Width;
    };
    if (Op == "COPY") {
      if (Width != From)
        return false;
    } else if (Op == "G_TRUNC") {
      if (Value.Converted || Value.Kept)
        return false;
      Value.Kept = Width;
      Apply("resizeVal false");
    } else if (Op == "G_ANYEXT") {
      if (!Value.Converted)
        return false;
      Value.Site = I;
      Value.Width = Width;
    } else if (is_contained({"G_UITOFP", "G_SITOFP", "G_FPTOUI", "G_FPTOSI"},
                            Op)) {
      bool ToInt = isFPToInt(Op), Signed = Op.contains("SI");
      // The lowering of a conversion from 16 bits has another shape.
      if (Value.Converted || (ToInt && (Value.Kept || From == 16)) ||
          (MI.size() > 5 && MI[5] == "bf16"))
        return false;
      (ToInt ? FromFP : FromInt) = true;
      Wide |= integerWidth(MI) > 32;
      Value.Converted = true;
      Value.Signed = Signed;
      Apply((ToInt ? "truncateFP " : "convert ") +
            std::string(Signed ? "true" : "false"));
    } else {
      return false;
    }
    // The terms read each register again.
    if (Dst < FirstInput && Values.count(Dst))
      return false;
    Values[Dst] = Value;
  }
  return Wide && FromInt != FromFP;
}
} // namespace

bool emitConversion(raw_ostream &OS, const O &Binding) {
  if (Binding.getObject("environment"))
    return false;
  const auto &Programs = array(Binding, "effects");
  const auto &Old = obj(Programs[0]);
  const auto &New = obj(Programs[1]);
  if (!isPlainProgram(Old) || !isPlainProgram(New))
    return false;
  const auto &Widths = array(Binding, "widths");
  const auto &Code = array(Old, "insts");
  // Without an expansion, the two sides have the same conversion.
  if (any_of(array(New, "insts"),
             [](const V &Step) { return integerWidth(arr(Step)) > 32; }))
    return false;
  std::map<unsigned, OldValue> Values;
  bool FromFP;
  if (!readOldSide(Code, Widths.size(), Values, FromFP))
    return false;
  bool Defined = Binding.getString("entryPolicy") == EntryPolicy;

  A Observed;
  if (const auto *List = Old.getArray("observations"))
    Observed = *List;
  else
    Observed.push_back(A{field(Old, "width"), field(Old, "location")});
  std::string Claims, Names, Holes, Evidence, Steps;
  std::map<unsigned, std::string> Coins;
  std::string Facts;
  if (Defined)
    for (unsigned I : seq<unsigned>(0, Widths.size()))
      Facts += ", hx" + std::to_string(I);
  for (auto [I, Item] : enumerate(Observed)) {
    unsigned Width = integer(arr(Item)[0]), Reg = integer(arr(Item)[1]);
    auto It = Values.find(Reg);
    if (It == Values.end() || !It->second.Converted)
      return false;
    const auto &Value = It->second;
    auto N = std::to_string(I), W = std::to_string(Width);
    auto At = "(tn " + W + " " + std::to_string(Reg) + ")";
    StringRef And = I ? " ∧ " : "", Comma = I ? ", " : "";
    Holes += (Comma + "?_").str();
    Evidence += (Comma + "o" + N).str();
    if (Value.Site) {
      // One choice has one value, so two outputs cannot both select it.
      if (!Coins.emplace(*Value.Site, "k" + N).second)
        return false;
      Names += (Comma + "⟨k" + N + ", o" + N + "⟩").str();
      Claims += (And + "(∃ k : Nat, GMIR.Refines (anyext " + Value.Term +
                 " (BitVec.ofNat " + W + " k)) " + At + ")")
                    .str();
    } else {
      Names += (Comma + "o" + N).str();
      Claims += (And + "GMIR.Refines " + Value.Term + " " + At).str();
    }
    // The rule for G_FLDEXP needs the expression of the instruction, not a
    // projection of the instruction.
    Steps += "    · try dsimp only\n      division_reads "
             "[↓WideConvert.eval_ldexp" +
             Facts + "]\n";
    if (FromFP) {
      Steps += "      wide_integer_site\n";
      continue;
    }
    if (!Defined)
      Steps += "      rcases s " + std::to_string(Value.InputWidth) + " " +
               std::to_string(Value.InputReg) +
               " with x | _\n      rotate_left\n      · poison_operand\n";
    Steps += "      integer_values [";
    if (Value.Kept)
      Steps +=
          (Value.Signed ? "WideConvert.convert_extended"
                        : "WideConvert.mask_site " +
                              std::to_string(Value.Kept) +
                              ", WideConvert.convert_wide") +
          (" (v:=" + Twine(Value.Kept) + ") (w:=" + Twine(Value.InputWidth) +
           "), resizeVal, Bool.false_eq_true, ite_true, ite_false")
              .str();
    Steps += "]\n      integer_result\n";
  }

  emitBlock(OS, "before", Old, Code, nullptr);
  emitBlock(OS, "after", New, array(New, "insts"), nullptr);
  if (Defined) {
    OS << "def inputs : GMIR.EntryContract := ⟨[";
    interleaveComma(seq<unsigned>(0, Widths.size()), OS, [&](unsigned I) {
      OS << "(" << Widths[I] << "," << (FirstInput + I) << ")";
    });
    OS << "]⟩\n";
  }
  OS << "theorem programVerified : beforeP."
     << (Defined ? "RefinesOn afterP (GMIR.EntryContract.Holds inputs)"
                 : "Refines afterP")
     << " := by\n  unfold beforeP afterP\n  apply "
     << (Defined ? "refines_of_entry_on\n  intro env s hs ns\n"
                 : "refines_of_entry\n  intro env s ns\n");
  if (Defined)
    for (auto [I, Width] : enumerate(Widths))
      OS << "  obtain ⟨x" << I << ",hx" << I << "⟩ := hs " << Width << " "
         << (FirstInput + I) << " (by decide)\n";
  OS << "  obtain ⟨tn, rn, " << Names
     << "⟩ : ∃ tn, fpRun env afterA ns s = some tn ∧ " << Claims
     << " := by\n    refine ⟨_, rfl, " << Holes << "⟩\n"
     << Steps << "  refine ⟨[";
  interleaveComma(seq<unsigned>(0, Code.size()), OS, [&](unsigned I) {
    auto It = Coins.find(I);
    OS << (It == Coins.end() ? "0" : It->second);
  });
  OS << R"(], .inr ⟨_, tn, rfl, rn, ?_⟩⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  division_reads []
  exact )"
     << (Observed.size() > 1 ? "⟨" + Evidence + "⟩" : Evidence) << "\n";
  return true;
}
} // namespace mir
