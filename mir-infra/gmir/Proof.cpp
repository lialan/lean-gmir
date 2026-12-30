#include "Control.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringExtras.h"
namespace mir {
static constexpr StringLiteral ScalarProof =
    "first | rfl | grind | (split <;> simp_all [Refines, choose])";
// A mask of contiguous ones can be printed as two width changes. The
// expression is a hint only. Lean proves every concrete mask identity and
// checks extensional equality on both halves of a 64-bit merge.
bool emitWordProof(raw_ostream &S, const O &Dag, const A &Target) {
  std::set<std::pair<unsigned, std::string>> masks;
  bool merge = false, extract = false, Bitwise = false, ShiftLeft = false;
  bool UnsignedMin = false, UnsignedLess = false, ArithmeticShift = false;
  bool Population = false, Trailing = false, Reverse = false;
  bool LogicalRightShift = false, SignExtend = false, SignedMinMax = false;
  auto collect = [&](const A &args) {
    for (auto &arg : args) {
      auto &a = arr(arg);
      if (a[0] != "lit")
        continue;
      auto bits = a[2].getAsString()->str();
      auto w = integer(a[1]);
      if (w != 8 && w != 16 && w != 32 && w != 64)
        return false;
      masks.emplace(w, bits);
      if (w == 16)
        masks.emplace(32, bits);
      masks.emplace(64, bits);
    }
    return true;
  };
  for (auto &Node : array(Dag, "nodes")) {
    auto &Inst = arr(Node);
    Population |= Inst[0] == "G_CTPOP";
    Trailing |= Inst[0] == "G_CTTZ" || Inst[0] == "G_CTTZ_ZERO_POISON";
    Reverse |= Inst[0] == "G_BITREVERSE" || Inst[0] == "G_BSWAP";
    SignedMinMax |= Inst[0] == "G_SMIN" || Inst[0] == "G_SMAX";
    UnsignedMin |= Inst[0] == "G_UMIN";
    UnsignedLess |= Inst[0] == "G_ICMP:ult";
    Bitwise |= Inst[0] == "G_AND" || Inst[0] == "G_OR" || Inst[0] == "G_XOR";
    ArithmeticShift |= Inst[0] == "G_ASHR";
    SignExtend |= Inst[0] == "G_SEXT" ||
                  Inst[0].getAsString()->starts_with("G_SEXT_INREG:");
    LogicalRightShift |= Inst[0] == "G_LSHR";
    ShiftLeft |= Inst[0] == "G_SHL";
    merge |= Inst[0] == "G_MERGE_VALUES";
    extract |= Inst[0] == "G_UBFX" || Inst[0] == "G_SBFX";
    if (!collect(arr(Inst[2])))
      return false;
  }
  for (auto &Pair : array(Dag, "outputs"))
    if (!collect(arr(Pair)))
      return false;
  // The target program keeps every ANYEXT coin. Its high mask only
  // appears after unfolding the choice semantics in Lean.
  for (const auto &Item : Target) {
    const auto &MI = arr(Item);
    if (MI[3] != "G_ANYEXT")
      continue;
    unsigned W = integer(MI[1]), Src = integer(arr(arr(MI[4])[0])[1]);
    if (Src < W)
      masks.emplace(W, toString(APInt::getHighBitsSet(W, W - Src), 16, false));
  }
  // Simplification can push a final truncation through an AND, changing
  // the width of a constant mask before bit extensionality.
  if (merge) {
    auto Original = masks;
    for (const auto &Node : array(Dag, "nodes")) {
      if (arr(Node)[0] != "G_TRUNC" && arr(Node)[0] != "G_UNMERGE_VALUES")
        continue;
      unsigned W = integer(arr(arr(Node)[1])[0]);
      for (const auto &[Width, Bits] : Original)
        if (W < Width)
          masks.emplace(W,
                        toString(APInt(Width, Bits, 16).trunc(W), 16, false));
    }
  }
  // Signed comparisons survive sign extension. Push truncation through the
  // selected value and subtraction to discard arbitrary high bits.
  if (SignedMinMax && SignExtend)
    S << R"(  all_goals try
    simp (disch := decide) [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add,
      BitVec.setWidth_add, BitVec.setWidth_not, BitVec.setWidth_setWidth_of_le,
      apply_ite (BitVec.setWidth _), BitVec.slt, BitVec.toInt_signExtend_of_le, MaskedCasts.lowSigned]
    done
)";
  if (UnsignedLess && !Bitwise)
    S << R"(  all_goals try
    split <;> simp_all [BitVec.ult, BitVec.toNat_setWidth, BitVec.reduceToNat] <;> omega
    done
)";
  if (UnsignedMin && !Bitwise)
    S << R"(  all_goals try
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_setWidth, BitVec.reduceToNat]
    intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.reduceToNat]
    omega
    done
)";
  if (ArithmeticShift && SignExtend)
    S << "  all_goals try simp (disch := decide) only "
         "[MaskedCasts.narrowAShr]\n";
  if (ShiftLeft && ArithmeticShift && !merge && !extract && !Bitwise)
    S << R"(  all_goals try
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend,
      BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft, hi]
    grind
    done
)";
  if (!merge && !extract) {
    if (!Reverse && (!Bitwise || masks.empty()))
      return false;
    // Preserve the scalar proofs before splitting a remaining mask equality.
    S << "  all_goals try\n    " << ScalarProof << "\n    done\n";
  }
  if (Population || Trailing) {
    // Normalize low masks and sentinel bits before comparing the counts.
    // A truncation can be narrower than the wide operand's bit count.
    S << R"(  all_goals try
    apply BitVec.eq_of_toNat_eq
    simp (disch := decide) only [← BitVec.ctz_eq_reverse_clz, BitVec.toNat_setWidth,
      Count.masked, Count.trailingSentinel, BitVec.toNat_cpop_setWidth_eq_of_le)";
    for (const auto &[Width, Bits] : masks) {
      APInt Mask(Width, Bits, 16);
      if (Trailing && Mask.isPowerOf2())
        S << ",\n      show 0x" << Bits << "#" << Width << " = BitVec.twoPow "
          << Width << " " << Mask.logBase2() << " by decide";
      else if (Population && Mask.isMask())
        S << ",\n      show 0x" << Bits << "#" << Width << " = (BitVec.allOnes "
          << Mask.popcount() << ").setWidth " << Width << " by decide";
    }
    S << R"(]
    all_goals
      symm
      apply Nat.mod_eq_of_lt
      first | exact BitVec.isLt _ | exact Nat.lt_of_le_of_lt (BitVec.toNat_cpop_le _) (by decide)
    done
)";
  }
  if (UnsignedMin && Bitwise) {
    // A low mask is reduction modulo a power of two. Keep both orders
    // of the unsigned comparison so Lean can check the boundary case.
    S << R"(  all_goals try
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, apply_ite BitVec.toNat, BitVec.ult, BitVec.reduceToNat]
    simp only [decide_eq_true_eq, Nat.and_two_pow_sub_one_eq_mod)";
    std::set<uint64_t> Seen;
    for (auto &[Width, Bits] : masks) {
      APInt Mask(Width, Bits, 16);
      if (Mask.isMask() && Seen.insert(Mask.getZExtValue()).second)
        S << ", show " << Mask.getZExtValue() << " = 2^" << Mask.popcount()
          << " - 1 by decide";
    }
    S << "]\n    split <;> (try split) <;> omega\n    done\n";
  }
  if (extract)
    S << "  all_goals simp [bitField]\n";
  // Compare widened additions at a common width before inspecting bits.
  if (llvm::any_of(array(Dag, "nodes"),
                   [](const V &Node) { return arr(Node)[0] == "G_ADD"; }))
    S << "  all_goals try simp (disch := decide) only [← "
         "BitVec.setWidth_add]\n";
  S << R"(  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp )";
  if (Reverse)
    S << "(disch := decide) only [getLsbD_swapBytes, BitVec.getLsbD_reverse, "
         "BitVec.getMsbD_eq_getLsbD, ";
  else
    S << "only [";
  std::set<unsigned> splits;
  for (auto &[w, bits] : masks) {
    APInt m(w, bits, 16);
    unsigned start, len;
    if (!m.isShiftedMask(start, len))
      continue;
    auto end = start + len;
    splits.insert(start);
    splits.insert(end);
    S << "show (0x" << bits << "#" << w << ") = (";
    if (start)
      S << "~~~((BitVec.allOnes " << start << ").setWidth " << end << ")";
    else
      S << "BitVec.allOnes " << end;
    S << ").setWidth " << w << " by decide,\n      ";
  }
  if (extract || ArithmeticShift || SignExtend)
    S << "BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, "
         "BitVec.msb_eq_getLsbD_last, ";
  S << R"(BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_not, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
      BitVec.getLsbD_xor, BitVec.getLsbD_zero, hi,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]
)";
  if (!merge || extract || Reverse) {
    S << "    grind\n";
    return true;
  }
  // A merge with more than two parts can cross several lane boundaries.
  // Normalize the nested offsets before reasoning about the bit index.
  bool MultiPart = llvm::any_of(array(Dag, "nodes"), [](const V &Node) {
    return arr(Node)[0] == "G_MERGE_VALUES" && arr(arr(Node)[2]).size() > 2;
  });
  if (MultiPart ||
      (hasPackedOutputs(Dag) && referencedInputs(Dag).size() > 4)) {
    S << R"(    try simp only [Nat.sub_sub, Nat.reduceAdd, decide_true, Bool.true_and]
    grind (branches := 128)
)";
    return true;
  }
  if (ShiftLeft || LogicalRightShift || ArithmeticShift || SignExtend)
    S << "    try grind\n  all_goals\n";
  S << R"(    by_cases low : i < 32
    · simp [hi, low, show ¬32 ≤ i by omega, show 32+i < 64 by omega, show ¬32+i < 32 by omega)";
  for (auto k : splits)
    if (k > 32)
      S << ", show i < " << k << " by omega";
  S << R"(]
    · first | exact False.elim (low hi) | simp [hi, low, show 32 ≤ i by omega, show i - 32 < 32 by omega,
        show i - 32 < 64 by omega, show 32 + (i-32) = i by omega)";
  for (auto k : splits)
    if (k > 0 && k < 32)
      S << ", show ¬i < " << k << " by omega, show (i-32 < " << k << ") ↔ (i < "
        << 32 + k << ") by omega";
  S << "]\n";
  return true;
}
// Normalize powers of two only when the source execution conditions
// establish the shift bound. Lean checks the literal and every side condition.
static void divisionProof(raw_ostream &S, const O &Dag) {
  std::set<std::string> Powers;
  for (auto &Node : array(Dag, "nodes")) {
    auto &N = arr(Node);
    if (N[0] != "G_SHL" && N[0] != "G_LSHR")
      continue;
    auto &Base = arr(arr(N[2])[0]);
    if (Base[0] != "lit")
      continue;
    APInt P(integer(Base[1]), *Base[2].getAsString(), 16);
    if (P.isPowerOf2())
      Powers.insert(std::to_string(P.logBase2()) + " 0x" +
                    Base[2].getAsString()->str() + "#" +
                    std::to_string(P.getBitWidth()) + " (by rfl)");
  }
  S << "divisionCases\n";
  if (!Powers.empty()) {
    S << R"(  all_goals try
    simp only [← ne_eq] at *
    refine power_mask _ _ _ (by assumption) (by rfl) ?_
    first
)";
    for (auto &P : Powers)
      S << "    | (rw [power_left " << P << "]\n"
        << "       try rw [BitVec.setWidth_shiftLeft_of_le (by decide)]\n"
        << "       exact ⟨_, rfl⟩)\n"
        << "    | exact ⟨_, power_right " << P << " _ (by assumption)⟩\n";
    S << "  all_goals try\n    simp only [← ne_eq";
    for (auto &P : Powers)
      S << ", power_shift " << P;
    S << "] at *\n    try simp (disch := assumption) only [";
    llvm::interleaveComma(Powers, S, [&](auto &P) {
      S << "power_div " << P << ", power_exact " << P;
    });
    S << R"(] at *
    simp +ground only [BitVec.toNat_add, BitVec.toNat_ofNat] at *
    all_goals first | omega | (congr 1 <;> omega) | (congr 2 <;> omega) | grind
    done
)";
  }
  S << "  all_goals divisionFold\n";
}
bool isModularSum(const A &Nodes) {
  return !Nodes.empty() && llvm::all_of(Nodes, [](const V &Node) {
    return arr(Node)[0] == "G_ADD";
  });
}
// Literal indices lower to closed comparisons and a poison sentinel.
// Lean reduces the selectors without case splitting on the lane values.
bool isConstantSelection(const A &Nodes) {
  auto IsExtension = [](const V &Op) {
    return Op == "G_SEXT" || Op == "G_ZEXT";
  };
  bool HasSelect = false;
  for (const auto &Node : Nodes) {
    const auto &N = arr(Node);
    const auto &Args = arr(N[2]);
    if (N[0] == "G_SELECT") {
      const auto &Cond = arr(Args[0]);
      if (Cond[0] != "n")
        return false;
      const auto &Op = arr(Nodes[integer(Cond[1])])[0];
      if (Op != "G_ICMP:eq" && Op != "G_ICMP:ult")
        return false;
      HasSelect = true;
      continue;
    }
    if (IsExtension(N[0]) && arr(Args[0])[0] == "lit")
      continue;
    if (N[0] != "G_ICMP:eq" && N[0] != "G_ICMP:ult" && N[0] != "G_SHL")
      return false;
    const auto &Left = arr(Args[0]);
    if (arr(Args[1])[0] != "lit" ||
        (Left[0] != "lit" &&
         (Left[0] != "n" || !IsExtension(arr(Nodes[integer(Left[1])])[0]))))
      return false;
  }
  return HasSelect;
}
// Keep every declared input in the entry relation and witness. Only inputs
// reached from the canonical roots need a poison split in the value proof.
std::set<unsigned> referencedInputs(const O &Dag) {
  std::set<unsigned> IDs;
  auto Collect = [&](const A &Refs) {
    for (auto &Ref : Refs)
      if (arr(Ref)[0] == "in")
        IDs.insert(integer(arr(Ref)[1]));
  };
  for (auto &Node : array(Dag, "nodes"))
    Collect(arr(arr(Node)[2]));
  for (auto &Pair : array(Dag, "outputs"))
    Collect(arr(Pair));
  return IDs;
}
void emitRewrite(raw_ostream &S, const O &Dag, bool GFX1100) {
  S << "def rewrite : Rule := " << (GFX1100 ? "gfx1100%" : "gmirProgram%")
    << " r#\"" << V(O(Dag)) << "\"#\n";
}
// Legalization may build a packed mask and then extract a lane. Prove
// the masks at the lane width even when no such literal occurs in the DAG.
void emitSignBits(raw_ostream &S) {
  S << R"(  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_intMin,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last,
)";
  for (unsigned Width : {16u, 32u, 64u}) {
    uint64_t Mask = uint64_t(1) << (Width - 1);
    S << "      show " << Mask - 1 << "#" << Width << " = ~~~(BitVec.intMin "
      << Width << ") by decide, show " << Mask << "#" << Width
      << " = BitVec.intMin " << Width << " by decide,\n";
  }
  S << "      hi, BitVec.reduceToNat]\n    grind\n";
}
bool hasPackedOutputs(const O &Dag) {
  const auto &Nodes = array(Dag, "nodes");
  return llvm::all_of(array(Dag, "outputs"), [&](const V &Pair) {
    const auto &Src = arr(arr(Pair)[0]);
    return Src[0] == "n" && arr(Nodes[integer(Src[1])])[0] == "G_MERGE_VALUES";
  });
}
void emitValid(raw_ostream &S, const O &Dag, unsigned CoinCount,
               const A *FreezeInputs) {
  bool Coins = CoinCount != 0;
  auto &Inputs = array(Dag, "inputs");
  bool Saturating = false, Modular = false, Division = false;
  bool Population = false, Unmerge = false, MultiplyOverflow = false;
  bool FPCompare = false;
  bool SplitWord = false, Carry = false, Compare = false, BooleanXor = false;
  std::set<unsigned> RotateWidths;
  bool SignedMinMax = false, UnsignedMinMax = false, BitOps = false,
       TrailingPoison = false;
  bool Intrinsic = false, Orc = false, Scale = false, Split = false;
  bool Sign = false, CopySign = false, ClassTest = false, ToInt = false,
       FromInt = false, Normal = false, UnsignedField = false;
  for (auto &Node : array(Dag, "nodes")) {
    auto &Op = arr(Node)[0];
    Compare |= Op.getAsString()->starts_with("G_ICMP:");
    FPCompare |= Op.getAsString()->starts_with("G_FCMP:");
    BooleanXor |= Op == "G_XOR" && integer(arr(arr(Node)[1])[0]) == 1;
    Orc |= Op == "G_ORC_B";
    Population |= Op == "G_CTPOP";
    MultiplyOverflow |= Op == "G_SMULO" || Op == "G_UMULO";
    Unmerge |= Op == "G_UNMERGE_VALUES";
    Carry |= Op == "G_UADDE" || Op == "G_USUBE";
    SplitWord |=
        Op == "G_SELECT" || Op.getAsString()->starts_with("G_SEXT_INREG:");
    TrailingPoison |= Coins && Op == "G_CTTZ_ZERO_POISON";
    BitOps |= !countKind(*Op.getAsString()).empty() || Op == "G_BITREVERSE" ||
              Op == "G_BSWAP";
    Split |= Op.getAsString()->starts_with(FrexpPrefix);
    Scale |= Op == "G_FFREXP" || Op == "G_FLDEXP" || Split;
    Intrinsic |= Op.getAsString()->starts_with("G_INTRINSIC:");
    FromInt |= Op == "G_SITOFP" || Op == "G_UITOFP";
    ToInt |= Op == "G_FPTOSI" || Op == "G_FPTOUI";
    Sign |= Op == "G_FNEG" || Op == "G_FABS";
    CopySign |= Op == "G_FCOPYSIGN";
    ClassTest |= Op == "G_IS_FPCLASS:1020";
    Normal |= Op == "G_IS_FPCLASS:256";
    UnsignedField |= Op == "G_UBFX";
    SignedMinMax |= Op == "G_SMIN" || Op == "G_SMAX";
    UnsignedMinMax |= Op == "G_UMIN" || Op == "G_UMAX";
    Division |=
        isDivision(*Op.getAsString()) || Op == "G_UDIVREM" || Op == "G_SDIVREM";
    Saturating |= Op == "G_SSHLSAT" || Op == "G_USHLSAT";
    if (Op == "G_ROTL" || Op == "G_ROTR" || Op == "G_FSHL" || Op == "G_FSHR") {
      Modular = true;
      unsigned W = integer(arr(arr(Node)[1])[0]);
      if (W > 1 && isPowerOf2_32(W))
        RotateWidths.insert(W);
    }
  }
  bool Repack = Unmerge && llvm::any_of(array(Dag, "nodes"), [](const V &Node) {
                  return arr(Node)[0] == "G_MERGE_VALUES";
                });
  if (Repack)
    S << R"(theorem repack {m n : Nat} (x : BitVec n) (h : n = m + m) :
    (x.setWidth m).setWidth n ||| (((x >>> m).setWidth m).setWidth n <<< m) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, hi]
  grind
)";
  if (Division || (Compare && BooleanXor))
    S << "open GMIR.DivisionFolds\n";
  bool WideSigned = Coins && SignedMinMax && Inputs.size() > 4;
  if (WideSigned)
    S << "set_option maxRecDepth 8192 in\n";
  if (FreezeInputs) {
    S << R"(theorem verified : rewrite.ValidWithTracks (newRegs ins)
    (tracks target (initSym (newRegs ins) [])) := by
  intro e he hg ht o ho
)";
    // The instruction stream determines the track and register slot.
    // Definitional equality checks both against the projected operand.
    for (auto [Index, Site] : llvm::enumerate(*FreezeInputs)) {
      unsigned Coin = integer(arr(Site)[0]), Source = integer(arr(Site)[1]);
      S << "  have hf" << Index << " : Refines (e.read " << Inputs[Coin] << " "
        << Source << ") (e.read " << Inputs[Coin] << " " << Coin << ") :=\n"
        << "    ht ⟨" << Inputs[Coin] << ", _, .input " << Source
        << "⟩ (List.mem_of_getElem? (i := " << Index << ") rfl) " << Coin
        << " rfl\n";
    }
    S << "  clear ht\n";
  } else {
    S << "theorem verified : rewrite.Valid := by\n  intro e he hg o ho\n";
  }
  S << R"(  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl)";
  for (unsigned K = 1; K < array(Dag, "outputs").size(); K++)
    S << " | rfl";
  const auto &Guard = array(Dag, "guard");
  if (Repack && llvm::is_contained(array(Dag, "inputs"), V(128)))
    S << R"(
  all_goals try
    first
    | exact bufferMask e (.input _) (.input _)
    | exact bufferIndexMask e (.input _) (.input _)
)";
  if (Guard[0] == "knownbits")
    S << R"(
  all_goals try
    first
    | exact knownAnd e _ _ _ _ _ _ (he _ _) hg (by decide) (by decide)
    | exact knownAndLeft e _ _ _ _ _ _ (he _ _) hg (by decide) (by decide)
)";
  if (Orc && Guard[0] == "knownbits")
    S << R"(  all_goals try
    exact Transfer.orcMask e _ _ _ _ _ _ (he _ _) hg (by decide)
)";
  if (Guard[0] == "sdivfits" || Guard[0] == "udivfits") {
    // Let unification check the operand order, narrowing, result slots and
    // extension against the library theorem for each observation.
    S << "\n  all_goals try\n    first\n";
    if (Guard[0] == "udivfits" && integer(Guard[1]) == 64 &&
        integer(Guard[4]) == 32)
      S << "    | exact unsignedHalves e " << Guard[2] << " " << Guard[3]
        << " _ _ _ hg\n";
    S << "    | exact narrowDiv e " << Guard[1] << " " << Guard[4] << " "
      << Guard[2] << " " << Guard[3]
      << (Guard[0] == "sdivfits" ? " true" : " false")
      << " _ _ _ (by decide) hg\n";
  }
  // Reassemble the complete word before expanding its producers. This
  // keeps a shared condition intact and avoids splitting on carry inputs.
  if ((Repack && SplitWord) || Carry || (Coins && SplitWord)) {
    S << "\n  all_goals try\n";
    if (Coins)
      S << R"(    simp only [rewrite, Guard.holds, Bool.and_eq_true] at hg
    repeat' obtain ⟨hcoin, hg⟩ := hg
)";
    S << R"(    simp only [rewrite, Expr.eval, Pieces.eval_more, Pieces.eval_last]
    simp (disch := first | assumption | decide) only [joinSign, joinSelect, Op.eval, selectBit,
      testLowBit, narrowFlag, narrowMaskedFlag, narrowXorFlag, narrowResizeFlag, narrowCoinFlag,
      narrowSelectFlag, Nat.reduceAdd]
    exact Refines.refl _
)";
  }
  // Discharge dropped address and offset checks compositionally. Keep
  // Op.eval folded for refineBin, and never strip a target-only check.
  if (llvm::any_of(array(Dag, "nodes"),
                   [](const V &Node) { return arr(Node)[0] == "within"; }))
    S << R"(
  all_goals try
    simp only [rewrite, Expr.eval, Pieces.eval]
    repeat' first
      | exact Refines.refl _
      | apply refineCheck
      | apply dropCheck
      | apply refineBin
    done
)";
  S << R"(
  all_goals simp only [rewrite, Guard.holds, Expr.eval, Pieces.eval, Op.eval)";
  if (Sign)
    S << ", FPBits.absNeg, FPBits.doubleNeg";
  // Keep the signed conditional intact until ShiftFolds.step can match.
  if (Saturating)
    S << ", -eq_self";
  S << "] at hg ⊢\n";
  if (Orc)
    S << R"(  all_goals try
    simp only [RISCV.orcTrunc]
    exact Refines.refl _
)";
  if (Intrinsic)
    S << R"(  all_goals try
    first
    | exact Refines.refl _
    | exact fullBitField _ _
    | exact zeroMaskedField _ _ _ _ (by intro v hv; cases hv; decide)
)";
  // The mask may itself be a constant expression. Let the kernel
  // check its value against the width of the extracted field.
  if (UnsignedField)
    S << R"(  all_goals try
    first
    | exact refineEq (lowField _ _ _ (by decide))
    | exact refineEq (Eq.symm (lowField _ _ _ (by decide)))
)";
  if (Normal)
    S << "  all_goals try exact FPBits.normalBits _ _\n";
  if (FromInt)
    S << R"(  all_goals try
    simp (disch := decide) only [convertExtended, convertZeroExtended]
    exact Refines.refl _
)";
  if (ToInt)
    S << "  all_goals try exact FPBits.narrowHalf _ _\n";
  // Planned choices have a definedness guard on the extra inputs.
  // Split only on the reads of the current output, as for unguarded DAGs.
  if (!Coins && Guard[0] == "and" && Inputs.size() > 4)
    S << R"(  all_goals try
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    repeat' obtain ⟨hz, hg⟩ := hg
    first
    | exact (xorZero _ _ _ (he _ _) (by assumption)).1
    | exact (xorZero _ _ _ (he _ _) (by assumption)).2
)";
  if (!Coins && Guard[0] != "true" && Inputs.size() <= 4) {
    for (unsigned I = 0; I < Inputs.size(); ++I)
      S << "  all_goals have hs" << I << " := he " << integer(Inputs[I]) << " "
        << I << "\n";
    S << "  all_goals ";
    for (unsigned I = 0; I < Inputs.size(); ++I)
      S << "cases h" << I << " : e.read " << integer(Inputs[I]) << " " << I
        << " <;> ";
    S << R"(simp [*, Facts.Contains, ValueFact.holds, ValueFact.test, resizeVal,
      band, bor, bxor, add, sub, strict, choose, shift, compareVal, requireBit,
      Count.eval, Refines] at *
  all_goals repeat' (split <;> try simp [Refines, strict, compareVal, choose])
  all_goals grind
)";
    return;
  }
  if (Saturating || Modular)
    S << R"(  all_goals
    try
      simp (disch := decide +kernel) only [↓ShiftFolds.step, ShiftFolds.chain,
        ShiftFolds.signedCap, ShiftFolds.selfFunnel, BitVec.reduceToNat,
        Nat.reduceLT, Nat.reduceAdd, Nat.reduceSub, ite_true, ite_false]
      exact Refines.refl _
)";
  if (isConstantSelection(array(Dag, "nodes"))) {
    S << "  all_goals first | exact Refines.refl _ | exact True.intro | "
         "simp [compareVal, choose, resizeVal, BitVec.ofBool, shift, "
         "Refines.refl, Refines]\n";
    return;
  }
  // Unchanged outputs can contain a select with poison alternatives.
  // Close them before reducing Refines to cases on individual bits.
  if (array(Dag, "outputs").size() > 1)
    S << "  all_goals try exact Refines.refl _\n";
  if (llvm::any_of(array(Dag, "nodes"),
                   [](const V &Node) { return arr(Node)[0] == "G_SADDO"; }))
    S << R"(  all_goals try
    simp (disch := decide +kernel) only [ScalarFolds.cancelSignedAdd]
    split <;> simp [resizeVal, Refines] <;> exact Refines.refl _
    done
)";
  // A source poison check can be discharged by proving the stronger
  // unguarded refinement. Never remove a target check.
  // A median may check the input directly where the source checks
  // an intermediate result. Preserve the source NaN conditions.
  if (ClassTest && !SignedMinMax)
    S << "  all_goals repeat apply dropCheck\n";
  auto Used = referencedInputs(Dag);
  if (Used.size() > 4 && array(Dag, "outputs").size() == 1 &&
      isModularSum(array(Dag, "nodes"))) {
    S << "  all_goals apply refineEq\n"
         "  all_goals simp only [addAssoc, addLeftComm, addComm]\n";
    return;
  }
  // Simplify constant lane selectors before enumerating poison cases.
  // The plan still checks every input and every target choice.
  if (Coins && Compare && SplitWord && Used.size() > 4)
    S << "  all_goals try simp [compareVal, choose, resizeVal, "
         "BitVec.ofBool]\n";
  if ((Used.size() > 4 || FPCompare) && !Division) {
    // After splitting on output membership, case-split only reads still
    // present in that goal. A missing pattern leaves the goal untouched.
    bool Packed = hasPackedOutputs(Dag);
    // planRule places all target choices after the ordinary live-ins.
    // Their definedness guard rules out poison before the next split.
    unsigned FirstCoin = Inputs.size() - CoinCount;
    for (unsigned I : Used) {
      S << "  all_goals try\n    conv => pattern e.read " << integer(Inputs[I])
        << " " << I << "\n    cases h" << I << " : e.read "
        << integer(Inputs[I]) << " " << I << "\n";
      // For a strict source merge, close poison immediately. A target-only
      // input may affect the result, so keep both branches in that case.
      if (I >= FirstCoin)
        S << "    case poison => simp [h" << I << "] at hg\n";
      else if (Packed)
        S << R"(    case poison =>
      try simp [Refines, strict, resizeVal, bor, shift, band, extractBits]
)";
    }
    // Keep the relation and its reverse together until fpFold can
    // split on the four IEEE outcomes, including unordered.
    if (FPCompare)
      S << "  all_goals try (fpFold; done)\n";
    S << "  all_goals ";
  } else {
    S << "  all_goals ";
    for (unsigned I : Used)
      S << "cases h" << I << " : e.read " << integer(Inputs[I]) << " " << I
        << " <;> ";
  }
  if (Division) {
    divisionProof(S, Dag);
    return;
  }
  // Simplify the widened operations and their truncations together,
  // before expanding the arithmetic into individual bit obligations.
  if (WideSigned)
    S << R"(try
    simp (disch := decide) [*, Refines, strict, add, sub, band, bor, resizeVal, shift,
      BitVec.sub_eq_add_neg, BitVec.setWidth_neg_of_le, BitVec.setWidth_add,
      BitVec.setWidth_setWidth_of_le, apply_ite (BitVec.setWidth _),
      BitVec.slt, BitVec.toInt_signExtend_of_le, MaskedCasts.lowSigned,
      MaskedCasts.narrowAShr, MaskedCasts.logical]
    done
  all_goals )";
  // Lift poison through a comparison before unfolding the matches in
  // compareVal and strict. The same lemmas handle division guards.
  if (Compare && BooleanXor)
    S << R"(try
    simp only [*, Carry.zero, Overflow.eval, uaddo] <;> divisionCases
    all_goals divisionFold
    done
  all_goals )";
  S << (CopySign || Scale || MultiplyOverflow ? "simp (disch := decide +kernel)"
                                              : "simp");
  S << (TrailingPoison ? " [*, refines_iff, " : " [*, Refines, ");
  if (MultiplyOverflow)
    S << "smulOverflow_two, umulOverflow_two, BitVec.mul_two, ";
  if (ClassTest && SignedMinMax)
    S << "FPBits.classify, ";
  if (Split)
    S << "AMDGCN.splitExponent, ";
  if (Scale)
    S << "FloatingFold.sextExponent, FloatingFold.truncExponent, "
         "-BitVec.toInt_setWidth, FloatingFold.ldexpNarrow, "
         "BitVec.toInt_signExtend_of_le, ";
  if (Sign)
    S << "FPBits.signOp, ";
  if (BitOps)
    S << "Count.eval, reverseVal, BitVec.ctz_eq_reverse_clz, "
         "BitVec.reverse_reverse_eq, BitVec.cpop_reverse, ";
  // Keep the low byte of a trailing-zero mask intact for the pair lemma.
  if (Population && Unmerge)
    S << "-BitVec.setWidth_and, ";
  // Reassociating the ANDs first would hide the two masked operands.
  if (CopySign)
    S << "FPBits.copySign, Flags.maskedDisjoint, ";
  else
    S << "BitVec.and_assoc, ";
  S << R"(strict, add, sub, band, bor, bxor, resizeVal, shift, choose,
    extractBits, insertBits, requireBit, compareVal, Carry.zero, Overflow.eval, uaddo,
    uaddOverflow_zero, saddOverflow_zero, smulOverflow_zero, saddOverflow_comm,
    BitVec.ofBool, BitVec.sub_eq_add_neg, BitVec.add_assoc] at hg ⊢
)";
  if (FreezeInputs)
    S << R"(  all_goals simp_all [Refines]
  all_goals try simp (disch := decide) [BitVec.setWidth_setWidth_of_le]
)";
  // A slice can expose the one-bit condition as a direct input even
  // when the function computes it by truncating a register.
  if (SplitWord && (BooleanXor || FreezeInputs))
    S << R"(  all_goals try
    generalize BitVec.setWidth 1 _ = b
    rcases BitVec.eq_zero_or_eq_one b with rfl | rfl <;> simp
    done
  all_goals try
    rename_i b
    rcases BitVec.eq_zero_or_eq_one b with rfl | rfl <;> simp
    done
)";
  // Normalize swapped equality tests before grind expands their operands.
  if (Compare)
    S << "  all_goals try simp only [eq_comm] <;> done\n";
  // A complemented branch guard can reverse both order and strictness.
  if (Compare && BooleanXor)
    S << R"(  all_goals try
    simp [BitVec.slt, BitVec.sle, BitVec.ult, BitVec.ule]
    all_goals grind
    done
)";
  if (ClassTest && SignedMinMax)
    S << "  all_goals try simp [BitVec.slt] <;> grind [BitVec.toInt_inj]\n";
  if (Population && Unmerge)
    S << R"(  all_goals try simp (disch := decide) only [Count.pairedShift, Count.paired,
    Count.merged, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq,
    Count.trailingMask, ← BitVec.ctz_eq_reverse_clz]
)";
  // Split the zero-poison branch before normalizing a widened count.
  if (TrailingPoison)
    S << "  all_goals try split <;> simp [*]\n";
  // Expose both true and false unsigned comparisons in nested clamps.
  if (UnsignedMinMax)
    S << R"(  all_goals try simp only [BitVec.ult, BitVec.ule, BitVec.reduceToNat, decide_eq_true_eq, decide_eq_false_iff_not]
)";
  if (Repack)
    S << "  all_goals try simp (disch := decide) only [repack]\n";
  if (Saturating)
    S << R"(  all_goals try simp (disch := decide +kernel) only [ShiftFolds.unsignedOr,
    ShiftFolds.unsignedMax, BitVec.or_allOnes]
)";
  if (Modular)
    S << R"(  all_goals try simp [rotate, funnel, BitVec.rotateLeft_def,
    BitVec.rotateRight_def, BitVec.or_comm]
)";
  // A legalized rotate masks both shift amounts, including the negated
  // count. Expose the remainder before splitting on the shift bounds.
  for (unsigned W : RotateWidths)
    S << "  all_goals try simp only [show ∀ n : Nat, n &&& " << W - 1
      << " = n % " << W << " from fun n => Nat.and_two_pow_sub_one_eq_mod n "
      << Log2_32(W) << ", ite_eq_left (Nat.mod_lt _ (by decide : 0 < " << W
      << "))]\n";
  if (llvm::any_of(array(Dag, "nodes"),
                   [](const V &Node) { return arr(Node)[0] == "require"; }))
    S << R"(  all_goals try
    simp only [BitVec.ult_iff_toNat_lt, BitVec.reduceToNat] at *
    repeat' (split at * <;> simp_all [Refines] <;> try omega)
    all_goals grind
    done
)";
  if (CopySign)
    emitSignBits(S);
  else if (!emitWordProof(S, Dag))
    S << "  all_goals " << ScalarProof << "\n";
}
// Check the actual instructions emitted for each context read, including
// the input register and temporary freshness, in both proof directions.
unsigned emitExpansions(raw_ostream &S, const O &Binding, const A &Programs) {
  const auto *X = Binding.getObject("workitemX");
  if (!X && !Binding.get("ldsSize"))
    return 0;
  unsigned Count = 0;
  for (const auto &P : Programs) {
    const auto &Code = array(obj(P), "insts");
    for (unsigned I = 1; I < Code.size(); ++I) {
      const auto &Prev = arr(Code[I - 1]), &Inst = arr(Code[I]);
      if (Prev[0] != Inst[0] || Inst[3] != (X ? "G_AND" : "COPY"))
        continue;
      auto Arg = X ? 1048576 + num(*X, "input") : num(Binding, "ldsSize");
      S << "theorem expansion" << Count++ << " : PureExpansion \"llvm.amdgcn."
        << (X ? "workitem.id.x" : "groupstaticsize") << "\" 32 " << Inst[2]
        << " [" << Prev[2] << "] "
        << (X ? "(fun s => AMDGPUGMIR.workitemX (s 32 "
              : "(fun _ => AMDGPUGMIR.groupStaticSize ")
        << Arg << (X ? ")) [" : ") [");
      emitInstruction(S, Prev);
      S << ",";
      emitInstruction(S, Inst);
      S << "] := AMDGPUGMIR." << (X ? "workitem_steps " : "group_steps ") << Arg
        << " " << Prev[2] << " " << Inst[2] << " (by decide)\n";
    }
  }
  require(Count, "missing intrinsic expansion");
  return Count;
}

// Each read carries its original lane and the identity of the freeze.
static void emitFrozenRule(raw_ostream &S, const O &Dag) {
  S << "open GMIR.Freeze\ndef outputs : List (Read × Read) := [";
  for (auto [I, Root] : llvm::enumerate(array(Dag, "outputs"))) {
    S << (I ? ", (" : "(");
    for (auto [Side, Item] : llvm::enumerate(arr(Root))) {
      const auto &Lane = arr(Item);
      S << (Side ? ", ⟨" : "⟨");
      if (Lane[0] == V(nullptr))
        S << "none";
      else
        S << "some " << Lane[0];
      S << ", " << Lane[1] << "⟩";
    }
    S << ")";
  }
  S << "]\ntheorem verified : ";
  unsigned Width = num(Dag, "freeze");
  if (const auto *Conflict = Dag.getArray("conflict")) {
    bool Split = Conflict->size() == 2;
    S << "¬ Valid " << Width << " outputs :=\n  "
      << (Split ? "splitChoice" : "wrongInput") << " outputs (by decide)";
    for (const auto &Slot : *Conflict)
      S << " (outputs.get ⟨" << Slot << ", by decide⟩)";
    S << " (by decide) (by decide) (by decide)" << (Split ? " (by decide)" : "")
      << "\n";
    return;
  }
  auto Low = Dag.getInteger("low");
  if (Low)
    S << "Projected " << Width << " " << *Low << " outputs :=\n  project "
      << *Low << " outputs ";
  else
    S << "Valid " << Width << " outputs :=\n  ";
  S << "(matchChoices outputs " << field(Dag, "choices") << " (by decide))\n";
}

// For a single NaN, the zero coin selects the number in every FPEnv.
// A counterexample must instead pin the witness and check all coins.
static unsigned emitNumberChoices(raw_ostream &S, const O &Binding,
                                  bool Refute) {
  auto *Choices = Binding.getArray("sourceNumberChoices");
  if (!Choices)
    return 0;
  for (auto [I, Choice] : llvm::enumerate(*Choices)) {
    const auto &Row = arr(Choice);
    auto &Input = arr(Row[1]);
    const auto *Op = Row[0] == "G_FMINNUM" ? ".minnum" : ".maxnum";
    const auto *Format = Input[2] == 32 ? ".single" : ".half";
    auto Bound = "0x" + arr(Row[2])[2].getAsString()->str();
    S << "theorem numberChoice" << I << " (env : FPEnv)";
    if (Refute)
      S << " (n : Nat) :\n    let m := (BitVec.ofNat " << Input[2]
        << " (nativeWitnessInputs[" << Input[1] << "]?.getD 0)).toNat\n";
    else
      S << " (m : Nat) (h : FPFormat" << Format << ".isNaN m = true) :\n";
    const auto *Coin = Refute ? " n" : " 0";
    S << "    extremeRun env " << Op << " " << Format << " m " << Bound << Coin
      << " = " << Bound << " ∧\n    extremeRun env " << Op << " " << Format
      << " " << Bound << " m" << Coin << " = " << Bound << " := by\n";
    if (Refute)
      S << "  exact (extremeRun_one (by decide) (by decide) n).2.1 "
           "(.inr rfl) (by decide)\n";
    else
      S << "  have hv : FPFormat" << Format << ".isNaN " << Bound
        << " = false := by decide\n  simp [extremeRun, FPExtreme.rule, h, "
           "hv]\n";
  }
  return Choices->size();
}

// Each lane has its own choices and reads exactly one independent input.
// A refutation projects the offending lane out of the full conjunction.
static void emitFPSelect(raw_ostream &OS, const A &Pairs, const A *Witness) {
  auto EmitLane = [&](const A &Lane) {
    if (Lane.size() == 1)
      OS << " (.maximum " << Lane[0] << "#32)";
    else
      OS << " (.select " << Lane[0] << "#32 " << Lane[1] << " " << Lane[2]
         << ")";
  };
  OS << "def proposition : Prop := ";
  for (auto [I, Pair] : llvm::enumerate(Pairs)) {
    if (I)
      OS << " ∧ ";
    OS << "FPSelect.Refines";
    for (const auto &Lane : arr(Pair))
      EmitLane(arr(Lane));
  }
  if (Witness) {
    require(Witness->size() == 5, "invalid binary32 witness");
    const auto &W = *Witness;
    unsigned Lane = integer(W[0]);
    require(Lane < Pairs.size(), "invalid binary32 lane");
    OS << "\ntheorem verified : ¬ proposition := by\n"
          "  intro h\n  unfold proposition at h\n  apply FPSelect.mismatch "
       << integer(W[1]) << "#32 " << integer(W[2]) << " _ h";
    for (unsigned I = 0; I < Lane; ++I)
      OS << ".2";
    if (Lane + 1 < Pairs.size())
      OS << ".1";
    OS << "\n  intro m\n  change (Value.val " << integer(W[3])
       << "#32 : Value 32) ≠ .val " << integer(W[4]) << "#32\n  decide\n";
    return;
  }
  OS << "\ntheorem verified : proposition := ";
  for (auto [I, Pair] : llvm::enumerate(Pairs)) {
    if (I)
      OS << ", ";
    if (I + 1 < Pairs.size())
      OS << "⟨";
    OS << (arr(Pair)[0] == arr(Pair)[1]
               ? "FPSelect.refl _"
               : "FPSelect.keep _ _ (by decide) (by decide)");
  }
  for (unsigned I = 1; I < Pairs.size(); ++I)
    OS << "⟩";
  OS << "\n";
}

std::string leanSource(const O &Binding, bool Refute, const A *Witness) {
  auto *Plan = Binding.getObject("slice");
  require(!Refute || !Plan, "local witnesses do not refute whole programs");
  if (Plan && Plan->getArray("segments"))
    return sequenceSource(Binding);
  auto &Dag = object(Plan ? *Plan : Binding, "dag");
  std::string source;
  raw_string_ostream s(source);
  bool GFX1100 =
      Binding.get("frexp") ||
      Binding.getString("target") == "amdgcn-amd-amdhsa gfx1100 ieee-preserve";
  if (GFX1100)
    s << "import AMDGCN\n";
  s << R"(import GMIR
import GMIR.Simulation
open GMIR
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
)";
  bool Closed = Dag.get("fixedDivision") || Dag.get("model");
  if (!Dag.get("freeze") && !Closed)
    emitRewrite(s, Dag, GFX1100);
  const auto *Layout = Binding.getObject("layout");
  unsigned Factor = Layout ? Layout->getInteger("scalable").value_or(0) : 0;
  if (Factor)
    s << "namespace Pointwise\n";
  unsigned Choices = 0;
  if (Dag.getString("model") == "storeInterleave") {
    if (Refute != storeMismatch(Dag).has_value())
      return {};
    emitInterleave(s, Dag);
  } else if (Dag.getString("model") == "registerBytes") {
    if (Refute != bool(Dag.get("witness")))
      return {};
    emitRegisterBytes(s, Dag);
  } else if (Dag.getString("model") == "fpSelect") {
    require(Refute == bool(Witness), "missing binary32 witness");
    emitFPSelect(s, array(Dag, "outputs"), Witness);
  } else if (Closed) {
    require(!Refute, "unexpected closed theorem refutation");
    auto Term = closedRewriteTerm(Dag);
    s << "def claim {p : Prop} (_ : p) : Prop := p\n"
      << "theorem verified : claim (" << Term << ") :=\n  " << Term << "\n";
  } else if (Dag.get("freeze")) {
    require(Refute == bool(Dag.get("conflict")), "wrong freeze claim");
    emitFrozenRule(s, Dag);
  } else if (!Refute) {
    if (auto *Resizes = Binding.getArray("frexpResizes"))
      for (const auto &Resize : *Resizes) {
        auto &Widths = arr(Resize);
        s << "theorem frexpChoice" << Choices++ << " (x m p : BitVec "
          << Widths[0] << ") (e : BitVec " << Widths[1]
          << ") : FloatingFold.frexpResult x m p (e.signExtend " << Widths[2]
          << ") = Prod.map id (BitVec.signExtend " << Widths[2]
          << ") (FloatingFold.frexpResult x m p e) :=\n"
             "  FloatingFold.frexpChoice (by decide) (by decide) x m p e\n";
      }
    if (auto Index = Binding.getInteger("registry")) {
      s << "theorem verified : rewrite.Valid := (checkedRules[" << *Index
        << "]'(by decide)).proof\n";
    } else if (auto Kind = Binding.getString("wordSym")) {
      require(*Kind == "eq-v1" || *Kind == "refine-v1" || *Kind == "guard-v1",
              "unexpected word proof");
      StringRef Lemma = *Kind == "eq-v1"       ? "check_sound"
                        : *Kind == "refine-v1" ? "checkRefine_sound"
                                               : "checkGuard_sound";
      s << "theorem verified : rewrite.Valid := WordSym." << Lemma
        << " rewrite (by decide)\n";
    } else {
      emitValid(s, Dag);
    }
  } else {
    // Search a bounded, deterministic set of assignments in Lean. The final
    // proof checks the concrete witness against the original unmodified rule.
    s << R"(def sample (xs : List Nat) : Assignment := Id.run do
  let a := Assignment.empty
)";
    const auto &Inputs = array(Dag, "inputs");
    bool Guarded = array(Dag, "guard")[0] != "true";
    for (unsigned I = 0; I < Inputs.size(); ++I) {
      auto W = integer(Inputs[I]);
      if (Guarded) {
        s << "  let x" << I << " := BitVec.ofNat " << W << " (xs[" << I
          << "]?.getD 0)\n"
          << "  let a := Assignment.bind a " << W << " " << I << " ⟨.val x" << I
          << ", ⟨~~~x" << I << ", x" << I << "⟩, by simp [Facts.Contains]⟩\n";
        continue;
      }
      s << "  let a := Assignment.bind a " << W << " " << I
        << " ⟨.val (BitVec.ofNat " << W << " (xs[" << I
        << "]?.getD 0)), ⟨0,0⟩, by simp [Facts.Contains]⟩\n";
    }
    s << "  return a\n";
    auto *Probes = Binding.getObject("conversionOperands");
    if (Probes) {
      // Inspect the original operands in Lean. A NaN conversion can produce
      // other payloads, so a mismatch in a dependent output is inconclusive.
      s << "def operands : Rule := " << (GFX1100 ? "gfx1100%" : "gmir%")
        << " r#\"" << V(O(*Probes)) << "\"#\n"
        << "def finiteOperands : List Nat := "
        << (Binding.get("finiteOperands") ? field(Binding, "finiteOperands")
                                          : V(A{}))
        << "\ndef groups : List (List Nat) := "
        << field(Binding, "conversionGroups") << R"(
def failsAt (a : Assignment) (i : Nat) : Bool := Id.run do
  let some (some x, y) := (rewrite.observations a)[i]? | return false
  let some group := groups[i]? | return false
  return some x != y && group.all fun j =>
    match operands.outputs[j]? with
    | none => false
    | some o => match o.src.eval a.env with
      | .poison => true
      | .val v =>
        if finiteOperands.contains j then decide (FPBits.magnitude v < FloatingFold.infinity o.width)
        else decide (FPBits.classBit v > 2)
def firstFailure (a : Assignment) : Nat :=
  (List.range rewrite.outputs.length).findIdx (failsAt a)
)";
    }
    // Standalone rewrites can lose definedness even when every bit-vector
    // input agrees. Preserve the facts on the poison value during replay.
    bool Standalone = Binding.getArray("inputs") && !Probes && !Inputs.empty();
    std::optional<unsigned> Poison;
    if (Witness) {
      require(Witness->size() == Inputs.size(), "wrong witness arity");
      s << "def nativeWitnessInputs : List Nat := [";
      for (auto [I, Value] : llvm::enumerate(*Witness)) {
        if (auto *Entry = Value.getAsArray()) {
          require(Standalone && !Poison && Entry->size() == 3 &&
                      (*Entry)[0] == "poison" && (*Entry)[2].getAsString(),
                  "invalid poison witness");
          // sample reconstructs exact facts from the one mask. The full
          // certificate comparison also checks the regenerated zero mask.
          auto Ones = *(*Entry)[2].getAsString();
          require(Ones.size() == (integer(Inputs[I]) + 3) / 4 &&
                      llvm::all_of(Ones, [](char C) { return isHexDigit(C); }),
                  "invalid witness mask");
          Poison = I;
          s << (I ? ",0x" : "0x") << Ones;
          continue;
        }
        auto Digits =
            Value.getAsString() ? Value.getAsString()->str() : bytes(Value);
        require(!Digits.empty() && Digits.size() <= 78 &&
                    llvm::all_of(Digits, [](char C) { return isDigit(C); }),
                "invalid witness input");
        s << (I ? "," : "") << Digits;
      }
      s << "]\n";
    } else {
      s << "def samples : List (List Nat) := [";
      bool First = true;
      // Include the least and greatest assignments allowed by the known bits.
      // The guard is still checked on every candidate, including combined
      // facts.
      bool Masks = false;
      if (Guarded) {
        std::map<unsigned, std::pair<std::string, std::string>> Bounds;
        auto *Rest = &array(Dag, "guard");
        while (Rest) {
          auto &Atom = (*Rest)[0] == "and" ? arr((*Rest)[1]) : *Rest;
          Masks |= Atom[0] == "masks";
          if (Atom[0] == "knownbits") {
            auto W = integer(Atom[1]);
            APInt Zero(W, *Atom[3].getAsString(), 16);
            Bounds[integer(Atom[2])] = {Atom[4].getAsString()->str(),
                                        toString(~Zero, 16, false)};
          }
          Rest = (*Rest)[0] == "and" ? &arr((*Rest)[2]) : nullptr;
        }
        if (!Bounds.empty()) {
          for (bool High : {false, true}) {
            s << (High ? ",[" : "[");
            for (unsigned I = 0; I < Inputs.size(); ++I) {
              auto It = Bounds.find(I);
              s << (I ? ",0x" : "0x")
                << (It == Bounds.end() ? "0"
                    : High             ? It->second.second
                                       : It->second.first);
            }
            s << "]";
          }
          First = false;
        }
      }
      SmallVector<uint64_t, 16> Samples = {1,
                                           0,
                                           2,
                                           255,
                                           256,
                                           65535,
                                           2147483647,
                                           4294967295,
                                           2147483648,
                                           16777216,
                                           8388608,
                                           65536,
                                           32768,
                                           128,
                                           0xffffffffffffffffULL,
                                           0x7fffffffffffffffULL};
      // A signalling NaN may be quieted even by an exact round trip.
      if (llvm::any_of(array(Dag, "nodes"), [](const V &Node) {
            return arr(Node)[0] == "G_FPEXT" || arr(Node)[0] == "G_FPTRUNC";
          }))
        Samples.append({0x7c01, 0x7f800001, 0x7ff0000000000001ULL});
      // Probe the first overflowing input for each constant unsigned shift.
      for (auto &Value : array(Dag, "nodes")) {
        auto &Node = arr(Value);
        if (Node[0] != "G_USHLSAT")
          continue;
        auto &Amount = arr(arr(Node[2])[1]);
        unsigned Width = integer(arr(Node[1])[0]), Shift;
        if (Amount[0] != "lit" ||
            Amount[2].getAsString()->getAsInteger(16, Shift) || !Shift ||
            Shift >= Width || Width - Shift >= 64)
          continue;
        uint64_t Input = uint64_t(1) << (Width - Shift);
        if (!llvm::is_contained(Samples, Input))
          Samples.push_back(Input);
      }
      // Clear one input at a time. This can satisfy a mask guard while
      // exposing overlap elsewhere, or make an expanded funnel shift poison.
      if (Masks || llvm::any_of(array(Dag, "nodes"), [](const V &Node) {
            return arr(Node)[0] == "G_FSHL" || arr(Node)[0] == "G_FSHR";
          })) {
        for (unsigned I : referencedInputs(Dag)) {
          if (!First)
            s << ",";
          First = false;
          s << "[";
          for (unsigned J = 0; J < Inputs.size(); ++J)
            s << (J ? "," : "") << (I == J ? 0 : 1);
          s << "]";
        }
      }
      for (uint64_t Sample : Samples) {
        for (unsigned I = 0; I <= Inputs.size(); I++) {
          if (!First)
            s << ",";
          First = false;
          s << "[";
          for (unsigned J = 0; J < Inputs.size(); J++) {
            if (J)
              s << ",";
            s << ((I == J || I == Inputs.size()) ? Sample : 0);
          }
          s << "]";
        }
      }
      s << "]\ndef nativeWitnessInputs : List Nat := (samples.find? fun xs "
           "=>\n";
      if (Guarded)
        s << "  rewrite.guard.holds (sample xs).env &&\n";
      if (Probes)
        s << "  firstFailure (sample xs) < rewrite.outputs.length).getD []\n";
      else
        s << R"(  (rewrite.observations (sample xs)).any fun (x,y) => x.isSome && x != y).getD []
)";
    }
    // A packed scalar operation can propagate poison from a different
    // input lane. Retain every lane (including poison) in the witness.
    bool Vector = Binding.getString("profile") == "amdgpu-fixed-vector/v1" ||
                  Binding.getString("profile") == "aarch64-fixed-vector/v1";
    if (Vector) {
      s << R"(def poisonLane (i : Nat) : Assignment := fun w j =>
  if i == j then Assignment.empty w j else sample [] w j
def witness : Assignment :=
  let i := (List.range rewrite.inputs.length).find? fun i =>
    (rewrite.observations (poisonLane i)).any fun (x,y) => x.isSome && x != y
  match i with
  | some j => poisonLane j
  | none => sample nativeWitnessInputs
def laneInputs := rewrite.inputs.zipIdx.map fun (w,i) => bitsOf (witness.env.read w i)
)";
    } else if (Standalone && (!Witness || Poison)) {
      s << R"(def poisonAt (xs : List Nat) (i : Nat) : Assignment := fun w j =>
  let b := sample xs w j
  if i == j then ⟨.poison, b.facts, ⟨b.sound.1, trivial⟩⟩ else b
)";
      if (Poison) {
        s << "def witness := poisonAt nativeWitnessInputs " << *Poison << "\n";
      } else {
        s << R"(def witness : Assignment := Id.run do
  if !nativeWitnessInputs.isEmpty then return sample nativeWitnessInputs
  for i in List.range rewrite.inputs.length do
    let a := poisonAt samples.head! i
    if rewrite.guard.holds a.env && (rewrite.observations a).any fun (x,y) => x.isSome && x != y then
      return a
  return sample []
)";
      }
      s << R"(def witnessInputs := rewrite.inputs.zipIdx.map fun (w,i) =>
  let b := witness w i
  match b.value with
  | .val x => Lean.toJson x.toNat
  | .poison => Lean.toJson ["poison", b.facts.zero.toHex, b.facts.one.toHex]
)";
    } else {
      s << "def witness := sample nativeWitnessInputs\n";
    }
    bool Many = array(Dag, "outputs").size() > 1;
    if (Probes)
      s << "def failingSlot := firstFailure witness\n";
    else if (Many)
      s << "def failingSlot := (rewrite.observations witness).findIdx fun "
           "(x,y) => x.isSome && x != y\n";
    // Reducing a large power of two in ldexp exceeds the elaborator's
    // recursion budget. Use the kernel's natural number evaluator directly.
    bool Scale = llvm::any_of(array(Dag, "nodes"), [](const V &Node) {
      return arr(Node)[0] == "G_FLDEXP";
    });
    s << "theorem verified : ¬rewrite.Valid :=\n  witness.refute rewrite "
      << (Many || Probes ? "failingSlot" : "0") << " (by decide) (by decide) "
      << (Scale ? "(by decide +kernel)" : "(by decide)") << R"(
#eval IO.println ("WITNESS " ++ (GMIR.witnessJson ()"
      << (Vector                               ? "laneInputs"
          : Standalone && (!Witness || Poison) ? "witnessInputs"
                                               : "nativeWitnessInputs")
      << R"(, rewrite.observations witness)).compress)
)";
    if (Binding.getArray("inputs"))
      s << "#eval IO.println (\"OUTPUT \" ++ toString "
        << (Many || Probes ? "failingSlot" : "(0 : Nat)") << ")\n";
  }
  if (Factor) {
    s << "end Pointwise\ndef proposition : Prop := rewrite.ScalableValid "
      << Factor << "\ntheorem verified : " << (Refute ? "¬" : "")
      << "proposition :=\n  ";
    if (Refute)
      s << "fun h => Pointwise.verified ((scalableValid_iff (by decide)).mp "
           "h)\n";
    else
      s << "(scalableValid_iff (by decide)).mpr Pointwise.verified\n";
  }
  auto *Insert = Binding.getObject("insert");
  if (Insert) {
    s << R"(def element := rewrite.outputs[0]'(by decide)
def indexOutput := rewrite.outputs[1]'(by decide)
def returned := Legalizer.insertReturns )"
      << num(*Insert, "factor") << " element indexOutput\n";
    if (Refute)
      s << R"(def lane := (bitsOf (indexOutput.src.eval witness.env)).getD 0
theorem programVerified : ¬ returned :=
  Legalizer.insertReturns_mismatch _ element indexOutput witness.env
    (fun w i => (witness w i).sound) 2 (by decide)
    (BitVec.ofNat indexOutput.width lane) (by decide) (by decide) (by decide)
    (by
      have bad : (element.src.eval witness.env != .poison &&
        element.src.eval witness.env != element.dst.eval witness.env) = true := by decide
      cases hs : element.src.eval witness.env <;>
        cases ht : element.dst.eval witness.env <;> simp_all [Refines])
#eval IO.println ("LANE " ++ toString lane)
)";
    else
      s << R"(theorem programVerified : returned :=
  Legalizer.insertReturns_of_valid _ element indexOutput rewrite.inputs verified
)";
  }
  auto *Programs = Binding.getArray("programs");
  if (Programs)
    linkProgram(s, *Programs, array(Dag, "inputs"), Refute, Plan,
                Binding.getObject("reverseDag"), Binding.getObject("wave"));
  unsigned Numbers = emitNumberChoices(s, Binding, Refute);
  unsigned Expansions = Programs ? emitExpansions(s, Binding, *Programs) : 0;
  s << "open Lean\nrun_cmd do\n  for theoremName in [``verified";
  if (Binding.getString("frexp") == "source-specialization")
    s << ", ``AMDGCN.frexpSpecialize";
  for (unsigned I = 0; I < Choices; ++I)
    s << ", ``frexpChoice" << I;
  for (unsigned I = 0; I < Numbers; ++I)
    s << ", ``numberChoice" << I;
  for (unsigned I = 0; I < Expansions; ++I)
    s << ", ``expansion" << I;
  if (Programs || Insert)
    s << ", ``programVerified";
  s << R"(] do
    for ax in (← collectAxioms theoremName) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
  IO.println "KERNEL_CHECKED"
)";
  return source;
}
} // namespace mir
