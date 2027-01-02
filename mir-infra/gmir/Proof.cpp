#include "Control.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringExtras.h"
namespace mir {
// An evaluation of wide words by rfl can take the complete time limit. Try it
// with a small limit first and with a large one after all other steps.
static constexpr StringLiteral ScalarProof =
    "first | (with_reducible rfl) | (within 20 rfl) | grind | "
    "((split <;> simp_all [Refines, choose]); done) | (within 400 rfl)";
// A mask of contiguous ones can be printed as two width changes. The
// expression is a hint only. Lean proves every concrete mask identity and
// checks extensional equality on both halves of a 64-bit merge.
bool emitWordProof(raw_ostream &S, const O &Dag, const A &Target,
                   bool DefinedEntry) {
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
  // "try" does not catch a resource limit of grind. Thus a bitwise operation
  // uses grind only in the last attempt, after the text without it failed.
  if (ShiftLeft || LogicalRightShift || ArithmeticShift || SignExtend ||
      (Bitwise && DefinedEntry))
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
// Op.reduces covers poison as well as defined values. Keep the existing
// modular sum proof for G_ADD. Lean checks the operands and their multiplicity.
StringRef reassociationOp(const O &Dag) {
  const auto &Nodes = array(Dag, "nodes"), &Outputs = array(Dag, "outputs");
  if (Nodes.empty() || Outputs.size() != 1 ||
      arr(Outputs.front())[0] == arr(Outputs.front())[1])
    return {};
  const auto &First = arr(Nodes.front());
  auto Op = *First[0].getAsString();
  if (!llvm::is_contained({"G_AND", "G_OR", "G_XOR", "G_MUL", "G_SMIN",
                           "G_SMAX", "G_UMIN", "G_UMAX"},
                          Op) ||
      !llvm::all_of(Nodes, [&](const V &Node) {
        return arr(Node)[0] == First[0] && arr(Node)[1] == First[1];
      }))
    return {};
  return Op;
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
// The inputs of the comparisons, also through other nodes.
static std::set<unsigned> comparedInputs(const O &Dag) {
  const auto &Nodes = array(Dag, "nodes");
  std::set<unsigned> Inputs, Seen;
  std::vector<unsigned> Work;
  auto Follow = [&](unsigned N) {
    for (const auto &Arg : arr(arr(Nodes[N])[2])) {
      const auto &Ref = arr(Arg);
      if (Ref[0] == "in")
        Inputs.insert(integer(Ref[1]));
      else if (Ref[0] == "n" && Seen.insert(integer(Ref[1])).second)
        Work.push_back(integer(Ref[1]));
    }
  };
  for (unsigned N = 0; N < Nodes.size(); ++N)
    if (arr(Nodes[N])[0].getAsString()->starts_with("G_ICMP:"))
      Follow(N);
  while (!Work.empty()) {
    unsigned N = Work.back();
    Work.pop_back();
    Follow(N);
  }
  return Inputs;
}
// Write the tests of the index over natural numbers. A split on a test of one
// side then decides the related tests of the other side with omega. If a goal
// has another form, "try" keeps it for the general proof.
static void emitLaneIndex(raw_ostream &S, const O &Dag) {
  S << "  all_goals try\n";
  for (unsigned I : comparedInputs(Dag)) {
    auto Read = "e.read " + std::to_string(integer(array(Dag, "inputs")[I])) +
                " " + std::to_string(I);
    S << "    cases h" << I << " : " << Read << "\n"
      << "    case poison => simp [Refines, strict, resizeVal, compareVal, "
         "choose, requireBit]\n";
  }
  S << R"(    simp only [resizeVal, strict, add, sub, Bool.false_eq_true, ite_false,
      LaneIndex.choose_ult, LaneIndex.choose_eq, LaneIndex.require_ult, BitVec.toNat_setWidth,
      BitVec.toNat_add, BitVec.toNat_mul, BitVec.reduceToNat, Nat.reducePow]
    repeat' first
    | exact True.intro
    | split <;> simp (disch := omega) only [ite_eq_left, ite_eq_right]
)";
}
// The operations that GMIR/WordArith.lean writes as linear arithmetic.
static bool isWordOperation(StringRef Op) {
  return Op.starts_with("G_ICMP:") ||
         llvm::is_contained({"G_MERGE_VALUES", "G_UNMERGE_VALUES",
                             "G_TRUNC",        "G_ZEXT",
                             "G_SEXT",         "G_LSHR",
                             "G_ASHR",         "G_SHL",
                             "G_AND",          "G_OR",
                             "G_XOR",          "G_ADD",
                             "G_SUB",          "G_SELECT",
                             "G_UADDO",        "G_USUBO",
                             "G_SADDO",        "G_SSUBO",
                             "G_UMULO",        "G_SMULO",
                             "require"},
                            Op);
}
// Each overflow flag has only one use: a comparison with zero that guards a
// result. This is the form of nuw and nsw.
static bool onlyGuards(const O &Dag) {
  const auto &Nodes = array(Dag, "nodes");
  auto IsResult = [](const V &Value, unsigned Node, unsigned Result) {
    const auto &Ref = arr(Value);
    return Ref[0] == "n" && integer(Ref[1]) == Node &&
           integer(Ref[2]) == Result;
  };
  // Test each use of a result as an operand. An output is never permitted.
  auto EachUse = [&](unsigned Node, unsigned Result, auto Permitted) {
    for (const auto &Output : array(Dag, "outputs"))
      for (const auto &Value : arr(Output))
        if (IsResult(Value, Node, Result))
          return false;
    bool Used = false;
    for (unsigned User = 0; User < Nodes.size(); ++User) {
      const auto &Args = arr(arr(Nodes[User])[2]);
      for (unsigned Slot = 0; Slot < Args.size(); ++Slot)
        if (IsResult(Args[Slot], Node, Result)) {
          Used = true;
          if (!Permitted(User, Slot))
            return false;
        }
    }
    return Used;
  };
  auto IsGuard = [&](unsigned User, unsigned Slot) {
    return Slot == 0 && arr(Nodes[User])[0] == "require";
  };
  auto IsTest = [&](unsigned User, unsigned Slot) {
    const auto &Args = arr(arr(Nodes[User])[2]);
    if (arr(Nodes[User])[0] != "G_ICMP:eq")
      return false;
    const auto &Zero = arr(Args[1 - Slot]);
    return Zero[0] == "lit" && Zero[2] == "0" && EachUse(User, 0, IsGuard);
  };
  for (unsigned I = 0; I < Nodes.size(); ++I)
    if (llvm::is_contained(
            {"G_UADDO", "G_USUBO", "G_SADDO", "G_SSUBO", "G_UMULO", "G_SMULO"},
            *arr(Nodes[I])[0].getAsString()) &&
        !EachUse(I, 1, IsTest))
      return false;
  return true;
}
// A selection between all ones and a count, as in appendScalar.
static bool hasScan(const A &Nodes) {
  return llvm::any_of(Nodes, [&](const V &Node) {
    const auto &Args = arr(arr(Node)[2]);
    if (arr(Node)[0] != "G_SELECT" || arr(Args[1])[0] != "lit" ||
        arr(Args[1])[2] != "ffffffff" || arr(Args[2])[0] != "n")
      return false;
    const auto &Count = arr(Nodes[integer(arr(Args[2])[1])])[0];
    return Count == "G_CTLZ" || Count == "G_CTTZ";
  });
}
// A selection between all ones and a successor of a sign count, as in
// appendScalar for SignScan.
static bool hasSignScan(const A &Nodes) {
  return llvm::any_of(Nodes, [&](const V &Node) {
    const auto &Args = arr(arr(Node)[2]);
    if (arr(Node)[0] != "G_SELECT" || arr(Args[1])[0] != "lit" ||
        arr(Args[1])[2] != "ffffffff" || arr(Args[2])[0] != "n")
      return false;
    const auto &Next = arr(Nodes[integer(arr(Args[2])[1])]);
    if (Next[0] != "G_ADD" || arr(arr(Next[2])[0])[0] != "n")
      return false;
    return arr(Nodes[integer(arr(arr(Next[2])[0])[1])])[0] == "G_CTLS";
  });
}
void emitValid(raw_ostream &S, const O &Dag, unsigned CoinCount,
               const A *FreezeInputs, bool DefinedEntry) {
  bool Coins = CoinCount != 0;
  auto &Inputs = array(Dag, "inputs");
  bool Saturating = false, Modular = false, Division = false;
  bool Population = false, Unmerge = false, MultiplyOverflow = false;
  bool FPCompare = false;
  bool SplitWord = false, Carry = false, Overflow = false, Compare = false,
       BooleanXor = false;
  std::set<unsigned> RotateWidths;
  bool SignedMinMax = false, UnsignedMinMax = false, BitOps = false,
       TrailingPoison = false;
  bool Intrinsic = false, Orc = false, Scale = false, Split = false;
  bool CheckedOr = false;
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
    Overflow |= llvm::is_contained(
        {"G_UADDO", "G_USUBO", "G_SADDO", "G_SSUBO", "G_UMULO", "G_SMULO"},
        *Op.getAsString());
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
    if (Op == "G_IS_FPCLASS:1020") {
      const auto &Arg = arr(arr(arr(Node)[2])[0]);
      CheckedOr |= Arg[0] == "n" &&
                   arr(array(Dag, "nodes")[integer(Arg[1])])[0] == "G_OR";
    }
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
  auto Used = referencedInputs(Dag);
  // Keep Op.eval folded for ac_rfl. Other equalities, such as idempotence,
  // still need the ordinary proof below.
  StringRef Reduction;
  if (!Coins && !FreezeInputs && Used.size() > 4)
    Reduction = reassociationOp(Dag);
  if (!Reduction.empty()) {
    auto Name = Reduction.drop_front(2).lower();
    auto Width = integer(arr(arr(array(Dag, "nodes").front())[1])[0]);
    S << "\n  all_goals try\n"
         "    simp only [Expr.eval]\n"
         "    apply refineEq\n"
         "    have laws := Op.reduces (w := "
      << Width << ") ." << Name << " (by decide)\n"
      << "    letI : Std.Commutative (Op.eval (w := " << Width << ") ." << Name
      << ") := ⟨laws.1⟩\n"
      << "    letI : Std.Associative (Op.eval (w := " << Width << ") ." << Name
      << ") := ⟨laws.2⟩\n"
         "    ac_rfl\n"
         "    done\n";
  }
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
  // Fold each target scan to its definition before the operations become
  // case distinctions. Then the lemmas about the cap and the zero case apply.
  if (hasScan(array(Dag, "nodes")))
    S << R"(
  all_goals try
    simp only [rewrite, Expr.eval, AMDGPUGMIR.high_select, AMDGPUGMIR.low_select]
    try simp only [AMDGPUGMIR.high_cap (w:=32) _ (.inl rfl), AMDGPUGMIR.high_cap (w:=64) _ (.inr rfl),
      AMDGPUGMIR.low_cap (w:=32) _ (.inl rfl), AMDGPUGMIR.low_cap (w:=64) _ (.inr rfl)]
    first
    | exact Refines.refl _
    | exact AMDGPUGMIR.zero_poison_forward false _
    | exact AMDGPUGMIR.zero_poison_forward true _
    | exact (Count.dropZeroPoison _).1
    | exact (Count.dropZeroPoison _).2
)";
  if (hasSignScan(array(Dag, "nodes")))
    S << R"(
  all_goals try
    simp only [rewrite, Expr.eval, AMDGPUGMIR.signScan_select, AMDGPUGMIR.signScan_cap]
    try simp (disch := first | decide | rfl) only [AMDGPUGMIR.sign_extend]
    exact Refines.refl _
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
  all_goals try
    exact Transfer.orcOr _ _ _ _ (by decide)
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
  // Equal sides need no theorem. Close them first, because an attempt to unify
  // lowField with another form takes much time. It has a limit for that reason.
  if (UnsignedField)
    S << R"(  all_goals try
    first
    | with_reducible exact Refines.refl _
    | with_reducible exact refineEq (topField _ _ _ _ (by decide) (by decide) (by decide))
    | with_reducible exact refineEq (Eq.symm (topField _ _ _ _ (by decide) (by decide) (by decide)))
    | (within 20 exact refineEq (lowField _ _ _ (by decide)))
    | (within 20 exact refineEq (Eq.symm (lowField _ _ _ (by decide))))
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
  // The guard of a defined entry only closes the poison cases below.
  bool Facts = !Coins && !DefinedEntry && Guard[0] != "true";
  if (Facts && Guard[0] == "and" && Inputs.size() > 4)
    S << R"(  all_goals try
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    repeat' obtain ⟨hz, hg⟩ := hg
    first
    | exact (xorZero _ _ _ (he _ _) (by assumption)).1
    | exact (xorZero _ _ _ (he _ _) (by assumption)).2
)";
  if (Facts && Inputs.size() <= 4) {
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
  all_goals first | knownWords | grind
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
  const auto &Outputs = array(Dag, "outputs");
  if (Outputs.size() > 1 || arr(Outputs[0])[0] == arr(Outputs[0])[1])
    S << "  all_goals try exact Refines.refl _\n";
  // The factors of a saturating product can have another order on the new side.
  if (llvm::any_of(array(Dag, "nodes"), [](const V &Node) {
        return arr(Node)[0].getAsString()->contains("MULFIXSAT");
      }))
    S << "  all_goals try\n    within 50 (simp only [FixOp.value_comm]; exact "
         "Refines.refl _)\n    done\n";
  // nuw G_ADD of a bit and itself is the condition of a pointer flag.
  if (llvm::any_of(array(Dag, "nodes"), [](const V &Node) {
        const auto &Args = arr(arr(Node)[2]);
        return arr(Node)[0] == "G_UADDO" &&
               integer(arr(arr(Node)[1])[0]) == 1 && Args[0] == Args[1];
      })) {
    S << "  all_goals try (pointerFlags; done)\n";
    auto Reads = referencedInputs(Dag);
    if (Reads.size() <= 4) {
      S << "  all_goals try\n    within 200 (";
      for (unsigned I : Reads)
        S << "cases h" << I << " : e.read " << integer(Inputs[I]) << " " << I
          << " <;> ";
      S << "pointerArith)\n    done\n";
    }
  }
  // The combined division and the separate ones have equal values. Only the old
  // value has the trap guard.
  if (Division)
    S << "  all_goals try\n    repeat first | exact Refines.refl _ | apply "
         "dropCheck\n    done\n";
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
  // A lowered copysign retains the magnitude check on the masked result.
  bool CheckedSign = CopySign && CheckedOr;
  if (CheckedOr)
    S << "  all_goals try ((repeat first | exact Refines.refl _ | apply "
         "refineCheck | apply dropCheck) <;> done)\n";
  if (ClassTest && !SignedMinMax && !CheckedSign)
    S << "  all_goals repeat apply dropCheck\n";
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
  // A lane of the target can come from several parts, each with its own tests
  // of the index. Decide them from the tests of the source lane, before each
  // case split on a lane value makes a copy of all tests.
  // The test of an overflow flag is not a test of an index.
  bool Indexed = Repack && !Overflow && !Coins && !Division && !DefinedEntry &&
                 !FreezeInputs && Guard[0] == "true" &&
                 llvm::any_of(array(Dag, "nodes"), [](const V &Node) {
                   return arr(Node)[0] == "require";
                 });
  if (Indexed)
    emitLaneIndex(S, Dag);
  if ((Used.size() > 4 || FPCompare || Indexed) && !Division) {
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
      // A strict source merge or reduction propagates poison immediately.
      // A target-only input may affect the result, so keep both branches.
      if (I >= FirstCoin)
        S << "    case poison => simp [h" << I << "] at hg\n";
      else if (!Reduction.empty())
        S << R"(    case poison =>
      try simp only [Refines, band, bor, bxor, strict_left, strict_right]
)";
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
  // An overflow flag and the comparisons that compute it, a wide sum and its
  // lanes, or the parts of a word. The bit expansion below does not close these.
  // Each step has its own limit, so that a failure does not end the proof.
  bool Parts = Unmerge || llvm::any_of(array(Dag, "nodes"), [](const V &Node) {
                 return arr(Node)[0] == "G_MERGE_VALUES";
               });
  // Parts of a word that go to another operation, such as a count, need the
  // theorems of that operation. These steps would only take time.
  bool Words = llvm::all_of(array(Dag, "nodes"), [](const V &Node) {
    return isWordOperation(*arr(Node)[0].getAsString());
  });
  // A flag that only guards a result does not need its definition.
  if (Overflow && !Carry && onlyGuards(Dag)) {
    S << "try\n    first\n    | (within 50 guardWords; done)\n";
    if (llvm::any_of(array(Dag, "nodes"),
                     [](const V &Node) { return arr(Node)[0] == "G_AND"; }))
      S << "    | (within 50 maskedWords; done)\n";
    if (Parts && Words && !MultiplyOverflow)
      S << "    | (within 200 wordArith; done)\n";
    S << "  all_goals ";
  } else if (Carry || Overflow ||
             (Parts && Words && Used.size() <= 4 &&
              array(Dag, "nodes").size() <= 16)) {
    S << "try\n    first\n";
    if (Carry && Parts)
      S << "    | (within 400 carryChain; done)\n";
    if (MultiplyOverflow)
      S << "    | (within 400 overflowWords; done)\n"
           "    | (within 200 wordArith; done)\n";
    else
      S << "    | (within 200 wordArith; done)\n";
    // Without an overflow operation, overflowWords only takes time, up to 50 s.
    if (!MultiplyOverflow && (Carry || Overflow))
      S << "    | (within 400 overflowWords; done)\n";
    S << "  all_goals ";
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
  S << (TrailingPoison || CheckedSign ? " [*, refines_iff, "
                                      : " [*, Refines, ");
  if (CheckedSign)
    S << "FPConvert.number_masked_or, ";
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
  if (CheckedSign)
    S << R"(  all_goals try
    simp only [FPBits.classify]
    repeat' (split <;> simp [*])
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
  else if (!emitWordProof(S, Dag, {}, DefinedEntry))
    S << "  all_goals " << ScalarProof << "\n";
}
// The instruction lists of all sides. The profile amdgpu-fp-cfg/v1 has an array
// of blocks for each side. The other profiles have one list for each side.
static SmallVector<const A *> instructionLists(const A &Programs) {
  SmallVector<const A *> Lists;
  for (const auto &Side : Programs) {
    if (const auto *Blocks = Side.getAsArray())
      for (const auto &Block : *Blocks)
        Lists.push_back(&array(obj(Block), "insts"));
    else
      Lists.push_back(&array(obj(Side), "insts"));
  }
  return Lists;
}

// Check the actual instructions emitted for each context read, including
// the input register and temporary freshness, in both proof directions.
static unsigned emitContextReads(raw_ostream &S, const O &Binding,
                                 const A &Programs) {
  const auto *X = Binding.getObject("workitemX");
  if (!X && !Binding.get("ldsSize"))
    return 0;
  unsigned Count = 0;
  for (const A *List : instructionLists(Programs)) {
    const auto &Code = *List;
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

// The emitted code of a target opcode has the meaning that the Lean library
// gives this opcode. One theorem for each opcode and operand width is enough,
// because the code differs in the register numbers only.
unsigned emitExpansions(raw_ostream &S, const O &Binding, const A &Programs) {
  unsigned Count = emitContextReads(S, Binding, Programs);
  std::set<std::pair<std::string, unsigned>> Seen;
  for (const A *List : instructionLists(Programs)) {
    const auto &Code = *List;
    for (unsigned I = 0; I < Code.size(); ++I) {
      const auto &Inst = arr(Code[I]);
      StringRef Op = *Inst[3].getAsString();
      if (isScan(Op)) {
        const auto &Src = arr(arr(Inst[4])[0]);
        unsigned Width = integer(Src[1]);
        if (!Seen.emplace(Op, Width).second)
          continue;
        StringRef Low = Op == "G_AMDGPU_FFBL_B32" ? "true" : "false";
        S << "theorem expansion" << Count++ << " (e : Env) : (";
        emitInstruction(S, Inst);
        S << " : Inst).e.eval e = AMDGPUGMIR.scan " << Low << " (e.read "
          << Width << " " << Src[2] << ") :=\n  AMDGPUGMIR.scan_select " << Low
          << " _\n";
        continue;
      }
      if (Op == SignScan) {
        if (!Seen.emplace(Op, 32).second)
          continue;
        S << "theorem expansion" << Count++ << " (e : Env) : (";
        emitInstruction(S, Inst);
        S << " : Inst).e.eval e = AMDGPUGMIR.signScan (e.read 32 "
          << integer(arr(arr(Inst[4])[0])[2])
          << ") :=\n  AMDGPUGMIR.signScan_select _\n";
        continue;
      }
      if (isIntegerMedian(Op) || !extremeOfThree(Op).empty()) {
        unsigned Width = integer(Inst[1]);
        if (!Seen.emplace(Op, Width).second)
          continue;
        std::string Meaning = Op == "G_AMDGPU_SMED3" ? "median true"
                              : Op == "G_AMDGPU_UMED3"
                                  ? "median false"
                                  : Op.drop_front(9).lower();
        S << "theorem expansion" << Count++ << " (e : Env) : (";
        emitInstruction(S, Inst);
        S << " : Inst).e.eval e = AMDGPUGMIR." << Meaning;
        for (const auto &Arg : arr(Inst[4]))
          S << " (e.read " << Width << " " << arr(Arg)[2] << ")";
        S << " := rfl\n";
        continue;
      }
      // A conversion of a byte is the only node with a shift, a mask and a
      // conversion.
      if (Op != "G_UITOFP" || I < 2 || arr(Code[I - 2])[0] != Inst[0])
        continue;
      const auto &Shift = arr(Code[I - 2]), &Mask = arr(Code[I - 1]);
      const auto &Args = arr(Shift[4]);
      unsigned Bit;
      require(Shift[3] == "G_LSHR" && Mask[3] == "G_AND" &&
                  !arr(Args[1])[2].getAsString()->getAsInteger(16, Bit),
              "byte conversion steps");
      if (!Seen.emplace(Op, Bit).second)
        continue;
      auto Src = integer(arr(Args[0])[2]);
      S << "theorem expansion" << Count++
        << " : AMDGPUGMIR.TypedExpansion \"G_AMDGPU_CVT_F32_UBYTE" << Bit / 8
        << "\" 32 " << Inst[2] << " [(32," << Shift[2] << "),(32," << Mask[2]
        << ")]\n    (fun s => AMDGPUGMIR.ubyte " << Bit / 8 << " (s 32 " << Src
        << ")) [";
      emitInstruction(S, Shift);
      S << ",";
      emitInstruction(S, Mask);
      S << ",⟨32," << Inst[2] << ",.toFP false (.input (n:=32) " << Mask[2]
        << ")⟩] :=\n  AMDGPUGMIR.ubyte_steps " << Bit / 8 << " 32 " << Src
        << " " << Shift[2] << " " << Mask[2] << " " << Inst[2]
        << " rfl (by decide)\n";
    }
  }
  return Count;
}

void emitAxiomCheck(raw_ostream &OS, StringLiteral Theorem, unsigned Indent) {
  OS.indent(Indent) << "for ax in (← collectAxioms " << Theorem << ") do\n";
  OS.indent(Indent + 2) << "unless [``propext, ``Classical.choice, "
                           "``Quot.sound].contains ax do\n";
  OS.indent(Indent + 4) << "throwError \"unexpected axiom {ax}\"\n";
}

void emitProgramAudit(raw_ostream &S, unsigned Expansions) {
  S << "open Lean\nrun_cmd do\n  for theoremName in [``programVerified";
  for (unsigned I = 0; I < Expansions; ++I)
    S << ", ``expansion" << I;
  S << "] do\n";
  emitAxiomCheck(S, "theoremName", /*Indent=*/4);
  S << "  IO.println \"KERNEL_CHECKED\"\n";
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

static void emitLane(raw_ostream &OS, const A &Lane) {
  if (Lane.size() == 1)
    OS << " (.maximum " << Lane[0] << "#32)";
  else
    OS << " (.select " << Lane[0] << "#32 " << Lane[1] << " " << Lane[2] << ")";
}

// Ask Lean for one lane with a mismatch, its input and its choice.
std::string laneQuery(const A &Pairs) {
  std::string Source;
  raw_string_ostream OS(Source);
  OS << "import GMIR\nopen GMIR\n#eval do\n"
        "  let lane ← GMIR.Separate.lanes [";
  interleaveComma(Pairs, OS, [&](const V &Pair) {
    OS << "(";
    emitLane(OS, arr(arr(Pair)[0]));
    OS << ",";
    emitLane(OS, arr(arr(Pair)[1]));
    OS << ")";
  });
  OS << "]\n  IO.println (\"LANE \" ++ (Lean.toJson lane).compress)\n";
  return Source;
}

// Each lane has its own choices and reads exactly one independent input.
// The rule of a function with operations that have a result on a range of
// operands only. Both sides become functions on bits.
static void emitRangedValid(raw_ostream &S, const O &Dag) {
  S << R"(theorem verified : rewrite.Valid := by
  intro e _ _ o ho
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl)";
  for (unsigned K = 1; K < array(Dag, "outputs").size(); ++K)
    S << " | rfl";
  // Decide a shift by a literal first. The theorem about a product applies to
  // two values, not to two conditions.
  S << R"(
  all_goals try with_reducible exact Refines.refl _
  all_goals simp only [Expr.eval, Op.eval]
  all_goals )";
  const auto &Inputs = array(Dag, "inputs");
  for (unsigned I : referencedInputs(Dag))
    S << "cases e.read " << integer(Inputs[I]) << " " << I << " <;> ";
  S << R"(
    (try simp only [shift, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceLT, ite_true]) <;> rangeFold
)";
}

// A refutation projects the offending lane out of the full conjunction.
static void emitFPSelect(raw_ostream &OS, const A &Pairs, const A *Witness) {
  OS << "def proposition : Prop := ";
  for (auto [I, Pair] : llvm::enumerate(Pairs)) {
    if (I)
      OS << " ∧ ";
    OS << "FPSelect.Refines";
    for (const auto &Lane : arr(Pair))
      emitLane(OS, arr(Lane));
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

std::string leanSource(const O &Binding, bool Refute, const A *Witness,
                       StringRef SavedClaim) {
  auto *Plan = Binding.getObject("slice");
  require(!Refute || !Plan, "local witnesses do not refute whole programs");
  if (Plan && Plan->getArray("segments"))
    return sequenceSource(Binding);
  auto &Whole = object(Plan ? *Plan : Binding, "dag");
  // A fixed vector needs one value proof for all equal lanes.
  auto Profile = Binding.getString("profile").value_or("");
  std::optional<O> Lanes;
  if (Profile.ends_with("-fixed-vector/v1") && !Plan &&
      !Binding.get("reverseDag") && !Binding.get("sourceNumberChoices"))
    Lanes = laneRule(Whole);
  auto &Dag = Lanes ? object(*Lanes, "dag") : Whole;
  // Only assumeEntryPolicy gives facts to a function without an interface.
  bool DefinedEntry = Binding.get("programs") && !Binding.get("interface") &&
                      array(Dag, "guard")[0] != "true";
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
  if (Lanes)
    s << "namespace Lane\n";
  if (!Dag.get("freeze") && !Closed)
    emitRewrite(s, Dag, GFX1100);
  const auto *Layout = Binding.getObject("layout");
  unsigned Factor = Layout ? Layout->getInteger("scalable").value_or(0) : 0;
  if (Factor)
    s << "namespace Pointwise\n";
  unsigned Choices = 0;
  bool Ranged = Binding.get("ranged");
  if (Ranged)
    emitRangedPrograms(s, array(Binding, "programs"), array(Whole, "inputs"));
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
  } else if (!Refute && Ranged) {
    emitRangedValid(s, Dag);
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
      // Optional lookup avoids reducing the length of the whole catalog.
      // Replay may select the old syntax. Both forms use the bound index and
      // the caller compares the entire regenerated claim.
      s << "theorem verified : rewrite.Valid := ";
      if (SavedClaim.contains(" := (checkedRules["))
        s << "(checkedRules[" << *Index << "]'(by decide)).proof\n";
      else
        s << "((checkedRules[" << *Index << "]?).get (by decide)).proof\n";
    } else if (auto Kind = Binding.getString("wordSym")) {
      require(*Kind == "eq-v1" || *Kind == "refine-v1" || *Kind == "guard-v1",
              "unexpected word proof");
      StringRef Lemma = *Kind == "eq-v1"       ? "check_sound"
                        : *Kind == "refine-v1" ? "checkRefine_sound"
                                               : "checkGuard_sound";
      s << "theorem verified : rewrite.Valid := WordSym." << Lemma
        << " rewrite (by decide)\n";
    } else {
      emitValid(s, Dag, 0, nullptr, DefinedEntry);
    }
  } else {
    // Solve for an assignment that separates the two sides. The final proof
    // checks the assignment against the original unmodified rule.
    s << R"(def assignment (xs : List Nat) : Assignment := Id.run do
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
    auto *Operands = Binding.getObject("conversionOperands");
    if (Operands) {
      // Inspect the original operands in Lean. A NaN conversion can produce
      // other payloads, so a mismatch in a dependent output is inconclusive.
      s << "def operands : Rule := " << (GFX1100 ? "gfx1100%" : "gmir%")
        << " r#\"" << V(O(*Operands)) << "\"#\n"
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
    // input agrees. A packed scalar operation can propagate poison from a
    // different input lane. Retain the poison inputs in the witness.
    bool Standalone =
        Binding.getArray("inputs") && !Operands && !Inputs.empty();
    bool Vector = Binding.getString("profile") == "amdgpu-fixed-vector/v1" ||
                  Binding.getString("profile") == "aarch64-fixed-vector/v1";
    A Poison;
    if (Witness) {
      require(Witness->size() == Inputs.size(), "wrong witness arity");
      s << "def nativeWitnessInputs : List Nat := [";
      for (auto [I, Value] : llvm::enumerate(*Witness)) {
        if (auto *Entry = Value.getAsArray()) {
          require(Standalone && Entry->size() == 3 && (*Entry)[0] == "poison" &&
                      (*Entry)[2].getAsString(),
                  "invalid poison witness");
          // assignment reconstructs exact facts from the one mask. The full
          // certificate comparison also checks the regenerated zero mask.
          auto Ones = *(*Entry)[2].getAsString();
          require(Ones.size() == (integer(Inputs[I]) + 3) / 4 &&
                      llvm::all_of(Ones, [](char C) { return isHexDigit(C); }),
                  "invalid witness mask");
          Poison.push_back(I);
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
      s << "]\ndef poisonInputs : List Nat := " << V(A(Poison)) << "\n";
    } else {
      // The live-ins of a function are defined, so the query has no poison.
      // Without defined operands in the range there is no counterexample.
      s << "run_cmd GMIR.Separate.solveRewrite "
        << (Ranged ? "(rewrite.decided beforeInsts afterInsts ins) "
                   : "rewrite ")
        << (Standalone ? "true" : "false")
        << (Operands ? " (some ⟨operands, finiteOperands, groups⟩) ["
                     : " none [");
      // The theorem for a source number choice applies to a quiet NaN.
      if (const auto *Choices = Binding.getArray("sourceNumberChoices"))
        interleaveComma(*Choices, s, [&](const V &Choice) {
          s << arr(arr(Choice)[1])[1];
        });
      s << "] ";
      if (const auto *Insert = Binding.getObject("insert"))
        s << "(some " << 2 * num(*Insert, "factor") << ")\n";
      else
        s << "none\n";
    }
    if (Vector || (Standalone && (!Witness || !Poison.empty())))
      s << R"(def witness : Assignment := fun w j =>
  let b := assignment nativeWitnessInputs w j
  if poisonInputs.contains j then ⟨.poison, b.facts, ⟨b.sound.1, trivial⟩⟩ else b
)";
    else
      s << "def witness := assignment nativeWitnessInputs\n";
    if (Vector)
      s << "def laneInputs := rewrite.inputs.zipIdx.map fun (w,i) => bitsOf "
           "(witness.env.read w i)\n";
    else if (Standalone && (!Witness || !Poison.empty()))
      s << R"(def witnessInputs := rewrite.inputs.zipIdx.map fun (w,i) =>
  let b := witness w i
  match b.value with
  | .val x => Lean.toJson x.toNat
  | .poison => Lean.toJson ["poison", b.facts.zero.toHex, b.facts.one.toHex]
)";
    bool Many = array(Dag, "outputs").size() > 1;
    if (Operands)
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
      << (Many || Operands ? "failingSlot" : "0") << " (by decide) (by decide) "
      << (Scale ? "(by decide +kernel)" : "(by decide)") << "\n";
    // The rule of all lanes prints its own witness.
    if (!Lanes)
      s << R"(#eval IO.println ("WITNESS " ++ (GMIR.witnessJson ()"
        << (Vector ? "laneInputs"
            : Standalone && (!Witness || !Poison.empty())
                ? "witnessInputs"
                : "nativeWitnessInputs")
        << R"(, rewrite.observations witness)).compress)
)";
    if (Binding.getArray("inputs"))
      s << "#eval IO.println (\"OUTPUT \" ++ toString "
        << (Many || Operands ? "failingSlot" : "(0 : Nat)") << ")\n";
  }
  if (Lanes)
    emitLanes(s, *Lanes, Whole, Refute);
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
  if (Ranged)
    linkRangedProgram(s, *Programs, array(Whole, "inputs"), Refute);
  else if (Programs && Binding.getObject("interface"))
    linkInterface(s, *Programs, array(Dag, "inputs"), Refute,
                  Binding.getObject("reverseDag"));
  else if (DefinedEntry)
    linkInterface(s, *Programs, array(Dag, "inputs"), Refute,
                  Binding.getObject("reverseDag"), /*Physical=*/true);
  else if (Programs)
    linkProgram(s, *Programs, array(Whole, "inputs"), Refute, Plan,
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
  s << "] do\n";
  emitAxiomCheck(s, "theoremName", /*Indent=*/4);
  s << "  IO.println \"KERNEL_CHECKED\"\n";
  return source;
}
} // namespace mir
