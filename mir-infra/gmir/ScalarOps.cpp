#include "Binding.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/FloatingPointMode.h"
#include "llvm/ADT/StringSwitch.h"
#include "llvm/CodeGen/MachineInstr.h"
#include "llvm/IR/InstrTypes.h"
#include "llvm/IR/IntrinsicsAMDGPU.h"
#include "llvm/IR/IntrinsicsRISCV.h"
namespace mir {
StringRef fpPredicateName(unsigned Pred) {
  require(Pred <= CmpInst::LAST_FCMP_PREDICATE, "invalid floating predicate");
  return CmpInst::getPredicateName(static_cast<CmpInst::Predicate>(Pred));
}

// These AArch64 pseudos have two vector inputs and encode the ordered
// predicate in the opcode. Operand order is already fixed by lowering.
std::optional<unsigned> neonFPredicate(StringRef Op) {
  if (Op == "G_FCMEQ")
    return CmpInst::FCMP_OEQ;
  if (Op == "G_FCMGT")
    return CmpInst::FCMP_OGT;
  if (Op == "G_FCMGE")
    return CmpInst::FCMP_OGE;
  return std::nullopt;
}

StringRef fpRounding(StringRef Op) {
  return llvm::StringSwitch<StringRef>(Op)
      .Case("G_FCEIL", "ceil")
      .Case("G_FFLOOR", "floor")
      .Case("G_FRINT", "rint")
      .Case("G_FNEARBYINT", "nearbyint")
      .Case("G_INTRINSIC_TRUNC", "trunc")
      .Case("G_INTRINSIC_ROUND", "round")
      .Case("G_INTRINSIC_ROUNDEVEN", "roundeven")
      .Default({});
}

StringRef fpExtreme(StringRef Op) {
  return llvm::StringSwitch<StringRef>(Op)
      .Case("G_FMINNUM", "minnum")
      .Case("G_FMAXNUM", "maxnum")
      .Case("G_FMINNUM_IEEE", "minnum_ieee")
      .Case("G_FMAXNUM_IEEE", "maxnum_ieee")
      .Case("G_FMINIMUM", "minimum")
      .Case("G_FMAXIMUM", "maximum")
      .Case("G_FMINIMUMNUM", "minimumnum")
      .Case("G_FMAXIMUMNUM", "maximumnum")
      .Default({});
}

unsigned positiveNormal(unsigned Width, const V &Arg) {
  const auto &Ref = arr(Arg);
  unsigned Bits;
  if ((Width != 32 && Width != 16) || Ref[0] != "lit" || Ref[1] != Width ||
      Ref[2].getAsString()->getAsInteger(16, Bits))
    return 0;
  unsigned Exponent = Bits >> (Width == 32 ? 23 : 10);
  return Exponent && Exponent < (Width == 32 ? 255u : 31u) ? Bits : 0;
}

// With a positive normal bound, signed integer order agrees with FP
// order for this comparison, including both zeros and negative inputs.
// The caller separately discharges the NaN and denormal requirements.
bool validFPBound(StringRef Op, unsigned Width, const A &Args) {
  if (Op != "G_AMDGPU_FMED3")
    return Args.size() == 2 &&
           (positiveNormal(Width, Args[0]) || positiveNormal(Width, Args[1]));
  if (Args.size() != 3)
    return false;
  unsigned Low = positiveNormal(Width, Args[1]);
  return Low && Low <= positiveNormal(Width, Args[2]);
}

StringRef countKind(StringRef Op) {
  return StringSwitch<StringRef>(Op)
      .Case("G_CTPOP", "population")
      .Case("G_CTLS", "sign")
      .Case("G_CTLZ", "leading")
      .Case("G_CTTZ", "trailing")
      .Case("G_CTLZ_ZERO_POISON", "leadingNZ")
      .Case("G_CTTZ_ZERO_POISON", "trailingNZ")
      .Default({});
}

// Only use predicates and flag combinations with an explicit Lean encoding.
// Keep flags on the program instruction. The expression graph below gives
// them an equivalent representation in GMIR's existing Rule grammar.
std::string scalarOp(const Graph &G, unsigned I) {
  // Binding requires integral pointers and equal index and register widths.
  // Keep flagged additions outside this representation-only profile.
  auto Op = scalarOp(G.mi(I));
  if (Op == "G_INTRINSIC") {
    const auto &Ops = array(G.mi(I), "operands");
    if (Ops.size() == 3) {
      const auto &ID = obj(Ops[1]);
      if (ID.getInteger("intrinsicID") == Intrinsic::amdgcn_frexp_mant &&
          ID.getString("intrinsic") == "llvm.amdgcn.frexp.mant")
        return FrexpPrefix.str() + "mant";
      if (ID.getInteger("intrinsicID") == Intrinsic::amdgcn_frexp_exp &&
          ID.getString("intrinsic") == "llvm.amdgcn.frexp.exp")
        return FrexpPrefix.str() + "exp";
    }
  }
  if (isFPBound(Op) && Op != "G_AMDGPU_FMED3")
    for (const auto &Input : G.nodes[I].inputs) {
      if (Input.def >= G.nodes.size())
        continue;
      auto &Producer = G.nodes[Input.def];
      const auto &Args = array(G.mi(Input.def), "operands");
      if (Producer.op == "G_FCANONICALIZE" ||
          (Producer.op == "COPY" && Args.size() == 2 &&
           obj(Args[1]).get("phys")))
        return Op + (Input.operand == 1 ? "!number0" : "!number1");
    }
  return Op == "G_PTR_ADD" ? "G_ADD" : Op;
}

unsigned allowedFPClasses(StringRef Flags) {
  if (Flags == "nnan")
    return fcAllFlags & ~fcNan;
  if (Flags == "ninf")
    return fcAllFlags & ~fcInf;
  if (Flags == "nnan!ninf")
    return fcFinite;
  return 0;
}

// Only the floating program can represent independent zero signs and
// check value promises on the actual rounded result of each operation.
std::string fpProgramOp(const O &MI) {
  unsigned Flags = num(MI, "flags");
  if (!Flags)
    return scalarOp(MI);
  auto Op = str(MI, "mnemonic");
  // Only nnan, ninf and reassoc affect fcmp. Keep rejecting reassoc.
  if (Op == "G_FCMP")
    Flags &= ~(MachineInstr::FmNsz | MachineInstr::FmArcp |
               MachineInstr::FmContract | MachineInstr::FmAfn);
  if (Flags &
      ~(MachineInstr::FmNsz | MachineInstr::FmNoNans | MachineInstr::FmNoInfs))
    return scalarOp(MI);
  if (Op == "G_FCMP") {
    O Compare = MI;
    Compare["flags"] = 0;
    Op = scalarOp(Compare);
    if (Op.empty())
      return {};
  } else if (Op == "G_SELECT" || isIntToFP(Op)) {
    if (Flags & MachineInstr::FmNsz)
      return {};
  } else if (fpArithmetic(Op).empty() && fpRounding(Op).empty() &&
             Op != "G_FABS" && Op != "G_FNEG" && Op != "G_FMA" &&
             Op != "G_FSQRT" && Op != "G_FPEXT" && Op != "G_FPTRUNC" &&
             Op != "G_FCANONICALIZE") {
    return scalarOp(MI);
  }
  if (Flags & MachineInstr::FmNoNans)
    Op += "!nnan";
  if (Flags & MachineInstr::FmNoInfs)
    Op += "!ninf";
  if (Flags & MachineInstr::FmNsz)
    Op += "!nsz";
  return Op;
}

std::string scalarOp(const O &MI) {
  auto Op = str(MI, "mnemonic");
  unsigned Flags = num(MI, "flags");
  if (!Flags && Op == "G_INTRINSIC") {
    auto &Ops = array(MI, "operands");
    if (Ops.size() == 3 &&
        obj(Ops[1]).getString("intrinsic") == "llvm.riscv.orc.b" &&
        obj(Ops[1]).getInteger("intrinsicID") == Intrinsic::riscv_orc_b)
      return "G_ORC_B";
  }
  if (Op == "G_IS_FPCLASS") {
    const auto &Operands = array(MI, "operands");
    unsigned Mask;
    if (Flags || Operands.size() != 3 || !obj(Operands[2]).getString("imm") ||
        obj(Operands[2]).getString("imm")->getAsInteger(10, Mask) ||
        Mask > fcAllFlags)
      return {};
    return Op + ":" + std::to_string(Mask);
  }
  if (Op == "G_FCMP") {
    const auto &Operands = array(MI, "operands");
    if (Operands.size() != 4 || (Flags && Flags != MachineInstr::FmNoNans))
      return {};
    // LLVM encodes the same four outcome bits as FPBits.compare.
    auto Pred = obj(Operands[1]).getInteger("predicate");
    if (!Pred || *Pred < 0 || *Pred > CmpInst::LAST_FCMP_PREDICATE)
      return {};
    return Op + ":" + std::to_string(*Pred) + (Flags ? "!nnan" : "");
  }
  if (Op == "G_ICMP") {
    auto &Operands = array(MI, "operands");
    if (Operands.size() != 4 ||
        !obj(Operands[1]).getString("integerPredicate") ||
        (Flags & ~unsigned(MachineInstr::SameSign)))
      return {};
    auto Predicate = str(obj(Operands[1]), "integerPredicate");
    static const std::set<std::string> Predicates{
        "eq", "ne", "slt", "sgt", "sle", "sge", "ult", "ugt", "ule", "uge"};
    if (!Predicates.count(Predicate))
      return {};
    return Op + ":" + Predicate + (Flags ? "!same" : "");
  }
  if (Op == "G_SEXT_INREG" || isAssertion(Op)) {
    auto &Operands = array(MI, "operands");
    if (Operands.size() != 3 || Flags || !obj(Operands[2]).getString("imm"))
      return {};
    uint64_t Width;
    if (obj(Operands[2]).getString("imm")->getAsInteger(10, Width) || !Width ||
        (Op == "G_ASSERT_ALIGN" ? !isPowerOf2_64(Width) || Width > INT64_MAX
                                : Width > 128))
      return {};
    return Op + ":" + std::to_string(Width);
  }
  if (Flags == MachineInstr::FmNoInfs && !fpArithmetic(Op).empty())
    return Op + "!ninf";
  if (Flags == MachineInstr::FmNoNans &&
      (Op == "G_FABS" || Op == "G_FNEG" || Op == "G_FCOPYSIGN" ||
       isFPBound(Op) || !fpExtreme(Op).empty() || Op == "G_FPEXT" ||
       Op == "G_FPTRUNC" || Op == "G_FSQRT" || !fpArithmetic(Op).empty()))
    return Op + "!nnan";
  // IsExact constrains discarded bits in division and right shifts.
  // G_SELECT discards no bits from the selected arm. Some pre-legalizer
  // MIR carries this flag even on selects. Reject any additional flags.
  if (Op == "G_SELECT" && Flags == MachineInstr::IsExact)
    return Op;
  // Legalization propagates fast-math flags onto integer bit operations.
  // An integer OR has no floating arguments or result. Keep disjoint.
  if (Op == "G_OR")
    Flags &= ~unsigned(MachineInstr::FmNoNans);
  if (!Flags)
    return Op;
  if (Op == "G_ZEXT" || Op == "G_UITOFP")
    return Flags == MachineInstr::NonNeg ? Op + "!nneg" : "";
  if (Op == "G_OR")
    return Flags == MachineInstr::Disjoint ? Op + "!disjoint" : "";
  if (Op == "G_LSHR" || Op == "G_ASHR" || Op == "G_SDIV" || Op == "G_UDIV")
    return Flags == MachineInstr::IsExact ? Op + "!e" : "";

  if ((Op != "G_ADD" && Op != "G_SUB" && Op != "G_MUL" && Op != "G_SHL" &&
       Op != "G_TRUNC") ||
      Flags &
          ~(unsigned(MachineInstr::NoUWrap) | unsigned(MachineInstr::NoSWrap)))
    return {};
  return Op + "!" + (Flags & MachineInstr::NoUWrap ? "u" : "") +
         (Flags & MachineInstr::NoSWrap ? "s" : "");
}
// Mirror Expr.safeAt and Expr.runs, including divisions with dead results.
void DivisionGuards::record(A &Nodes, bool Old, StringRef Op, unsigned W,
                            const A &Args) {
  bool Signed = Op.starts_with("G_S");
  auto &Divisor = arr(Args[1]);
  if (Divisor[0] == "lit") {
    APInt D(W, *Divisor[2].getAsString(), 16);
    if (!D.isZero() && !(Signed && D.isAllOnes()))
      return;
  }
  auto Literal = [&](const APInt &Value) {
    SmallString<32> Bits;
    Value.toStringUnsigned(Bits, 16);
    return A{"lit", W,
             std::string((W + 3) / 4 - Bits.size(), '0') + Bits.str().lower()};
  };
  V Runs =
      appendScalar(Nodes, "G_ICMP:ne", A{1}, A{Args[1], Literal(APInt(W, 0))});
  if (Signed) {
    auto MinusOne = appendScalar(Nodes, "G_ICMP:eq", A{1},
                                 A{Args[1], Literal(APInt::getAllOnes(W))});
    auto Fits = appendScalar(Nodes, "G_ICMP:ne", A{1},
                             A{Args[0], Literal(APInt::getSignedMinValue(W))});
    Runs = appendScalar(Nodes, "G_SELECT", A{1}, A{MinusOne, Fits, Runs});
  }
  Conditions[!Old].push_back(std::move(Runs));
}
// guardRule guards each source value and adds a separate execution
// obligation. Reversing refinement exchanges the conditions first.
A DivisionGuards::roots(A &Nodes, const A &Before, const A &After,
                        bool Reverse) {
  auto Under = [&](V Value, unsigned W, const A &Checks) {
    for (unsigned K = Checks.size(); K; --K)
      Value = appendScalar(Nodes, "require", A{W}, A{Checks[K - 1], Value});
    return Value;
  };
  A Roots;
  for (unsigned I = 0; I < Before.size(); ++I) {
    auto &Ref = arr(Before[I]);
    unsigned W =
        Ref[0] == "lit" ? integer(Ref[1])
        : Ref[0] == "in"
            ? integer(Ref[2])
            : integer(arr(arr(Nodes[integer(Ref[1])])[1])[integer(Ref[2])]);
    Roots.push_back(A{Under(Before[I], W, Conditions[Reverse]), After[I]});
  }
  V One = A{"lit", 1, "1"};
  Roots.push_back(A{Under(One, 1, Conditions[Reverse]),
                    Under(One, 1, Conditions[!Reverse])});
  return Roots;
}

V appendScalar(A &nodes, StringRef tagged, const A &widths, const A &args) {
  auto [op, flags] = tagged.split('!');
  auto push = [&](StringRef code, A ws, A values, unsigned slot = 0) -> V {
    auto i = nodes.size();
    nodes.push_back(A{code.str(), std::move(ws), std::move(values)});
    return A{"n", i, slot};
  };
  auto Width = [&](const V &Value) -> unsigned {
    const auto &Ref = arr(Value);
    if (Ref[0] == "n")
      return integer(arr(arr(nodes[integer(Ref[1])])[1])[integer(Ref[2])]);
    return integer(Ref[Ref[0] == "in" || Ref[0] == "pick" ? 2 : 1]);
  };
  if (op == "G_FMAD") {
    auto Product = push("G_FMUL", A(widths), A{args[0], args[1]});
    return push("G_FADD", A(widths), A{Product, args[2]});
  }
  // The pointer profile has a full-width index. Use the mask's local
  // width at both the region cut and the whole-function boundary.
  if (op == "G_PTRMASK") {
    require(widths.size() == 1 && args.size() == 2, "invalid pointer mask");
    unsigned W = integer(widths[0]);
    unsigned M = Width(args[1]);
    V Bits = args[1];
    if (M != W)
      Bits = push(M < W ? "G_ZEXT" : "G_TRUNC", A{W}, A{Bits});
    return push("G_AND", A{W}, A{args[0], Bits});
  }
  if (op == "G_AMDGPU_SMIN3" || op == "G_AMDGPU_UMIN3" ||
      op == "G_AMDGPU_SMAX3" || op == "G_AMDGPU_UMAX3") {
    require(args.size() == 3 && widths.size() == 1,
            "invalid three-input min/max");
    auto Binary = ("G_" + op.drop_front(9).drop_back()).str();
    auto Pair = push(Binary, A(widths), A{args[0], args[1]});
    return push(Binary, A(widths), A{Pair, args[2]});
  }
  // This is AMDGPUGMIR.median for all argument orders, including poison.
  if (op == "G_AMDGPU_SMED3" || op == "G_AMDGPU_UMED3") {
    bool Signed = op == "G_AMDGPU_SMED3";
    StringRef Min = Signed ? "G_SMIN" : "G_UMIN";
    StringRef Max = Signed ? "G_SMAX" : "G_UMAX";
    auto Low = push(Min, A(widths), A{args[0], args[1]});
    auto High = push(Max, A(widths), A{args[0], args[1]});
    auto Middle = push(Min, A(widths), A{High, args[2]});
    return push(Max, A(widths), A{Low, Middle});
  }
  // An invalid promise poisons only the result. It cannot constrain the
  // source register or the execution of other instructions.
  auto [Name, Imm] = op.split(':');
  if (isAssertion(Name)) {
    V Back(nullptr);
    if (Name == "G_ASSERT_SEXT")
      Back = push("G_SEXT_INREG:" + Imm.str(), A(widths), A(args));
    else {
      unsigned W = integer(widths[0]);
      uint64_t K;
      require(!Imm.getAsInteger(10, K), "invalid assertion immediate");
      APInt Mask =
          Name == "G_ASSERT_ZEXT" ? APInt::getLowBitsSet(W, K) : -APInt(W, K);
      SmallString<32> Bits;
      Mask.toStringUnsigned(Bits, 16);
      V Lit =
          A{"lit", W,
            std::string((W + 3) / 4 - Bits.size(), '0') + Bits.str().lower()};
      Back = push("G_AND", A(widths), A{args[0], std::move(Lit)});
    }
    auto Valid = push("G_ICMP:eq", A{1}, A{args[0], std::move(Back)});
    return push("require", A(widths), A{std::move(Valid), args[0]});
  }
  V Result(nullptr);
  if (op == "G_AMDGPU_FMED3") {
    auto Upper = push("G_SMIN", A(widths), A{args[0], args[2]});
    Result = push("G_SMAX", A(widths), A{Upper, args[1]});
    if (flags.empty()) {
      // The standalone Med3 model selects the lower bound for NaN.
      auto Number = push("G_IS_FPCLASS:1020", A{1}, A{args[0]});
      Result = push("G_SELECT", A(widths), A{Number, Result, args[1]});
    }
  } else if (isFPBound(op)) {
    Result = push(op.starts_with("G_FMIN") ? "G_SMIN" : "G_SMAX", A(widths),
                  A(args));
  } else {
    Result = push(op, A(widths), A(args));
  }
  // Select the number for a quiet NaN or a checked source choice.
  if (flags == "number0" || flags == "number1") {
    unsigned I = flags == "number1";
    auto Number = push("G_IS_FPCLASS:1020", A{1}, A{args[I]});
    return push("G_SELECT", A(widths), A{Number, Result, args[1 - I]});
  }
  if (flags.empty())
    return Result;
  if (op == "G_SHL" || op == "G_LSHR" || op == "G_ASHR") {
    auto Checked = Result;
    for (char kind : flags) {
      auto inverse = kind == 'e' ? "G_SHL" : kind == 's' ? "G_ASHR" : "G_LSHR";
      auto Back = push(inverse, A(widths), A{Result, args[1]});
      auto Cond = push("G_ICMP:eq", A{1}, A{Back, args[0]});
      Checked = push("require", A(widths), A{Cond, Checked});
    }
    return Checked;
  }
  if (isDivision(op)) {
    auto Rem = push(op == "G_SDIV" ? "G_SREM" : "G_UREM", A(widths), A(args));
    auto Zero =
        A{"lit", widths[0], std::string((integer(widths[0]) + 3) / 4, '0')};
    auto Exact = push("G_ICMP:eq", A{1}, A{Rem, std::move(Zero)});
    return push("require", A(widths), A{Exact, Result});
  }
  if (flags == "nnan" || flags == "ninf") {
    const auto *Test =
        flags == "nnan" ? "G_IS_FPCLASS:1020" : "G_IS_FPCLASS:507";
    if (!fpArithmetic(op).empty()) {
      auto Valid = push(Test, A{1}, A{Result});
      Result = push("require", A(widths), A{Valid, Result});
    }
    // Check each input as well as the rounded result.
    for (const auto &Arg : args) {
      auto Valid = push(Test, A{1}, A{Arg});
      Result = push("require", A(widths), A{Valid, Result});
    }
    return Result;
  }
  if (flags == "disjoint") {
    auto Common = push("G_AND", A(widths), A(args));
    auto Zero =
        A{"lit", widths[0], std::string((integer(widths[0]) + 3) / 4, '0')};
    auto Valid = push("G_ICMP:eq", A{1}, A{Common, std::move(Zero)});
    return push("require", A(widths), A{Valid, Result});
  }
  if (op == "G_TRUNC") {
    // Each flag checks the original value, independently of the other flag.
    unsigned W = Width(args[0]);
    V Checked = Result;
    for (char Kind : flags) {
      auto Back = push(Kind == 's' ? "G_SEXT" : "G_ZEXT", A{W}, A{Result});
      auto Fits = push("G_ICMP:eq", A{1}, A{args[0], Back});
      Checked = push("require", A(widths), A{Fits, Checked});
    }
    return Checked;
  }
  if (flags == "same" || flags == "nneg") {
    auto W = Width(args[0]);
    auto Bits = flags == "same" ? push("G_XOR", A{W}, A(args)) : args[0];
    auto Cond = push("G_ICMP:sge", A{1},
                     A{Bits, A{"lit", W, std::string((W + 3) / 4, '0')}});
    return push("require", A(widths), A{Cond, Result});
  }
  for (char kind : flags) {
    auto name =
        std::string(kind == 'u' ? "G_U" : "G_S") + op.drop_front(2).str() + "O";
    auto overflow = push(name, A{widths[0], 1}, A(args), 1);
    auto cond = push("G_ICMP:eq", A{1}, A{overflow, A{"lit", 1, "0"}});
    Result = push("require", A(widths), A{cond, Result});
  }
  return Result;
}
} // namespace mir
