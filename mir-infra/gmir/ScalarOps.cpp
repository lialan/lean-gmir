#include "Licence.h"
#include "Preserved.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/FloatingPointMode.h"
#include "llvm/ADT/StringExtras.h"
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
      // The two results of G_FMODF, from expandOperations.
      .Case("G_FMODF:fraction", "modfFraction")
      .Case("G_FMODF:integer", "modfInteger")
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

// The value opcodes of the function path. Acceptance, the operand checks and
// the independent program use this one table. An opcode without a row has no
// program term, so it cannot be accepted. A deterministic function proof has a
// link theorem: Lean decodes the DAG by the opcode name, and the kernel checks
// that the term in a row gives the same value. A program without a link
// theorem, for example an ordered store, depends on the term alone. Three
// decisions of this file reach the DAG and the program, so the kernel cannot
// find an error in them: the lane operation of a reduction, the barrier as a
// COPY and the scale of an exact fixed-point product.
// A new opcode in GMIR/Decode.lean with one of these shapes needs only a row.
static constexpr ValueOpcode ValueOpcodes[] = {
    {"G_ABS", ValueShape::Unary, ".abs"},
    {"G_ADD", ValueShape::Binary, ".bin .add"},
    {"G_SUB", ValueShape::Binary, ".bin .sub"},
    {"G_MUL", ValueShape::Binary, ".bin .mul"},
    {"G_AND", ValueShape::Binary, ".bin .and"},
    {"G_OR", ValueShape::Binary, ".bin .or"},
    {"G_XOR", ValueShape::Binary, ".bin .xor"},
    {"G_UMIN", ValueShape::Binary, ".bin .umin"},
    {"G_UMAX", ValueShape::Binary, ".bin .umax"},
    {"G_SMIN", ValueShape::Binary, ".bin .smin"},
    {"G_SMAX", ValueShape::Binary, ".bin .smax"},
    {"G_UADDSAT", ValueShape::Binary, ".bin .uaddsat"},
    {"G_SADDSAT", ValueShape::Binary, ".bin .saddsat"},
    {"G_USUBSAT", ValueShape::Binary, ".bin .usubsat"},
    {"G_SSUBSAT", ValueShape::Binary, ".bin .ssubsat"},
    {"G_UMULH", ValueShape::Binary, ".bin .umulh"},
    {"G_SMULH", ValueShape::Binary, ".bin .smulh"},
    {"G_UAVGFLOOR", ValueShape::Binary, ".bin .uavgfloor"},
    {"G_UAVGCEIL", ValueShape::Binary, ".bin .uavgceil"},
    {"G_SAVGFLOOR", ValueShape::Binary, ".bin .savgfloor"},
    {"G_SAVGCEIL", ValueShape::Binary, ".bin .savgceil"},
    {"G_ABDS", ValueShape::Binary, ".bin .abds"},
    {"G_ABDU", ValueShape::Binary, ".bin .abdu"},
    {"G_CLMUL", ValueShape::Binary, ".bin .clmul"},
    {"G_CLMULH", ValueShape::Binary, ".bin .clmulh"},
    {"G_CLMULR", ValueShape::Binary, ".bin .clmulr"},
    {"G_PEXT", ValueShape::Binary, ".bin .pext"},
    {"G_PDEP", ValueShape::Binary, ".bin .pdep"},
    {"G_SHL", ValueShape::Shift, ".shl"},
    {"G_LSHR", ValueShape::Shift, ".lshr"},
    {"G_ASHR", ValueShape::Shift, ".ashr"},
    {"G_ROTL", ValueShape::Shift, ".rotateBy true"},
    {"G_ROTR", ValueShape::Shift, ".rotateBy false"},
    {"G_SSHLSAT", ValueShape::Shift, ".shlSat true"},
    {"G_USHLSAT", ValueShape::Shift, ".shlSat false"},
    {"G_FSHL", ValueShape::Funnel, ".funnelShift true"},
    {"G_FSHR", ValueShape::Funnel, ".funnelShift false"},
    {"G_SMULFIX:0", ValueShape::Fixed, ".fix ⟨true,false,false⟩ 0 false false"},
    {"G_UMULFIX:0", ValueShape::Fixed,
     ".fix ⟨false,false,false⟩ 0 false false"},
    {"G_SMULFIXSAT:0", ValueShape::Fixed,
     ".fix ⟨true,false,true⟩ 0 false false"},
    {"G_UMULFIXSAT:0", ValueShape::Fixed,
     ".fix ⟨false,false,true⟩ 0 false false"},
    {"G_BITREVERSE", ValueShape::Reverse, ".reverse false"},
    {"G_BSWAP", ValueShape::Reverse, ".reverse true"},
    {"G_CTPOP", ValueShape::Count, ".count .population"},
    {"G_CTLS", ValueShape::Count, ".count .sign"},
    {"G_CTLZ", ValueShape::Count, ".count .leading"},
    {"G_CTTZ", ValueShape::Count, ".count .trailing"},
    {"G_CTLZ_ZERO_POISON", ValueShape::Count, ".count .leadingNZ"},
    {"G_CTTZ_ZERO_POISON", ValueShape::Count, ".count .trailingNZ"},
    {"G_TRUNC_SSAT_S", ValueShape::Narrow, ".truncSat .signed"},
    {"G_TRUNC_SSAT_U", ValueShape::Narrow, ".truncSat .signedToUnsigned"},
    {"G_TRUNC_USAT_U", ValueShape::Narrow, ".truncSat .unsigned"},
    {"G_TRUNC", ValueShape::Truncate, ".resize false"},
    {"G_ZEXT", ValueShape::Extend, ".resize false"},
    {"G_SEXT", ValueShape::Extend, ".resize true"},
    {"G_SCMP", ValueShape::Threeway, ".cmp3 true"},
    {"G_UCMP", ValueShape::Threeway, ".cmp3 false"},
};

const ValueOpcode *valueOpcode(StringRef Code) {
  const auto *It = llvm::find_if(
      ValueOpcodes, [&](const ValueOpcode &Op) { return Op.Name == Code; });
  return It == std::end(ValueOpcodes) ? nullptr : It;
}

// The lane operation of an integer reduction. Op.reduces proves that these
// operations are associative and commutative, so the lane order is free.
StringRef reductionOp(StringRef Op) {
  if (!Op.consume_front("G_VECREDUCE_"))
    return {};
  for (const auto &Lane : ValueOpcodes)
    if (Lane.Shape == ValueShape::Binary && Lane.Name.drop_front(2) == Op)
      return Lane.Name;
  return {};
}

StringRef countKind(StringRef Op) {
  const auto *Count = valueOpcode(Op);
  return Count && Count->Shape == ValueShape::Count
             ? Count->Term.drop_front(StringRef(".count .").size())
             : StringRef();
}

static constexpr std::pair<unsigned, StringLiteral> PoisonFlags[] = {
    {MachineInstr::NoUWrap, "nuw"},   {MachineInstr::NoSWrap, "nsw"},
    {MachineInstr::NoUSWrap, "nusw"}, {MachineInstr::InBounds, "inbounds"},
    {MachineInstr::IsExact, "exact"}, {MachineInstr::Disjoint, "disjoint"},
    {MachineInstr::NonNeg, "nneg"},   {MachineInstr::FmNoNans, "nnan"},
    {MachineInstr::FmNoInfs, "ninf"}, {MachineInstr::SameSign, "samesign"},
};
static constexpr unsigned poisonFlags() {
  unsigned All = 0;
  for (const auto &Entry : PoisonFlags)
    All |= Entry.first;
  return All;
}
static_assert(poisonFlags() == MachineInstr::getPoisonGeneratingFlags(),
              "a poison flag of LLVM has no name here");

// The flags in PoisonFlags that a model of a function reads, for each opcode.
// LLVM gives such a flag a meaning on each opcode: for example, isKnownNeverNaN
// reads nnan on any instruction. An opcode that is not here has no such flag.
// So a new opcode or a new flag is refused, also if a model accepts it. A model
// can read fewer flags than this list, and then it refuses the others.
static unsigned modeledFlags(StringRef Op) {
  constexpr unsigned Wrap = MachineInstr::NoUWrap | MachineInstr::NoSWrap;
  constexpr unsigned Value = MachineInstr::FmNoNans | MachineInstr::FmNoInfs;
  // The name of an operation without a known meaning contains its flags.
  if (isOpaqueFunction(Op) || isOpaqueEvent(Op) || isPartialOperation(Op))
    return poisonFlags();
  if (!fpArithmetic(Op).empty() || !fpRounding(Op).empty())
    return Value;
  if (!fpExtreme(Op).empty() || isFPBound(Op))
    return MachineInstr::FmNoNans;
  return StringSwitch<unsigned>(Op)
      .Cases({"G_ADD", "G_SUB", "G_MUL", "G_SHL", "G_TRUNC"}, Wrap)
      // The machine instructions of bindSelected.
      .Cases({"V_ADD_U32_e32", "V_ADD_U32_e64"}, Wrap)
      .Cases({"G_LSHR", "G_ASHR", "G_SDIV", "G_UDIV"}, MachineInstr::IsExact)
      .Case("G_PTR_ADD", MachineInstr::NoUWrap | MachineInstr::NoUSWrap |
                             MachineInstr::InBounds)
      .Case("G_OR", MachineInstr::Disjoint)
      .Case("G_ZEXT", MachineInstr::NonNeg)
      .Case("G_ICMP", MachineInstr::SameSign)
      .Case("G_UITOFP", MachineInstr::NonNeg | Value)
      .Cases({"G_SITOFP", "G_FABS", "G_FNEG", "G_FMA", "G_FSQRT"}, Value)
      .Cases({"G_FPEXT", "G_FPTRUNC", "G_FCANONICALIZE", "G_FMODF"}, Value)
      .Cases({"G_FCMP", "G_SELECT", "G_PHI"}, Value)
      .Cases({"G_VECREDUCE_SEQ_FADD", "G_VECREDUCE_SEQ_FMUL"}, Value)
      // fract and fmul.legacy, and the intrinsics without a known meaning.
      .Case("G_INTRINSIC", Value)
      .Case("G_FCOPYSIGN", MachineInstr::FmNoNans)
      .Default(0);
}

static bool isNSZExtreme(StringRef Op, unsigned Flags) {
  return (Flags & MachineInstr::FmNsz) && !fpExtreme(Op).empty() &&
         !Op.ends_with("_IEEE");
}

std::string unmodeledFlags(const O &MI) {
  auto Op = str(MI, "mnemonic");
  unsigned Flags = num(MI, "flags");
  // The nsz expansion also checks the operands and result for infinity.
  if (isNSZExtreme(Op, Flags))
    Flags &= ~MachineInstr::FmNoInfs;
  Flags &= poisonFlags();
  if (Flags)
    Flags &= ~modeledFlags(Op);
  std::string Names;
  for (const auto &[Flag, Name] : PoisonFlags)
    if (Flags & Flag)
      Names += (Name + " ").str();
  return Names.empty() ? Names : Names + "on " + Op;
}

std::optional<std::pair<unsigned, std::string>>
findUnmodeledFlag(const O &Facts, const O &Binding, bool New) {
  for (auto [I, MI] : llvm::enumerate(array(Facts, "mi"))) {
    auto Flags = unmodeledFlags(obj(MI));
    if (Flags.empty())
      continue;
    // Only the scalar programs that emitted both checks read nnan on OR.
    // A different model or a second, unguarded OR must still fail closed.
    if (Flags == "nnan on G_OR" && !Binding.get("refutation")) {
      auto Kind = Binding.getString("kind");
      const auto *Sides = Kind == "Rule"     ? Binding.getArray("programs")
                          : Kind == "Choice" ? Binding.getArray("effects")
                                             : nullptr;
      const auto *Side = Sides ? (*Sides)[New].getAsObject() : nullptr;
      const auto *Insts = Side ? Side->getArray("insts") : nullptr;
      if (Insts && llvm::any_of(*Insts, [Index = I](const V &Step) {
            const auto &Inst = arr(Step);
            return Inst[0] == Index && Inst[3] == "G_OR!nnan!disjoint";
          }))
        continue;
    }
    return std::pair(unsigned(I), std::move(Flags));
  }
  return std::nullopt;
}

std::string unmodeledFlagReason(StringRef Flag) {
  return ("unsupported flag " + Flag +
          ": the flag can make the result poison, and the tool has no model of "
          "it")
      .str();
}

// LegalizerHelper::lowerFCopySign carries nnan onto the final integer OR.
// Its operands are the magnitude and a signed zero, so the magnitude and
// the result have the same NaN classification.
static bool isCopySignOr(const Graph &G, unsigned I) {
  const auto &N = G.nodes[I];
  if (N.inputs.size() != 2 || N.defs.size() != 1)
    return false;
  const auto &Type = arr(G.RegisterAttrs.at(N.defs[0]))[0];
  if (Type != "i16" && Type != "i32")
    return false;
  auto HasMask = [&](unsigned Def, StringRef Mask) {
    if (Def >= G.nodes.size() || G.nodes[Def].op != "G_AND" ||
        G.nodes[Def].inputs.size() != 2)
      return false;
    unsigned C = G.nodes[Def].inputs[1].def;
    if (C >= G.nodes.size() || G.nodes[C].op != "G_CONSTANT")
      return false;
    const auto &Ops = array(G.mi(C), "operands");
    return Ops.size() == 2 && obj(Ops[1]).getString("bits") == Mask;
  };
  return HasMask(N.inputs[0].def, Type == "i16" ? "7fff" : "7fffffff") &&
         HasMask(N.inputs[1].def, Type == "i16" ? "8000" : "80000000");
}

// Only use predicates and flag combinations with an explicit Lean encoding.
// Keep flags on the program instruction. The expression graph below gives
// them an equivalent representation in GMIR's existing Rule grammar.
std::string scalarOp(const Graph &G, unsigned I) {
  // Binding requires integral pointers and equal index and register widths.
  auto Op = scalarOp(G.mi(I));
  if (Op == "G_OR!disjoint" &&
      (num(G.mi(I), "flags") & MachineInstr::FmNoNans) && isCopySignOr(G, I))
    return "G_OR!nnan!disjoint";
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
  // LangRef, getelementptr, "nuw": the unsigned sum of the address and the
  // offset does not wrap the index type. This is the meaning of nuw on G_ADD.
  // The other pointer flags have an expansion only (expandPointerFlags).
  if (Op.empty() && G.nodes[I].op == "G_PTR_ADD" &&
      num(G.mi(I), "flags") == MachineInstr::NoUWrap)
    return "G_ADD!u";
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
  auto Op = str(MI, "mnemonic");
  if (!Flags)
    return Op == "G_PTR_ADD" ? "G_ADD" : scalarOp(MI);
  // Only nnan, ninf and reassoc affect fcmp. Keep rejecting reassoc.
  if (Op == "G_FCMP")
    Flags &= ~(MachineInstr::FmNsz | MachineInstr::FmArcp |
               MachineInstr::FmContract | MachineInstr::FmAfn);
  // The program records these flags apart from the operation (Licence.cpp).
  if (unsigned Rewrites = rewriteFlags(MI)) {
    O Plain = MI;
    Plain["flags"] = Flags & ~Rewrites;
    return fpProgramOp(Plain);
  }
  if (Flags &
      ~(MachineInstr::FmNsz | MachineInstr::FmNoNans | MachineInstr::FmNoInfs))
    return scalarOp(MI);
  if (Op == "G_FCMP") {
    O Compare = MI;
    Compare["flags"] = 0;
    Op = scalarOp(Compare);
    if (Op.empty())
      return {};
  } else if (Op == "G_SELECT") {
  } else if (isIntToFP(Op)) {
    if (Flags & MachineInstr::FmNsz)
      return {};
  } else if (fpArithmetic(Op).empty() && fpRounding(Op).empty() &&
             !isNSZExtreme(Op, Flags) && Op != "G_FABS" && Op != "G_FNEG" &&
             Op != "G_FMA" && Op != "G_FSQRT" && Op != "G_FPEXT" &&
             Op != "G_FPTRUNC" && Op != "G_FCANONICALIZE") {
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

// True gives G_AMDGPU_RCP_IFLAG the exact result of the device on the CPUs of
// hasDeviceResult. False keeps each result within 1 ulp for each CPU. The only
// source of the last bit is rcpF32Bits, the rocjitsu model for gfx1100 and
// gfx1201. No hardware measurement of each operand is known, so this is off
// until the owner accepts the source. The proofs of division and remainder of
// 25 to 32 bits depend on it: without it they are UNKNOWN. The constant
// DEVICE_RESULT of tests/integer-lowering.py must have the same value.
static constexpr bool UseDeviceReciprocal = false;

// The meaning rests on the rocjitsu model of the reciprocal. Its source says that
// it reproduces each normalized reciprocal "captured on physical gfx1100 and
// gfx1201" (math/rcp_model.h). Other CPUs of the same generations have no such
// statement.
// The quiet bit of a NaN result depends on the IEEE mode. So the operand must
// be the result of an integer conversion, which is not a NaN.
static bool hasDeviceResult(const Graph &G, const Node &N) {
  return UseDeviceReciprocal && isReciprocal(N.op) &&
         is_contained({"gfx1100", "gfx1201"}, str(G.facts, "cpu")) &&
         N.inputs.size() == 1 && N.inputs[0].def < G.nodes.size() &&
         isIntToFP(G.nodes[N.inputs[0].def].op);
}

std::string fpProgramOp(const Graph &G, unsigned I) {
  auto Op = fpProgramOp(G.mi(I));
  if (!Op.empty() && hasDeviceResult(G, G.nodes[I]))
    Op += DeviceResult;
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
    if (Ops.size() == 3 &&
        obj(Ops[1]).getString("intrinsic") == "llvm.amdgcn.sffbh" &&
        obj(Ops[1]).getInteger("intrinsicID") == Intrinsic::amdgcn_sffbh)
      return SignScan.str();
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
  // The barrier only stops constant folding. Its value is its operand.
  if (!Flags && Op == "G_CONSTANT_FOLD_BARRIER")
    return "COPY";
  // Without fraction bits a saturating product is exact, so the unspecified
  // rounding direction and overflow behavior have no effect.
  if (Op == "G_SMULFIXSAT" || Op == "G_UMULFIXSAT") {
    const auto &Operands = array(MI, "operands");
    if (Flags || Operands.size() != 4 ||
        obj(Operands[3]).getString("imm") != "0")
      return {};
    return Op + ":0";
  }
  // No model reads this flag on a select. Some pre-legalizer MIR has it.
  // bindGMIR limits the claims of such a function (modeledFlags).
  if (Op == "G_SELECT" && Flags == MachineInstr::IsExact)
    return Op;
  // Only the graph can identify the masked OR of a lowered G_FCOPYSIGN.
  // findUnmodeledFlag limits claims for every other OR with nnan.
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
  // AMDGPUGMIR.scan_select: a count, and all ones for zero.
  if (isScan(op)) {
    require(widths.size() == 1 && args.size() == 1, "invalid bit scan");
    unsigned W = Width(args[0]);
    auto Zero = push("G_ICMP:eq", A{1},
                     A{args[0], A{"lit", W, std::string((W + 3) / 4, '0')}});
    auto Count = push(op == "G_AMDGPU_FFBH_U32" ? "G_CTLZ" : "G_CTTZ",
                      A(widths), A(args));
    return push("G_SELECT", A(widths),
                A{Zero, A{"lit", 32, "ffffffff"}, Count});
  }
  // AMDGPUGMIR.signScan_select: one more than the count of the redundant sign
  // bits, and all ones if each bit is equal to the sign bit.
  if (op == SignScan) {
    auto Count = push("G_CTLS", A(widths), A(args));
    auto Equal =
        push("G_ICMP:eq", A{1}, A{Count, A{"lit", 32, "0000001f"}});
    auto Next = push("G_ADD", A(widths), A{Count, A{"lit", 32, "00000001"}});
    return push("G_SELECT", A(widths),
                A{Equal, A{"lit", 32, "ffffffff"}, Next});
  }
  // AMDGPUGMIR.byte_value: the byte and its exact conversion.
  if (auto Byte = convertedByte(op)) {
    auto Word = [](unsigned Value) {
      return A{"lit", 32, utohexstr(Value, /*LowerCase=*/true, 8)};
    };
    auto Shifted = push("G_LSHR", A{32}, A{args[0], Word(8 * *Byte)});
    auto Bits = push("G_AND", A{32}, A{Shifted, Word(255)});
    return push("G_UITOFP", A(widths), A{Bits});
  }
  if (StringRef Binary = extremeOfThree(op); !Binary.empty()) {
    require(args.size() == 3 && widths.size() == 1,
            "invalid three-input min/max");
    auto Pair = push(Binary, A(widths), A{args[0], args[1]});
    return push(Binary, A(widths), A{Pair, args[2]});
  }
  // This is AMDGPUGMIR.median for all argument orders, including poison.
  if (isIntegerMedian(op)) {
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
  if (flags == "nnan!disjoint") {
    auto Number = push("G_IS_FPCLASS:1020", A{1}, A{Result});
    Result = push("require", A(widths), A{Number, Result});
    flags = "disjoint";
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
