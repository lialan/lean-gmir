#pragma once
#include "Graph.h"
namespace mir {
struct IntegerShape {
  unsigned Count = 1, Width = 0;
  std::string location(StringRef Reg, unsigned Lane) const;
};
unsigned aarch64Width(StringRef Reg);
IntegerShape integerShape(StringRef Type, unsigned MaxWidth = 256);
// The largest width of a scalar in an AMDGPU function. Lean has no limit for
// the width of a value, but gmirProgram% (GMIR/Quote.lean) has this one.
inline constexpr unsigned WideScalarLimit = 2048;
// The position that a G_CONSTANT gives to an element insertion or extraction,
// if it is a lane of the vector.
std::optional<unsigned> constantLane(const Graph &G, unsigned I,
                                     unsigned Count);
A regroupLanes(A &Nodes, const A &Source, unsigned InputWidth,
               unsigned OutputWidth);
// The width that the data layout gives to an integral pointer type, or 0. Only
// for captures that do not have the pointer facts of a register.
unsigned pointerWidth(StringRef Type, StringRef Layout);
// The address spaces of MemoryEffect.supported (GMIR/MemoryEffect.lean).
inline bool isMemorySpace(unsigned AS) {
  return AS == 0 || AS == 1 || AS == 3 || AS == 4 || AS == 5;
}
inline bool isNEONPermutation(StringRef Op) {
  return Op == "G_REV32" || Op == "G_REV64" || Op == "G_ZIP1" ||
         Op == "G_ZIP2" || Op == "G_UZP1" || Op == "G_UZP2" || Op == "G_TRN1" ||
         Op == "G_TRN2";
}
// True if operand \p K of \p MI is the condition or the target of a branch.
// LLVM says that S_SETPC_B64 is a branch. Its first operand is the target, and
// the other operands are outputs of the function, as for S_ENDPGM.
inline bool isBranchOperand(const llvm::json::Object &MI, unsigned K) {
  return MI.getBoolean("branch").value_or(false) &&
         !(K && MI.getString("mnemonic") == "S_SETPC_B64");
}
inline bool isPlainLoad(StringRef Op) {
  return Op == "G_LOAD" || Op == "G_SEXTLOAD" || Op == "G_ZEXTLOAD";
}
inline constexpr StringLiteral FrexpPrefix =
    "G_INTRINSIC:amdgcn-amd-amdhsa:gfx1100:ieee-preserve:llvm.amdgcn.frexp.";
inline bool isOverflowPair(StringRef Op) {
  return Op == "G_UADDO" || Op == "G_SADDO" || Op == "G_USUBO" ||
         Op == "G_SSUBO" || Op == "G_UMULO" || Op == "G_SMULO" ||
         Op == "G_UADDE" || Op == "G_SADDE" || Op == "G_USUBE" ||
         Op == "G_SSUBE";
}
// The 65-bit sum of a 64-bit value and the product of two 32-bit values: the
// low 64 bits and the carry (SIInstructions.td, G_AMDGPU_MAD_64_32, and
// AMDGPURegisterBankInfo::applyMappingMAD_64_32). The product has 64 bits, so
// the model is G_UADDO of the product and the third operand.
inline bool isWideMad(StringRef Op) { return Op == "G_AMDGPU_MAD_U64_U32"; }
inline bool isDivRem(StringRef Op) {
  return Op == "G_SDIVREM" || Op == "G_UDIVREM";
}
inline bool isDivision(StringRef Op) {
  return Op == "G_UDIV" || Op == "G_UREM" || Op == "G_SDIV" || Op == "G_SREM";
}
inline bool isAssertion(StringRef Op) {
  return Op == "G_ASSERT_SEXT" || Op == "G_ASSERT_ZEXT" ||
         Op == "G_ASSERT_ALIGN";
}
inline bool isFixedDivision(StringRef Op) {
  return Op == "G_SDIVFIX" || Op == "G_SDIVFIXSAT" || Op == "G_UDIVFIX" ||
         Op == "G_UDIVFIXSAT";
}
// Fixed-point multiplication and division, with a scale operand.
inline bool isFixedPoint(StringRef Op) {
  return Op == "G_SMULFIX" || Op == "G_UMULFIX" || Op == "G_SMULFIXSAT" ||
         Op == "G_UMULFIXSAT" || isFixedDivision(Op);
}
// A fixed-point product without fraction bits, or an empty string. It has no
// rounding. LangRef: "It is undefined behavior if the result value does not fit
// within the range of the fixed point type." So a claim must also prove that
// the product fits, and only bindPrograms makes such a claim.
inline std::string exactProduct(const llvm::json::Object &MI) {
  auto Op = str(MI, "mnemonic");
  if ((Op != "G_SMULFIX" && Op != "G_UMULFIX") || num(MI, "flags") ||
      array(MI, "operands").size() != 4 ||
      obj(array(MI, "operands")[3]).getString("imm") != "0")
    return {};
  return Op + ":0";
}
// The operands of a value opcode relative to its result.
enum class ValueShape {
  Unary,    // one integer with the width of the result
  Binary,   // two operands with the width of the result
  Shift,    // a value and an amount with its own width
  Funnel,   // two values and an amount with its own width
  Fixed,    // two integers and an immediate scale, encoded in the name
  Reverse,  // one integer, bits or bytes in reverse order
  Count,    // one integer, a bit count that fits in the result
  Narrow,   // one wider integer with a saturated result
  Truncate, // one wider operand
  Extend,   // one narrower operand
  Threeway, // two equal operands, a result with at least two bits
};
struct ValueOpcode {
  StringLiteral Name;
  ValueShape Shape;
  StringLiteral Term; // The Expr constructor that GMIR/Decode.lean selects.
};
const ValueOpcode *valueOpcode(StringRef Code);
StringRef reductionOp(StringRef Op);
std::optional<O> bindRegisterBytes(const O &Old, const O &New, bool Reverse,
                                   bool Standalone = false);
// Bounds for a function with fixed vectors whose lanes share a value proof.
// Each argument lane is an input and each operation on a lane is a node.
inline constexpr unsigned LaneInputLimit = 256, LaneNodeLimit = 4096;
// The limits of one rule with vectors. decodeBounded (GMIR/Decode.lean) has the
// same limit for the outputs.
inline constexpr unsigned RuleNodeLimit = 256, RuleOutputLimit = 64;
// The other limits of `decode` there. The search for a library theorem uses
// it, also for the rule of a rewrite on the function path.
inline constexpr unsigned DecodeInputLimit = 16, DecodeNodeLimit = 64,
                          DecodeWidthLimit = 256, DecodeGuardLimit = 256;
// The rule of one lane has at most RuleNodeLimit nodes.
std::optional<O> laneRule(const O &Dag);
void emitLanes(raw_ostream &S, const O &Rule, const O &Whole, bool Refute);
std::string transferTerm(const O &Dag);
void emitRegisterBytes(raw_ostream &OS, const O &Dag);
std::optional<O> bindInterleave(const O &Old, const O &New, bool Standalone);
std::optional<unsigned> storeMismatch(const O &Dag);
A storeWitness(const O &Dag);
void emitInterleave(raw_ostream &OS, const O &Dag);
bool isPolicyRewrite(StringRef Text);
O bindPolicy(StringRef Text);
std::string policyTerm(const O &Dag);
std::string closedRewriteTerm(const O &Dag);
std::string fixedDivisionTerm(const O &Dag);
StringRef countKind(StringRef Op);
inline bool isFPSelection(StringRef Op) {
  return Op == "G_AMDGPU_FMED3" || Op == "G_AMDGPU_CLAMP";
}
StringRef fpRounding(StringRef Op);
StringRef fpExtreme(StringRef Op);
inline StringRef fpArithmetic(StringRef Op) {
  if (Op == "G_FADD")
    return "add";
  if (Op == "G_FSUB")
    return "sub";
  if (Op == "G_FMUL")
    return "mul";
  if (Op == "G_FDIV")
    return "div";
  if (Op == "G_FREM")
    return "rem";
  return {};
}
inline bool isIntToFP(StringRef Op) {
  return Op == "G_SITOFP" || Op == "G_UITOFP";
}
// AMDGPUISD::FFBH_U32 and FFBL_B32: "ctlz with -1 if input is zero" and "cttz
// with -1 if input is zero" (AMDGPUInstrInfo.td).
inline bool isScan(StringRef Op) {
  return Op == "G_AMDGPU_FFBH_U32" || Op == "G_AMDGPU_FFBL_B32";
}
// llvm.amdgcn.sffbh without flags. "v_ffbh_i32, as opposed to v_ffbh_u32"
// (IntrinsicsAMDGPU.td). V_FFBH_I32 and S_FLBIT_I32 select it in each
// generation. The value is AMDGPUGMIR.signScan.
inline constexpr StringLiteral SignScan = "G_INTRINSIC:llvm.amdgcn.sffbh";
// llvm.amdgcn.div.fmas if its condition is true, from expandOperations. The
// operation is FPModed.divFmas.
inline constexpr StringLiteral DivFmas = "G_FMA:divFmas";
// The generic operation of an integer minimum or maximum of three values:
// AMDGPUGMIR.smin3, smax3, umin3 and umax3.
inline StringRef extremeOfThree(StringRef Op) {
  return StringSwitch<StringRef>(Op)
      .Case("G_AMDGPU_SMIN3", "G_SMIN")
      .Case("G_AMDGPU_SMAX3", "G_SMAX")
      .Case("G_AMDGPU_UMIN3", "G_UMIN")
      .Case("G_AMDGPU_UMAX3", "G_UMAX")
      .Default("");
}
inline bool isIntegerMedian(StringRef Op) {
  return Op == "G_AMDGPU_SMED3" || Op == "G_AMDGPU_UMED3";
}
// An approximate operation. GMIR/FPReciprocal.lean has the permitted results.
inline bool isReciprocal(StringRef Op) { return Op == "G_AMDGPU_RCP_IFLAG"; }
// The same operation with the exact result of the device
// (GMIR/DeviceReciprocal.lean). This is a suffix of the program operation.
constexpr StringLiteral DeviceResult = "!device";
inline bool isDeviceReciprocal(StringRef Op) {
  return Op.consume_back(DeviceResult) && isReciprocal(Op);
}
// The byte that G_AMDGPU_CVT_F32_UBYTE0 to UBYTE3 converts to binary32.
inline std::optional<unsigned> convertedByte(StringRef Op) {
  unsigned Byte;
  if (!Op.consume_front("G_AMDGPU_CVT_F32_UBYTE") ||
      Op.getAsInteger(10, Byte) || Byte > 3)
    return std::nullopt;
  return Byte;
}
inline bool isFPToInt(StringRef Op) {
  return Op == "G_FPTOSI" || Op == "G_FPTOUI" || Op == "G_FPTOSI_SAT" ||
         Op == "G_FPTOUI_SAT";
}
inline bool isFPBound(StringRef Op) {
  return Op == "G_FMINNUM" || Op == "G_FMAXNUM" || Op == "G_FMINNUM_IEEE" ||
         Op == "G_FMAXNUM_IEEE" || Op == "G_AMDGPU_FMED3";
}
unsigned positiveNormal(unsigned Width, const V &Arg);
bool validFPBound(StringRef Op, unsigned Width, const A &Args);
bool hasPackedOutputs(const O &Dag);
bool isModularSum(const A &Nodes);
StringRef reassociationOp(const O &Dag);
bool isConstantSelection(const A &Nodes);
std::set<unsigned> referencedInputs(const O &Dag);
StringRef fpPredicateName(unsigned Pred);
std::optional<unsigned> neonFPredicate(StringRef Op);
std::string scalarOp(const O &MI);
std::string fpProgramOp(const O &MI);
// The same, with the facts of the function for an operation that needs them.
std::string fpProgramOp(const Graph &, unsigned);
unsigned allowedFPClasses(StringRef Flags);
// The flags of an instruction that can make its result poison in LLVM and that
// no model reads for this opcode, with the opcode: "nnan on G_OR".
std::string unmodeledFlags(const O &MI);
// The first instruction with such a flag: its number and the text.
std::optional<std::pair<unsigned, std::string>>
findUnmodeledFlag(const O &Facts);
// The reason of a direction that has such a flag on its new side.
std::string unmodeledFlagReason(StringRef Flag);
std::string scalarOp(const Graph &, unsigned);
V appendScalar(A &, StringRef, const A &, const A &);
struct DivisionGuards {
  A Conditions[2];
  void record(A &, bool, StringRef, unsigned, const A &);
  A roots(A &, const A &, const A &, bool);
};
V program(const Graph &, const std::map<std::string, unsigned> &, StringRef,
          bool Mixed = false, bool PickAddress = false, bool FP = false,
          unsigned VolatilePrefix = 0);
V splicePlan(A &, const O &, const A &);
void refuteTuple(raw_ostream &, const O &, const O *);
void emitBadReturn(raw_ostream &, const O *, StringRef);
void linkProgram(raw_ostream &, const A &, const A &, bool, const O *, bool,
                 const O *);
void requireRanges(const V &Binding);
void emitRangedPrograms(raw_ostream &, const A &Pair, const A &Inputs);
void linkRangedProgram(raw_ostream &, const A &Pair, const A &Inputs,
                       bool Refute);
void emitWaveClaim(raw_ostream &, const O &, bool Choice, bool Negative);
void emitWaveProof(raw_ostream &, const O &, bool);
bool isOpaqueFunction(StringRef Op);
// The operation has a model, but not in each function. G_FLDEXP has one only if
// its first operand is not a NaN. G_AMDGPU_RCP_IFLAG has one only on the new
// side.
inline bool isPartialOperation(StringRef Op) {
  return Op == "G_FLDEXP" || isReciprocal(Op);
}
struct OpaquePair {
  Pair Pairing;
  A Operations;
  std::string Unsupported, Unproved;
};
// \p Partial adds the operations of isPartialOperation to the tier. They then
// have no model in this pair.
std::optional<OpaquePair> bindOpaque(const Pair &P, bool Partial);
const A *opaquePrograms(const O &Binding);
// The pair after the replacement of each instruction that LLVM defines by
// other ones. `FreeOrder` lists the reductions of the old side for which one
// permitted order was selected. `Origin` has the original instructions.
// The registers of a claim with the inputs of the function, and the two
// registers with the bounds of an object.
inline constexpr unsigned EntryBase = 1 << 20, ObjectBase = 1 << 21;
// The registers with the high bits of the old extensions, after all others.
inline constexpr unsigned OpenBase = EntryBase + (1 << 16);
// A counterexample states an object with less than this number of bytes. The
// kernel looks at each byte, and 5000 bytes need about one second.
inline constexpr unsigned ObjectLimit = 1 << 14;
struct ExpandedPair {
  Pair Pairing;
  O Analysis, Location;
  A FreeOrder;
  std::string Unsupported;
  std::vector<unsigned> Origin[2];
  // The equal ranges of a copy have two rules. A part of a copy has more than
  // one byte.
  bool OpenRanges = false, WideCopy = false;
  // A side has an AMDGPU intrinsic with steps in generic opcodes.
  bool Intrinsics = false;
  // The words of a launch in the input registers of the workitem numbers.
  A Launch;
  // The accesses of a function with an atomic access, if both sides have equal
  // ones. `Unproved` has the reason if they are different.
  std::optional<O> Atomics;
  A AccessNames[2];
  std::string Unproved;
  // The divided form with `inbounds`, for each side: the instruction that
  // defines the pointer, the sums with `inbounds`, and the sums with a flag.
  // `Ends` and `Accesses` have ranges that the object contains if the side has
  // no undefined behavior: the offset from the pointer and the size. `Blocks`
  // has the accesses with their aligned blocks, for AMDGPU.
  struct ObjectRows {
    unsigned Root;
    std::vector<unsigned> InBounds, Kept;
    std::vector<std::pair<uint64_t, uint64_t>> Ends, Accesses, Blocks;
  };
  std::optional<std::array<ObjectRows, 2>> Object;
};
// `Exact`: give steps to the exact intrinsics of AMDGPU.
std::optional<ExpandedPair> expandOperations(const Pair &P, const O &Analysis,
                                             bool Exact = true);
// Can a launch give the input values of this counterexample?
bool isLaunch(const O &Binding, const A &Inputs);
// The mode of the function for a format: IEEE, with preserved denormals.
bool preservesIEEE(const O &Facts, unsigned Width);
// The object condition of `inbounds`, as an operation without a known meaning.
// No opcode of LLVM has a period in its name.
constexpr llvm::StringLiteral InBoundsCheck = "G_PTR_ADD.inbounds";
// The name of an unknown value that an atomic operation reads, see Expand.cpp.
constexpr llvm::StringLiteral MemoryValue = "memory value";
// The pair without `nusw` and `inbounds`, if a function has one of these flags
// and the expansion keeps their complete meaning.
std::optional<ExpandedPair> expandPointerFlags(const Pair &P,
                                               const O &Analysis);
// The pair with the form that keeps each access at its place, if one side has
// one load or store, and the other side has smaller accesses of the same kind
// at one pointer plus constants. Also if each side has one load, and the new
// one reads no other byte. This only selects the claim: dividedOK in
// GMIR/MemorySplit.lean checks the bytes, the alignment and the values. With
// `inbounds` on a sum, the claim has the object of the pointer, see
// GMIR/MemoryObjects.lean.
std::optional<ExpandedPair> selectDivided(const Pair &P, const O &Analysis);
// The pair with an integer type for each pointer that is only a value, if a
// function loads such a pointer. An address keeps its pointer type.
std::optional<ExpandedPair> selectPointerValues(const Pair &P,
                                                const O &Analysis);
// The pair with each load from address space 6 as a load from address space 4,
// if the two sides have no other use of these pointers that needs a model.
std::optional<ExpandedPair> expandShortPointers(const Pair &P,
                                                const O &Analysis);
// The accesses that use pointers into one object: copies, sums and masks of the
// same entry registers, in one address space. Volatile and atomic accesses are
// not here. Each row has the number of the instruction, the number of the
// group, and the index width of the captured pointer if it is not the width of
// the address. A group without this width is here only if it can have bytes
// between its accesses, or if it has loads and stores. A group with this width
// is here if it has two accesses: the width also limits the addresses of
// accesses without bytes between them. This selects the condition of a
// counterexample (MemoryProgram.grantsSpans in GMIR/MemoryRefute.lean). An
// error here cannot give PROVED, and a missing or a wrong row cannot give a
// REFUTED that is not there without this condition.
struct ObjectAccesses {
  A Groups;
  bool Hole = false;
};
ObjectAccesses objectAccesses(const O &Facts);
// The model of floating-point operations with memory has no condition about the
// object of a pointer. Is a counterexample in this direction not possible for
// that reason? This is so if the old side has two accesses through one pointer
// of address space 6. A counterexample could have addresses that one object
// cannot contain: a sum goes around the end of the address space, or the
// distance of two accesses is half of the address space.
bool shortObjects(const O &Binding);
// The number of an instruction and the reason, if a value that depends on a
// register without a value has more than one use, and splitUndefined does not
// give each use another value.
std::optional<std::pair<unsigned, std::string>> sharedUndefined(const O &Facts);
std::optional<std::pair<unsigned, std::string>>
sharedUndefined(const O &Function, unsigned Inputs, ArrayRef<StringRef> Returns,
                bool EachUse);
// LLVM has two readings for a value that depends on a G_IMPLICIT_DEF: it is one
// value for all uses, or each use has another value. `Every`: the readings
// differ for one side of the pair. `Trap`: this side branches on such a value
// or uses it as an address, and this is undefined behavior.
struct UndefinedReading {
  bool Every = false, Trap = false;
  unsigned Row = 0;
  std::string Reason;
};
// Give each use of a G_IMPLICIT_DEF a definition of its own. For a side with
// `Every`, also give each use of a value that depends on one an arbitrary
// value. Nothing, if no side changes.
std::optional<ExpandedPair> splitUndefined(const Pair &P, const O &Analysis,
                                           std::array<bool, 2> Every,
                                           UndefinedReading (&Readings)[2]);
// Make a G_PHI without flags and a G_SELECT with its flags from each
// floating-point G_PHI. `Origin` gives the original number of each instruction.
V splitPhis(const O &Facts, std::vector<unsigned> &Origin);
// G_MEMCPY, G_MEMMOVE, G_MEMSET, G_BZERO and the inline forms. Their memory
// operands do not have the length: IRTranslator gives each one the size 1.
bool isBlock(llvm::StringRef Op);
// The number of bytes, if it is a constant.
std::optional<uint64_t> blockLength(const O &Facts, const O &MI);
StringRef atomicUse(const V &Endpoint);
void appendOpaque(const A &Operations, unsigned MI,
                  const std::map<std::string, unsigned> &Entry,
                  const std::map<unsigned, IntegerShape> &Shapes,
                  std::map<unsigned, unsigned> &Registers, A &Insts, A &Table);
std::string opaqueClaim(const O &Binding);
// The exit of a program with a virtual interface. The capture cannot make it.
inline constexpr StringLiteral InterfaceExit = "INTERFACE_RET";
// The floating-point environment of a virtual interface.
inline constexpr StringLiteral InterfaceEnvironment = "ieee-preserve";
O interfaceTarget();
std::string bindInterface(Pair &P, const O &Interface);
void linkInterface(raw_ostream &, const A &Programs, const A &Inputs,
                   bool Refute, bool Division, bool Physical = false);
// Each physical live-in of a function is one arbitrary defined word that both
// sides share. The inputs of a virtual interface can be poison.
inline constexpr StringLiteral EntryPolicy = "gmir-entry-v2";
void emitEntryContract(raw_ostream &, const A &Widths);
// The premise of a counterexample about its inputs, its evidence for the state
// of the witness, and the argument that gives it to the query. With notNull
// in the binding, no pointer in the inputs is null. Entries is for a
// state that is the list of the witness.
struct InputPremise {
  std::string Holds, Evidence, Query;
};
InputPremise inputPremise(const O &Binding, StringRef Contract, bool Entries);
std::optional<O> assumeEntryPolicy(const O &Binding);
V bindGMIR(const Pair &P, const O &Analysis, O &Location, StringRef Profile,
           bool ComposeRegions);
// The binding states one permitted behavior of the old side. A proof is valid,
// but a counterexample or a claim with swapped sides is not.
bool selectsSource(const O &Binding);
// The reason of an open claim, if the readings of an undefined value differ.
std::string undefinedReason(StringRef Uses);
// Swap the two programs of a choice or memory claim. A claim that fixes the
// choices of one direction needs a new binding instead.
bool needsReverseBinding(const O &Binding);
// The pair with its sides exchanged, and the analysis of that pair.
std::pair<Pair, O> reversePair(const Pair &P, const O &Analysis);
void reverseEffects(O &Binding);
std::optional<O> bindConditions(const O &Old, const O &New);
void emitConditions(raw_ostream &OS, const O &Binding, bool Refute,
                    const A *Inputs);
V bindSelected(const O &Old, const O &New, bool Cross, O &Location);
std::string selectedSource(const O &Binding, bool Refute, const A *Inputs);
std::string laneQuery(const A &Pairs);
std::string leanSource(const O &Binding, bool Refute,
                       const A *Witness = nullptr, StringRef SavedClaim = {});
} // namespace mir
