//===- ScalarProjection.cpp - Project scalar instructions -----------------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//
#include "ScalarProjection.h"
#include "FloatFlow.h"
#include "Licence.h"
#include "Preserved.h"
#include "Projection.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/CodeGen/MachineMemOperand.h"
#include "llvm/CodeGen/MachineOperand.h"
#include "llvm/IR/DataLayout.h"
#include "llvm/IR/InstrTypes.h"
#include "llvm/IR/Intrinsics.h"
#include "llvm/IR/IntrinsicsAMDGPU.h"
#include "llvm/Support/MathExtras.h"
#include "llvm/TargetParser/Triple.h"
#include <numeric>

namespace mir {
static bool pairReg(StringRef name) {
  return name.starts_with("VGPR") && registerUnits(name).size() == 2;
}

// An AArch64 bank says where the bits of a value are. The value has the width
// of its LLT, and a COPY between banks keeps the bits. So a bank needs only
// space for the value. GPR can also hold a pair of X registers (128 bits), but
// no rule needs it.
static bool fitsAArch64Bank(const O &Register, unsigned Count, unsigned Width) {
  auto Bank = Register.getString("bank");
  return Bank == "GPR"   ? Count == 1 && Width <= 64
         : Bank == "FPR" ? Count * Width <= 128
                         : false;
}

namespace {
// Size bits of a lane that has Width bits, from the bit Low.
struct FieldPiece {
  V Lane;
  unsigned Width, Low, Size;
};
} // namespace

// Concatenate the pieces of one result lane, lowest first. The lane is poison
// only if a lane with one of these bits is poison.
static V joinPieces(A &Nodes, ArrayRef<FieldPiece> Pieces, unsigned W) {
  auto Word = [](const APInt &Value) -> V {
    SmallString<64> Bits;
    Value.toStringUnsigned(Bits, 16);
    unsigned Digits = (Value.getBitWidth() + 3) / 4;
    return A{"lit", Value.getBitWidth(),
             std::string(Digits - Bits.size(), '0') + Bits.str().lower()};
  };
  auto Slice = [&](const FieldPiece &P) -> V {
    if (P.Size == P.Width)
      return P.Lane;
    if (P.Size >= 8 && P.Width % P.Size == 0 && P.Low % P.Size == 0)
      return regroupLanes(Nodes, A{P.Lane}, P.Width, P.Size)[P.Low / P.Size];
    V Bits = P.Lane;
    if (P.Low)
      Bits = appendScalar(Nodes, "G_LSHR", A{P.Width},
                          A{Bits, Word(APInt(32, P.Low))});
    return appendScalar(Nodes, "G_TRUNC", A{P.Size}, A{Bits});
  };
  if (Pieces.size() == 1)
    return Slice(Pieces[0]);
  // An insertion keeps the other bits of its source lane in their places.
  // lowerInsert gives a mask for such a field, and words for a field of words.
  unsigned Unit = W, At = 0;
  bool Keeps = false;
  for (const auto &P : Pieces) {
    Unit = std::gcd(Unit, std::gcd(P.Width, std::gcd(P.Low, P.Size)));
    Keeps |= P.Width == W && P.Low == At;
    At += P.Size;
  }
  if (Unit >= (Keeps ? 32 : 8)) {
    A Parts;
    for (const auto &P : Pieces) {
      auto Units = regroupLanes(Nodes, A{P.Lane}, P.Width, Unit);
      for (unsigned K = P.Low / Unit; K < (P.Low + P.Size) / Unit; ++K)
        Parts.push_back(Units[K]);
    }
    return appendScalar(Nodes, "G_MERGE_VALUES", A{W}, Parts);
  }
  V Kept(nullptr);
  APInt Mask(W, 0);
  A Terms;
  At = 0;
  for (const auto &P : Pieces) {
    if (P.Width == W && P.Low == At) {
      Kept = P.Lane;
      Mask.setBits(At, At + P.Size);
    } else {
      auto Bits = appendScalar(Nodes, "G_ZEXT", A{W}, A{Slice(P)});
      if (At)
        Bits = appendScalar(Nodes, "G_SHL", A{W}, A{Bits, Word(APInt(32, At))});
      Terms.push_back(std::move(Bits));
    }
    At += P.Size;
  }
  if (!Mask.isZero())
    Terms.insert(Terms.begin(),
                 appendScalar(Nodes, "G_AND", A{W}, A{Kept, Word(Mask)}));
  V Result = Terms[0];
  for (const auto &Term : llvm::drop_begin(Terms))
    Result = appendScalar(Nodes, "G_OR", A{W}, A{Result, Term});
  return Result;
}

// The pointers from an entry register that the function only stores as a value
// or converts to an integer type. No access uses one as its address, so a
// function sees only the bits of such a pointer.
static std::set<unsigned> storedPointers(const Graph &G) {
  std::set<unsigned> Entry, Stored, Other;
  for (auto [I, N] : llvm::enumerate(G.nodes))
    for (const auto &[J, Arg] : llvm::enumerate(array(G.mi(I), "operands"))) {
      const auto &Op = obj(Arg);
      auto Reg = Op.getInteger("vreg");
      if (!Reg)
        continue;
      const auto &Ops = array(G.mi(I), "operands");
      if (flag(Op, "def")) {
        if (N.op == "COPY" && Ops.size() == 2 && obj(Ops[1]).get("phys"))
          Entry.insert(*Reg);
      } else if ((N.op == "G_STORE" && J == 0) ||
                 ((N.op == "G_BITCAST" || N.op == "G_PTRTOINT") && J == 1)) {
        Stored.insert(*Reg);
      } else {
        Other.insert(*Reg);
      }
    }
  std::set<unsigned> Result;
  for (const auto &Row : array(G.facts, "vregs")) {
    unsigned Reg = num(obj(Row), "vreg");
    if (obj(Row).getObject("pointer") && Entry.count(Reg) &&
        Stored.count(Reg) && !Other.count(Reg))
      Result.insert(Reg);
  }
  return Result;
}

static bool preservesDenormals(const O &Facts, unsigned Width) {
  // bindPrograms accepts an interface only in the default environment.
  if (Facts.get("interface"))
    return InterfaceEnvironment == "ieee-preserve";
  const auto *Mode = Facts.getObject("amdgpu");
  return snapshotVersion(Facts) >= 13 && Mode &&
         Mode->getString(Width == 32 ? "fp32Input" : "fp64FP16Input") ==
             "ieee" &&
         Mode->getString(Width == 32 ? "fp32Output" : "fp64FP16Output") ==
             "ieee";
}

bool preservesIEEE(const O &Facts, unsigned Width) {
  return preservesDenormals(Facts, Width) &&
         (Facts.get("interface") || flag(object(Facts, "amdgpu"), "ieee"));
}

// A shuffle may name an undef operand without reading any of its lanes.
// Keep the defining choice in the program and check the full mask when
// projecting the shuffle. Only selected operands consume the choice.
static bool ignoresShuffleInput(const Graph &G, unsigned I, unsigned Operand,
                                unsigned Count) {
  if (G.nodes[I].op != "G_SHUFFLE_VECTOR" || (Operand != 1 && Operand != 2))
    return false;
  const auto &Ops = array(G.mi(I), "operands");
  if (Ops.size() != 4)
    return false;
  const auto *Mask = obj(Ops[3]).getArray("shuffleMask");
  return Mask && llvm::none_of(*Mask, [&](const V &Lane) {
           auto Index = Lane.getAsInteger();
           return !Index ||
                  (*Index >= (Operand - 1) * Count && *Index < Operand * Count);
         });
}

// Name the first property of an instruction that the scalar projection does
// not have. Only the text of a refusal depends on it, never the refusal. An
// empty result means that no single property explains the refusal.
static StringRef missingProperty(const O &MI, const Node &N, bool HasRule,
                                 bool PlainHasRule, bool Access, bool Effect,
                                 bool IsReturn) {
  bool Memory = flag(MI, "load") || flag(MI, "store") || num(MI, "mmoCount");
  if (!Access && Memory)
    return "no model of this memory access";
  if (Access && num(MI, "mmoCount") != 1)
    return "a memory access without exactly one memory operand";
  if (!HasRule && num(MI, "flags") && PlainHasRule)
    return "instruction flags";
  if (Effect) {
    if (flag(MI, "bundlePred") || flag(MI, "bundleSucc"))
      return "an instruction bundle";
    if (flag(MI, "call"))
      return "a call";
    if (flag(MI, "convergent"))
      return "a convergent operation";
    if (flag(MI, "mayRaiseFPException"))
      return "floating-point exceptions";
    if (N.op == "G_FREEZE" || N.op == "IMPLICIT_DEF" ||
        N.op == "G_IMPLICIT_DEF")
      return "no choice of an undefined value in this function";
    if (flag(MI, "sideEffects"))
      return "side effects";
    for (const auto &Operand : array(MI, "operands")) {
      const auto &Op = obj(Operand);
      // Only a register operand has the fields below.
      if (!Op.get("def")) {
        if (Op.get("detail") || Op.get("preserved") || Op.get("liveOut"))
          return "an operand that has no model";
        continue;
      }
      if (flag(Op, "undef") || flag(Op, "internal") || flag(Op, "earlyClobber"))
        return "an undef, internal or early-clobber register";
    }
  }
  if (flag(MI, "return") != IsReturn || flag(MI, "branch") ||
      flag(MI, "terminator") != IsReturn || flag(MI, "barrier") != IsReturn)
    return "control flow at this position";
  if (!HasRule && !num(MI, "flags"))
    return "no rule for its predicate or immediate operand";
  return {};
}

bool Scalar::project(const Graph &g, bool old, A &results, std::string &ret) {
  auto &f = g.facts;
  unsigned End = g.executableEnd();
  const auto *Interface = f.getObject("interface");
  auto HasGap = [&](const V &Gap) {
    const auto *Item = Gap.getAsObject();
    if (!Item)
      return true;
    unsigned Index = num(*Item, "node");
    if (FPProgram && Index < g.nodes.size() &&
        g.nodes[Index].op == "IMPLICIT_DEF")
      return false;
    if (Index < g.nodes.size() && g.mi(Index).get("opaque"))
      return false;
    return !(NopExit && Index + 1 == End) && !isDebugValue(g, Index);
  };
  if (!flag(f, "ssa") || array(f, "blocks").size() != 1 ||
      (!choice && !memory && !Division && !Wave &&
       llvm::any_of(g.gaps, HasGap)))
    return fail("requires single-block effect-free SSA");
  auto &block = obj(array(f, "blocks")[0]);
  if (flag(block, "eh") || !array(block, "succ").empty() ||
      !array(block, "pred").empty())
    return fail("control-flow");
  std::set<std::string> live;
  if (!readLiveIns(g, old, block, Interface, live))
    return false;
  std::map<unsigned, unsigned> width;
  std::map<unsigned, IntegerShape> Shapes;
  std::map<unsigned, StringRef> Banks;
  bool HasVCC = false;
  std::map<unsigned, unsigned> pointers;
  std::set<unsigned> FullIndexPointers, IntegerOperands;
  bool Little = StringRef(str(f, "layout")).starts_with("e-");
  if (!Little && memory)
    return fail("memory access in a big-endian data layout");
  bool AArch64 = !gpu && !XLen && Little;
  bool PointerFacts = snapshotVersion(f) >= 10;
  bool PointerBits = !memory && PointerFacts;
  // Loads run before the pure prefix. Only stores without reads can
  // consume addresses computed by that prefix.
  bool StoreAddress =
      FinalStore && (!Reads || Straight) && snapshotVersion(f) >= 10;
  std::set<unsigned> ScalarBooleans, EntryCopies, IEEERegisters, RawFP;
  std::set<unsigned> BFloatRegisters;
  // The MMO offset describes provenance, not an addition to the address
  // operand. LLVM already accounts for it in getAlign(). Do not infer
  // permissions or disjointness from IR objects. Exclude frame objects.
  auto PlainObject = [](const O &Mem) {
    const auto &Object = field(Mem, "object");
    return Object == V(nullptr) ||
           (Object.getAsObject() &&
            Object.getAsObject()->getString("kind") == "ir");
  };
  std::set<unsigned> StoredPointers;
  if (gpu && memory && FinalStore && PointerFacts)
    StoredPointers = storedPointers(g);
  auto Properties = str(f, "properties");
  bool Banked = gpu && StringRef(Properties).contains("Legalized") &&
                StringRef(Properties).contains("RegBankSelected");
  std::set<unsigned> ScalarClass, ConstantWords, LiteralRegisters;
  std::map<unsigned, V> values;
  std::set<unsigned> Scalable;
  std::optional<unsigned> Base, Inserted;
  for (auto &v : array(f, "vregs")) {
    auto &o = obj(v);
    auto l = o.getString("llt");
    if (InsertReturn) {
      StringRef Type = l.value_or("");
      if (Type.consume_front("<vscale x ")) {
        auto [Count, Element] = Type.split(" x ");
        unsigned Factor;
        if (Count.getAsInteger(10, Factor) || !isPowerOf2_32(Factor) ||
            Factor > 64 || !Element.consume_back(">") ||
            !Element.starts_with("s") || field(o, "bank") != V(nullptr) ||
            field(o, "class") != V(nullptr))
          return fail("invalid scalable register");
        unsigned W = integerShape(Element, 64).Width;
        if (!isPowerOf2_32(W) || (W != 1 && W < 8) || Factor * W > 512 ||
            (InsertFactor && (Factor != InsertFactor || W != InsertWidth)))
          return fail("inconsistent scalable shape");
        InsertFactor = Factor;
        InsertWidth = W;
        Scalable.insert(num(o, "vreg"));
        continue;
      }
      if (!Type.starts_with("s"))
        return fail("expected scalar integer");
    }
    const auto *Ptr = o.getObject("pointer");
    // LLVM reads the facts of an address space from the data layout. Only
    // an integral pointer is equal to the integer of its bits.
    if (Ptr && !flag(*Ptr, "integral"))
      return fail(("non-integral pointer in address space " +
                   Twine(num(*Ptr, "addressSpace")))
                      .str());
    unsigned PtrWidth = Ptr ? num(*Ptr, "layoutWidth")
                            : pointerWidth(l.value_or(""), str(f, "layout"));
    unsigned PtrLanes = Ptr && Ptr->get("lanes") ? num(*Ptr, "lanes") : 1;
    if (Ptr && StoredPointers.count(num(o, "vreg"))) {
      // The value has no access through it, so its address space needs no
      // memory model. The checks of a bank and of a vector stay the same.
      if (!PtrWidth || num(*Ptr, "width") != PtrWidth ||
          field(o, "class") != V(nullptr) || field(o, "bank") != V(nullptr))
        return fail("width, class or bank of a stored pointer");
      if (PtrLanes != 1 &&
          (!Little || PtrLanes > 64 || Wave || Group || Workitem || Mixed))
        return fail("unsupported pointer vector");
      Vector |= PtrLanes != 1;
      Shapes[num(o, "vreg")] = {PtrLanes, PtrWidth};
      width[num(o, "vreg")] = PtrWidth;
      continue;
    }
    if (Ptr && memory && !isMemorySpace(num(*Ptr, "addressSpace")))
      return fail(("no memory model for address space " +
                   Twine(num(*Ptr, "addressSpace")))
                      .str());
    if ((!choice || PointerBits || (FPProgram && Reads)) &&
        ((PointerBits && Ptr) ||
         (AArch64 && StoreAddress && Ptr && l == "p0") ||
         (gpu && PtrWidth &&
          (Reads || l == "p1" || (FinalStore && l == "p0") ||
           (StoreAddress && Ptr && (l == "p3" || l == "p5"))))) &&
        field(o, "class") == V(nullptr) &&
        (field(o, "bank") == V(nullptr) ||
         (AArch64 && fitsAArch64Bank(o, PtrLanes, PtrWidth)) ||
         (FinalStore && o.getString("bank") == "SGPR") ||
         (Banked &&
          (o.getString("bank") == "SGPR" || o.getString("bank") == "VGPR")))) {
      unsigned AS;
      if (Ptr) {
        AS = num(*Ptr, "addressSpace");
        unsigned Bits = num(*Ptr, "width");
        if (Bits != PtrWidth || (Bits != 32 && Bits != 64) ||
            (memory && l != "p" + std::to_string(AS)))
          return fail(("pointer width in address space " + Twine(AS)).str());
      } else {
        // Older captures only support the original fixed address spaces.
        std::string Layout = l == "p0" ? "-p:" : "-" + l->str() + ":";
        if (l->drop_front().getAsInteger(10, AS) || !isMemorySpace(AS) ||
            !StringRef(str(f, "layout"))
                 .contains(Layout + std::to_string(PtrWidth) + ":"))
          return fail("pointer layout");
      }
      auto r = num(o, "vreg");
      pointers.emplace(r, AS);
      if (auto Bank = o.getString("bank"); Bank && gpu)
        Banks.emplace(r, *Bank);
      if ((PointerBits || StoreAddress) && Ptr &&
          Ptr->getInteger("indexWidth") == PtrWidth)
        FullIndexPointers.insert(r);
      if (PtrLanes != 1) {
        if (!Little)
          return fail("vector in a big-endian data layout");
        if ((!gpu && !AArch64) || memory || Wave || Group || Workitem ||
            (choice && !FixChoices) || PtrLanes > 64)
          return fail("unsupported pointer vector");
        Vector = true;
      }
      Shapes[r] = {PtrLanes, PtrWidth};
      width[r] = PtrWidth;
      continue;
    }
    auto Element = l.value_or("");
    if (Element.starts_with("<")) {
      Element = Element.split(" x ").second;
      Element.consume_back(">");
    }
    if (Element == "s32" || Element == "s16" ||
        (FPProgram && Element == "s64"))
      RawFP.insert(num(o, "vreg"));
    if (Element == "f16" || Element == "f32" || Element == "f64")
      IEEERegisters.insert(num(o, "vreg"));
    if (Element == "bf16")
      BFloatRegisters.insert(num(o, "vreg"));
    auto Shape = integerShape(l.value_or(""), gpu ? WideScalarLimit : 256);
    // A virtual VCC condition represents one bit per execution lane.
    // Physical wave masks are outside the lane-local model.
    bool Predicate = gpu && o.getString("bank") == "VCC" &&
                     Shape.Count == 1 && Shape.Width == 1;
    // The legalizer can also constrain some registers to a bank before the
    // bank selection.
    bool General = AArch64 && fitsAArch64Bank(o, Shape.Count, Shape.Width);
    if (XLen && FPProgram) {
      if (l != "f64" ||
          (o.getString("bank") != "FPRB" && o.getString("bank") != "GPRB"))
        return fail("unsupported RISC-V FP bank or format");
      General = true;
    }
    HasVCC |= Predicate;
    if (FinalStore && o.getString("class") == "SReg_32" && Shape.Count == 1 &&
        Shape.Width == 32 && field(o, "bank") == V(nullptr)) {
      ScalarBooleans.insert(num(o, "vreg"));
    } else if (FPProgram && o.getString("class") == "VGPR_32" &&
               (l == "f32" || l == "<2 x f16>") &&
               field(o, "bank") == V(nullptr)) {
      auto Def = o.getInteger("uniqueMI");
      if (!Def || uint64_t(*Def) >= g.nodes.size() ||
          g.nodes[*Def].op != "IMPLICIT_DEF")
        return fail("expected implicit VGPR definition");
      Banks.emplace(num(o, "vreg"), "VGPR");
    } else if (Banked && !choice && !memory && !ReturnOp.empty() &&
               o.getString("class") == "SReg_32" && l == "i32" &&
               field(o, "bank") == V(nullptr)) {
      ScalarClass.insert(num(o, "vreg"));
      Banks.emplace(num(o, "vreg"), "SGPR");
    } else if (!Shape.Width || field(o, "class") != V(nullptr) ||
               (field(o, "bank") != V(nullptr) && !General && !Predicate &&
                !(gpu && (o.getString("bank") == "SGPR" ||
                          o.getString("bank") == "VGPR")))) {
      return fail("requires integer LLT and modeled bank");
    }
    if (Shape.Count > 1) {
      if (!Little)
        return fail("vector in a big-endian data layout");
      if ((!gpu && !AArch64) || Group || Workitem || Mixed ||
          (choice && !FixChoices) || (memory && !Reads && !FinalStore))
        return fail("unsupported vector profile");
      Vector = true;
    }
    if (Element.starts_with("s") || Element.starts_with("i"))
      IntegerOperands.insert(num(o, "vreg"));
    Shapes.emplace(num(o, "vreg"), Shape);
    width[num(o, "vreg")] = Shape.Width;
    if (auto Bank = o.getString("bank"))
      Banks.emplace(num(o, "vreg"), *Bank);
  }
  for (unsigned I = 0; I < g.nodes.size(); ++I) {
    CurrentMI = I;
    auto &Ops = array(g.mi(I), "operands");
    if (g.nodes[I].op != "COPY" || Ops.size() != 2 ||
        !obj(Ops[1]).get("phys") || !obj(Ops[0]).get("vreg"))
      continue;
    auto Reg = str(obj(Ops[1]), "phys");
    if (Scalable.count(num(obj(Ops[0]), "vreg")))
      return fail("unsupported vector live-in");
    auto Shape = Shapes.at(num(obj(Ops[0]), "vreg"));
    if ((!Interface && Shape.Width * Shape.Count != regWidth(Reg)) ||
        EntryViews.emplace(Reg, Shape).first->second.Count != Shape.Count)
      return fail("inconsistent input view");
  }
  CurrentMI.reset();
  unsigned InputCount = 0;
  for (auto &Reg : live) {
    auto Shape = EntryViews.count(Reg) ? EntryViews.at(Reg)
                                       : IntegerShape{1, regWidth(Reg)};
    if (Shape.Width > 256 && !EntryViews.count(Reg))
      return fail("untyped wide tuple");
    for (unsigned K = 0; K < Shape.Count; ++K) {
      auto Name = Shape.location(Reg, K);
      if (old) {
        ports.emplace(Name, inputs.size());
        inputs.push_back(Shape.Width);
      } else if (!ports.count(Name))
        return fail("input identity");
      ++InputCount;
    }
  }
  // The results of the operations without a given meaning are entry values.
  if (const auto *Slots = f.getArray("opaqueSlots"))
    for (auto [K, Width] : llvm::enumerate(*Slots)) {
      if (old) {
        ports.emplace("opaque." + std::to_string(K), inputs.size());
        inputs.push_back(Width);
      }
      ++InputCount;
    }
  if (ports.size() != InputCount)
    return fail("input arity");
  // A program keeps its input lanes, results and choices in separate ranges
  // of registers. The range of the inputs has 257 places, and a return
  // address can use one of them.
  if (inputs.size() > 256)
    return fail("more than 256 input lanes");
  A source, writes, ReadsFrom;
  std::map<unsigned, std::string> ScalarInputs;
  // At the AMDGPU register-bank stage scalar min/max and med3 have
  // half instructions for s16. BF16 is widened or packed by legalization.
  auto BoundType = [&](unsigned R) {
    return IEEERegisters.count(R) || (Banked && RawFP.count(R));
  };
  // An untyped s16 does not name half or bfloat. Each format must be
  // unambiguous, so s16 needs the conditions of Scalar::UntypedHalf.
  auto FPType = [&](unsigned R) {
    return IEEERegisters.count(R) || BFloatRegisters.count(R) ||
           (RawFP.count(R) && (width.at(R) != 16 || UntypedHalf));
  };
  std::set<unsigned> Broadcast, Constants, NumericBounds, Canonicalized;
  std::set<unsigned> Uniform, SingleReadExtensions, MaskedFlags;
  bool NeedsActiveLane = false;
  auto IsScalarWord = [&](unsigned Reg) {
    return Banked && Banks.count(Reg) && Banks.at(Reg) == "SGPR" &&
           IntegerOperands.count(Reg) && Shapes.at(Reg).Count == 1 &&
           width.at(Reg) == 32;
  };
  unsigned Loaded = 0;
  bool SawStore = false;
  if (g.nodes.size() > 16384 || g.nodes.size() < 2)
    return fail("size");
  // A scalable register has no entry in Shapes. It never holds a pointer.
  auto FixedVector = [&](const O &Op) {
    auto Reg = Op.getInteger("vreg");
    return Reg && Shapes.count(*Reg) && Shapes.at(*Reg).Count > 1;
  };
  for (unsigned i = 0; i < g.nodes.size(); i++) {
    CurrentMI = i;
    // Region origins are indexed by the original instruction number.
    if (isDebugValue(g, i)) {
      source.push_back(A{i, "debug"});
      continue;
    }
    auto &n = g.nodes[i];
    if (i < VolatilePrefix && n.op != "COPY") {
      source.push_back(A{i, "volatile-prefix"});
      continue;
    }
    auto &mi = g.mi(i);
    auto &a = array(mi, "operands");
    if (mi.get("ranges")) {
      for (const auto &Arg : a) {
        unsigned Reg = num(obj(Arg), "vreg");
        if (!Straight || !values.count(Reg) ||
            (!pointers.count(Reg) && !mi.get("shortPointer")))
          return fail("pointer of a block operation");
      }
      source.push_back(A{i, "ranges"});
      continue;
    }
    if (mi.get("access")) {
      for (const auto &Arg : a)
        if (!Straight || !values.count(num(obj(Arg), "vreg")))
          return fail("operand of an atomic access");
      // The function ends after this access, as after a last G_STORE.
      if (SawStore && i + 1 == End && writes.empty())
        ret = "memory";
      source.push_back(A{i, "access"});
      continue;
    }
    if (const auto *Operations = mi.getArray("opaque")) {
      // The claim is about one lane. A register of the bank SGPR has one value
      // for the wave. So the result of a function can have this bank only if
      // all operands have it. bindGMIR also has the closed list of operations
      // that can write this bank. A value from the memory has no operands, so
      // it never has this bank. An event is not a function of its operands,
      // and it has no rule here.
      auto InBank = [&](const V &Lane, StringRef Bank) {
        auto It = Banks.find(integer(arr(Lane)[0]));
        return It != Banks.end() && It->second == Bank;
      };
      std::map<unsigned, A> Results;
      for (const auto &Item : *Operations) {
        const auto &Op = obj(Item);
        if (Banked || HasVCC) {
          bool Memory = str(Op, "name") == MemoryValue;
          auto IsScalar = [&](const V &Lane) { return InBank(Lane, "SGPR"); };
          auto HasBank = [&](const V &Lane) {
            return IsScalar(Lane) || InBank(Lane, "VGPR");
          };
          const auto &Args = array(Op, "args"), &Dsts = array(Op, "dsts");
          if (flag(Op, "event") || !llvm::all_of(Args, HasBank) ||
              !llvm::all_of(Dsts, HasBank))
            return fail("unsupported register banks for " + n.op);
          if (Memory && llvm::any_of(Dsts, IsScalar))
            return fail("SGPR result of a memory access");
          if (llvm::any_of(Dsts, IsScalar) && !llvm::all_of(Args, IsScalar))
            return fail("lane-varying input to scalar bank");
        }
        for (const auto &Arg : array(Op, "args"))
          if (!values.count(integer(arr(Arg)[0])))
            return fail("missing operand of " + n.op);
        unsigned Slot = num(Op, "slot");
        for (auto [J, Dst] : llvm::enumerate(array(Op, "dsts"))) {
          unsigned Reg = integer(arr(Dst)[0]);
          auto &Lanes = Results[Reg];
          if (integer(arr(Dst)[1]) != Lanes.size())
            return fail("lane order of " + n.op);
          Lanes.push_back(A{"in",
                            ports.at("opaque." + std::to_string(Slot + J)),
                            width.at(Reg)});
        }
      }
      for (auto &[Reg, Lanes] : Results)
        if (Lanes.size() != Shapes.at(Reg).Count ||
            !values
                 .emplace(Reg, Lanes.size() == 1
                                   ? Lanes[0]
                                   : V(A{"lanes", std::move(Lanes)}))
                 .second)
          return fail("results of " + n.op);
      source.push_back(A{i, "opaque"});
      continue;
    }
    bool split = n.op == "G_UNMERGE_VALUES", merge = n.op == "G_MERGE_VALUES";
    bool Frexp = n.op == "G_FFREXP";
    bool DivRem = isDivRem(n.op);
    bool Pair = isOverflowPair(n.op) || Frexp || DivRem;
    bool Mad = isWideMad(n.op);
    unsigned DefCount = Pair || Mad ? 2 : split && !a.empty() ? a.size() - 1 : 1;
    bool end = gpu && n.op == "S_ENDPGM";
    bool Nop = NopExit && i + 1 == End;
    bool IsReturn = (!ReturnOp.empty() || end) && i + 1 == End;
    bool Results = Interface && IsReturn;
    if (Nop &&
        (!writes.empty() || !flag(mi, "pseudo") || !flag(mi, "sideEffects") ||
         flag(mi, "bundlePred") || flag(mi, "bundleSucc") ||
         flag(mi, "debug") || flag(mi, "load") || flag(mi, "store") ||
         flag(mi, "call") || flag(mi, "convergent") ||
         flag(mi, "mayRaiseFPException") || n.inputs.size() + 1 != a.size()))
      return fail("unsupported implicit observation");
    auto op = FPProgram ? fpProgramOp(g, i) : scalarOp(g, i);
    if (auto Exact = exactProduct(mi); ProvesRange && !Exact.empty()) {
      op = std::move(Exact);
      Ranged.insert(n.op);
    }
    if (op.empty() && num(mi, "flags")) {
      O Plain = mi;
      Plain["flags"] = 0;
      if (valueOpcode(scalarOp(Plain)) || isScan(n.op) ||
          convertedByte(n.op) || !extremeOfThree(n.op).empty())
        return fail("unsupported " + n.op + ": instruction flags");
    }
    // The division can trap. The other opcodes have an unspecified rounding
    // direction or overflow. This path has no choice site for either.
    if (isFixedPoint(n.op) && !valueOpcode(op))
      return fail("unsupported " + n.op +
                  (isFixedDivision(n.op)
                       ? ": division trap and unspecified rounding"
                       : ": unspecified rounding or overflow"));
    auto NEONPred = neonFPredicate(n.op);
    if (NEONPred &&
        (!AArch64 || a.size() != 3 || mi.getString("domain") != "target"))
      return fail("invalid NEON comparison");
    bool FPCompare = NEONPred || ((FPProgram || AArch64) && n.op == "G_FCMP");
    if (FPCompare && AArch64) {
      // The DAG uses predicate names. The independent program retains
      // the numeric LLVM predicate for Lean's FPBits.compare.
      if (op.empty() || num(mi, "flags"))
        return fail("unsupported floating comparison flags or predicate");
      unsigned Pred = NEONPred ? *NEONPred : num(obj(a[1]), "predicate");
      op = ("G_FCMP:" + fpPredicateName(Pred)).str();
    }
    bool Flip = StringRef(op).ends_with("!nsz");
    bool GuardedFP = FPProgram && (StringRef(op).contains("!nnan") ||
                                   StringRef(op).contains("!ninf"));
    // The scalar projection checks the interface. Only the independently
    // lowered floating program applies the flags, including combinations.
    if (Flip || GuardedFP)
      op.resize(op.find('!'));
    bool Implicit = FPProgram && n.op == "IMPLICIT_DEF";
    bool Pick =
        Implicit || ((choice || DividedPicks) && n.op == "G_IMPLICIT_DEF");
    bool Site =
        Pick || (choice && (n.op == "G_ANYEXT" || n.op == "G_FREEZE"));
    bool Store = memory && n.op == "G_STORE";
    bool Load = Reads && isPlainLoad(n.op);
    bool Div = isDivision(n.op) || DivRem;
    bool Lane = Wave && n.op == "G_INTRINSIC_CONVERGENT";
    bool Part = StringRef(op).starts_with(FrexpPrefix);
    bool Context = (Group || Workitem) && op == "G_INTRINSIC";
    bool TP = ThreadPointer && op == "G_INTRINSIC";
    bool Orc = XLen && op == "G_ORC_B";
    bool Sffbh = gpu && op == SignScan;
    // Compare the full representation only for integral pointers in the
    // same address space. The lane and width checks still apply below.
    bool PointerEquality = false;
    if (op == "G_ICMP:eq" || op == "G_ICMP:ne") {
      auto LHS = obj(a[2]).getInteger("vreg");
      auto RHS = obj(a[3]).getInteger("vreg");
      PointerEquality = LHS && RHS && FullIndexPointers.count(*LHS) &&
                        FullIndexPointers.count(*RHS) &&
                        pointers.at(*LHS) == pointers.at(*RHS);
    }
    bool ScalarBFE = Banked && (n.op == "S_BFE_I32" || n.op == "S_BFE_U32");
    bool SetPC = IsReturn && n.op == "S_SETPC_B64_return";
    if ((Site || Store || Load || Div || Lane || Context || Part || Frexp ||
         Orc || Sffbh || TP || SetPC || ScalarBFE) &&
        (flag(mi, "bundlePred") || flag(mi, "bundleSucc") ||
         flag(mi, "debug") || flag(mi, "load") != Load ||
         flag(mi, "store") != Store || flag(mi, "call") ||
         flag(mi, "sideEffects") || flag(mi, "convergent") != Lane ||
         flag(mi, "mayRaiseFPException")))
      return fail("unexpected effect");
    bool Effect = n.uncertain && !Site && !Store && !Load && !Div && !Lane &&
                  !SetPC && !Nop && !ScalarBFE;
    if (Effect || op.empty() ||
        num(mi, "mmoCount") != unsigned(Store || Load) ||
        flag(mi, "branch") || flag(mi, "return") != IsReturn ||
        flag(mi, "terminator") != IsReturn ||
        flag(mi, "barrier") != IsReturn) {
      O Plain = mi;
      Plain["flags"] = 0;
      auto Property = missingProperty(
          mi, n, !op.empty(),
          !(FPProgram ? fpProgramOp(Plain) : scalarOp(Plain)).empty(),
          Store || Load, Effect, IsReturn);
      if (Property.empty())
        return fail("effects or flags");
      return fail("unsupported " + n.op + ": " + Property.str());
    }
    for (unsigned j = 0; j < a.size(); ++j) {
      auto &o = obj(a[j]);
      if (o.get("def")) {
        // The scalar extract defines SCC even when the MIR lacks a dead
        // flag. In this single exit block no other operand may observe it.
        if (ScalarBFE && j == 3) {
          if (o.getString("phys") != "SCC" || !flag(o, "def") ||
              !flag(o, "implicit") || flag(o, "readsReg") ||
              flag(o, "debug") || flag(o, "undef") || flag(o, "internal") ||
              flag(o, "earlyClobber") || num(o, "sub") || o.get("tiedTo"))
            return fail("expected implicit SCC definition");
          continue;
        }
        if (!ScalarClass.empty() && o.getString("phys") == "SCC")
          return fail("observable SCC");
        if (auto Reg = o.getInteger("vreg"))
          if (ScalarClass.count(*Reg) && !ScalarBFE && n.op != "COPY")
            return fail("unsupported scalar class use");
        if (SetPC && j == 0) {
          auto Reg = o.getString("phys");
          if (!Reg || !Reg->starts_with("SGPR") || registerUnits(*Reg).size() != 2 ||
              flag(o, "def") || flag(o, "debug") || flag(o, "implicit") ||
              !flag(o, "undef") || flag(o, "readsReg") ||
              flag(o, "internal") || flag(o, "earlyClobber") ||
              num(o, "sub") || o.get("tiedTo") || o.get("vreg"))
            return fail("unsupported return address");
          continue;
        }
        // Register-only packing preserves the representation of integral
        // pointers. Lane operations check the address spaces below.
        bool RawPointer =
            PointerBits && (Nop || end || Results || (TP && !j) ||
                            (n.op == "G_SELECT" && j != 1) ||
                            (PointerEquality && j >= 2) || (merge && !j) ||
                            (split && obj(a.back()).get("vreg") &&
                             (j == DefCount || FixedVector(obj(a.back())))) ||
                            n.op == "G_PTR_ADD" || n.op == "G_BUILD_VECTOR" ||
                            n.op == "G_CONCAT_VECTORS" ||
                            n.op == "G_PTRTOINT" || n.op == "G_INTTOPTR" ||
                            n.op == "G_CONSTANT" || n.op == "G_PTRMASK" ||
                            (n.op == "G_EXTRACT_VECTOR_ELT" && j < 2) ||
                            n.op == "G_EXTRACT" || n.op == "G_INSERT" ||
                            Pick);
        if (!memory && !RawPointer && o.get("vreg") &&
            pointers.count(num(o, "vreg"))) {
          if (a.size() != 2 || (op != "COPY" && n.op != "G_BITCAST"))
            return fail("unsupported pointer use");
          const auto &Other = obj(a[1 - j]);
          if (!PointerBits) {
            if (j || n.op != "COPY" || !Other.get("phys") ||
                !pairReg(str(Other, "phys")))
              return fail("unsupported pointer use");
          } else if (auto Reg = Other.getInteger("vreg")) {
            if (!pointers.count(*Reg) ||
                (op == "COPY" &&
                 pointers.at(*Reg) != pointers.at(num(o, "vreg"))))
              return fail("pointer type mismatch");
          } else if (n.op != "COPY" || !Other.get("phys")) {
            return fail("pointer register");
          }
        }
        // Epilog returns also accept explicit physical uses. They must
        // still name every terminal write in order.
        bool Epilog = Results || (IsReturn && n.op == "SI_RETURN_TO_EPILOG");
        if (flag(o, "def") != (j < DefCount && !IsReturn && !Nop && !Store) ||
            flag(o, "debug") ||
            (!Epilog && flag(o, "implicit") != (IsReturn || Nop)) ||
            flag(o, "undef") || flag(o, "readsReg") == flag(o, "def") ||
            flag(o, "internal") || flag(o, "earlyClobber") || num(o, "sub") ||
            o.get("tiedTo") || bool(o.get("vreg")) == bool(o.get("phys")))
          return fail("register role");
      } else if ((end || Nop) && j == 0 && o.getString("imm") == "0" &&
                 !num(o, "targetFlags")) {
        continue;
      } else if ((n.op == "G_SEXT_INREG" || isAssertion(n.op) ||
                  ((FPProgram || Interface) && n.op == "G_IS_FPCLASS")) &&
                 j == 2 && o.getString("imm") && !num(o, "targetFlags")) {
        continue;
      } else if (isFixedPoint(n.op) && j == 3 && o.getString("imm") &&
                 !num(o, "targetFlags")) {
        continue;
      } else if (n.op == "G_SHUFFLE_VECTOR" && j == 3 &&
                 o.getArray("shuffleMask") && !num(o, "targetFlags")) {
        continue;
      } else if ((n.op == "G_EXTRACT" || n.op == "G_INSERT" ||
                  n.op == "G_EXTRACT_SUBVECTOR" ||
                  n.op == "G_INSERT_SUBVECTOR") &&
                 j + 1 == a.size() && o.getString("imm") &&
                 !num(o, "targetFlags")) {
        continue;
      } else if ((Context || Lane || Part || Orc || Sffbh || TP) && j == 1 &&
                 o.getString("intrinsic") && o.getInteger("intrinsicID") &&
                 !num(o, "targetFlags")) {
        continue;
      } else if (num(o, "targetFlags") ||
                 (n.op != "G_CONSTANT" && n.op != "G_FCONSTANT" &&
                  n.op != "G_ICMP" && n.op != "G_FCMP") ||
                 j != 1)
        return fail("non-register");
    }
    if (InsertReturn && !IsReturn) {
      // Keep the vector choice outside the scalar DAG. Only the returned
      // insert can consume it, and its two scalar operands are ordered.
      if (a.empty() || !writes.empty())
        return fail("invalid scalable return sequence");
      auto Dst = obj(a[0]).getInteger("vreg");
      if (Pick) {
        if (Base || a.size() != 1 || !Dst || !Scalable.count(*Dst))
          return fail("expected one scalable implicit def");
        Base = *Dst;
        source.push_back(A{i, *Base, "implicit"});
        continue;
      }
      if (n.op == "G_INSERT_VECTOR_ELT") {
        if (!Base || Inserted || !Dst || !Scalable.count(*Dst) ||
            *Dst == *Base || a.size() != 4 ||
            obj(a[1]).getInteger("vreg") != *Base)
          return fail("expected insert into scalable implicit def");
        for (unsigned K : {2u, 3u}) {
          auto Reg = obj(a[K]).getInteger("vreg");
          if (!Reg || !values.count(*Reg) ||
              width.at(*Reg) != (K == 2 ? InsertWidth : XLen))
            return fail("invalid insert element or index");
          results.push_back(values.at(*Reg));
        }
        Inserted = *Dst;
        source.push_back(A{i, *Inserted, *Base, A(results)});
        continue;
      }
      if (!Dst) {
        if (n.op != "COPY" || !Inserted || a.size() != 2 ||
            obj(a[1]).getInteger("vreg") != *Inserted ||
            !obj(a[0]).get("phys"))
          return fail("expected scalable return copy");
        auto Reg = str(obj(a[0]), "phys");
        unsigned GroupSize = std::max(1u, InsertWidth * InsertFactor / 64);
        if (Reg != (InsertWidth == 1 ? "V0"
                    : GroupSize == 1 ? "V8"
                                     : "V8M" + std::to_string(GroupSize)))
          return fail("inconsistent vector return register");
        ret = Reg;
        writes.push_back(Reg);
        source.push_back(A{i, "output", *Inserted});
        continue;
      }
      // No traps or other choices may be lost when projecting the pure
      // element and index expressions.
      if ((n.op != "G_CONSTANT" && n.op != "COPY" && !merge &&
           n.op != "G_TRUNC" && n.op != "G_ZEXT" && n.op != "G_SEXT" &&
           n.op != "G_AND" && n.op != "G_OR" && n.op != "G_XOR") ||
          llvm::any_of(a, [&](const V &Arg) {
            auto Reg = obj(Arg).getInteger("vreg");
            return Reg && Scalable.count(*Reg);
          }))
        return fail("unsupported scalable insert operand");
    }
    // A lane-local program cannot justify collapsing a varying value
    // into a scalar register. Check every result, including physical
    // writes. The wave model checks explicit lane reads separately.
    bool ReadAny = n.op == "G_AMDGPU_READANYLANE";
    bool CopySCC = n.op == "G_AMDGPU_COPY_SCC_VCC";
    if (Banked || HasVCC || ReadAny || CopySCC) {
      bool ScalarDef = false, VectorUse = false;
      for (const auto &Operand : a) {
        const auto &Op = obj(Operand);
        if (!Op.get("def"))
          continue;
        StringRef Bank;
        if (auto Reg = Op.getInteger("vreg")) {
          if (!Banks.count(*Reg))
            return fail("missing register bank");
          Bank = Banks.at(*Reg);
        } else {
          Bank = Op.getString("phys").value_or("").take_front(4);
        }
        if (flag(Op, "def"))
          ScalarDef |= Bank == "SGPR";
        else
          VectorUse |= Bank == "VGPR" || Bank == "VCC";
      }
      // A scalar load reads one time for the wave. This is the read of each
      // lane only for a uniform address in shared memory. Refuse each one.
      if (Load && ScalarDef)
        return fail("SGPR result of a memory access");
      if ((ReadAny || CopySCC) && memory)
        return fail("lane read in a function with a memory access");
      if (ScalarDef && VectorUse && !Lane && !ReadAny && !CopySCC)
        return fail("lane-varying input to scalar bank");
    }
    if (Site) {
      if (!ReadsFrom.empty() || a.size() != (Pick ? 1 : 2) ||
          !obj(a[0]).get("vreg") || !writes.empty())
        return fail("choice role");
      unsigned d = num(obj(a[0]), "vreg");
      if (!width[d] || values.count(d))
        return fail("choice definition");
      if (Implicit) {
        // Only the interface is projected here. The FP program chooses
        // a new value for each consuming instruction.
        if (!IEEERegisters.count(d))
          return fail("unsupported implicit FP register");
        for (const auto &User : g.nodes)
          if (llvm::any_of(User.inputs,
                           [&](const Read &R) { return R.def == i; }) &&
              User.op != "G_FMAD" && User.op != "G_FMA" &&
              User.op != "G_FCMP" && !isFPSelection(User.op) &&
              fpArithmetic(User.op).empty())
            return fail("unsupported implicit FP use");
        A Lanes;
        for (unsigned K = 0; K < Shapes.at(d).Count; ++K)
          Lanes.push_back(A{"pick", i, width[d]});
        values.emplace(d, Lanes.size() == 1
                              ? Lanes[0]
                              : V(A{"lanes", std::move(Lanes)}));
        continue;
      }
      if (Pick) {
        unsigned Uses = 0;
        bool MaskedUse = false;
        for (unsigned K = 0; K < g.nodes.size(); ++K)
          for (const auto &Arg : array(g.mi(K), "operands"))
            if (obj(Arg).getInteger("vreg") == d && !flag(obj(Arg), "def")) {
              if (FixChoices && Shapes.at(d).Count > 1 &&
                  ignoresShuffleInput(g, K, num(obj(Arg), "operand"),
                                      Shapes.at(d).Count)) {
                MaskedUse = true;
                continue;
              }
              ++Uses;
              // A single-use undef index can choose an out-of-range lane.
              // The planned proof still evaluates the actual extraction.
              if (old && PairedChoices &&
                  g.nodes[K].op == "G_EXTRACT_VECTOR_ELT" &&
                  num(obj(Arg), "operand") == 2)
                IndexPicks.insert(PickWidths.size());
            }
        // splitUndefined gives each use a definition of its own.
        if (Uses > 1 || (!Uses && !MaskedUse))
          return fail("choice use count");
        if (DividedPicks) {
          // The programs have the choice. Here it is a value without a name.
          // An arbitrary address has no proof in each LLVM reading
          // (UndefinedReading).
          if (pointers.count(d))
            return fail("unsupported G_IMPLICIT_DEF: a pointer together with "
                        "a memory access");
          A Lanes;
          for (unsigned K = 0; K < Shapes.at(d).Count; ++K, ++Loaded) {
            LoadedWidths.push_back(width[d]);
            Lanes.push_back(A{"in", inputs.size() + Loaded, width[d]});
          }
          values.emplace(d, Lanes.size() == 1
                                ? Lanes[0]
                                : V(A{"lanes", std::move(Lanes)}));
          source.push_back(A{i, d, values.at(d)});
          continue;
        }
      } else {
        auto Src = obj(a[1]).getInteger("vreg");
        if (!Src || !values.count(*Src) ||
            Shapes.at(*Src).Count != Shapes.at(d).Count ||
            (n.op == "G_ANYEXT" ? width[*Src] >= width[d]
                                : width[*Src] != width[d]))
          return fail("choice source");
      }
      // A scalar extension chooses one word for the wave. A vector
      // extension chooses independently per lane. If its only use is
      // READANYLANE, quantify the chosen lane's high bits once, without
      // identifying them with any other lane's choice.
      if (Wave && Banked && PairedChoices && !old && n.op == "G_ANYEXT" &&
          Shapes.at(d).Count == 1 && Banks.count(d) &&
          Uniform.count(num(obj(a[1]), "vreg"))) {
        if (Banks.at(d) == "SGPR")
          Uniform.insert(d);
        else if (Banks.at(d) == "VGPR") {
          unsigned Uses = 0;
          for (const auto &User : g.nodes)
            for (const auto &Input : User.inputs)
              Uses += Input.def == i;
          if (Uses == 1)
            SingleReadExtensions.insert(d);
        }
      }
      // Keep the operand in the DAG for insertion or a returned freeze.
      // The independent program still contains the actual freeze site.
      if (FixChoices && !TrackFreezes && n.op == "G_FREEZE") {
        values.emplace(d, values.at(num(obj(a[1]), "vreg")));
        source.push_back(A{i, d, values.at(d)});
        continue;
      }
      // These are candidate source witnesses. The independent program
      // retains each lane's choice and Lean checks all fixes together.
      if (FixChoices) {
        unsigned Count = Shapes.at(d).Count;
        if (!projectChoice(old, Pick, n.op, a, width[d], Count, d, width,
                           values))
          return false;
      } else
        values.emplace(d, A{"pick", i, width[d]});
      source.push_back(A{i, d, values.at(d)});
      continue;
    }
    if (Load) {
      if (!Little)
        return fail("load in a big-endian data layout");
      if (a.size() != 2 || !obj(a[0]).get("vreg") || !obj(a[1]).get("vreg") ||
          !writes.empty() || array(mi, "memory").size() != 1)
        return fail("load role");
      unsigned Dst = num(obj(a[0]), "vreg"), Ptr = num(obj(a[1]), "vreg");
      const auto &Mem = obj(array(mi, "memory")[0]);
      auto Type = integerShape(Mem.getString("llt").value_or(""));
      auto Result = Shapes.at(Dst);
      // LangRef models a non-byte load as a whole number of bytes
      // followed by trunc nuw. Check the padding before any extension.
      unsigned Storage = alignTo(Type.Width, 8u);
      if (Storage != Type.Width &&
          (Type.Count != 1 || num(Mem, "flags") != MachineMemOperand::MOLoad))
        return fail("unsupported padded load");
      unsigned Align;
      if (FPProgram && (pointers.find(Ptr) == pointers.end() ||
                        pointers.at(Ptr) != 1 || width.at(Ptr) != 64 ||
                        Type.Width != Result.Width || Storage != Type.Width))
        return fail("unsupported volatile FP read");
      if (!values.count(Ptr) || !pointers.count(Ptr) || pointers.count(Dst) ||
          values.count(Dst) || !Type.Width || Type.Count != Result.Count ||
          (n.op == "G_LOAD" ? Type.Width > Result.Width
                            : Type.Width >= Result.Width) ||
          (!FPProgram && num(Mem, "addressSpace") != pointers.at(Ptr)) ||
          (num(Mem, "flags") != MachineMemOperand::MOLoad &&
           (FinalStore || Mixed || pointers.at(Ptr) != 1 ||
            num(Mem, "flags") != (MachineMemOperand::MOLoad |
                                  MachineMemOperand::MOVolatile))) ||
          num(Mem, "success") || num(Mem, "failure") ||
          !flag(Mem, "precise") || flag(Mem, "scalable") ||
          !PlainObject(Mem) ||
          str(Mem, "bytes") != std::to_string(Storage * Type.Count / 8) ||
          StringRef(str(Mem, "align")).getAsInteger(10, Align) ||
          !isPowerOf2_32(Align))
        return fail("unsupported load");
      if (n.op == "G_LOAD" && Type.Width < Result.Width) {
        // The selected extension is a candidate source witness only. Keep the
        // choice in each program and never project it as a pure rewrite.
        // A G_INDEXED_LOAD of a smaller type also stops here. Without this
        // check, two uses of its high bits are right only because
        // splitUndefined marks these bits (Row::Low).
        if ((FinalStore && !Divided) || Mixed)
          return fail("unresolved load extension");
        LoadChoice = true;
      }
      A Lanes;
      for (unsigned K = 0; K < Type.Count; ++K, ++Loaded) {
        if (old || OneSidedRead || RepeatedRead || Straight)
          LoadedWidths.push_back(Storage);
        else if (Loaded >= LoadedWidths.size())
          return fail(n.op +
                      ": the two sides load a different number of lanes");
        else if (LoadedWidths[Loaded] != Storage &&
                 (FinalStore || LoadChoice || LoadedWidths.size() != 1))
          return fail("different load widths");
        V Raw = A{"in", inputs.size() + Loaded, Storage};
        if (Storage != Type.Width) {
          Raw = appendScalar(nodes,
                             "G_ASSERT_ZEXT:" + std::to_string(Type.Width),
                             A{Storage}, A{V(Raw)});
          Raw = appendScalar(nodes, "G_TRUNC", A{Type.Width}, A{V(Raw)});
        }
        if (Type.Width < Result.Width) {
          bool Signed = n.op == "G_SEXTLOAD" ||
                        (old && SignWitness && n.op == "G_LOAD");
          Raw = appendScalar(nodes, Signed ? "G_SEXT" : "G_ZEXT",
                             A{Result.Width}, A{V(Raw)});
        }
        Lanes.push_back(std::move(Raw));
      }
      V Ref = Type.Count == 1 ? Lanes[0] : V(A{"lanes", std::move(Lanes)});
      values.emplace(Dst, Ref);
      source.push_back(A{i, Dst, Ref});
      continue;
    }
    if (Store) {
      bool Fallthrough = i + 1 == End;
      if (FinalStore && !OrderedStores &&
          (SawStore || (!Fallthrough && i + 1 != g.skipDebugValues(End - 1))))
        return fail("multiple or nonterminal stores");
      if (a.size() != 2 || !obj(a[0]).get("vreg") || !obj(a[1]).get("vreg") ||
          !writes.empty() || array(mi, "memory").size() != 1)
        return fail("store role");
      unsigned v = num(obj(a[0]), "vreg"), ptr = num(obj(a[1]), "vreg");
      auto &m = obj(array(mi, "memory")[0]);
      auto Type = integerShape(m.getString("llt").value_or(""));
      // An access of the same type stores all bits of a pointer.
      bool Pointer = StoredPointers.count(v);
      if (Pointer &&
          m.getString("llt") == arr(g.RegisterAttrs.at(v))[0].getAsString())
        Type = Shapes.at(v);
      unsigned Storage = alignTo(Type.Width, 8u);
      unsigned align;
      if (!values.count(v) || !values.count(ptr) || !pointers.count(ptr) ||
          pointers.count(v) || !Type.Width ||
          Type.Count != Shapes.at(v).Count || Type.Width > width[v] ||
          (Pointer && Type.Width != width[v]) ||
          (Type.Count > 1 && (!FinalStore || Type.Width != width[v] ||
                              Storage != Type.Width)) ||
          (!FinalStore &&
           (Type.Width != width[v] || Storage != Type.Width)) ||
          num(m, "addressSpace") != pointers.at(ptr) || !Little ||
          num(m, "flags") != MachineMemOperand::MOStore ||
          num(m, "success") || num(m, "failure") || !flag(m, "precise") ||
          flag(m, "scalable") || !PlainObject(m) ||
          str(m, "bytes") != std::to_string(Storage * Type.Count / 8) ||
          StringRef(str(m, "align")).getAsInteger(10, align) || !align ||
          (align & (align - 1)))
        return fail("unsupported store");
      if (FinalStore && pointers.at(ptr) == 4)
        return fail("store to constant memory");
      if (Mixed && (SawStore || pointers.at(ptr) == 4 ||
                    !EntryCopies.count(v) || !EntryCopies.count(ptr)))
        return fail("requires one store from entry registers");
      SawStore = true;
      if (FinalStore) {
        results.push_back(values.at(ptr));
        // G_STORE truncates to the MMO type. Unused bits of the last
        // byte are zero, even if the input register is wider.
        V Payload = values.at(v);
        if (Type.Count > 1) {
          for (const auto &Lane : arr(arr(Payload)[1]))
            results.push_back(Lane);
        } else {
          if (Type.Width < width[v])
            Payload =
                appendScalar(nodes, "G_TRUNC", A{Type.Width}, A{Payload});
          if (Storage != Type.Width)
            Payload = appendScalar(nodes, "G_ZEXT", A{Storage}, A{Payload});
          results.push_back(std::move(Payload));
        }
        if (Fallthrough)
          ret = "memory";
      }
      source.push_back(A{i, "store", v, ptr});
      continue;
    }
    // AArch64 can return registers after the last store. In that case
    // validate the full return sequence below.
    if (FinalStore && IsReturn &&
        (!(AArch64 || Straight) || writes.empty()) &&
        !(Straight && end && a.size() > 1)) {
      if (!SawStore || !writes.empty() ||
          (end ? a.size() != 1 || obj(a[0]).getString("imm") != "0"
               : n.op != ReturnOp || !a.empty()))
        return fail("store exit");
      ret = "memory";
      source.push_back(A{i, "exit", ret});
      continue;
    }
    if (end || Nop || Results) {
      unsigned First = !Results;
      if ((!IsReturn && !Nop) || a.size() <= First ||
          (First && (a.size() > 5 || obj(a[0]).getString("imm") != "0")))
        return fail("no observable output");
      if (writes.empty()) {
        // Observations are indexed by slot, independent of local vreg IDs.
        for (unsigned j = First; j < a.size(); j++) {
          auto id = obj(a[j]).getInteger("vreg");
          if (!id || !values.count(*id) || (Wave && !Broadcast.count(*id)))
            return fail("virtual observation");
          auto Shape = Shapes.at(*id);
          auto Name = "virtual" + std::to_string(j - First);
          if (pointers.count(*id))
            Name += ".p" + std::to_string(pointers.at(*id));
          const auto &Value = values.at(*id);
          for (unsigned K = 0; K < Shape.Count; ++K) {
            if (!ret.empty())
              ret += ",";
            ret += Shape.location(Name, K);
            results.push_back(Shape.Count == 1 ? Value
                                               : arr(arr(Value)[1])[K]);
          }
        }
      } else {
        if (a.size() != 1 + writes.size())
          return fail("physical exit arity");
        for (unsigned j = 1; j < a.size(); j++)
          if (!obj(a[j]).get("phys") ||
              field(obj(a[j]), "phys") != writes[j - 1])
            return fail("physical exit identity");
      }
      source.push_back(A{i, "exit", ret});
      continue;
    }
    if (IsReturn) {
      // AArch64 may list only a prefix of the terminal writes, or none.
      // Keep every write observable and check the implicit uses separately.
      bool Prefix = AArch64 && a.size() < writes.size();
      if (n.op != ReturnOp || writes.empty() ||
          (!Prefix && a.size() != writes.size() + unsigned(SetPC)))
        return fail("exit arity");
      for (unsigned J = SetPC; J < a.size(); ++J) {
        auto Reg = obj(a[J]).getString("phys");
        if (!Reg)
          return fail("exit observation");
        auto Write = *writes[J - SetPC].getAsString();
        if (*Reg == Write)
          continue;
        // A W write clears the high half of its X register. Keep both
        // the scalar write and the full register read by the return.
        if (AArch64 && a.size() == 1 && ret == Write &&
            Write.starts_with("W") && Reg->starts_with("X") &&
            Write.drop_front() == Reg->drop_front()) {
          ret += "," + Reg->str();
          results.push_back(
              appendScalar(nodes, "G_ZEXT", A{64}, A{results.back()}));
          continue;
        }
        // A single return operand may be a preserved input. Check every
        // terminal write for aliases before reading its entry value.
        if (!AArch64 || a.size() != 1 || !aarch64Width(*Reg) ||
            !ports.count(Reg->str()) || llvm::any_of(writes, [&](const V &W) {
              return alias(*Reg) == alias(*W.getAsString());
            }))
          return fail("exit observation");
        unsigned Port = ports.at(Reg->str());
        ret += "," + Reg->str();
        results.push_back(A{"in", Port, aarch64Width(*Reg)});
      }
      source.push_back(A{i, "exit", ret});
      continue;
    }
    if (a.size() < 2 || !obj(a[0]).get("def"))
      return fail("arity");
    auto &dst = obj(a[0]), &x = obj(a[1]);
    if (dst.get("phys")) {
      if (n.op != "COPY" || a.size() != 2 || !x.get("vreg"))
        return fail("physical write");
      auto r = num(x, "vreg");
      auto reg = str(dst, "phys");
      if (Wave && !Broadcast.count(r))
        return fail("lane-local exit");
      unsigned slot = writes.size();
      bool Overwrite =
          FPProgram && !Vector && llvm::is_contained(writes, V(reg));
      if (gpu) {
        auto ids = registerUnits(reg);
        if (slot >= (memory ? 4u : 64u) || ids.empty())
          return fail("output register");
        for (const auto &Write : writes) {
          if (Overwrite && Write == reg)
            continue;
          for (auto &Part : registerUnits(*Write.getAsString()))
            if (ids.count(Part))
              return fail("overlapping output registers");
        }
      } else if (XLen) {
        if (slot || reg != (FPProgram ? "F10_D" : "X10"))
          return fail("RISC-V exit");
      } else {
        if (!aarch64Width(reg) ||
            (!AArch64 && (slot || (reg[0] != 'W' && reg[0] != 'X'))))
          return fail("AArch64 exit");
        for (const auto &Write : writes)
          if (alias(*Write.getAsString()) == alias(reg))
            return fail("overlapping output registers");
      }
      auto Shape = Shapes.at(r);
      if (Shape.Width * Shape.Count != regWidth(reg) || !values.count(r))
        return fail("output type");
      auto &Value = values.at(r);
      // FP programs execute every write. Repeated writes to exactly
      // the same location contribute one final observation.
      if (Overwrite) {
        source.push_back(A{i, "output", Value});
        continue;
      }
      writes.push_back(reg);
      for (unsigned K = 0; K < Shape.Count; ++K) {
        if (!ret.empty())
          ret += ",";
        ret += Shape.location(reg, K);
        results.push_back(Shape.Count == 1 ? Value : arr(arr(Value)[1])[K]);
      }
      source.push_back(A{i, "output", Value});
      continue;
    }
    // Bank legalization can move or repack the next lane source
    // between SGPR writes. Neither operation may read physical state.
    bool WaveTransfer = Wave && (n.op == "COPY" || n.op == "G_BITCAST") &&
                        a.size() == 2 && x.get("vreg");
    // The FP program can interleave pure virtual computations with
    // output copies. Physical reads still belong to the entry prefix.
    if (!writes.empty() && !Lane && !WaveTransfer &&
        (!FPProgram || x.get("phys")))
      return fail("nonterminal physical write");
    unsigned d = num(dst, "vreg"), w = width[d];
    if (!w || values.count(d))
      return fail("bad definition");
    if (memory) {
      bool PointerInput = AArch64 && StoreAddress && pointers.count(d) &&
                          n.op == "COPY" && x.get("phys") &&
                          StringRef(str(x, "phys")).starts_with("X");
      // The entry contract gives each live-in tuple one defined value. An
      // SGPR has the same value in each lane, and the claim of one lane
      // holds for each value. So an address in an SGPR is the same address for
      // each lane.
      bool EntryPointer = gpu && n.op == "COPY" && x.get("phys") &&
                          !registerUnits(str(x, "phys")).empty();
      bool ComputeAddress = StoreAddress && FullIndexPointers.count(d) &&
                            (n.op == "G_CONSTANT" || n.op == "G_PTR_ADD" ||
                             n.op == "G_INTTOPTR");
      // The bank selection copies a uniform address to a VGPR.
      auto From = x.getInteger("vreg");
      bool PointerCopy = gpu && n.op == "COPY" && From && pointers.count(d) &&
                         pointers.count(*From) &&
                         pointers.at(*From) == pointers.at(d);
      if ((merge && pointers.count(d) && w != 64) ||
          (FinalStore && !Divided && pointers.count(d) && !pointers.at(d) &&
           !merge && !ComputeAddress && !PointerInput && !PointerCopy &&
           !EntryPointer) ||
          end || (ScalarBooleans.count(d) && n.op != "G_ICMP"))
        return fail("memory operands");
      if (!merge && !ComputeAddress && !PointerInput && !PointerCopy &&
          !EntryPointer && pointers.count(d)) {
        bool Computes = n.op == "G_CONSTANT" || n.op == "G_PTR_ADD" ||
                        n.op == "G_INTTOPTR";
        std::string Property = "a pointer result in a function with a "
                               "memory access";
        if (n.op == "COPY")
          Property = x.get("phys")
                         ? "a pointer from the register " + str(x, "phys")
                         : "a copy of a pointer";
        else if (Computes && Mixed)
          Property = "computed address in a function where a store is not "
                     "the last operation";
        else if (Computes && !FinalStore)
          Property = "computed address in a function without a store";
        else if (Computes && Reads && !Straight)
          Property = "computed address in a function with loads and stores";
        return fail("unsupported " + n.op + ": " + Property);
      }
      for (unsigned k = 1; k < a.size(); ++k)
        if ((obj(a[k]).get("vreg") && pointers.count(num(obj(a[k]), "vreg")) &&
             !PointerCopy &&
             !(ComputeAddress && n.op == "G_PTR_ADD" && k == 1)) ||
            (obj(a[k]).get("phys") && pointers.count(d) && !PointerInput &&
             32 * registerUnits(str(obj(a[k]), "phys")).size() != w))
          return fail("pointer use");
    }
    unsigned Count = Shapes.at(d).Count;
    auto Literal = [](unsigned Width, unsigned Value) -> V {
      auto Bits = utohexstr(Value, true);
      return A{"lit", Width,
               std::string((Width + 3) / 4 - Bits.size(), '0') + Bits};
    };
    auto SameElementType = [&](unsigned Src) {
      return pointers.count(d) == pointers.count(Src) &&
             (!pointers.count(d) || pointers.at(d) == pointers.at(Src));
    };
    V ref(nullptr);
    bool ScalarInput = (Wave || HasVCC) && n.op == "COPY" && x.get("phys") &&
                       StringRef(str(x, "phys")).starts_with("SGPR") &&
                       Count * w == 32;
    if (ScalarInput && Count == 1)
      ScalarInputs.emplace(d, str(x, "phys"));
    if (Wave && n.constant)
      Constants.insert(d);
    // READANYLANE permits any active lane. Only project the operand at
    // the common wave selector when all active lanes agree. Seed this
    // fact from scalar live-ins and constants, never from a bank alone.
    if (Banked && (ScalarInput || n.constant))
      Uniform.insert(d);
    if (ReadAny) {
      auto Src = x.getInteger("vreg");
      if (!Wave || !Banked || !ReadsFrom.empty() || !Src ||
          (!Uniform.count(*Src) && !SingleReadExtensions.count(*Src)) ||
          Banks.at(*Src) != "VGPR" || Banks.at(d) != "SGPR" ||
          Count * w != 32 || !IntegerOperands.count(d) ||
          !IntegerOperands.count(*Src))
        return fail("requires uniform VGPR word before wave read");
    }
    // All post-read arithmetic must commute with broadcasting the
    // selected lane. Never substitute the consumer's local VGPR.
    if (WaveTransfer) {
      unsigned Src = num(x, "vreg");
      if (Broadcast.count(Src))
        Broadcast.insert(d);
      if (Constants.count(Src))
        Constants.insert(d);
    } else if (Wave && !ReadsFrom.empty() && !Lane) {
      if ((n.op != "G_AND" && n.op != "G_OR" && n.op != "G_XOR") ||
          a.size() != 3)
        return fail("unsupported wave continuation");
      for (unsigned K : {1u, 2u}) {
        auto R = obj(a[K]).getInteger("vreg");
        if (!R || (!Broadcast.count(*R) && !Constants.count(*R)))
          return fail("lane-local continuation");
      }
      Broadcast.insert(d);
    }
    if (Part || Frexp) {
      if (a.size() != 3 || !obj(a[2]).get("vreg"))
        return fail("frexp operands");
      unsigned Src = num(obj(a[2]), "vreg");
      if (!gpu || str(f, "cpu") != "gfx1100" || !values.count(Src) ||
          !IEEERegisters.count(Src) || !preservesIEEE(f, width.at(Src)))
        return fail("requires gfx1100 IEEE frexp with preserved denormals");
      bool Exp = Part && StringRef(op).ends_with(".exp");
      if (Shapes.at(Src).Count != Count || (Part && Count != 1) ||
          (Exp ? !IntegerOperands.count(d) ||
                     w != std::min(width.at(Src), 32u)
               : !IEEERegisters.count(d) || w != width.at(Src)))
        return fail("frexp result type");
    }
    bool UniformOp = merge || split || isOverflowPair(n.op);
    if (ScalarBFE) {
      if (a.size() != 4 ||
          !llvm::all_of(ArrayRef<V>(a).take_front(3), [&](const V &Arg) {
            auto Reg = obj(Arg).getInteger("vreg");
            return Reg && ScalarClass.count(*Reg);
          }))
        return fail("scalar bitfield operands");
      unsigned Src = num(x, "vreg"), Control = num(obj(a[2]), "vreg");
      if (!values.count(Src) || !ConstantWords.count(Control))
        return fail("requires constant scalar bitfield control");
      // Accept only canonical packed offset and width, both in range.
      // Reserved control bits and hardware corner cases stay unsupported.
      unsigned Packed;
      if (arr(values.at(Control))[2].getAsString()->getAsInteger(16, Packed))
        return fail("invalid scalar bitfield control");
      unsigned Offset = Packed & 0xffff, Size = Packed >> 16;
      if (!Size || Offset >= 32 || Size > 32 - Offset)
        return fail("scalar bitfield range");
      ref = appendScalar(
          nodes, n.op == "S_BFE_I32" ? "G_SBFX" : "G_UBFX", A{32},
          A{values.at(Src), Literal(32, Offset), Literal(32, Size)});
      if (Uniform.count(Src))
        Uniform.insert(d);
    } else if (CopySCC) {
      // A uniform comparison produces EXEC or zero. A successful wave
      // read or an observed active VGPR lane establishes nonempty EXEC,
      // so a nonzero mask gives that lane's comparison bit.
      auto Src = x.getInteger("vreg");
      if (!IsScalarWord(d) || a.size() != 2 || !Src ||
          Banks.at(*Src) != "VCC" || !Uniform.count(*Src) ||
          n.inputs.size() != 1 || n.inputs[0].def >= g.nodes.size() ||
          g.nodes[n.inputs[0].def].op != "G_ICMP")
        return fail("requires uniform VCC comparison");
      NeedsActiveLane = !Wave;
      ref = appendScalar(nodes, "G_ZEXT", A{32}, A{values.at(*Src)});
      Uniform.insert(d);
    } else if (n.op == "G_AMDGPU_COPY_VCC_SCC") {
      // S_CSELECT broadcasts the scalar predicate to active lanes.
      // Only a Boolean word permits replacing the nonzero test by bit 0.
      auto Src = x.getInteger("vreg");
      if (a.size() != 2 || !Src || !MaskedFlags.count(*Src) ||
          !Uniform.count(*Src) || !Banks.count(d) || Banks.at(d) != "VCC")
        return fail("requires masked uniform SCC predicate");
      ref = appendScalar(nodes, "G_TRUNC", A{1}, A{values.at(*Src)});
      Uniform.insert(d);
    } else if (Part) {
      ref =
          appendScalar(nodes, op, A{w}, A{values.at(num(obj(a[2]), "vreg"))});
    } else if (Orc) {
      auto Src = obj(a[2]).getInteger("vreg");
      if (!Src || !values.count(*Src) || !IntegerOperands.count(*Src) ||
          !IntegerOperands.count(d) || Count != 1 ||
          Shapes.at(*Src).Count != 1 || width.at(*Src) != w ||
          (w != 32 && w != 64) || w > XLen)
        return fail("unsupported RISC-V intrinsic or type");
      ref = appendScalar(nodes, op, A{w}, A{values.at(*Src)});
    } else if (Sffbh) {
      auto Src = obj(a[2]).getInteger("vreg");
      if (!Src || !values.count(*Src) || !IntegerOperands.count(*Src) ||
          !IntegerOperands.count(d) || Count != 1 || w != 32 ||
          Shapes.at(*Src).Count != 1 || width.at(*Src) != 32)
        return fail("llvm.amdgcn.sffbh requires an operand and a result of "
                    "32 bits");
      ref = appendScalar(nodes, op, A{32}, A{values.at(*Src)});
    } else if (TP) {
      if (Count != 1 || w != XLen || !FullIndexPointers.count(d) ||
          pointers.at(d) != 0 || a.size() != 2 || num(mi, "flags") ||
          x.getString("intrinsic") != "llvm.thread.pointer" ||
          x.getInteger("intrinsicID") != Intrinsic::thread_pointer)
        return fail("unsupported RISC-V thread pointer");
      ref = A{"in", ports.at("X4"), XLen};
    } else if (Context && Workitem) {
      if (Count != 1 || w != 32 || a.size() != 2 ||
          x.getString("intrinsic") != "llvm.amdgcn.workitem.id.x" ||
          x.getInteger("intrinsicID") != Intrinsic::amdgcn_workitem_id_x ||
          !ports.count(Preload) || integer(inputs[ports.at(Preload)]) != 32)
        return fail("unsupported workitem preload");
      // A direct COPY and a context read share the same physical word.
      ref = appendScalar(
          nodes, "G_AND", A{32},
          A{A{"in", ports.at(Preload), 32}, A{"lit", 32, "000003ff"}});
    } else if (Context) {
      if (Count != 1 || w != 32 || a.size() != 2 ||
          x.getString("intrinsic") != "llvm.amdgcn.groupstaticsize" ||
          x.getInteger("intrinsicID") != Intrinsic::amdgcn_groupstaticsize)
        return fail("unsupported context intrinsic");
      auto Bits = utohexstr(num(object(f, "amdgpu"), "ldsSize"), true);
      ref = A{"lit", 32, std::string(8 - Bits.size(), '0') + Bits};
    } else if (Lane) {
      bool First =
          x.getString("intrinsic") == "llvm.amdgcn.readfirstlane" &&
          x.getInteger("intrinsicID") == Intrinsic::amdgcn_readfirstlane;
      bool Indexed =
          x.getString("intrinsic") == "llvm.amdgcn.readlane" &&
          x.getInteger("intrinsicID") == Intrinsic::amdgcn_readlane;
      if ((!First && !Indexed) || w != 32 || Count != 1 ||
          a.size() != (First ? 3 : 4))
        return fail("unsupported convergent intrinsic");
      auto Src = obj(a[2]).getInteger("vreg");
      // Packed computation may precede a read, but the wave selects
      // exactly one scalar word per intrinsic.
      if (!Src || !values.count(*Src) || Shapes.at(*Src).Count != 1 ||
          width.at(*Src) != 32 || Broadcast.count(*Src))
        return fail("wave source");
      V Selector(nullptr);
      if (Indexed) {
        auto Index = obj(a[3]).getInteger("vreg");
        if (!Index || !ScalarInputs.count(*Index))
          return fail("missing uniform wave selector");
        Selector = ports.at(ScalarInputs.at(*Index));
      }
      if (!ReadsFrom.empty() && ReadsFrom.front() != Selector)
        return fail("mixed wave selectors");
      ReadsFrom.push_back(Selector);
      Broadcast.insert(d);
      ref = values.at(*Src);
    } else if (n.op == "G_EXT" || n.op == "G_DUPLANE" + utostr(w) ||
               isNEONPermutation(n.op)) {
      StringRef Op = n.op;
      bool Ext = Op == "G_EXT", Dup = Op.starts_with("G_DUPLANE");
      unsigned Block = Op == "G_REV32" ? 32 : Op == "G_REV64" ? 64 : 0;
      unsigned Sources = Block || Dup ? 1 : 2;
      if (!AArch64 || a.size() != 1 + Sources + (Ext || Dup) ||
          num(mi, "flags") || Count < 2 || (Block && w >= Block) ||
          (w != 8 && w != 16 && w != 32 && w != 64) ||
          (Count * w != 64 && Count * w != 128))
        return fail("invalid AArch64 shuffle");
      unsigned Start = 0;
      if (Ext || Dup) {
        auto Index = obj(a.back()).getInteger("vreg");
        if (!Index || !values.count(*Index) ||
            !IntegerOperands.count(*Index) || Shapes.at(*Index).Count != 1 ||
            width.at(*Index) != (Ext ? 32 : 64))
          return fail("invalid shuffle control");
        const auto &Control = arr(values.at(*Index));
        if (!ConstantWords.count(*Index) || Control[0] != "lit" ||
            Control[2].getAsString()->getAsInteger(16, Start))
          return fail("expected constant shuffle control");
        // EXT counts bytes in the concatenation. DUPLANE selects a lane
        // of a 128-bit source, including for a 64-bit destination.
        if (Ext) {
          if (Start >= Count * w / 8 || Start % (w / 8))
            return fail("unaligned or out-of-range EXT byte offset");
          Start /= w / 8;
        } else if (Start >= 128 / w) {
          return fail("out-of-range DUPLANE index");
        }
      }
      A Input;
      for (unsigned J = 1; J <= Sources; ++J) {
        auto Src = obj(a[J]).getInteger("vreg");
        if (!Src || !values.count(*Src) || !SameElementType(*Src) ||
            width.at(*Src) != w ||
            Shapes.at(*Src).Count != (Dup ? 128 / w : Count))
          return fail("invalid AArch64 shuffle source");
        for (const auto &Lane : arr(arr(values.at(*Src))[1]))
          Input.push_back(Lane);
      }
      // Read from the concatenated source vectors. ZIP interleaves
      // halves, TRN interleaves even or odd lanes and UZP selects them.
      A Lanes;
      unsigned Part = Op.ends_with("2");
      for (unsigned K = 0; K < Count; ++K) {
        unsigned Lane = Start;
        if (Ext)
          Lane += K;
        else if (Block)
          Lane = K ^ (Block / w - 1);
        else if (Op.starts_with("G_UZP"))
          Lane = 2 * K + Part;
        else if (Op.starts_with("G_ZIP"))
          Lane = K % 2 * Count + (Part * Count + K) / 2;
        else if (Op.starts_with("G_TRN"))
          Lane = K % 2 * Count + K / 2 * 2 + Part;
        Lanes.push_back(Input[Lane]);
      }
      ref = A{"lanes", std::move(Lanes)};
    } else if (n.op == "G_SHUFFLE_VECTOR") {
      if (Count < 2 || a.size() != 4 || !x.get("vreg") ||
          !obj(a[2]).get("vreg") || !obj(a[3]).getArray("shuffleMask"))
        return fail("shuffle operands");
      unsigned Left = num(x, "vreg"), Right = num(obj(a[2]), "vreg");
      unsigned N = Shapes.at(Left).Count;
      const auto &Mask = array(obj(a[3]), "shuffleMask");
      if (N < 2 || Shapes.at(Right).Count != N || width[Left] != w ||
          width[Right] != w || !values.count(Left) || !values.count(Right) ||
          Mask.size() != Count)
        return fail("shuffle shape");
      A Lanes;
      for (const auto &Entry : Mask) {
        auto K = Entry.getAsInteger();
        if (!K || *K < -1 || *K >= 2 * N)
          return fail("shuffle index");
        if (*K == -1) {
          // A mask hole creates poison, independent of both input vectors.
          Lanes.push_back(appendScalar(nodes, "G_SHL", A{w},
                                       A{Literal(w, 0), Literal(32, w)}));
          continue;
        }
        const auto &Src = values.at(*K < N ? Left : Right);
        Lanes.push_back(arr(arr(Src)[1])[*K % N]);
      }
      ref = A{"lanes", std::move(Lanes)};
    } else if (n.op == "G_EXTRACT" && Count == 1 && a.size() == 3 &&
               x.get("vreg") && Shapes.at(num(x, "vreg")).Count == 1) {
      unsigned Src = num(x, "vreg"), Bits = width.at(Src), Start;
      auto Offset = obj(a[2]).getString("imm");
      if (w >= Bits || !values.count(Src) || !Offset ||
          Offset->getAsInteger(10, Start) || Start > Bits - w)
        return fail("scalar extract shape or range");
      // A piece of a pointer is not a pointer in another address space.
      if (pointers.count(d) && pointers.count(Src))
        return fail("pointer field in another pointer");
      ref = values.at(Src);
      if (Start)
        ref = appendScalar(nodes, "G_LSHR", A{Bits},
                           A{ref, Literal(32, Start)});
      ref = appendScalar(nodes, "G_TRUNC", A{w}, A{ref});
    } else if (n.op == "G_EXTRACT" || n.op == "G_INSERT" ||
               n.op == "G_EXTRACT_SUBVECTOR" ||
               n.op == "G_INSERT_SUBVECTOR") {
      bool Insert = n.op == "G_INSERT" || n.op == "G_INSERT_SUBVECTOR";
      bool Bits = n.op == "G_INSERT" || n.op == "G_EXTRACT";
      unsigned Start;
      auto Offset = obj(a.back()).getString("imm");
      if (a.size() != (Insert ? 4 : 3) || !x.get("vreg") ||
          (Insert && !obj(a[2]).get("vreg")) || !Offset ||
          Offset->getAsInteger(10, Start))
        return fail("field operands");
      if (Bits && !Little)
        return fail("bit field in a big-endian data layout");
      unsigned Src = num(x, "vreg"),
               Part = Insert ? num(obj(a[2]), "vreg") : d;
      unsigned N = Shapes.at(Src).Count, Size = Shapes.at(Part).Count;
      bool Whole =
          !(Bits && Start % w) && width[Src] == w && width[Part] == w;
      if (Bits) {
        // MachineVerifier.cpp, G_EXTRACT and G_INSERT: the field is smaller
        // than the register and does not go past its end.
        unsigned Total = N * width[Src], Field = Size * width[Part];
        if (!values.count(Src) || Field >= Total || Start > Total - Field ||
            (Insert && (Count != N || width[Src] != w ||
                        !SameElementType(Src) || !values.count(Part))))
          return fail("vector field shape or range");
        // LegalizerHelper::lowerExtract and lowerInsert move the bits of an
        // integral pointer as an integer. A pointer in a pointer must be a
        // complete lane of the same address space.
        unsigned Other = Insert ? Part : Src;
        if (pointers.count(d) && pointers.count(Other) &&
            (!Whole || !SameElementType(Other)))
          return fail("pointer field in another pointer");
      }
      A Lanes;
      if (Bits && !Whole) {
        // The registers are little-endian, so bit B of a register is bit
        // B % W of the lane B / W.
        SmallVector<FieldPiece, 4> Pieces;
        auto Read = [&](unsigned Reg, unsigned Bit, unsigned Left) {
          unsigned W = width.at(Reg);
          const auto &Value = values.at(Reg);
          while (Left) {
            unsigned Lane = Bit / W, Low = Bit % W;
            unsigned Taken = std::min(Left, W - Low);
            Pieces.push_back(
                {Shapes.at(Reg).Count == 1 ? Value : arr(arr(Value)[1])[Lane],
                 W, Low, Taken});
            Bit += Taken;
            Left -= Taken;
          }
        };
        unsigned Stop = Start + Size * width[Part];
        for (unsigned First = 0; First < Count * w; First += w) {
          Pieces.clear();
          if (Insert) {
            unsigned From = std::clamp(Start, First, First + w);
            unsigned To = std::clamp(Stop, First, First + w);
            Read(Src, First, From - First);
            Read(Part, From - Start, To - From);
            Read(Src, To, First + w - To);
          } else {
            Read(Src, Start + First, w);
          }
          Lanes.push_back(joinPieces(nodes, Pieces, w));
        }
      } else {
        if (Bits)
          Start /= w;
        if (!values.count(Src) || width[Src] != w || width[Part] != w ||
            Size >= N || Start > N - Size ||
            (!Bits && (Size < 2 || Start % Size)) ||
            (Insert && (Count != N || !values.count(Part))))
          return fail("vector field shape or range");
        const auto &Source = arr(arr(values.at(Src))[1]);
        for (unsigned K = 0; K < Count; ++K) {
          if (!Insert || K < Start || K >= Start + Size) {
            Lanes.push_back(Source[Insert ? K : Start + K]);
            continue;
          }
          const auto &Value = values.at(Part);
          Lanes.push_back(Size == 1 ? Value : arr(arr(Value)[1])[K - Start]);
        }
      }
      ref = Count == 1 ? Lanes[0] : V(A{"lanes", std::move(Lanes)});
    } else if (n.op == "G_BUILD_VECTOR" || n.op == "G_BUILD_VECTOR_TRUNC" ||
               n.op == "G_SPLAT_VECTOR") {
      UniformOp = true;
      bool Splat = n.op == "G_SPLAT_VECTOR";
      if (Count == 1 || a.size() != (Splat ? 2 : Count + 1))
        return fail("vector construction arity");
      A Lanes;
      for (unsigned K = 0; K < Count; ++K) {
        auto Src = obj(a[Splat ? 1 : 1 + K]).getInteger("vreg");
        if (!Src || !values.count(*Src) || Shapes.at(*Src).Count != 1 ||
            width[*Src] < w ||
            (n.op == "G_BUILD_VECTOR" && width[*Src] != w) ||
            (n.op == "G_BUILD_VECTOR_TRUNC" && width[*Src] == w) ||
            (!Splat && K && width[*Src] != width.at(num(x, "vreg"))))
          return fail("vector element");
        if (!SameElementType(*Src))
          return fail("pointer element mismatch");
        auto &Value = values.at(*Src);
        Lanes.push_back(width[*Src] == w ? Value
                                         : appendScalar(nodes, "G_TRUNC",
                                                        A{w}, A{V(Value)}));
      }
      ref = A{"lanes", std::move(Lanes)};
    } else if (n.op == "G_PTRMASK") {
      if (a.size() != 3 || !x.get("vreg") || !obj(a[2]).get("vreg"))
        return fail("pointer mask operands");
      unsigned Ptr = num(x, "vreg"), Mask = num(obj(a[2]), "vreg");
      if (Count != 1 || Shapes.at(Ptr).Count != 1 ||
          !FullIndexPointers.count(d) || !FullIndexPointers.count(Ptr) ||
          !SameElementType(Ptr) || !IntegerOperands.count(Mask) ||
          Shapes.at(Mask).Count != 1 || !values.count(Ptr) ||
          !values.count(Mask))
        return fail("pointer mask types or layout");
      ref = appendScalar(nodes, op, A{w}, A{values.at(Ptr), values.at(Mask)});
    } else if (n.op == "G_INTTOPTR" || n.op == "G_PTRTOINT") {
      auto Src = x.getInteger("vreg");
      bool ToPtr = n.op == "G_INTTOPTR";
      bool Stored = !ToPtr && Src && StoredPointers.count(*Src);
      if ((!PointerBits && !(StoreAddress && ToPtr) && !Stored) ||
          a.size() != 2 || !Src || !values.count(*Src) ||
          (!Stored && !pointers.count(ToPtr ? d : *Src)) ||
          !IntegerOperands.count(ToPtr ? *Src : d) ||
          Shapes.at(*Src).Count != Count)
        return fail("pointer conversion shape");
      // Integral pointer casts resize each lane as an unsigned value.
      unsigned W = width.at(*Src);
      ref = values.at(*Src);
      if (W != w) {
        A Lanes;
        for (unsigned K = 0; K < Count; ++K) {
          const auto &Lane = Count == 1 ? ref : arr(arr(ref)[1])[K];
          Lanes.push_back(appendScalar(nodes, W < w ? "G_ZEXT" : "G_TRUNC",
                                       A{w}, A{Lane}));
        }
        ref = Count == 1 ? Lanes[0] : V(A{"lanes", std::move(Lanes)});
      }
    } else if (n.op == "G_UADDLP" || n.op == "G_SADDLP") {
      auto Src = x.getInteger("vreg");
      if (!AArch64 || a.size() != 2 || num(mi, "flags") || !Src ||
          !values.count(*Src) || !IntegerOperands.count(*Src) ||
          !IntegerOperands.count(d) || Shapes.at(*Src).Count != 2 * Count ||
          width.at(*Src) * 2 != w || (w != 16 && w != 32 && w != 64) ||
          (w * Count != 64 && w * Count != 128))
        return fail("invalid AArch64 pairwise widening add");
      const auto &Input = arr(arr(values.at(*Src))[1]);
      auto Extend = [&](unsigned K) {
        return appendScalar(nodes, n.op == "G_UADDLP" ? "G_ZEXT" : "G_SEXT",
                            A{w}, A{Input[K]});
      };
      A Lanes;
      for (unsigned K = 0; K < Count; ++K)
        Lanes.push_back(appendScalar(nodes, "G_ADD", A{w},
                                     A{Extend(2 * K), Extend(2 * K + 1)}));
      ref = Count == 1 ? Lanes[0] : V(A{"lanes", std::move(Lanes)});
    } else if (auto Lane = reductionOp(op); !Lane.empty()) {
      UniformOp = true;
      auto Src = x.getInteger("vreg");
      if (a.size() != 2 || !Src || !values.count(*Src) || Count != 1 ||
          Shapes.at(*Src).Count < 2 || width.at(*Src) != w ||
          !IntegerOperands.count(*Src) || !IntegerOperands.count(d))
        return fail("unsupported " + n.op + " operand shape");
      const auto &Input = arr(arr(values.at(*Src))[1]);
      ref = Input[0];
      for (const auto &Value : llvm::drop_begin(Input))
        ref = appendScalar(nodes, Lane, A{w}, A{ref, Value});
    } else if (n.op == "G_BITCAST") {
      UniformOp = true;
      auto Src = x.getInteger("vreg");
      if (!Little)
        return fail("bitcast in a big-endian data layout");
      if (a.size() != 2 || !Src || !values.count(*Src))
        return fail("bitcast operands");
      auto Input = Shapes.at(*Src);
      if (Input.Width * Input.Count != w * Count ||
          (Input.Width % w && w % Input.Width))
        return fail("unsupported bitcast shape");
      const auto &Value = values.at(*Src);
      const auto &Source = Input.Count == 1 ? A{Value} : arr(arr(Value)[1]);
      PacksLanes |= Input.Width < w;
      auto Lanes = regroupLanes(nodes, Source, Input.Width, w);
      ref = Count == 1 ? Lanes[0] : V(A{"lanes", std::move(Lanes)});
    } else if (n.op == "G_EXTRACT_VECTOR_ELT" ||
               n.op == "G_INSERT_VECTOR_ELT") {
      bool Insert = n.op == "G_INSERT_VECTOR_ELT";
      if (a.size() != (Insert ? 4 : 3) || !x.get("vreg") ||
          !obj(a[2]).get("vreg") || !obj(a.back()).get("vreg"))
        return fail("vector element operands");
      unsigned Src = num(x, "vreg"), Index = num(obj(a.back()), "vreg");
      auto Input = Shapes.at(Src);
      unsigned IndexWidth = width.at(Index);
      if (!values.count(Src) || !values.count(Index) || Input.Count < 2 ||
          Input.Width != w || !SameElementType(Src) ||
          Shapes.at(Index).Count != 1 ||
          (IndexWidth != 32 && IndexWidth != 64) ||
          Count != (Insert ? Input.Count : 1))
        return fail("vector element shape or index");
      // As in VectorOp.lower, an invalid index poisons the whole result.
      auto Position = constantLane(g, i, Input.Count);
      if (!Position)
        ref = appendScalar(nodes, "G_SHL", A{w},
                           A{Literal(w, 0), Literal(32, w)});
      auto &Lanes = arr(arr(values.at(Src))[1]);
      if (Insert) {
        unsigned Elt = num(obj(a[2]), "vreg");
        // AArch64 also inserts byte and halfword elements from GPR32.
        bool Narrow = AArch64 && (w == 8 || w == 16) && width[Elt] == 32 &&
                      IntegerOperands.count(Elt) && IntegerOperands.count(d);
        if (!values.count(Elt) || Shapes.at(Elt).Count != 1 ||
            (width[Elt] != w && !Narrow))
          return fail("inserted element shape");
        V Element = values.at(Elt);
        if (Narrow)
          Element = appendScalar(nodes, "G_TRUNC", A{w}, A{Element});
        A Result;
        V Valid = nullptr;
        if (Position) {
          Result = Lanes;
          Result[*Position] = std::move(Element);
        } else {
          Valid =
              appendScalar(nodes, "G_ICMP:ult", A{1},
                           A{values.at(Index), Literal(IndexWidth, Count)});
        }
        for (unsigned K = 0; !Position && K < Count; ++K) {
          auto Match =
              appendScalar(nodes, "G_ICMP:eq", A{1},
                           A{values.at(Index), Literal(IndexWidth, K)});
          auto Lane = appendScalar(nodes, "G_SELECT", A{w},
                                   A{Match, Element, Lanes[K]});
          Result.push_back(
              appendScalar(nodes, "G_SELECT", A{w}, A{Valid, Lane, ref}));
        }
        ref = A{"lanes", std::move(Result)};
      } else if (Position) {
        ref = Lanes[*Position];
      } else {
        for (unsigned K = Input.Count; K--;) {
          auto Match =
              appendScalar(nodes, "G_ICMP:eq", A{1},
                           A{values.at(Index), Literal(IndexWidth, K)});
          ref =
              appendScalar(nodes, "G_SELECT", A{w}, A{Match, Lanes[K], ref});
        }
      }
    } else if (n.op == "G_CONCAT_VECTORS") {
      unsigned Parts = a.size() - 1;
      if (Parts < 2 || Count % Parts || Count / Parts < 2)
        return fail("vector concatenation shape");
      A Lanes;
      for (unsigned J = 1; J < a.size(); ++J) {
        auto Src = obj(a[J]).getInteger("vreg");
        if (!Src || !values.count(*Src) || width[*Src] != w ||
            Shapes.at(*Src).Count != Count / Parts || !SameElementType(*Src))
          return fail("vector concatenation operand");
        for (auto &Lane : arr(arr(values.at(*Src))[1]))
          Lanes.push_back(Lane);
      }
      ref = A{"lanes", std::move(Lanes)};
    } else if (split && obj(a.back()).get("vreg") &&
               Shapes.at(num(obj(a.back()), "vreg")).Count > 1) {
      // Split consecutive lanes directly. Packing first would spread a
      // single poison lane to every result of the unmerge.
      unsigned Src = num(obj(a.back()), "vreg"), Parts = a.size() - 1;
      unsigned Bits = width.at(Src);
      if (Parts < 2 || !values.count(Src) || Bits % w ||
          Shapes.at(Src).Count * (Bits / w) != Parts * Count ||
          !SameElementType(Src) ||
          (Bits != w && (pointers.count(Src) || Count != 1 || !Little)))
        return fail("vector unmerge shape");
      auto Lanes = regroupLanes(nodes, arr(arr(values.at(Src))[1]), Bits, w);
      for (unsigned J = 0; J < Parts; ++J) {
        auto Dst = obj(a[J]).getInteger("vreg");
        if (!Dst || (J && *Dst == d) || values.count(*Dst) ||
            width[*Dst] != w || Shapes.at(*Dst).Count != Count ||
            !SameElementType(*Dst))
          return fail("vector unmerge result");
        V Result = Lanes[J * Count];
        if (Count > 1) {
          A Part;
          for (unsigned K = 0; K < Count; ++K)
            Part.push_back(Lanes[J * Count + K]);
          Result = A{"lanes", std::move(Part)};
        }
        if (J)
          values.emplace(*Dst, std::move(Result));
        else
          ref = std::move(Result);
      }
    } else if (Mad) {
      auto Second = x.getInteger("vreg");
      if (num(mi, "flags") || a.size() != 5 || Count != 1 || w != 64 ||
          !IntegerOperands.count(d) || !Second || *Second == d ||
          values.count(*Second) || width.at(*Second) != 1 ||
          Shapes.at(*Second).Count != 1)
        return fail("unsupported " + n.op + " shape or flags");
      A Args;
      for (unsigned J = 2; J < 5; ++J) {
        auto Src = obj(a[J]).getInteger("vreg");
        if (!Src || !values.count(*Src) || Shapes.at(*Src).Count != 1 ||
            width.at(*Src) != (J == 4 ? 64 : 32))
          return fail("unsupported " + n.op + " operands");
        const auto &Value = values.at(*Src);
        Args.push_back(J == 4 ? Value
                              : appendScalar(nodes, "G_ZEXT", A{64}, A{Value}));
      }
      auto Product = appendScalar(nodes, "G_MUL", A{64}, A{Args[0], Args[1]});
      ref = A{"n", nodes.size(), 0};
      values.emplace(*Second, A{"n", nodes.size(), 1});
      nodes.push_back(A{"G_UADDO", A{64, 1}, A{std::move(Product), Args[2]}});
    } else if (Pair) {
      auto Second = x.getInteger("vreg");
      if (a.size() != (Frexp                            ? 3
                       : StringRef(n.op).ends_with("E") ? 5
                                                        : 4) ||
          !Second || *Second == d || values.count(*Second) ||
          Shapes.at(*Second).Count != Count)
        return fail("paired result shape");
      unsigned Bits = width.at(*Second);
      if (DivRem && (Bits != w || !IntegerOperands.count(*Second) ||
                     !IntegerOperands.count(d)))
        return fail("division result shape");
      bool WideFlag = !Frexp && !DivRem && Bits != 1;
      if (Frexp &&
          (!IntegerOperands.count(*Second) || (Bits != 16 && Bits != 32)))
        return fail("paired result width");
      bool ScalarCarry = IsScalarWord(d) && IsScalarWord(*Second) &&
                         (n.op == "G_UADDO" || n.op == "G_USUBO" ||
                          n.op == "G_UADDE" || n.op == "G_USUBE");
      if (WideFlag && !ScalarCarry &&
          (!AArch64 || !IntegerOperands.count(*Second) ||
           !StringRef(n.op).ends_with("O")))
        return fail("paired result width");
      for (unsigned J = 2; J < a.size(); ++J) {
        auto Src = obj(a[J]).getInteger("vreg");
        if (!Src || !values.count(*Src) || Shapes.at(*Src).Count != Count ||
            (ScalarCarry
                 ? !IsScalarWord(*Src) || (J == 4 && !MaskedFlags.count(*Src))
                 : width[*Src] != (J == 4 ? 1 : w)))
          return fail("paired operand shape");
      }
      A Words, Extra;
      std::vector<A> Operands;
      for (unsigned K = 0; K < Count; ++K) {
        A Args;
        for (unsigned J = 2; J < a.size(); ++J) {
          const auto &Value = values.at(num(obj(a[J]), "vreg"));
          Args.push_back(Count == 1 ? Value : arr(arr(Value)[1])[K]);
        }
        if (ScalarCarry && Args.size() == 3)
          Args[2] = appendScalar(nodes, "G_TRUNC", A{1}, A{Args[2]});
        Operands.push_back(Args);
        Words.push_back(A{"n", nodes.size(), 0});
        Extra.push_back(A{"n", nodes.size(), 1});
        nodes.push_back(A{n.op, A{w, WideFlag ? 1u : Bits}, std::move(Args)});
        // SCC and AArch64 scalar flags use one for true. AArch64
        // vector flags use all ones in each true lane.
        if (WideFlag)
          Extra.back() = appendScalar(nodes, Count == 1 ? "G_ZEXT" : "G_SEXT",
                                      A{Bits}, A{Extra.back()});
      }
      // Each trapping lane ends the execution. The program has the division of
      // each lane for the quotients, and then again for the remainders.
      for (unsigned J = 0; DivRem && J < 2; ++J)
        for (const A &Args : Operands)
          Guards.record(nodes, old, n.op, w, Args);
      ref = Count == 1 ? Words[0] : V(A{"lanes", std::move(Words)});
      values.emplace(*Second,
                     Count == 1 ? Extra[0] : V(A{"lanes", std::move(Extra)}));
    } else if (split || merge) {
      unsigned Parts = a.size() - 1;
      if (Parts < 2 || Parts > 64 || Count != 1)
        return fail("word operands");
      ref = A{"n", nodes.size(), 0};
      if (split) {
        auto Src = obj(a.back()).getInteger("vreg");
        if (!Src || width[*Src] != Parts * w || !values.count(*Src))
          return fail("unmerge shape");
        A Widths{w};
        for (unsigned J = 1; J < Parts; ++J) {
          auto Dst = obj(a[J]).getInteger("vreg");
          if (!Dst || *Dst == d || width[*Dst] != w ||
              Shapes.at(*Dst).Count != 1 ||
              !values.emplace(*Dst, A{"n", nodes.size(), J}).second)
            return fail("unmerge result");
          Widths.push_back(w);
        }
        nodes.push_back(A{n.op, std::move(Widths), A{values.at(*Src)}});
      } else {
        A Args;
        for (unsigned J = 1; J <= Parts; ++J) {
          auto Src = obj(a[J]).getInteger("vreg");
          if (!Src || !values.count(*Src) || Shapes.at(*Src).Count != 1 ||
              Parts * width[*Src] != w)
            return fail("merge shape");
          // Only two entry words can be hoisted as a load address.
          if (Reads && pointers.count(d) &&
              (Parts != 2 || !EntryCopies.count(*Src)))
            return fail("load address requires two entry words");
          Args.push_back(values.at(*Src));
        }
        nodes.push_back(A{n.op, A{w}, std::move(Args)});
      }
    } else if (n.op == "COPY" && a.size() == 2 && x.get("phys")) {
      auto r = str(x, "phys");
      if (Reads && Count == 1)
        EntryCopies.insert(d);
      A Lanes;
      for (unsigned K = 0; K < Count; ++K) {
        auto Name = Shapes.at(d).location(r, K);
        if (!ports.count(Name) || integer(inputs[ports.at(Name)]) != w)
          return fail("unbound input");
        Lanes.push_back(A{"in", ports.at(Name), w});
      }
      ref = Count == 1 ? Lanes[0] : V(A{"lanes", std::move(Lanes)});
    } else if (Count == 1 && a.size() == 2 && x.get("bits") &&
               num(x, "width") == w &&
               ((n.constant &&
                 num(x, "kind") == MachineOperand::MO_CImmediate) ||
                (n.op == "G_FCONSTANT" &&
                 num(x, "kind") == MachineOperand::MO_FPImmediate))) {
      if (n.op == "G_FCONSTANT") {
        // An integer LLT can carry the exact bits of a floating immediate
        // through an unmerge. This does not give the register an FP type.
        bool RawBits = AArch64 && !FPProgram && IntegerOperands.count(d) &&
                       (w == 16 || w == 32 || w == 64);
        if (!RawBits && !FPType(d) && (FPProgram || !BoundType(d)))
          return fail("ambiguous floating constant type");
        StringRef Expected = BFloatRegisters.count(d) ? "bfloat"
                             : w == 16                ? "half"
                             : w == 32                ? "float"
                                                      : "double";
        if (x.getString("fpFormat") != Expected)
          return fail("missing or mismatched floating constant format");
      }
      auto bits = str(x, "bits");
      if (bits.empty() || bits.size() > (w + 3) / 4 ||
          !llvm::all_of(bits, [](char c) { return isHexDigit(c); }) ||
          (bits.size() * 4 > w &&
           hexDigitValue(bits[0]) >= (1u << (4 + w - bits.size() * 4))))
        return fail("literal");
      ref = A{"lit", w, std::string((w + 3) / 4 - bits.size(), '0') + bits};
    } else {
      if (n.op == "G_PTR_ADD") {
        auto Base = x.getInteger("vreg");
        auto Offset =
            a.size() == 3 ? obj(a[2]).getInteger("vreg") : std::nullopt;
        if (!Base || !Offset || !FullIndexPointers.count(d) ||
            !FullIndexPointers.count(*Base) || !SameElementType(*Base) ||
            !IntegerOperands.count(*Offset))
          return fail("pointer addition types or layout");
      }
      if (LoadChoice && n.op == "G_ANYEXT")
        op = old && SignWitness ? "G_SEXT" : "G_ZEXT";
      const ValueOpcode *Value =
          n.op == "G_PTR_ADD" ? nullptr
                              : valueOpcode(StringRef(op).split('!').first);
      auto IsShape = [&](ValueShape Shape) {
        return Value && Value->Shape == Shape;
      };
      bool Scan = (gpu || Interface) && isScan(n.op) && w == 32;
      bool Byte = (gpu || Interface) && FPProgram && convertedByte(n.op) &&
                  w == 32;
      bool ToFP = isIntToFP(n.op) || Byte;
      bool Convert = FPProgram && (ToFP || isFPToInt(n.op));
      bool Cast = FPProgram && (n.op == "G_FPEXT" || n.op == "G_FPTRUNC");
      bool Narrow = IsShape(ValueShape::Narrow),
           Threeway = IsShape(ValueShape::Threeway),
           Fixed = IsShape(ValueShape::Fixed),
           Unary = IsShape(ValueShape::Unary);
      bool Truncate = Narrow || IsShape(ValueShape::Truncate) ||
                      (Cast && n.op == "G_FPTRUNC"),
           Extend =
               IsShape(ValueShape::Extend) || (Cast && n.op == "G_FPEXT");
      bool ClassTest = (FPProgram || Interface) && n.op == "G_IS_FPCLASS";
      bool FPTest = FPCompare || ClassTest;
      bool WideComparison =
          AArch64 && n.op == "G_ICMP" && w != 1 && IntegerOperands.count(d);
      bool Compare = n.op == "G_ICMP" || FPCompare,
           Select = n.op == "G_SELECT", Copy = op == "COPY" || ReadAny;
      bool shift = IsShape(ValueShape::Shift),
           inreg = n.op == "G_SEXT_INREG" || isAssertion(n.op),
           funnel = IsShape(ValueShape::Funnel),
           extract = n.op == "G_UBFX" || n.op == "G_SBFX";
      bool Sign = n.op == "G_FABS" || n.op == "G_FNEG";
      bool CopySign = n.op == "G_FCOPYSIGN";
      if (op == "G_OR!nnan!disjoint" && w == 16 && &n != HalfCopySignOr)
        return fail("ambiguous floating format on masked G_OR");
      bool BitCount = IsShape(ValueShape::Count) || Scan;
      bool Reverse = IsShape(ValueShape::Reverse);
      if (Threeway && w < 2)
        return fail(n.op + " result is narrower than 2 bits");
      if (op == "G_BSWAP" && w % 16)
        return fail("byte swap width");
      auto IsFPWidth = [](unsigned Width) {
        return Width == 16 || Width == 32 || Width == 64;
      };
      bool Scale = n.op == "G_FLDEXP";
      if (Scale && ((!gpu && !Interface) || !preservesIEEE(f, w)))
        return fail("requires IEEE ldexp with preserved denormals");
      if ((Sign || CopySign || Scale) && !IsFPWidth(w))
        return fail("unsupported floating width");
      bool Extreme = FPProgram && !fpExtreme(n.op).empty();
      bool Selection = FPProgram && isFPSelection(n.op);
      if (Selection && (num(mi, "flags") || !IEEERegisters.count(d) ||
                        (n.op == "G_AMDGPU_FMED3" && w == 64) ||
                        (Count != 1 && !(n.op == "G_AMDGPU_CLAMP" &&
                                         Count == 2 && w == 16))))
        return fail("unsupported floating selection shape or flags");
      bool Bound = !Extreme && !Selection && isFPBound(n.op);
      bool Canon = n.op == "G_FCANONICALIZE";
      bool FMA = FPProgram &&
                 (n.op == "G_FMA" || n.op == "G_FMAD" || n.op == DivFmas);
      bool Reciprocal = FPProgram && isReciprocal(n.op);
      // The device selects one result that LLVM does not give. So an old site
      // does not permit each result of the model.
      if (Reciprocal && old)
        return fail("unsupported " + n.op + " on the old side");
      if (Reciprocal && (num(mi, "flags") || Count != 1 || w != 32))
        return fail("unsupported " + n.op + " shape or flags");
      bool UnaryFP =
          FPProgram && (n.op == "G_FSQRT" || n.op == "G_AMDGPU_CLAMP" ||
                        !fpRounding(n.op).empty() || Reciprocal);
      bool Arithmetic = UnaryFP || Extreme || Selection ||
                        (FPProgram && !fpArithmetic(n.op).empty());
      if (Extreme && BFloatRegisters.count(d) &&
          StringRef(n.op).ends_with("_IEEE"))
        return fail("unsupported bfloat IEEE minimum or maximum");
      if ((Cast || FMA || Arithmetic) && !FPType(d))
        return fail("requires typed floating-point operation");
      if (Canon && FPProgram) {
        if (!FPType(d))
          return fail("requires typed floating-point canonicalization");
      } else if ((Bound || Canon) &&
                 (!gpu || Count != 1 || !BoundType(d) ||
                  (w != 32 && w != 16) || !preservesDenormals(f, w))) {
        return fail("requires scalar FP bounds with preserved denormals");
      }
      bool Median = (gpu || Interface) && (w == 16 || w == 32) &&
                    (isIntegerMedian(n.op) || n.op == "G_AMDGPU_FMED3" ||
                     !extremeOfThree(n.op).empty());
      uint64_t bits;
      if (inreg &&
          (StringRef(op).split(':').second.getAsInteger(10, bits) ||
           (n.op == "G_ASSERT_ALIGN" ? Log2_64(bits) > w : bits >= w)))
        return fail("in-register width");
      bool ExplicitPredicate = Compare && !NEONPred;
      if (!(Value || Scan || Compare || ClassTest || Select || extract ||
            inreg || Copy || Truncate || Extend || Median || Sign ||
            CopySign || Scale || Bound || Canon || FMA || Arithmetic ||
            Convert || Div || n.op == "G_PTR_ADD") ||
          a.size() != (ExplicitPredicate || Select || funnel || extract ||
                               Median || FMA || Fixed
                           ? 4
                       : Truncate || Extend || Copy || Sign || BitCount ||
                               Reverse || Canon || Convert || UnaryFP || Unary
                           ? 2
                           : 3) ||
          (n.op == "G_ICMP" && w != 1 &&
           ((!WideComparison && !ScalarBooleans.count(d) &&
             !IsScalarWord(d)) ||
            num(mi, "flags"))))
        return fail("unsupported " + n.op);
      if (Count > 1 &&
          (extract || Median || Scan || Byte || isAssertion(n.op) ||
           n.op == "G_PEXT" || n.op == "G_PDEP"))
        return fail("scalar-only operation");
      SmallVector<A, 4> Arguments(Count);
      unsigned firstWidth = 0;
      for (unsigned Index = ExplicitPredicate ? 2 : 1;
           Index < a.size() - unsigned(inreg || ClassTest || Fixed);
           Index++) {
        const auto &Operand = obj(a[Index]);
        if (!Operand.get("vreg"))
          return fail("source");
        unsigned Reg = num(Operand, "vreg");
        if (Select && Index != 1 && !SameElementType(Reg))
          return fail("select pointer type mismatch");
        if (WideComparison && !PointerEquality && !IntegerOperands.count(Reg))
          return fail("requires integer comparison operands");
        if (FPCompare && AArch64) {
          if (!IEEERegisters.count(Reg) || !IntegerOperands.count(d) ||
              (Count == 1 && w != 1 && w != 32) ||
              (NEONPred && (Count < 2 || w != width.at(Reg) ||
                            (Count * w != 64 && Count * w != 128))))
            return fail("unsupported AArch64 floating comparison type");
        } else if (ClassTest && !FPProgram && BFloatRegisters.count(Reg)) {
          // The rule reads the class with the IEEE format of the width.
          return fail("unsupported G_IS_FPCLASS on bf16");
        } else if (FPTest &&
                   ((w != 1 && (w != 32 || BFloatRegisters.count(Reg))) ||
                    !IntegerOperands.count(d) ||
                    (!IEEERegisters.count(Reg) &&
                     !BFloatRegisters.count(Reg)) ||
                    (FPCompare &&
                     BFloatRegisters.count(Reg) !=
                         BFloatRegisters.count(num(obj(a[2]), "vreg"))) ||
                    (!FPCompare && !preservesIEEE(f, width.at(Reg))))) {
          return fail("requires IEEE test with preserved denormals and "
                      "i1 or i32 result");
        }
        if (Convert) {
          unsigned FP = ToFP ? d : Reg;
          unsigned Int = ToFP ? Reg : d;
          // The width selects the format of an AMDGPU result of 32 bits, also
          // if the register has the type i32.
          bool Word =
              (gpu || Byte) && ToFP && w == 32 && IntegerOperands.count(d);
          if ((!Word && !FPType(FP)) || !preservesIEEE(f, width.at(FP)))
            return fail(
                "requires typed IEEE conversion with preserved denormals");
          if (!IntegerOperands.count(Int) || width.at(Int) > 64 ||
              (Byte && width.at(Int) != 32))
            return fail("unsupported integer conversion operand");
          if (BFloatRegisters.count(d) && width.at(Int) > 24 &&
              num(mi, "flags"))
            return fail("unsupported wide bfloat conversion flags");
        }
        if ((Narrow || Threeway || Fixed || Unary) &&
            (!IntegerOperands.count(d) || !IntegerOperands.count(Reg)))
          return fail(n.op + " requires integer operands");
        // AMDGPURegBankLegalizeRules.cpp has scans of 32 and 64 bits only.
        if (Scan && width.at(Reg) != 32 && width.at(Reg) != 64)
          return fail(n.op + " requires an operand of 32 or 64 bits");
        if (BitCount || Reverse) {
          if (!IntegerOperands.count(d) || !IntegerOperands.count(Reg))
            return fail("requires integer bit operands");
          // Zero-poison counts exclude the all-zero input. CTLS
          // excludes the sign bit from its result.
          if (BitCount) {
            unsigned Largest = width.at(Reg);
            if (StringRef(op).ends_with("_ZERO_POISON") || op == "G_CTLS")
              --Largest;
            if (!isUIntN(w, Largest))
              return fail("count result too narrow");
          }
        }
        if (Scale && (!IEEERegisters.count(d) ||
                      (Index == 1 ? !IEEERegisters.count(Reg)
                                  : !IntegerOperands.count(Reg))))
          return fail("requires floating value and integer exponent");
        // Class tests distinguish IEEE half from bfloat16. Width alone
        // cannot establish the exponent layout of a sign operand.
        if (Selection && !IEEERegisters.count(Reg))
          return fail("requires IEEE floating selection operand");
        if (GuardedFP && Sign && BFloatRegisters.count(d) && !Flip) {
          if (!BFloatRegisters.count(Reg))
            return fail("requires matching bfloat operands");
        } else if (((Flip && !Extreme) || (GuardedFP && !FPCompare)) &&
                   !(Select && Index == 1)) {
          // Both value promises and zero-sign choices use the IEEE
          // format selected by width. Raw s16 is ambiguous with bfloat.
          auto IsIEEE = [&](unsigned R) {
            return FPType(R) && !BFloatRegisters.count(R);
          };
          if ((!isIntToFP(n.op) && !IsIEEE(Reg)) || !IsIEEE(d))
            return fail("requires IEEE floating LLT");
        }
        if ((Cast || FMA) && !FPType(Reg))
          return fail("requires typed floating-point operand");
        if ((Canon && FPProgram) || FMA || Arithmetic
                ? !FPType(Reg) ||
                      BFloatRegisters.count(d) != BFloatRegisters.count(Reg)
            : (Bound || Canon)
                ? !BoundType(Reg)
                : !FPCompare && StringRef(op).ends_with("!nnan") &&
                      (!IEEERegisters.count(Reg) || !IEEERegisters.count(d)))
          return fail("requires IEEE floating LLT");
        if ((n.op == "G_ASSERT_SEXT" || n.op == "G_ASSERT_ZEXT") &&
            Banks.count(d) && Banks.at(d) != Banks[Reg])
          return fail("assertion bank");
        unsigned N = Shapes.at(Reg).Count;
        if (N != Count && !(Select && Index == 1 && N == 1))
          return fail("inconsistent lane counts");
        if (!firstWidth)
          firstWidth = width[Reg];
        if (!values.count(Reg) ||
            !(Truncate                           ? width[Reg] > w
              : Extend                           ? width[Reg] < w
              : BitCount || Convert || ClassTest ? true
              : Compare || Threeway              ? width[Reg] == firstWidth
              : Select && Index == 1
                  ? width[Reg] == 1 ||
                        (Count == 1 && MaskedFlags.count(Reg)) ||
                        (AArch64 && N == Count && IntegerOperands.count(Reg))
              : Scale && Index == 2    ? width[Reg] > 0
              : CopySign && Index == 2 ? IsFPWidth(width[Reg])
              : extract && Index > 1   ? width[Reg] > 0
              : (shift && Index == 2) || (funnel && Index == 3)
                  ? width[Reg] > 0
                  : width[Reg] == w))
          return fail("width or use");
        auto &Value = values.at(Reg);
        for (unsigned K = 0; K < Count; ++K)
          Arguments[K].push_back(N == 1 ? Value : arr(arr(Value)[1])[K]);
      }
      UniformOp = Copy || ReadAny || Truncate || Extend || Compare ||
                  n.op == "G_SEXT_INREG" || Value;
      // The scale is a part of the opcode. An exact product rounds down.
      if (Fixed)
        for (auto &Lane : Arguments)
          Lane.push_back(Literal(1, 0));
      auto &args = Arguments.front();
      // Copies to SCC test for nonzero. Truncation is equivalent only
      // when the widened condition has no bits set above bit zero.
      if (n.op == "G_AND" && IsScalarWord(d) &&
          llvm::is_contained(args, Literal(32, 1)))
        MaskedFlags.insert(d);
      // G_SELECT tests zero versus nonzero, even for a lane whose
      // least significant bit is clear.
      if (Select && AArch64 && firstWidth != 1) {
        for (auto &Lane : Arguments)
          Lane[0] = appendScalar(nodes, "G_ICMP:ne", A{1},
                                 A{Lane[0], Literal(firstWidth, 0)});
      } else if (Select && firstWidth == 32) {
        args[0] = appendScalar(nodes, "G_TRUNC", A{1}, A{args[0]});
      }
      if (Canon)
        Canonicalized.insert(d);
      if (Bound) {
        if (!validFPBound(n.op, w, args))
          return fail("expected positive normal floating bounds");
        if (!num(mi, "flags"))
          for (unsigned K = 1; K < a.size(); ++K) {
            unsigned R = num(obj(a[K]), "vreg");
            if (NumericBounds.count(R) || Canonicalized.count(R) ||
                positiveNormal(w, args[K - 1]))
              continue;
            // Non-IEEE med3 selects the lower bound even for an sNaN.
            if (n.op == "G_AMDGPU_FMED3" && !preservesIEEE(f, w))
              continue;
            // G_FMINNUM and G_FMAXNUM permit the number in every
            // FPEnv. Specialize only a source choice on a direct input.
            // On refutation Lean must exclude all other outcomes.
            if (!old || (n.op != "G_FMINNUM" && n.op != "G_FMAXNUM") ||
                arr(args[K - 1])[0] != "in" ||
                !StringRef(op).ends_with(K == 1 ? "!number0" : "!number1"))
              return fail("unresolved signaling NaN input");
            NumberChoices.push_back(A{n.op, args[K - 1], args[2 - K]});
          }
        NumericBounds.insert(d);
      }
      if (extract) {
        // The pin gives no result outside this range. Do not assume
        // that a dynamic field is in bounds, even for a dead result. A
        // chosen value can be a literal here, so ask for the register.
        auto &offset = arr(args[1]), &size = arr(args[2]);
        if (!LiteralRegisters.count(num(obj(a[2]), "vreg")) ||
            !LiteralRegisters.count(num(obj(a[3]), "vreg"))) {
          if (!ProvesRange)
            return fail("dynamic bitfield range");
          if (width.at(num(obj(a[2]), "vreg")) !=
              width.at(num(obj(a[3]), "vreg")))
            return fail("bitfield operand widths");
          Ranged.insert(n.op);
        } else {
          unsigned start, count;
          if (offset[0] != "lit" || size[0] != "lit" ||
              offset[1] != size[1] ||
              offset[2].getAsString()->getAsInteger(16, start) ||
              size[2].getAsString()->getAsInteger(16, count) || !count ||
              start >= w || count > w - start)
            return fail("bitfield range");
        }
      }
      // AArch64 vector comparisons produce all ones in each true lane.
      // SI and AArch64 scalar comparisons represent true as one.
      if ((Compare || ClassTest) && w != 1) {
        for (auto &Lane : Arguments)
          Lane = A{appendScalar(nodes, op, A{1}, Lane)};
        op = AArch64 && Count > 1 ? "G_SEXT" : "G_ZEXT";
      }
      A Lanes;
      for (auto &Args : Arguments) {
        // One trapping lane invalidates the entire execution, even if
        // its quotient is unused or only another lane is returned.
        if (Div)
          Guards.record(nodes, old, n.op, w, Args);
        Lanes.push_back(Copy || Canon ? Args[0]
                                      : appendScalar(nodes, op, A{w}, Args));
      }
      ref = Count == 1 ? Lanes[0] : V(A{"lanes", std::move(Lanes)});
    }
    // Uniformity compares active execution lanes. The elements of a
    // packed word can differ from each other.
    // Every register input must be known uniform, including carry-in.
    if (Banked && UniformOp &&
        llvm::all_of(ArrayRef<V>(a).drop_front(DefCount), [&](const V &Arg) {
          auto &Operand = obj(Arg);
          auto Src = Operand.getInteger("vreg");
          return Src ? Uniform.count(*Src) != 0 : !Operand.get("phys");
        }))
      for (unsigned J = 0; J < DefCount; ++J)
        Uniform.insert(num(obj(a[J]), "vreg"));
    // Program lowering can read a control literal only through copies
    // of G_CONSTANT. A chosen value for G_IMPLICIT_DEF is not a literal.
    if ((AArch64 || IsScalarWord(d)) &&
        (n.op == "G_CONSTANT" || (op == "COPY" && x.get("vreg") &&
                                  ConstantWords.count(num(x, "vreg")))))
      ConstantWords.insert(d);
    if (n.op == "G_CONSTANT" ||
        (op == "COPY" && x.get("vreg") &&
         LiteralRegisters.count(num(x, "vreg"))))
      LiteralRegisters.insert(d);
    values.emplace(d, ref);
    A Row{i, d, ref};
    for (unsigned J = 1; J < DefCount; ++J) {
      unsigned Dst = num(obj(a[J]), "vreg");
      Row.push_back(Dst);
      Row.push_back(values.at(Dst));
    }
    source.push_back(std::move(Row));
  }
  // With denormals preserved, canonicalization can change a NaN's
  // payload and signaling bit. Only direct numeric comparisons that
  // discard the payload may consume this abstract value.
  if (!FPProgram && !Canonicalized.empty())
    for (const auto &User : g.nodes)
      for (const auto &Input : User.inputs)
        if (Input.def < g.nodes.size() &&
            g.nodes[Input.def].op == "G_FCANONICALIZE" && !isFPBound(User.op))
          return fail("observable canonical NaN payload");
  CurrentMI.reset();
  if (Wave) {
    if (ReadsFrom.empty() || (!old && Selectors != ReadsFrom))
      return fail("different convergent reads");
    Selectors = std::move(ReadsFrom);
  }
  if (NeedsActiveLane && (memory || Division || writes.empty() ||
                          llvm::any_of(writes, [](const V &Reg) {
                            return !Reg.getAsString()->starts_with("VGPR");
                          })))
    return fail("requires active VGPR observations");
  if (Mixed && !SawStore)
    return fail("missing corresponding store");
  if (!OneSidedRead && !RepeatedRead && !Straight &&
      Loaded != LoadedWidths.size())
    return fail("the two sides load a different number of lanes");
  origins.push_back(std::move(source));
  return !ret.empty() || fail("no observable output");
}
} // namespace mir
