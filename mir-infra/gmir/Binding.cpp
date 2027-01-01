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
#include <array>
#include <numeric>
#include <optional>
namespace mir {
// LLT is printed by LLVM in the capture. Preserve the view in both the
// entry and exit contract so a vector can never alias an independent scalar.
IntegerShape integerShape(StringRef Type, unsigned MaxWidth) {
  IntegerShape Shape;
  if (Type.consume_front("<")) {
    auto [Lanes, Element] = Type.split(" x ");
    if (!Element.consume_back(">") || Lanes.getAsInteger(10, Shape.Count) ||
        Shape.Count < 2 || Shape.Count > 64)
      return {};
    Type = Element;
  }
  // Floating sign operations and bitcasts use the raw lane bits. No
  // assumption about the exponent or significand format is required.
  if (Type == "bf16" || Type == "f16")
    return {Shape.Count, 16};
  if (Type == "f32" || Type == "f64")
    return {Shape.Count, Type == "f32" ? 32u : 64u};
  if (!(Type.consume_front("s") || Type.consume_front("i")) ||
      Type.getAsInteger(10, Shape.Width) || Shape.Width > MaxWidth)
    return {};
  return Shape;
}
std::string IntegerShape::location(StringRef Reg, unsigned Lane) const {
  if (Count == 1)
    return Reg.str();
  return Reg.str() + "[" + std::to_string(Lane) + ":" + std::to_string(Count) +
         "xi" + std::to_string(Width) + "]";
}

// Both callers supply lanes in little-endian order. A poison lane affects
// only the result lanes whose bits overlap it.
A regroupLanes(A &Nodes, const A &Source, unsigned InputWidth,
               unsigned OutputWidth) {
  if (InputWidth == OutputWidth)
    return Source;
  A Lanes;
  if (InputWidth < OutputWidth) {
    unsigned Parts = OutputWidth / InputWidth;
    for (unsigned K = 0; K < Source.size(); K += Parts) {
      A Args;
      for (unsigned J = 0; J < Parts; ++J)
        Args.push_back(Source[K + J]);
      Lanes.push_back(
          appendScalar(Nodes, "G_MERGE_VALUES", A{OutputWidth}, Args));
    }
  } else {
    unsigned Parts = InputWidth / OutputWidth;
    for (const auto &Lane : Source) {
      A Widths;
      for (unsigned J = 0; J < Parts; ++J) {
        Widths.push_back(OutputWidth);
        Lanes.push_back(A{"n", Nodes.size(), J});
      }
      Nodes.push_back(A{"G_UNMERGE_VALUES", std::move(Widths), A{Lane}});
    }
  }
  return Lanes;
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

unsigned pointerWidth(StringRef Type, StringRef Layout) {
  unsigned AS;
  if (!Type.consume_front("p") || Type.getAsInteger(10, AS))
    return 0;
  auto DL = DataLayout::parse(Layout);
  if (!DL) {
    consumeError(DL.takeError());
    return 0;
  }
  return DL->isNonIntegralAddressSpace(AS) ? 0 : DL->getPointerSizeInBits(AS);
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

unsigned aarch64Width(StringRef Reg) {
  unsigned Index;
  if (Reg.size() < 2 || Reg.drop_front().getAsInteger(10, Index) ||
      Index >= 32 || Reg.drop_front() != std::to_string(Index))
    return 0;
  if ((Reg[0] == 'W' || Reg[0] == 'X') && Index >= 8)
    return 0;
  switch (Reg[0]) {
  case 'B':
    return 8;
  case 'H':
    return 16;
  case 'S':
  case 'W':
    return 32;
  case 'D':
  case 'X':
    return 64;
  case 'Q':
    return 128;
  default:
    return 0;
  }
}
namespace {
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

// Whole-function binding. No hypothesis about a matched instruction is
// introduced into the proof. Both sides are lowered from scratch.
struct Scalar {
  unsigned XLen = 0;
  bool InsertReturn = false;
  unsigned InsertFactor = 0, InsertWidth = 0;
  bool gpu = false, choice = false, memory = false;
  bool FixChoices = false, PairedChoices = false;
  bool NopExit = false;
  A CoinWidths, PickWidths, NumberChoices;
  std::set<unsigned> IndexPicks;
  bool TrackFreezes = false;
  A SourceFreezes;
  std::map<unsigned, V> FrozenOperands;
  unsigned WidePick = 0;
  bool OrderedStores = false;
  // Each access stays at its place in the independent programs. The DAG only
  // checks the interface.
  bool Straight = false;
  // One access and its parts, or one store with other lanes. See
  // selectDivided.
  bool Divided = false;
  // Each G_IMPLICIT_DEF is a choice of the divided programs.
  bool DividedPicks = false;
  // All accesses are loads, and their memory operands have one address space.
  bool SharedSpace = false;
  unsigned VolatilePrefix = 0;
  bool Reads = false, FinalStore = false, OneSidedRead = false;
  bool Mixed = false;
  bool LoadChoice = false, SignWitness = false, RepeatedRead = false;
  bool Wave = false, Group = false, Workitem = false;
  bool ThreadPointer = false;
  std::string Preload;
  A Selectors;
  A LoadedWidths;
  StringRef ReturnOp;
  // A tuple is one atomic value only when no other view of any of
  // its lanes is read. The code never equates partial and whole aliases.
  static std::set<std::string> units(StringRef name) {
    name.consume_back("_LO16");
    SmallVector<StringRef, 4> parts;
    name.split(parts, '_');
    if (parts.empty() || parts.size() > 32)
      return {};
    auto file = parts.front().take_front(4);
    if (file != "SGPR" && file != "VGPR")
      return {};
    unsigned next = 0;
    std::set<std::string> result;
    for (auto part : parts) {
      StringRef index = part;
      unsigned n;
      if (!index.consume_front(file) || index.getAsInteger(10, n) || n >= 256 ||
          index != std::to_string(n) || (!result.empty() && n != next))
        return {};
      result.insert(part.str());
      next = n + 1;
    }
    return result;
  }
  static bool pairReg(StringRef name) {
    return name.starts_with("VGPR") && units(name).size() == 2;
  }
  bool doubleRegister(StringRef Reg) const {
    return XLen && FPProgram && Reg.consume_front("F1") &&
           Reg.consume_back("_D") && Reg.size() == 1 && Reg[0] >= '0' &&
           Reg[0] <= '7';
  }
  unsigned regWidth(StringRef Reg) const {
    if (doubleRegister(Reg))
      return 64;
    if (XLen)
      return XLen;
    if (!gpu)
      return aarch64Width(Reg);
    if (Reg.ends_with("_LO16"))
      return 16;
    auto IDs = units(Reg);
    return IDs.empty() ? (Reg.starts_with("X") ? 64 : 32) : 32 * IDs.size();
  }
  A inputs, nodes, origins;
  bool Division = false, Vector = false, FPProgram = false;
  bool PacksLanes = false;
  // A read has bits that the list of live-ins does not declare. The entry
  // contract does not cover them.
  bool UndeclaredBits = false;
  // The claim can say that each operation has operands in its range
  // (GMIR/InRange.lean). Ranged has the names of these operations.
  bool ProvesRange = false;
  std::set<std::string> Ranged;
  DivisionGuards Guards;
  std::map<std::string, unsigned> ports;
  std::map<std::string, std::array<std::optional<unsigned>, 2>> EntryReads;
  std::map<std::string, IntegerShape> EntryViews;
  std::string error;
  std::optional<unsigned> CurrentMI;
  bool fail(StringRef reason) {
    error = reason.str();
    return false;
  }
  bool project(const Graph &g, bool old, A &results, std::string &ret) {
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
    auto Alias = [](StringRef Reg) {
      bool GPR = Reg.starts_with("W") || Reg.starts_with("X");
      return ((GPR ? "X" : "Q") + Reg.drop_front()).str();
    };
    std::set<std::string> live, lanes;
    for (auto &v : array(block, "live")) {
      auto &l = obj(v);
      auto reg = str(l, "reg");
      // A repeated full live-in names exactly the same physical register.
      if (gpu && str(l, "lanes") == "18446744073709551615" && live.count(reg))
        continue;
      if (str(l, "lanes") != "18446744073709551615" || !live.insert(reg).second)
        return fail("live-in lanes");
      if (gpu) {
        auto ids = units(reg);
        if (ids.empty() || StringRef(reg).ends_with("_LO16"))
          return fail("unsupported GPU input");
        for (auto &p : ids)
          if (!lanes.insert(p).second)
            return fail("overlapping GPU live-ins");
      } else if (XLen) {
        if (FPProgram) {
          if (!doubleRegister(reg))
            return fail("unsupported RISC-V FP live-in");
          continue;
        }
        if (ThreadPointer && reg == "X4")
          continue;
        if (reg.size() != 3 || !StringRef(reg).starts_with("X1") ||
            reg[2] < '0' || reg[2] > '7')
          return fail("unsupported RISC-V live-in");
      } else {
        // W and X alias each other. B, H, S, D and Q are views of a
        // separate register file, even when the register number matches.
        if (!aarch64Width(reg) || !lanes.insert(Alias(reg)).second)
          return fail("unsupported or aliased AArch64 live-in");
      }
    }
    // The RISC-V ABI reserves X4 for the thread pointer. Treat it as an
    // arbitrary XLEN-bit input shared by both sides, even without a live-in.
    if (ThreadPointer)
      live.insert("X4");
    if (Interface) {
      // Every declared input exists on both sides, also without a reader.
      for (unsigned I = 0; I < array(*Interface, "inputs").size(); ++I)
        live.insert(str(obj(array(g.mi(I), "operands")[1]), "phys"));
    } else if (!gpu && !XLen) {
      // A tracked W live-in can accompany an X read. Quantify the entire
      // read, leaving the upper bits unconstrained. Untracked lists can
      // also omit inputs. Never split overlapping views into two ports.
      bool Tracked = StringRef(str(f, "properties")).contains("TracksLiveness");
      auto Declared = std::move(live);
      live.clear();
      lanes.clear();
      for (const auto &[Name, Sites] : EntryReads) {
        CurrentMI = Sites[old];
        if (!aarch64Width(Name) || !lanes.insert(Alias(Name)).second)
          return fail("unsupported or aliased AArch64 input");
        if ((Tracked || !Declared.empty()) && !Declared.count(Name)) {
          // A declared super-register supplies its low subregister. The
          // entry still has a single view, shared by both sides.
          bool Covered = false;
          for (const auto &Reg : Declared)
            Covered |= Alias(Reg) == Alias(Name) &&
                       aarch64Width(Reg) > aarch64Width(Name);
          if (Tracked && !Covered &&
              (Name[0] != 'X' || !Declared.count("W" + Name.substr(1))))
            return fail("unbound input");
          UndeclaredBits |= !Covered;
        }
        live.insert(Name);
      }
      for (const auto &Name : Declared)
        if (!lanes.count(Alias(Name)))
          live.insert(Name);
      CurrentMI.reset();
    }
    if (gpu) {
      // LLVM may print a tuple as one live-in or its consecutive units.
      // Preserve the actual COPY read, and reject any inconsistent view.
      std::map<std::string, std::string> views;
      live.clear();
      // Keep a tuple intact on both sides even when the last read is
      // removed on one side. A missing access may also eliminate its
      // address live-in. Keep that input unconstrained in both programs,
      // and still require all units on every side that actually reads it.
      for (const auto &[Name, Sites] : EntryReads) {
        CurrentMI = Sites[old];
        auto pieces = units(Name);
        if (pieces.empty())
          return fail("unmodeled GPU register");
        bool Absent = OneSidedRead && !Sites[old] &&
                      llvm::none_of(pieces, [&](const auto &Part) {
                        return lanes.count(Part);
                      });
        for (auto &part : pieces) {
          if (!Absent && !lanes.count(part))
            return fail("unbound GPU register");
          auto [it, ok] = views.emplace(part, Name);
          if (!ok && it->second != Name)
            return fail("overlapping GPU views");
        }
        live.insert(Name);
      }
      CurrentMI.reset();
      for (auto &part : lanes)
        if (!views.count(part))
          live.insert(part);
    }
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
    // AMDGPU pointers to global and constant memory have the same bits and name
    // the same bytes. If all memory operands have one space, and no access
    // writes, the permissions of the other space have no use.
    auto SameBytes = [&](const O &Mem, unsigned Space) {
      unsigned Named = num(Mem, "addressSpace");
      return Named == Space ||
             (SharedSpace && num(Mem, "flags") == MachineMemOperand::MOLoad &&
              ((Named == 1 && Space == 4) || (Named == 4 && Space == 1)));
    };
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
      if (Ptr && StoredPointers.count(num(o, "vreg"))) {
        // The value has no access through it, so its address space needs no
        // memory model. The checks of a bank and of a vector stay the same.
        unsigned Count = Ptr->get("lanes") ? num(*Ptr, "lanes") : 1;
        if (!PtrWidth || num(*Ptr, "width") != PtrWidth ||
            field(o, "class") != V(nullptr) || field(o, "bank") != V(nullptr))
          return fail("width, class or bank of a stored pointer");
        if (Count != 1 &&
            (!Little || Count > 64 || Wave || Group || Workitem || Mixed))
          return fail("unsupported pointer vector");
        Vector |= Count != 1;
        Shapes[num(o, "vreg")] = {Count, PtrWidth};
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
            (l == "p1" || (FinalStore && (!Reads || Straight) && l == "p0") ||
             (FinalStore && PointerFacts && Ptr && (l == "p3" || l == "p5")) ||
             (Reads && (!FinalStore || Straight))))) &&
          field(o, "class") == V(nullptr) &&
          (field(o, "bank") == V(nullptr) ||
           (FinalStore && o.getString("bank") == "SGPR"))) {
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
        if ((PointerBits || StoreAddress) && Ptr &&
            Ptr->getInteger("indexWidth") == PtrWidth)
          FullIndexPointers.insert(r);
        unsigned Count = Ptr && Ptr->get("lanes") ? num(*Ptr, "lanes") : 1;
        if (Count != 1) {
          if (!Little)
            return fail("vector in a big-endian data layout");
          if ((!gpu && !AArch64) || memory || Wave || Group || Workitem ||
              (choice && !FixChoices) || Count > 64)
            return fail("unsupported pointer vector");
          Vector = true;
        }
        Shapes[r] = {Count, PtrWidth};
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
      // Pre-legalization AArch64 can constrain only the condition and
      // its producer to GPR. The LLT still determines the value width.
      bool General = AArch64 && o.getString("bank") == "GPR" &&
                     Shape.Count == 1 && Shape.Width <= 64 &&
                     (Element.starts_with("i") || Element.starts_with("s"));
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
    // An untyped s16 cannot distinguish half from bfloat. A canonical
    // site in this profile must have an unambiguous IEEE format.
    auto FPType = [&](unsigned R) {
      return IEEERegisters.count(R) || BFloatRegisters.count(R) ||
             (RawFP.count(R) && width.at(R) != 16);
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
        if (Banked || HasVCC)
          return fail("unsupported register banks for " + n.op);
        std::map<unsigned, A> Results;
        for (const auto &Item : *Operations) {
          const auto &Op = obj(Item);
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
      unsigned DefCount = Pair ? 2 : split && !a.empty() ? a.size() - 1 : 1;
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
      auto op = FPProgram ? fpProgramOp(mi) : scalarOp(g, i);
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
            if (!Reg || !Reg->starts_with("SGPR") || units(*Reg).size() != 2 ||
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
        // Only the intermediate target uses the unfrozen operand. The
        // original stream retains the site for ChoicesSim.insertFreezes.
        if (FixChoices && !TrackFreezes && n.op == "G_FREEZE") {
          values.emplace(d, values.at(num(obj(a[1]), "vreg")));
          source.push_back(A{i, d, values.at(d)});
          continue;
        }
        // These are candidate source witnesses. The independent program
        // retains each lane's choice and Lean checks all fixes together.
        if (FixChoices) {
          unsigned Count = Shapes.at(d).Count;
          A Lanes;
          for (unsigned K = 0; K < Count; ++K) {
            // Mirror ChoiceRegion.coined in instruction and lane order.
            // A target pick contributes its whole word, an extension only
            // the high bits. Keep these separate from physical live-ins.
            unsigned W = width[d];
            bool Coined = PairedChoices && !old;
            // Match independent source picks to target picks in order.
            // The plan must prove that each reused target coin is defined.
            bool SourcePick = PairedChoices && old && Pick;
            auto &Widths = SourcePick ? PickWidths : CoinWidths;
            unsigned CoinWidth = SourcePick && WidePick ? WidePick : W;
            V Coin = A{"in", inputs.size() + Widths.size(), CoinWidth};
            if (Coined || SourcePick)
              Widths.push_back(CoinWidth);
            if (CoinWidth != W) {
              Coin = appendScalar(nodes, CoinWidth < W ? "G_ZEXT" : "G_TRUNC",
                                  A{W}, A{Coin});
            }
            if (Pick) {
              if (Coined || SourcePick)
                Lanes.push_back(std::move(Coin));
              else
                Lanes.push_back(A{"lit", W, std::string((W + 3) / 4, '0')});
              continue;
            }
            auto &Input = values.at(num(obj(a[1]), "vreg"));
            auto &Arg = Count == 1 ? Input : arr(arr(Input)[1])[K];
            if (n.op == "G_FREEZE") {
              if (old) {
                if (arr(Arg)[0] != "in" ||
                    integer(arr(Arg)[1]) >= inputs.size())
                  return fail("expected a frozen input lane");
                Coin = A{"in", inputs.size() + SourceFreezes.size(), W};
                SourceFreezes.push_back(Arg);
              } else {
                FrozenOperands.emplace(integer(arr(Coin)[1]), Arg);
              }
              Lanes.push_back(std::move(Coin));
              continue;
            }
            auto Result = appendScalar(
                nodes, old && SignWitness ? "G_SEXT" : "G_ZEXT", A{W}, A{Arg});
            if (Coined) {
              unsigned Low = width.at(num(obj(a[1]), "vreg"));
              SmallString<32> Mask;
              APInt::getHighBitsSet(W, W - Low).toStringUnsigned(Mask, 16);
              auto High =
                  appendScalar(nodes, "G_AND", A{W},
                               A{Coin, A{"lit", W, Mask.str().lower()}});
              Result = appendScalar(nodes, "G_OR", A{W}, A{Result, High});
            }
            Lanes.push_back(std::move(Result));
          }
          values.emplace(d, Count == 1 ? Lanes[0]
                                       : V(A{"lanes", std::move(Lanes)}));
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
            (!FPProgram && !SameBytes(Mem, pointers.at(Ptr))) ||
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
        if (Straight && pointers.at(ptr) == 4)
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
                return Alias(*Reg) == Alias(*W.getAsString());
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
          auto ids = units(reg);
          if (slot >= (memory ? 4u : 64u) || ids.empty())
            return fail("output register");
          for (const auto &Write : writes) {
            if (Overwrite && Write == reg)
              continue;
            for (auto &Part : units(*Write.getAsString()))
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
            if (Alias(*Write.getAsString()) == Alias(reg))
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
        // holds for each value.
        bool EntryPointer = gpu && n.op == "COPY" && x.get("phys") &&
                            !units(str(x, "phys")).empty();
        bool ComputeAddress = StoreAddress && FullIndexPointers.count(d) &&
                              (n.op == "G_CONSTANT" || n.op == "G_PTR_ADD" ||
                               n.op == "G_INTTOPTR");
        if ((merge && pointers.count(d) && w != 64) ||
            (FinalStore && !Divided && pointers.count(d) && !pointers.at(d) &&
             !merge && !ComputeAddress && !PointerInput && !EntryPointer) ||
            end || (ScalarBooleans.count(d) && n.op != "G_ICMP"))
          return fail("memory operands");
        if (!merge && !ComputeAddress && !PointerInput && !EntryPointer &&
            pointers.count(d)) {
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
          if ((obj(a[k]).get("vreg") &&
               pointers.count(num(obj(a[k]), "vreg")) &&
               !(ComputeAddress && n.op == "G_PTR_ADD" && k == 1)) ||
              (obj(a[k]).get("phys") && pointers.count(d) && !PointerInput &&
               32 * units(str(obj(a[k]), "phys")).size() != w))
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
          } else if ((Flip || (GuardedFP && !FPCompare)) &&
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
};
} // namespace

static std::string normalizeMIR(StringRef Text) {
  std::string Result;
  while (!Text.empty()) {
    auto [Line, Rest] = Text.split('\n');
    if (!Line.starts_with("legalized:")) {
      Result += Line.str();
      Result += '\n';
    }
    Text = Rest;
  }
  return Result;
}

// Facts establish the operand identities. Also require byte identity of the
// surrounding serialized MIR, including state outside the snapshot schema.
static bool sameBranchContext(StringRef Old, StringRef New, StringRef Predicate,
                              StringRef Inverse, unsigned Taken,
                              unsigned Other) {
  auto Change = [&](StringRef From, StringRef To) {
    while (!Old.empty() && !New.empty()) {
      auto [L, Left] = Old.split('\n');
      auto [R, Right] = New.split('\n');
      Old = Left;
      New = Right;
      if (L == R)
        continue;
      return L.contains(From) && R.contains(To) &&
             L.rsplit(From) == R.rsplit(To);
    }
    return false;
  };
  auto A = "%bb." + std::to_string(Taken);
  auto B = "%bb." + std::to_string(Other);
  return Change(("intpred(" + Predicate + ")").str(),
                ("intpred(" + Inverse + ")").str()) &&
         Change(A, B) && Change(B, A) && Old == New;
}

static unsigned scalarWidth(const Graph &G, const V &Reg, bool Def) {
  const auto &Op = obj(Reg);
  if (!Op.get("vreg") || flag(Op, "def") != Def ||
      flag(Op, "readsReg") == Def || flag(Op, "undef") ||
      flag(Op, "implicit") || flag(Op, "internal") ||
      flag(Op, "earlyClobber") || flag(Op, "debug") || num(Op, "sub") ||
      Op.get("tiedTo"))
    return 0;
  const auto &Attrs = arr(G.RegisterAttrs.at(num(Op, "vreg")));
  auto Type = Attrs[0].getAsString().value_or("");
  return (Type.starts_with("i") || Type.starts_with("s")) &&
                 Attrs[1] == nullptr && Attrs[2] == nullptr
             ? integerShape(Type, 128).Width
             : 0;
}

// A private comparison and its two explicit jumps form a single dispatch.
// The rest of the program can observe the destination of every lane, but
// cannot read the inverted bit. In particular, do not equate convergent
// operations on opposite sides of a branch.
static std::optional<O> bindBranch(const Pair &P, const Graph &Old,
                                   const Graph &New) {
  if (!flag(Old.facts, "ssa") || Old.nodes.size() != New.nodes.size() ||
      field(obj(P.old), "module") != field(obj(P.now), "module"))
    return {};
  unsigned I = 0;
  while (I < Old.nodes.size() && Old.mi(I) == New.mi(I))
    ++I;
  if (I + 2 >= Old.nodes.size() || Old.nodes[I].op != "G_ICMP" ||
      Old.nodes[I + 1].op != "G_BRCOND" || Old.nodes[I + 2].op != "G_BR")
    return {};
  unsigned Block = Old.nodes[I].bb;
  if (I + 3 < Old.nodes.size() && Old.nodes[I + 3].bb == Block)
    return {};
  for (unsigned J = I; J <= I + 2; ++J) {
    const auto &MI = Old.mi(J);
    if (Old.nodes[J].bb != Block || num(MI, "flags") || num(MI, "mmoCount") ||
        flag(MI, "bundlePred") || flag(MI, "bundleSucc"))
      return {};
  }
  const auto &Cmp = array(Old.mi(I), "operands");
  const auto &Cond = array(Old.mi(I + 1), "operands");
  const auto &Jump = array(Old.mi(I + 2), "operands");
  if (Cmp.size() != 4 || Cond.size() != 2 || Jump.size() != 1 ||
      !obj(Cmp[1]).getString("integerPredicate") ||
      num(obj(Cmp[1]), "targetFlags") || !obj(Cond[1]).getInteger("block") ||
      !obj(Jump[0]).getInteger("block") || num(obj(Cond[1]), "targetFlags") ||
      num(obj(Jump[0]), "targetFlags"))
    return {};
  auto Width = [&](const V &Reg, bool Def = false) {
    return scalarWidth(Old, Reg, Def);
  };
  unsigned Bits = Width(Cmp[2]);
  if (!Bits || Bits != Width(Cmp[3]) || Width(Cmp[0], true) != 1 ||
      Width(Cond[0]) != 1 ||
      field(obj(Cmp[0]), "vreg") != field(obj(Cond[0]), "vreg"))
    return {};
  for (const auto &Reg : array(Old.facts, "vregs"))
    if (field(obj(Reg), "vreg") == field(obj(Cmp[0]), "vreg") &&
        array(obj(Reg), "usesNoDbg").size() != 1)
      return {};

  unsigned Taken = num(obj(Cond[1]), "block"),
           Other = num(obj(Jump[0]), "block");
  const auto &Blocks = array(Old.facts, "blocks");
  auto BB = llvm::find_if(
      Blocks, [&](const V &B) { return num(obj(B), "bb") == Block; });
  if (BB == Blocks.end() || flag(obj(*BB), "eh"))
    return {};
  const auto &Succ = array(obj(*BB), "succ");
  if (Taken == Other || Succ.size() != 2 || !is_contained(Succ, V(Taken)) ||
      !is_contained(Succ, V(Other)))
    return {};
  auto Pred = static_cast<CmpInst::Predicate>(num(obj(Cmp[1]), "predicate"));
  if (!CmpInst::isIntPredicate(Pred))
    return {};
  auto Inverse = CmpInst::getInversePredicate(Pred);
  auto Name = CmpInst::getPredicateName(Pred);
  auto Flip = CmpInst::getPredicateName(Inverse);
  O Expected = Old.facts;
  auto Operand = [&](unsigned J, unsigned K) -> O & {
    auto &MI = *(*Expected.getArray("mi"))[J].getAsObject();
    return *(*MI.getArray("operands"))[K].getAsObject();
  };
  Operand(I, 1)["predicate"] = unsigned(Inverse);
  Operand(I, 1)["integerPredicate"] = Flip;
  Operand(I + 1, 1)["block"] = Other;
  Operand(I + 2, 0)["block"] = Taken;
  if (Expected != New.facts ||
      !sameBranchContext(str(obj(P.old), "mir"), str(obj(P.now), "mir"), Name,
                         Flip, Taken, Other))
    return {};
  return O{{"kind", "Branch"},
           {"mi", I},
           {"block", Block},
           {"width", Bits},
           {"old", A{Name, Taken, Other}},
           {"new", A{Flip, Other, Taken}},
           {"context", sha(bytes(P.old))}};
}

// When stack effects block composition, check the scalar value at a
// matched consumer of a newly inserted freeze. The input may be poison.
// The observation ends at the index or byte offset. Object bounds are
// checked separately and do not establish memory equivalence.
static std::optional<O> bindFrozenValue(const Pair &P, const O &Analysis) {
  Graph Old(P.old), New(P.now);
  Context Matched;
  for (const auto &Match : array(Analysis, "context"))
    Matched.emplace(integer(arr(Match)[0]), integer(arr(Match)[1]));
  // A changed bound can move the consumer out of the common context.
  // Pair its results at a shared use without assuming the two bounds agree.
  Context Candidates = Matched;
  for (const auto &Port : array(Analysis, "ports"))
    if (obj(Port).getArray("consumers"))
      Candidates.emplace(integer(array(obj(Port), "old")[0]),
                         integer(array(obj(Port), "new")[0]));
  for (auto [I, J] : Candidates) {
    const auto &L = Old.nodes[I], &R = New.nodes[J];
    if ((L.op != "G_AND" && L.op != "G_UMIN") || R.op != L.op ||
        L.inputs.size() != 2 || R.inputs.size() != 2 ||
        Old.nodes[L.inputs[0].def].op == "G_FREEZE")
      continue;
    unsigned F = R.inputs[0].def;
    const auto &Freeze = New.nodes[F];
    if (Freeze.op != "G_FREEZE" || Freeze.inputs.size() != 1 ||
        !Matched.count(L.inputs[0].def) ||
        Matched.at(L.inputs[0].def) != Freeze.inputs[0].def ||
        Freeze.inputs[0].slot != L.inputs[0].slot)
      continue;
    unsigned W = scalarWidth(New, array(New.mi(F), "operands")[0], true);
    if (W != 32 && W != 64)
      continue;
    auto Valid = [&](const Graph &G, unsigned K, unsigned Count) {
      const auto &MI = G.mi(K);
      const auto &Ops = array(MI, "operands");
      if (G.nodes[K].event || num(MI, "flags") || flag(MI, "bundlePred") ||
          flag(MI, "bundleSucc") || flag(MI, "debug") || num(MI, "mmoCount") ||
          Ops.size() != Count)
        return false;
      for (unsigned N = 0; N < Count; ++N) {
        if (N == 1 && G.nodes[K].op == "G_CONSTANT") {
          auto Bits = obj(Ops[N]).getString("bits");
          if (!Bits || Bits->size() > W / 4 || num(obj(Ops[N]), "width") != W ||
              num(obj(Ops[N]), "targetFlags"))
            return false;
        } else if (scalarWidth(G, Ops[N], N == 0) != W) {
          return false;
        }
      }
      return true;
    };
    unsigned AIdx = L.inputs[1].def, BIdx = R.inputs[1].def;
    if (Old.nodes[AIdx].op != "G_CONSTANT" ||
        New.nodes[BIdx].op != "G_CONSTANT" || !Valid(Old, I, 3) ||
        !Valid(New, J, 3) || !Valid(New, F, 2) || !Valid(Old, AIdx, 2) ||
        !Valid(New, BIdx, 2))
      continue;
    auto Constant = [](const Graph &G, unsigned K) {
      return str(obj(array(G.mi(K), "operands")[1]), "bits");
    };
    struct Offset {
      unsigned Mul, Scale;
      O Bounds;
    };
    // Trace the address operand, not a nearby multiplication. The unsigned
    // bound holds for both a bit mask and an unsigned minimum. Require the
    // entire access to fit even at that bound, without wrapping the offset.
    auto FindOffset = [&](const Graph &G, unsigned Index,
                          unsigned Limit) -> std::optional<Offset> {
      for (unsigned K = 0; K < G.nodes.size(); ++K) {
        const auto &Access = G.nodes[K];
        if (Access.op != "G_LOAD" && Access.op != "G_STORE")
          continue;
        const auto &Memory = array(G.mi(K), "memory");
        if (Memory.size() != 1 || Access.inputs.empty() ||
            Access.inputs.back().operand != 1)
          continue;
        const auto &Ptr = G.nodes[Access.inputs.back().def];
        if (Ptr.op != "G_PTR_ADD" || Ptr.inputs.size() != 2)
          continue;
        unsigned Base = Ptr.inputs[0].def, Mul = Ptr.inputs[1].def;
        const auto &Product = G.nodes[Mul];
        if (G.nodes[Base].op != "G_FRAME_INDEX" ||
            array(G.mi(Base), "operands").size() != 2 ||
            Product.op != "G_MUL" || Product.inputs.size() != 2 ||
            Product.inputs[0].def != Index || !Valid(G, Mul, 3))
          continue;
        unsigned Scale = Product.inputs[1].def;
        if (G.nodes[Scale].op != "G_CONSTANT" || !Valid(G, Scale, 2))
          continue;
        auto Size =
            obj(array(G.mi(Base), "operands")[1]).getInteger("frameBytes");
        const auto &Mem = obj(Memory.front());
        uint64_t Bytes, Stride, Max;
        if (!Size || *Size <= 0 || !flag(Mem, "precise") ||
            flag(Mem, "scalable") ||
            StringRef(str(Mem, "bytes")).getAsInteger(10, Bytes) || !Bytes ||
            Bytes > uint64_t(*Size) ||
            StringRef(Constant(G, Scale)).getAsInteger(16, Stride) || !Stride ||
            StringRef(Constant(G, Limit)).getAsInteger(16, Max) ||
            Max > (uint64_t(*Size) - Bytes) / Stride ||
            Max > ((uint64_t(1) << (W - 1)) - 1) / Stride)
          continue;
        return Offset{Mul, Scale,
                      O{{"operation", Access.op},
                        {"frameBytes", *Size},
                        {"accessBytes", Bytes},
                        {"maxOffset", Max * Stride}}};
      }
      return {};
    };
    auto Before = FindOffset(Old, I, AIdx);
    auto AfterOffset = FindOffset(New, J, BIdx);
    bool Scaled = Before && AfterOffset;
    A Nodes, Roots, Streams;
    constexpr unsigned Input = 1 << 20;
    for (bool After : {false, true}) {
      const auto &G = After ? New : Old;
      A Code;
      if (After)
        Code.push_back(A{F, W, 0, "G_FREEZE", A{V(A{"read", W, Input})}});
      V Root = A{"in", 0, W};
      auto Apply = [&](unsigned K, unsigned C, unsigned Src, unsigned Dst) {
        auto Bits = Constant(G, C);
        auto Op = G.nodes[K].op;
        Code.push_back(A{C, W, 1, "G_CONSTANT", A{V(A{"lit", W, Bits})}});
        Code.push_back(
            A{K, W, Dst, Op, A{V(A{"read", W, Src}), V(A{"read", W, 1})}});
        Root = appendScalar(
            Nodes, Op, A{W},
            A{Root,
              V(A{"lit", W, std::string(W / 4 - Bits.size(), '0') + Bits})});
      };
      Apply(After ? J : I, After ? BIdx : AIdx, After ? 0u : Input,
            Scaled ? 2u : Input);
      if (Scaled) {
        const auto &Off = After ? *AfterOffset : *Before;
        Apply(Off.Mul, Off.Scale, 2, Input);
      }
      Streams.push_back(O{{"insts", std::move(Code)},
                          {"location", Input},
                          {"width", W},
                          {"terminal", "value"}});
      Roots.push_back(std::move(Root));
    }
    A Observations{L.op, W};
    if (Scaled)
      Observations = A{"G_MUL", W, std::move(Before->Bounds),
                       std::move(AfterOffset->Bounds)};
    return O{{"kind", "ValueSlice"},
             {"fixChoices", "freeze"},
             {"entry", A{L.inputs[0].def, Freeze.inputs[0].def}},
             {"returns", Scaled ? A{Before->Mul, AfterOffset->Mul} : A{I, J}},
             {"observations", std::move(Observations)},
             {"widths", A{W}},
             {"effects", std::move(Streams)},
             {"dag", Canonical{Nodes}.dag(A{W}, A{V(std::move(Roots))})}};
  }
  return {};
}

// The operations that a program with floating-point choices can have.
static bool isFloatOperation(const O &Facts, const Node &N, bool ReadFP,
                             bool Selection, bool AArch64) {
  if (AArch64 && (N.op == "RET_ReallyLR" || N.op == InterfaceExit))
    return true;
  if (AArch64 && !fpExtreme(N.op).empty())
    return !StringRef(N.op).ends_with("_IEEE");
  if (Selection && (isFPSelection(N.op) || isIntegerMedian(N.op)))
    return true;
  if (!fpExtreme(N.op).empty())
    return Facts.getObject("amdgpu") && flag(object(Facts, "amdgpu"), "ieee");
  if (ReadFP && N.op == "G_LOAD")
    return true;
  return isDivision(N.op) || N.op == "COPY" || N.op == "G_FCONSTANT" ||
         N.op == "G_CONSTANT" || N.op == "G_BITCAST" || N.op == "G_TRUNC" ||
         N.op == "G_ZEXT" || N.op == "G_ANYEXT" || N.op == "G_XOR" ||
         N.op == "G_AND" || N.op == "G_FMA" || N.op == "G_FMAD" ||
         N.op == DivFmas || N.op == "G_FNEG" || N.op == "G_FABS" ||
         N.op == "G_FPEXT" || N.op == "G_FPTRUNC" ||
         N.op == "G_FCANONICALIZE" || N.op == "G_FSQRT" ||
         !fpRounding(N.op).empty() || isIntToFP(N.op) ||
         !fpArithmetic(N.op).empty() || isFPToInt(N.op) || N.op == "G_SELECT" ||
         N.op == "G_SEXT" || N.op == "G_SEXT_INREG" || N.op == "G_LSHR" ||
         N.op == "G_SHL" || N.op == "G_OR" || N.op == "G_ADD" ||
         N.op == "G_SUB" || N.op == "G_SMIN" || N.op == "G_SMAX" ||
         N.op == "G_MERGE_VALUES" || N.op == "G_UNMERGE_VALUES" ||
         N.op == "G_BUILD_VECTOR" || N.op == "G_CONCAT_VECTORS" ||
         N.op == "S_ENDPGM" || N.op == "SI_RETURN" ||
         N.op == "SI_RETURN_TO_EPILOG" || N.op == "G_EXTRACT_VECTOR_ELT" ||
         N.op == "G_IS_FPCLASS" || N.op == "G_FCMP" || N.op == "G_ICMP" ||
         N.op == "S_NOP" || N.op == "G_IMPLICIT_DEF" ||
         N.op == "IMPLICIT_DEF" || N.op == "G_FREEZE" ||
         isOpaqueFunction(N.op) || isOpaqueEvent(N.op) || convertedByte(N.op);
}

// The other operations of a lowered integer conversion or division. Each
// integer operation has the same term as in a function without floating-point
// operations.
static bool isConversionStep(const Graph &G, const Node &N) {
  if (N.op != "G_FLDEXP")
    return N.op == "G_UMIN" || N.op == "G_MUL" || N.op == "G_UMULH" ||
           N.op == "G_ASHR" || N.op == "G_FSHL" || N.op == "G_FSHR" ||
           N.op == "G_ROTL" || N.op == "G_ROTR" || N.op == "G_UADDO" ||
           N.op == "G_USUBO" || N.op == "G_UADDE" || N.op == "G_USUBE" ||
           isScan(N.op) || isReciprocal(N.op);
  // The term keeps the payload of a NaN, and LLVM permits other payloads. The
  // result of an integer conversion is not a NaN.
  return !num(G.mi(&N - G.nodes.data()), "flags") &&
         llvm::any_of(N.inputs, [&](const Read &R) {
           return R.operand == 1 && isIntToFP(G.nodes[R.def].op);
         });
}

std::set<std::string> registerUnits(StringRef Name) {
  return Scalar::units(Name);
}

// The part has the form of a function with a virtual interface, so it gets the
// checks and the lowering of such a function.
std::string lowerFloatPart(const V &Side, O &Program,
                           std::map<std::string, unsigned> &Ports,
                           std::optional<unsigned> &At) {
  Graph G(Side);
  for (auto [I, N] : llvm::enumerate(G.nodes)) {
    // A division can trap, and Lean does not move a trap (singleDefs).
    // Lowering::classify checks the mode that a minimum or maximum needs.
    if (N.op == "G_PTR_ADD" || N.op == "G_MUL" || N.op == "G_ASHR" ||
        N.op == "G_INTTOPTR" || N.op == "G_PTRTOINT" ||
        !fpExtreme(N.op).empty() || isIntegerFlowOperation(N.op))
      continue;
    if (isDivision(N.op) || !isFloatOperation(G.facts, N, /*ReadFP=*/false,
                                              /*Selection=*/false,
                                              /*AArch64=*/true)) {
      At = I;
      return "unsupported " + N.op;
    }
  }
  Scalar S;
  S.FPProgram = true;
  S.ReturnOp = InterfaceExit;
  S.choice = S.FixChoices = llvm::any_of(G.nodes, [](const Node &N) {
    return N.op == "G_IMPLICIT_DEF" || N.op == "G_FREEZE" || N.op == "G_ANYEXT";
  });
  A Results;
  std::string Names;
  if (!S.project(G, /*old=*/true, Results, Names)) {
    At = S.CurrentMI;
    return S.error;
  }
  Program = O(obj(program(G, S.ports, Names, false, false, /*FP=*/true)));
  Ports = std::move(S.ports);
  return {};
}

// \p Flow is true if the function has a form that bindFloatFlow can have.
static V bindModel(const Pair &P, const O &Analysis, O &Location,
                   StringRef Profile, bool ComposeRegions, bool &Flow) {
  auto &a = obj(P.old), &b = obj(P.now);
  auto &f = object(a, "facts"), &h = object(b, "facts");
  const auto *Interface = f.getObject("interface");
  auto gap = [](StringRef why) -> V {
    return O{{"kind", "UNSUPPORTED"}, {"reason", why.str()}};
  };
  for (auto k : {"cpu", "features", "layout", "triple", "ssa"})
    if (field(f, k) != field(h, k))
      return gap("target or SSA transition");
  auto Selected = [](const O &Facts) {
    return StringRef(str(Facts, "properties")).contains(", Selected");
  };
  bool FromMachine = Selected(f), ToMachine = Selected(h);
  StringRef Expected =
      ToMachine ? (FromMachine ? "machine" : "gmir-to-machine") : "gmir-v1";
  if ((FromMachine && !ToMachine) || (Profile != "auto" && Profile != Expected))
    return gap("incompatible semantic profile for machine stages");
  O l = f, r = h;
  l.erase("properties");
  r.erase("properties");
  auto HasPhi = [](const V &MI) { return flag(obj(MI), "phi"); };
  bool NoPhis = llvm::none_of(array(f, "mi"), HasPhi) &&
                llvm::none_of(array(h, "mi"), HasPhi);
  auto PropertiesOf = [&](const O &Facts) {
    auto Properties = str(Facts, "properties");
    auto Legalized = Properties.find(", Legalized");
    if (Legalized != std::string::npos)
      Properties.erase(Legalized, StringRef(", Legalized").size());
    // Legalizer clears NoPHIs even when it inserts no PHI. Check the
    // actual instructions before disregarding that bookkeeping change.
    auto NoPHIs = Properties.find(", NoPHIs");
    if (NoPHIs != std::string::npos && NoPhis)
      Properties.erase(NoPHIs, StringRef(", NoPHIs").size());
    return Properties;
  };
  // A NoPHIs transition is compatible with the model above, but still
  // changes the captured MIR. Keep its function proof obligation.
  if (!Interface && !ToMachine && l == r &&
      PropertiesOf(f) == PropertiesOf(h) &&
      normalizeMIR(str(a, "mir")) == normalizeMIR(str(b, "mir")) &&
      field(a, "module") == field(b, "module"))
    return O{{"kind", "NO_GMIR_CHANGE"}};
  auto Target = str(f, "triple"), CPU = str(f, "cpu");
  // LLVM reads the names amdgcn and amdgpu*, also without a vendor and an
  // operating system. No profile assumes an operating system: the capture has
  // each fact that depends on it (AMDGPUFacts.h).
  bool IsAMDGCN = Triple(Target).isAMDGCN();
  bool gpu = IsAMDGCN && StringRef(CPU).starts_with("gfx");
  bool wave32 = gpu && CPU == "gfx1250" &&
                StringRef(str(f, "features")).contains("+wavefrontsize32");
  auto Arch = StringRef(Target).split('-').first;
  unsigned XLen = Arch == "riscv64" ? 64 : Arch == "riscv32" ? 32 : 0;
  bool AArch64 = Arch.starts_with("aarch64") || Arch == "arm64";
  bool BankSelection =
      gpu && !ToMachine &&
      StringRef(str(f, "properties")).contains(", Legalized") &&
      StringRef(str(h, "properties")).contains(", Legalized") &&
      PropertiesOf(h) == PropertiesOf(f) + ", RegBankSelected" &&
      array(f, "blocks").size() == 1 && array(h, "blocks").size() == 1;
  if (IsAMDGCN && !gpu)
    return gap("the CPU \"" + CPU + "\" of the target triple " + Target +
               " is not a gfx processor");
  if (!gpu && (!XLen || ToMachine) && !AArch64)
    return gap("no semantic profile for the target triple " + Target +
               (XLen ? " after instruction selection" : ""));
  if (!ToMachine && !BankSelection && PropertiesOf(f) != PropertiesOf(h))
    return gap("the two sides have different machine function properties");
  if (!ToMachine && flag(f, "ssa") && f.getObject("frame") &&
      h.getObject("frame") && num(object(f, "frame"), "objects") &&
      num(object(h, "frame"), "objects") &&
      !StringRef(str(f, "properties")).contains("FailedISel") &&
      !StringRef(str(h, "properties")).contains("FailedISel"))
    if (auto Slice = bindFrozenValue(P, Analysis))
      return std::move(*Slice);
  for (auto *facts : {&f, &h}) {
    auto *frame = facts->getObject("frame");
    if (!frame || num(*frame, "objects") || str(*frame, "stackSize") != "0" ||
        StringRef(str(*facts, "properties")).contains("FailedISel"))
      return gap("missing or nonempty frame");
    for (auto role : {"variable", "calls", "tail", "opaqueSP", "stackMap",
                      "patchPoint", "frameAddress", "returnAddress", "winCFI"})
      if (flag(*frame, role))
        return gap("unsupported frame state");
  }
  if (ToMachine && !FromMachine && (Arch == "aarch64" || Arch == "arm64")) {
    if (auto Selection = bindRegisterBytes(f, h, false))
      return std::move(*Selection);
    if (auto Conditions = bindConditions(f, h)) {
      if (flag(*Conditions, "comparesFP"))
        for (auto *Side : {&a, &b})
          if (fpEnvironment(*Side, str(P.identity, "fn")) != V("ieee-preserve"))
            return gap("unsupported scalar condition environment");
      return std::move(*Conditions);
    }
    return gap("unsupported AArch64 selection or physical register boundary");
  }
  if (ToMachine)
    return bindSelected(f, h, !FromMachine, Location);
  if (Arch == "aarch64" || Arch == "arm64")
    if (auto Store = bindInterleave(f, h, false))
      return std::move(*Store);
  Graph old(P.old), now(P.now);
  auto Locate = [&](const Graph &G, unsigned I) {
    Location["side"] = &G == &old ? "old" : "new";
    Location["mi"] = I;
    Location["block"] = "bb." + std::to_string(G.nodes[I].bb);
    Location["opcode"] = G.nodes[I].op;
    Location["instruction"] = O(G.mi(I));
  };
  if (AArch64) {
    auto IsCompare = [](const Node &N) {
      return N.op == "G_FCMP" || neonFPredicate(N.op);
    };
    StringRef Environment = "ieee-preserve";
    if (Interface)
      Environment = InterfaceEnvironment;
    if (Interface || llvm::any_of(old.nodes, IsCompare) ||
        llvm::any_of(now.nodes, IsCompare))
      for (const auto *Side : {&a, &b})
        if (fpEnvironment(*Side, str(P.identity, "fn")) != V(Environment))
          return gap("unsupported floating-point environment");
  }
  if (gpu && !Interface &&
      (needsFloatFlow(old) || needsFloatFlow(now) ||
       (isIntegerFlow(old) && isIntegerFlow(now))))
    Flow = llvm::all_of(ArrayRef<const O *>{&a, &b}, [&](const O *Side) {
      return fpEnvironment(*Side, str(P.identity, "fn")) == V("ieee-preserve");
    });
  if (wave32 && array(f, "blocks").size() > 1) {
    bool FP = false;
    for (const auto *G : {&old, &now})
      for (const auto &N : G->nodes)
        FP |= N.op == "G_FPEXT" || N.op == "G_FPTRUNC" || N.op == "G_FCMP";
    if (FP)
      for (const auto *Side : {&a, &b}) {
        const auto &Facts = object(*Side, "facts");
        if (!preservesIEEE(Facts, 16) || !preservesIEEE(Facts, 32) ||
            fpEnvironment(*Side, str(P.identity, "fn")) != V("ieee-preserve"))
          return gap("unsupported floating-point environment");
      }
    auto Binding = controlBinding(old, now, Analysis, FP);
    if (auto *Control = Binding.getAsObject()) {
      if (!FP)
        (*Control)["regions"] = controlRegions(old, now, Analysis);
      return Binding;
    }
  }
  if (array(f, "blocks").size() > 1) {
    if (array(Analysis, "gaps").empty())
      if (auto Branch = bindBranch(P, old, now))
        return std::move(*Branch);
    if (wave32)
      return gap("unsupported control or effect");
  }
  Scalar s;
  auto IsFreeze = [](const Node &N) { return N.op == "G_FREEZE"; };
  bool AnyExt = false, Frexp = false, SourceFrexp = false;
  unsigned OldLoads = 0, NewLoads = 0;
  s.Straight = f.get("straightMemory");
  s.Divided = f.get("divided");
  if (gpu || s.Straight)
    for (auto *g : {&old, &now})
      for (auto &n : g->nodes) {
        s.Wave |= gpu && n.op == "G_INTRINSIC_CONVERGENT";
        if (isPlainLoad(n.op))
          ++(g == &old ? OldLoads : NewLoads);
      }
  for (auto *G : {&old, &now})
    for (unsigned I = 0; I < G->nodes.size(); ++I) {
      const auto &N = G->nodes[I];
      s.memory |= (gpu || AArch64) && N.op == "G_STORE";
      s.choice |= N.op == "G_IMPLICIT_DEF" || N.op == "G_FREEZE";
      AnyExt |= N.op == "G_ANYEXT";
      s.Division |= isDivision(N.op) || isDivRem(N.op);
      if (N.op == "G_FFREXP") {
        // The source may specialize unspecified non-finite results. A
        // target choice would require quantifying over every exponent.
        if (G == &now)
          return gap("unconstrained target frexp results");
        Frexp = SourceFrexp = true;
      }
      if (XLen && N.op == "G_INTRINSIC") {
        const auto &Ops = array(G->mi(I), "operands");
        if (Ops.size() == 2 &&
            obj(Ops[1]).getInteger("intrinsicID") == Intrinsic::thread_pointer)
          s.ThreadPointer = true;
      }
      if (gpu && N.op == "G_INTRINSIC" && !G->mi(I).get("opaque")) {
        const auto &Ops = array(G->mi(I), "operands");
        if (Ops.size() == 2 && obj(Ops[1]).getInteger("intrinsicID") ==
                                   Intrinsic::amdgcn_workitem_id_x)
          s.Workitem = true;
        else if (Ops.size() == 2 && obj(Ops[1]).getInteger("intrinsicID") ==
                                        Intrinsic::amdgcn_groupstaticsize)
          s.Group = true;
        else if (StringRef(scalarOp(*G, I)).starts_with(FrexpPrefix))
          Frexp = true;
        else if (scalarOp(*G, I) != SignScan)
          return gap("unsupported AMDGPU intrinsic");
      }
      if ((gpu || AArch64) && N.op == "COPY") {
        const auto &Ops = array(G->mi(I), "operands");
        if (Ops.size() == 2 && obj(Ops[1]).get("phys")) {
          auto Name = str(obj(Ops[1]), "phys");
          s.EntryReads[Name][G == &old] = I;
          // A dead entry COPY can be absent on either side. Seed the common
          // lane layout before projecting the source, then validate every
          // actual read against that layout in project().
          if (auto Reg = obj(Ops[0]).getInteger("vreg")) {
            const auto &Attrs = arr(G->RegisterAttrs.at(*Reg));
            auto Shape = integerShape(Attrs[0].getAsString().value_or(""));
            if (Shape.Count > 1 && Shape.Width)
              s.EntryViews.emplace(Name, Shape);
          }
        }
      }
    }
  // dividedOK has a rule for an arbitrary value, but not for a frozen one.
  if (s.Divided && s.choice && !llvm::any_of(old.nodes, IsFreeze) &&
      !llvm::any_of(now.nodes, IsFreeze)) {
    s.choice = false;
    s.DividedPicks = true;
  }
  unsigned OldEnd = old.executableEnd(), NewEnd = now.executableEnd();
  if (!OldEnd || !NewEnd)
    return gap("missing executable instruction");
  const auto &OldLast = old.nodes[OldEnd - 1], &NewLast = now.nodes[NewEnd - 1];
  auto EndsWithStore = [](const Graph &G, unsigned End) {
    const auto &Op = G.nodes[End - 1].op;
    if (Op != "SI_RETURN" && Op != "S_ENDPGM" && Op != "RET_ReallyLR")
      return Op == "G_STORE";
    unsigned Prev = G.skipDebugValues(End - 1);
    return Prev && G.nodes[Prev - 1].op == "G_STORE";
  };
  if (BankSelection && (s.memory || OldLoads || NewLoads || s.Workitem))
    return gap("unsupported bank selection context");
  bool WaveExtensions = s.Wave && AnyExt && !s.choice;
  s.Reads = OldLoads || NewLoads;
  bool TerminalStores =
      EndsWithStore(old, OldEnd) && EndsWithStore(now, NewEnd);
  if (AArch64 && s.memory &&
      (OldLast.op != "RET_ReallyLR" || NewLast.op != "RET_ReallyLR" || AnyExt ||
       s.choice))
    return gap("unsupported AArch64 store context");
  s.FinalStore = s.Straight || (gpu ? TerminalStores : s.memory);
  // A flat address can name a byte of local or private memory. The memory
  // model has separate bytes for these spaces, and it rejects a program with
  // both (coherent in GMIR/MemoryEffect.lean). Give the reason before the
  // proof. Accesses on different sides count also.
  if (gpu) {
    std::set<unsigned> Spaces;
    for (const auto *G : {&old, &now})
      for (unsigned I = 0; I < G->nodes.size(); ++I)
        for (const auto &Mem : array(G->mi(I), "memory"))
          Spaces.insert(num(obj(Mem), "addressSpace"));
    for (unsigned AS : {3u, 5u})
      if (Spaces.count(0) && Spaces.count(AS))
        return gap(
            ("address spaces 0 and " + Twine(AS) + " can name the same memory")
                .str());
    s.SharedSpace = Spaces.size() == 1 && !s.memory;
  }
  if (s.Straight && ((AnyExt && !s.Divided) || s.choice || s.Wave ||
                     s.Workitem || s.Group || Frexp || (!gpu && !AArch64)))
    return gap("a nondeterministic operation or a context value together with "
               "an indexed access or a block operation");
  // The single-store proof may only move a total computation into its prefix.
  auto MultipleStores = [](const Graph &G) {
    return llvm::count_if(G.nodes,
                          [](const Node &N) { return N.op == "G_STORE"; }) > 1;
  };
  if (s.FinalStore && !s.Straight && !s.Reads && !AnyExt && !s.Workitem &&
      !s.Group && !s.Wave && s.Division &&
      field(a, "module") == field(b, "module")) {
    s.VolatilePrefix = commonVolatilePrefix(old, now);
    if (s.VolatilePrefix) {
      for (const auto *G : {&old, &now})
        for (unsigned I = s.VolatilePrefix; I < G->nodes.size(); ++I)
          if (G->nodes[I].op == "G_IMPLICIT_DEF" ||
              G->nodes[I].op == "G_FREEZE")
            return gap("choice after volatile prefix");
      s.choice = false;
    }
  }
  // Keep interleaved stores and trapping arithmetic in execution order.
  s.OrderedStores =
      s.Straight ||
      (s.FinalStore && !s.Reads && !s.choice && !AnyExt && !s.Workitem &&
       (!TerminalStores || s.Division || MultipleStores(old) ||
        MultipleStores(now)));
  if (s.FinalStore && s.Reads && AnyExt &&
      field(a, "module") == field(b, "module")) {
    auto Context = bindStoreContext(old, now);
    if (Context.getAsObject())
      return Context;
  }
  if (s.memory && !wave32 && !s.FinalStore)
    return gap("unsupported store profile");
  s.Mixed = s.Reads && s.memory && !s.FinalStore;
  if (s.Mixed && (!OldLoads || !NewLoads || OldLoads > 2 || NewLoads > 2 ||
                  (OldLoads == 2 && NewLoads == 2) || AnyExt))
    return gap("unsupported mixed memory profile");
  if (s.Reads && !s.FinalStore) {
    s.OneSidedRead = !OldLoads || !NewLoads;
    // Separate programs bind their own raw load registers. Only the
    // ordered effects can establish that both reads use the same bytes.
    s.RepeatedRead =
        (OldLoads == 2 && NewLoads == 1) || (OldLoads == 1 && NewLoads == 2);
    s.LoadChoice = AnyExt;
    // Try the target's extension for a single read. Lean validates the
    // candidate on the complete source stream, including all uses.
    s.SignWitness = NewLoads == 1 && llvm::any_of(now.nodes, [](const auto &N) {
                      return N.op == "G_SEXTLOAD";
                    });
  } else if (s.FinalStore) {
    // The candidate DAG tracks dependencies only. The store simulation
    // checks both original choice streams, including arbitrary high bits.
    s.LoadChoice = AnyExt;
  } else {
    s.choice |= AnyExt;
  }
  // An unconstrained address can be matched before the volatile request.
  // Keep the MMO space even when an anonymous MMO uses the default space.
  // project() checks the pointer type and its single use independently.
  auto PickedRead = [](const Graph &G) {
    if (G.nodes.size() < 3 || G.nodes[0].op != "G_IMPLICIT_DEF" ||
        G.nodes[1].op != "G_LOAD")
      return false;
    const auto &Pick = array(G.mi(0), "operands");
    const auto &Args = array(G.mi(1), "operands");
    const auto &Memory = array(G.mi(1), "memory");
    if (Pick.size() != 1 || Args.size() != 2 || Memory.size() != 1 ||
        !obj(Pick[0]).get("vreg") ||
        obj(Pick[0]).getInteger("vreg") != obj(Args[1]).getInteger("vreg"))
      return false;
    const auto &Mem = obj(Memory[0]);
    return num(Mem, "flags") ==
               (MachineMemOperand::MOLoad | MachineMemOperand::MOVolatile) &&
           field(Mem, "object") == V(nullptr) && str(Mem, "offset") == "0" &&
           num(Mem, "addressSpace") <= 1;
  };
  bool ReadFP = !s.memory && OldLoads == 1 && NewLoads == 1 &&
                PickedRead(old) && PickedRead(now) &&
                field(old.mi(1), "memory") == field(now.mi(1), "memory");
  s.memory |= s.Reads;
  if ((s.choice && s.memory && !ReadFP) ||
      (s.Division && s.memory && !s.OrderedStores))
    return gap("mixed effects");
  bool DividedChoice = s.Division && s.choice;
  if (Frexp && (s.memory || s.Wave || s.Group || s.Workitem || s.Division))
    return gap("unsupported frexp context");
  if (s.Wave || s.Group || s.Workitem) {
    const auto *GPU = f.getObject("amdgpu");
    if (!GPU || !h.getObject("amdgpu") || *GPU != object(h, "amdgpu") ||
        (s.memory && !(s.Workitem && s.FinalStore && !s.Reads)) || s.Division ||
        (s.Group && (s.Wave || s.choice)) ||
        (s.Workitem && (s.Group || s.Wave || s.choice)))
      return gap("missing or different intrinsic context");
    if (s.Workitem) {
      const auto *X = GPU->getObject("workitemX");
      if (!X || num(*X, "mask") != 1023 || num(*X, "max") != 1023 ||
          (str(*X, "reg") != "VGPR31" && str(*X, "reg") != "VGPR0"))
        return gap("missing workitem X preload or range");
      s.Preload = str(*X, "reg");
      s.EntryReads.try_emplace(s.Preload);
    }
    // selectGroupStaticSize gives a number for two operating systems only. The
    // code for the others has a symbol, and the linker gives its value.
    if (s.Group && !flag(*GPU, "immediateSize"))
      return gap("the size of the local memory is a symbol for the target "
                 "triple " +
                 Target);
    if (s.Group && (flag(*GPU, "localGlobals") || flag(*GPU, "ldsAttribute") ||
                    str(*GPU, "dynamicAlign") != "1" ||
                    num(*GPU, "ldsSize") > num(*GPU, "ldsLimit") ||
                    num(*GPU, "ldsSize") > 327680))
      return gap("unresolved static LDS size");
    if (s.Wave && num(*GPU, "waveSize") != 32 && num(*GPU, "waveSize") != 64)
      return gap("unsupported wave width");
  }
  if (s.Wave && AnyExt) {
    auto Extensions = [](const Graph &G) {
      return llvm::count_if(G.nodes,
                            [](const Node &N) { return N.op == "G_ANYEXT"; });
    };
    // Keep the common-tail cut for matching single-site choices. When
    // only the target extends, plan every target site against the
    // deterministic source.
    unsigned Before = Extensions(old), After = Extensions(now);
    // Bank legalization may replace an extension with a merge whose
    // high word is an independent target pick. Quantify that word too.
    auto HasSite = [](const Graph &G, StringRef Opcode) {
      return llvm::any_of(G.nodes,
                          [&](const Node &N) { return N.op == Opcode; });
    };
    bool TargetPick = Before && HasSite(now, "G_IMPLICIT_DEF") &&
                      !HasSite(old, "G_IMPLICIT_DEF") &&
                      !HasSite(old, "G_FREEZE") && !HasSite(now, "G_FREEZE");
    s.FixChoices = s.PairedChoices =
        TargetPick || (WaveExtensions && After && (Before != 1 || After != 1));
  }
  if (s.choice && !s.Wave) {
    auto IsSite = [](const auto &N) {
      return N.op == "G_ANYEXT" || N.op == "G_IMPLICIT_DEF";
    };
    auto Src = llvm::find_if(old.nodes, IsSite);
    auto Dst = llvm::find_if(now.nodes, IsSite);
    bool Before = Src != old.nodes.end(), After = Dst != now.nodes.end();
    bool Vector = llvm::any_of(array(f, "vregs"), [](const V &Reg) {
      return obj(Reg).getString("llt").value_or("").starts_with("<");
    });
    // Keep the scalar single-site cut for matching tails. When a returned
    // extension moves across the computation, plan its low bits instead.
    bool Moved = Before && After && Src->op == "G_ANYEXT" &&
                 old.nodes.end() - Src != now.nodes.end() - Dst;
    // A widened implicit definition can supply a narrower source pick.
    // Require one target coin and check its width again after projection.
    if (!Vector && AnyExt && Before && After && Src->op == "G_IMPLICIT_DEF" &&
        Dst->op == "G_IMPLICIT_DEF" && llvm::count_if(now.nodes, IsSite) == 1) {
      const auto &Args = array(now.mi(Dst - now.nodes.begin()), "operands");
      if (Args.size() == 1)
        for (const auto &Reg : array(h, "vregs"))
          if (obj(Args[0]).getInteger("vreg") == obj(Reg).getInteger("vreg"))
            s.WidePick =
                integerShape(obj(Reg).getString("llt").value_or("")).Width;
    }
    s.PairedChoices =
        (Vector || Frexp || Moved || s.WidePick) && Before && After;
    s.FixChoices = Before != After || s.PairedChoices;
    // The cut needs a value of the prefix that the tail reads. There is none if
    // each side starts with its only choice, an undefined value. Then the
    // source takes the choice of the target. The widths can be different.
    auto StartsWithPick = [&](const Graph &G) {
      return G.nodes.front().op == "G_IMPLICIT_DEF" &&
             llvm::count_if(G.nodes, [&](const Node &N) {
               return IsSite(N) || N.op == "G_FREEZE";
             }) == 1;
    };
    if (!s.FixChoices && StartsWithPick(old) && StartsWithPick(now)) {
      const auto &Pick = obj(array(now.mi(0), "operands").front());
      const auto &Attrs = arr(now.RegisterAttrs.at(num(Pick, "vreg")));
      auto Type = Attrs[0].getAsString().value_or("");
      unsigned Width = pointerWidth(Type, str(h, "layout"));
      s.WidePick = Width ? Width : integerShape(Type, WideScalarLimit).Width;
      s.FixChoices = s.PairedChoices = s.WidePick != 0;
    }
    auto HasFreeze = [](const Graph &G) {
      return llvm::any_of(G.nodes,
                          [](const Node &N) { return N.op == "G_FREEZE"; });
    };
    if (HasFreeze(old) || HasFreeze(now)) {
      // Keep the common-tail cut for existing freezes. For insertion,
      // quantify target coins and specialize source extensions only.
      s.FixChoices = s.PairedChoices =
          !HasFreeze(old) && llvm::none_of(old.nodes, [](const Node &N) {
            return N.op == "G_IMPLICIT_DEF";
          });
    }
    // A packed shuffle reads multiple lanes even when only one reaches
    // the result. Keep all target coins, including interleaved picks.
    s.TrackFreezes = Vector && HasFreeze(now) && !Before &&
                     llvm::any_of(old.nodes, [](const Node &N) {
                       return N.op == "G_SHUFFLE_VECTOR";
                     });
    // A strict boolean operation can read an unselected poison arm.
    // Keep the target freeze coin when planning the returned extension.
    if (s.FixChoices && Before && HasFreeze(now) &&
        llvm::any_of(old.nodes,
                     [](const Node &N) { return N.op == "G_SELECT"; }))
      s.TrackFreezes = true;
    if (s.TrackFreezes)
      s.FixChoices = s.PairedChoices = true;
    if (OldLast.op == "S_SETPC_B64_return" ||
        NewLast.op == "S_SETPC_B64_return")
      s.FixChoices = false;
    // Propagate a signed observation back through a single source choice.
    // A nonnegative promise also observes the sign bit. The kernel must
    // still prove the complete program with the chosen extension.
    if (s.FixChoices && Before && !After && Src->op == "G_ANYEXT" &&
        llvm::count_if(old.nodes, IsSite) == 1) {
      // A plain target ZEXT still needs the zero witness even when the
      // source sign-extends the intermediate word.
      auto Target = llvm::find_if(now.nodes, [](const Node &N) {
        return N.op == "G_SEXT" || N.op == "G_ZEXT";
      });
      unsigned Index = Src - old.nodes.begin();
      for (auto [I, User] : llvm::enumerate(old.nodes)) {
        if (!llvm::any_of(User.inputs,
                          [&](const Read &R) { return R.def == Index; }))
          continue;
        auto Op = scalarOp(old.mi(I));
        if ((Op != "G_SEXT" && Op != "G_ZEXT!nneg") ||
            Target == now.nodes.end() ||
            scalarOp(now.mi(Target - now.nodes.begin())) != Op) {
          s.SignWitness = false;
          break;
        }
        s.SignWitness = true;
      }
    }
  }
  if (!s.choice && !s.memory)
    for (auto &Gap : array(Analysis, "gaps")) {
      // Keep structural gaps visible. The full program checks unused
      // assertions and discharges division traps even for dead results.
      auto *Item = Gap.getAsArray();
      if (!Item || Item->size() != 3) {
        Location["gaps"] = A(array(Analysis, "gaps"));
        return gap("incomplete coverage");
      }
      auto &G = (*Item)[0] == "old" ? old : now;
      unsigned Index = integer((*Item)[1]);
      auto &Op = G.nodes[Index].op;
      // An unused entry copy still participates in the complete program.
      // Both sides must bind the same physical inputs, even if one no
      // longer copies a live-in into a virtual register.
      const auto &Ops = array(G.mi(Index), "operands");
      bool EntryCopy = Op == "COPY" && Ops.size() == 2 &&
                       obj(Ops[0]).get("vreg") && obj(Ops[1]).get("phys");
      if (!(Op == InterfaceExit ||
            ((*Item)[2] == "unpaired-event" &&
             (isDivision(Op) || isDivRem(Op) ||
              (s.Wave && Op == "G_INTRINSIC_CONVERGENT"))) ||
            ((*Item)[2] == "unresolved" && (isAssertion(Op) || EntryCopy)) ||
            G.mi(Index).get("opaque"))) {
        Locate(G, Index);
        Location["gap"] = (*Item)[2];
        Location["gaps"] = A(array(Analysis, "gaps"));
        return gap("incomplete coverage");
      }
    }
  // Some MIR tests end in a side-effecting S_NOP with implicit uses.
  // Retain the final event and all of its inputs. No other instruction
  // may follow it or depend on unmodeled state from it.
  if (gpu && (OldLast.op == "S_NOP" || NewLast.op == "S_NOP")) {
    if ((s.memory && !ReadFP) || s.Wave || OldLast.op != "S_NOP" ||
        NewLast.op != "S_NOP" || OldLast.shape != NewLast.shape)
      return gap("different or unsupported implicit observation");
    s.NopExit = true;
  }
  // With no earlier choice the undef jump address is itself the sole
  // choice on both sides. Check the deterministic body and the arbitrary
  // target PC together, retaining the usual structural coverage checks.
  bool ReturnChoice = gpu && !s.choice && !s.memory && !s.Division && !s.Wave &&
                      !s.Workitem && !s.Group &&
                      OldLast.op == "S_SETPC_B64_return";
  if (ReturnChoice)
    s.choice = s.FixChoices = s.PairedChoices = true;
  auto HasSelection = [](const Graph &G) {
    return llvm::any_of(G.nodes,
                        [](const Node &N) { return isFPSelection(N.op); });
  };
  bool Selection = gpu && str(f, "cpu") == "gfx1250" &&
                   (HasSelection(old) || HasSelection(now));
  auto HasConversion = [](const Graph &G) {
    return llvm::any_of(G.nodes, [](const Node &N) { return isIntToFP(N.op); });
  };
  // No other model has a conversion, so this changes no answer of one.
  bool Conversion = gpu && (HasConversion(old) || HasConversion(now));
  auto FPCode = [ReadFP, Selection, AArch64, Conversion](const Graph &G) {
    return llvm::all_of(G.nodes, [&](const Node &N) {
      return G.mi(&N - G.nodes.data()).get("opaque") ||
             isFloatOperation(G.facts, N, ReadFP, Selection, AArch64) ||
             (Conversion && isConversionStep(G, N));
    });
  };
  auto HasCanon = [](const Graph &G) {
    return llvm::any_of(
        G.nodes, [](const Node &N) { return N.op == "G_FCANONICALIZE"; });
  };
  auto HasFP = [](const Graph &G) {
    for (auto [I, N] : llvm::enumerate(G.nodes)) {
      if (N.op != "G_FNEG" && N.op != "G_FABS" && N.op != "G_SELECT")
        continue;
      if (rewriteFlags(G.mi(I)) ||
          StringRef(fpProgramOp(G.mi(I))).contains('!'))
        return true;
    }
    return llvm::any_of(G.nodes, [](const Node &N) {
      return N.op == "G_FPEXT" || N.op == "G_FPTRUNC" || N.op == "G_FMA" ||
             N.op == "G_FMAD" || N.op == "G_FCMP" || N.op == "G_IS_FPCLASS" ||
             N.op == "G_FSQRT" || !fpRounding(N.op).empty() ||
             isIntToFP(N.op) || isFPToInt(N.op) || convertedByte(N.op) ||
             !fpArithmetic(N.op).empty() || !fpExtreme(N.op).empty();
    });
  };
  bool HasOperation = Selection || HasFP(old) || HasFP(now);
  // A test without flags has one result, so it stays on the ordinary DAG.
  auto HasFPChoice = [&](const Graph &G) {
    return HasCanon(G) || llvm::any_of(G.nodes, [&](const Node &N) {
             unsigned I = &N - G.nodes.data();
             if (N.op == "G_FNEG" || N.op == "G_FABS" || N.op == "G_SELECT" ||
                 N.op == "G_FCMP")
               return rewriteFlags(G.mi(I)) ||
                      StringRef(fpProgramOp(G.mi(I))).contains('!');
             return N.op == "G_FPEXT" || N.op == "G_FPTRUNC" ||
                    N.op == "G_FMA" || N.op == "G_FMAD" || N.op == "G_FSQRT" ||
                    !fpRounding(N.op).empty() || isIntToFP(N.op) ||
                    convertedByte(N.op) || isFPToInt(N.op) ||
                    !fpArithmetic(N.op).empty() || !fpExtreme(N.op).empty();
           });
  };
  // Keep deterministic AArch64 comparisons on the ordinary DAG path.
  // Min/max can choose a NaN payload, so they require the full program.
  auto HasExtreme = [](const Graph &G) {
    return llvm::any_of(G.nodes,
                        [](const Node &N) { return !fpExtreme(N.op).empty(); });
  };
  // Check GMIR values before instruction selection. A bank crossing is
  // a bit-preserving COPY here. This does not assert its target legality.
  auto BankedDouble = [](const Graph &G) {
    if (!StringRef(str(G.facts, "properties")).contains("RegBankSelected") ||
        G.facts.getString("features") != "+d")
      return false;
    for (auto [I, N] : llvm::enumerate(G.nodes))
      if (N.op != "COPY" && N.op != "PseudoRET" && fpArithmetic(N.op).empty() &&
          !isDebugValue(G, I))
        return false;
    return true;
  };
  s.FPProgram = ((gpu && (HasOperation || HasCanon(old) || HasCanon(now))) ||
                 (AArch64 && (HasExtreme(old) || HasExtreme(now))) ||
                 (Interface && (HasFPChoice(old) || HasFPChoice(now)))) &&
                FPCode(old) && FPCode(now);
  if (XLen && HasOperation && BankedDouble(old) && BankedDouble(now))
    s.FPProgram = true;
  // Only the programs with floating-point sites keep each trap and each choice
  // of a side in the order of its instructions.
  if (DividedChoice && !s.FPProgram)
    return gap("mixed effects");
  if (Selection && !s.FPProgram)
    return gap("unsupported floating selection context");
  if (s.FPProgram && s.choice)
    s.FixChoices = true;
  if (ReadFP && !s.FPProgram)
    return gap("unsupported volatile continuation");
  s.gpu = gpu;
  s.XLen = XLen;
  if (s.ThreadPointer && (s.choice || AnyExt || s.Division || s.memory))
    return gap("unsupported RISC-V thread pointer context");
  s.InsertReturn = XLen && s.choice && f.getString("features") == "+v" &&
                   llvm::any_of(old.nodes, [](const Node &N) {
                     return N.op == "G_INSERT_VECTOR_ELT";
                   });
  if (s.InsertReturn && (field(a, "module") != field(b, "module") ||
                         !StringRef(str(f, "layout")).starts_with("e-") ||
                         !str(f, "cpu").empty() ||
                         StringRef(str(a, "module")).contains("vscale_range") ||
                         old.nodes.size() > 128 || now.nodes.size() > 128))
    return gap("unsupported scalable insert context");
  if (!gpu) {
    // Only paired terminal COPYs can use the physical fallthrough boundary.
    if (OldLast.op != "COPY" || NewLast.op != "COPY")
      s.ReturnOp = Interface ? StringRef(InterfaceExit)
                   : XLen    ? "PseudoRET"
                             : "RET_ReallyLR";
  } else if (OldLast.op == "SI_RETURN_TO_EPILOG" || OldLast.op == "SI_RETURN" ||
             (s.choice && !s.Wave && OldLast.op == "S_SETPC_B64_return")) {
    s.ReturnOp = OldLast.op;
  }
  if (gpu &&
      (flag(old.mi(OldEnd - 1), "return") ||
       flag(now.mi(NewEnd - 1), "return")) &&
      OldLast.op != NewLast.op)
    return gap("different return instruction");
  // Only the claim of a deterministic function has a statement about ranges.
  s.ProvesRange = !Interface && !s.FPProgram && !s.choice && !s.memory &&
                  !s.Division && !Frexp && !s.Wave && !s.Group && !s.Workitem &&
                  !s.ThreadPointer;
  A x, y;
  std::string left, right;
  bool OldOK = s.project(old, true, x, left);
  if (!OldOK || !s.project(now, false, y, right)) {
    Location["side"] = OldOK ? "new" : "old";
    if (s.CurrentMI)
      Locate(OldOK ? now : old, *s.CurrentMI);
    return gap(s.error);
  }
  if (!s.Ranged.empty() && s.Vector)
    return gap(*s.Ranged.begin() + ": the range of its operands has no claim "
                                   "in a function with vectors");
  if (!s.NumberChoices.empty() &&
      (s.choice || s.memory || s.Division || s.Wave || s.Vector || Frexp))
    return gap("unsupported minnum choice context");
  // Reuse target lanes cyclically when a vector of independent picks
  // shrinks. The target coins remain independent and universally quantified.
  A PickWitnesses;
  for (unsigned I = 0; I < s.PickWidths.size(); ++I) {
    unsigned Width = integer(s.PickWidths[I]);
    if (s.IndexPicks.count(I)) {
      PickWitnesses.push_back(A{"lit", Width, std::string(Width / 4, 'f')});
      continue;
    }
    // Legalization widens a pick. The low bits of the wider coin are also an
    // arbitrary word. Lean checks each use of this candidate witness.
    unsigned Coin = s.CoinWidths.empty() ? 0 : I % s.CoinWidths.size();
    if (s.CoinWidths.empty() || integer(s.CoinWidths[Coin]) < Width)
      return gap("incompatible choice sites");
    PickWitnesses.push_back(
        A{"in", s.inputs.size() + Coin, s.CoinWidths[Coin]});
  }
  // The interface already fixes the type of each result.
  if (AArch64 && !Interface && !s.ReturnOp.empty() &&
      OldLast.shape != NewLast.shape)
    return gap("different return operands");
  if (AArch64 && !s.Straight && s.memory && left == "memory" && !TerminalStores)
    return gap("nonterminal store without register outputs");
  if (left != right || (!s.OrderedStores && x.size() != y.size()))
    return gap("return register");
  auto AttachFrexp = [&](O &Binding) {
    Binding["frexp"] = SourceFrexp ? "source-specialization" : "intrinsics";
  };
  auto AttachWorkitem = [&](O &Binding) {
    auto Info = object(object(f, "amdgpu"), "workitemX");
    Info["input"] = s.ports.at(s.Preload);
    Binding["workitemX"] = std::move(Info);
  };
  auto AttachWave = [&](O &Binding) {
    Binding["wave"] =
        O{{"width", num(object(f, "amdgpu"), "waveSize")},
          {"selectors", A(s.Selectors)},
          {"unavailable", "inactive, absent or nonuniform source"}};
    Binding["regions"] = A{};
  };
  // A witness has its values in the order of the input numbers. The names of
  // the ports have another order, for example VGPR10 before VGPR1[0:2xi16].
  A inputs(std::vector<V>(s.ports.size(), nullptr));
  for (auto &[reg, id] : s.ports)
    inputs[id] = A{reg, id};
  // The choice programs state their claim on every entry. They have no
  // place for a fact, and a counterexample could break the fact.
  if (Interface && (s.FPProgram || s.choice || s.memory) &&
      field(*Interface, "guard") != V(A{"true"}))
    return gap("entry facts with a nondeterministic operation");
  // A bitcast to a scalar combines poison across lanes. Compare packed
  // sign masks under the same physical input contract as FP conversions.
  auto HasSign = [](const Graph &G) {
    return llvm::any_of(G.nodes, [](const Node &N) {
      return N.op == "G_FNEG" || N.op == "G_FABS";
    });
  };
  bool PackedSign = gpu && s.PacksLanes && !s.choice &&
                    (HasSign(old) || HasSign(now)) && FPCode(old) &&
                    FPCode(now);
  if (s.FPProgram || PackedSign) {
    // The limit is for the time of a proof and has no effect on the meaning.
    // The lowering of a division of two 64-bit lanes has more than 300
    // operations.
    unsigned Limit = Conversion ? 512 : 128;
    if (old.nodes.size() > Limit || now.nodes.size() > Limit)
      return gap("floating-point program limit");
    // The scalar projection validates the interface only. Keep every
    // floating-point site in the independently lowered choice programs.
    if (ReadFP && s.PacksLanes)
      return gap("packed inputs after volatile read");
    A Programs{program(old, s.ports, left, false, ReadFP, true),
               program(now, s.ports, right, false, ReadFP, true)};
    for (const auto &P : Programs)
      if (array(obj(P), "insts").size() > Limit)
        return gap("floating-point lane limit");
    auto Env = fpEnvironment(a, str(P.identity, "fn"), Selection);
    if (!Env || Env != fpEnvironment(b, str(P.identity, "fn"), Selection))
      return gap("unsupported floating-point environment");
    if (Env->getAsObject()) {
      for (const auto &P : Programs)
        for (const auto &Step : array(obj(P), "insts")) {
          const auto &MI = arr(Step);
          auto Op = MI[3].getAsString()->split('!').first;
          if (MI[3].getAsString()->ends_with("!nsz"))
            return gap("requires preserved denormals for nsz");
          // The fraction of a denormal is this denormal. FPIntegral.value has
          // no choice to flush it. All other fractions and integers are normal
          // or zero.
          if (Op == "G_FMODF:fraction") {
            const auto &Modes = *Env->getAsObject();
            StringRef Kind = integer(MI[1]) == 32 ? "fp32" : "fp64FP16";
            if (Modes.getString((Kind + "Input").str()) == "ieee" &&
                Modes.getString((Kind + "Output").str()) != "ieee")
              return gap("requires preserved denormal results for G_FMODF");
          }
          if ((MI.size() > 5 && MI[5] == "bf16" && Op != "G_FPEXT" &&
               Op != "G_FPTRUNC") ||
              isIntToFP(Op) || isFPToInt(Op))
            return gap(
                "requires preserved denormals for floating-point operation");
        }
    }
    O Binding{{"kind", "Choice"},
              {"profile", Interface ? "interface-fp-choice/v1"
                          : XLen    ? "riscv-fp-choice/v1"
                          : AArch64 ? "aarch64-fp-choice/v1"
                          : HasOperation || PackedSign
                              ? "amdgpu-fp-choice/v1"
                              : "amdgpu-canonicalize/v1"},
              {"environment", std::move(*Env)},
              {"entry", std::move(inputs)},
              {"widths", std::move(s.inputs)},
              {"exit", left},
              {"effects", std::move(Programs)}};
    if (auto Site = llvm::find_if(
            now.nodes, [](const Node &N) { return isReciprocal(N.op); });
        Site != now.nodes.end())
      Binding["approximate"] = A{Site->op};
    if (ReadFP) {
      Binding["kind"] = "Memory";
      Binding["profile"] = "amdgpu-fp-volatile/v1";
      Binding["memory"] = O{{"model", "volatile-fp-choice"},
                            {"address", "pick64"},
                            {"pointerSpace", 1},
                            {"transaction", array(old.mi(1), "memory")[0]}};
    }
    if (auto Problem = licenceProblem(Binding); !Problem.empty())
      return gap(Problem);
    if (ReadFP && isLicensed(Binding))
      return gap("a rewrite flag after a volatile read");
    // An interface input can be poison. Never assume a defined entry.
    if (s.PacksLanes && !Interface && !s.UndeclaredBits)
      Binding["entryPolicy"] = EntryPolicy;
    return Binding;
  }
  if (s.InsertReturn) {
    if (s.ReturnOp != "PseudoRET" || x.size() != 2)
      return gap("missing scalable return");
    A Roots{A{x[0], y[0]}, A{x[1], y[1]}};
    return O{{"kind", "Choice"},
             {"profile", "riscv-scalable-insert/v1"},
             {"fixChoices", "paired"},
             {"entry", std::move(inputs)},
             {"exit", left},
             {"insert", O{{"factor", s.InsertFactor},
                          {"element", s.InsertWidth},
                          {"index", XLen}}},
             {"sourceMap", std::move(s.origins)},
             {"dag", Canonical{s.nodes}.dag(s.inputs, Roots)}};
  }
  if (s.choice || s.memory) {
    // This proof form has no place for the operations.
    if (f.get("opaqueSlots") && !s.Straight)
      return gap("a choice or a memory access together with an operation "
                 "without a given meaning");
    // planRule discharges paired choices per output, including split
    // scalar selects that no longer carry a vector LLT.
    // A load of 32 bytes in parts of one byte has about 150 instructions.
    unsigned ProgramLimit = s.PairedChoices || s.Divided ? 256 : 128;
    bool WidePlan = s.OrderedStores || (AArch64 && s.choice) ||
                    (s.Vector && (s.FinalStore || s.FixChoices)) ||
                    s.PairedChoices;
    // Two 128-bit vector inputs can supply 32 independent byte lanes.
    unsigned InputLimit = s.Vector && s.FixChoices ? 32 : WidePlan ? 16 : 4;
    if ((s.memory && !s.Reads && !s.FinalStore &&
         (x.size() != 1 || left != "VGPR0")) ||
        inputs.size() > InputLimit || old.nodes.size() > ProgramLimit ||
        now.nodes.size() > ProgramLimit)
      return gap("effect profile");
    A Streams{
        program(old, s.ports, left, s.Mixed, false, false, s.VolatilePrefix),
        program(now, s.ports, right, s.Mixed, false, false, s.VolatilePrefix)};
    if (ReturnChoice) {
      // The final observation in each independently lowered program is
      // the return address. Pair its source pick with the target coin.
      for (unsigned Side : {0u, 1u}) {
        auto &P = *Streams[Side].getAsObject();
        const auto &PC = arr(array(P, "observations").back());
        auto Index = (Side ? now : old).nodes.size() - 1;
        P.getArray("insts")->push_back(
            A{Index, PC[0], PC[1], "G_IMPLICIT_DEF", A{}});
      }
      V PC = A{"in", s.inputs.size(), 64};
      x.push_back(PC);
      y.push_back(PC);
      s.CoinWidths.push_back(64);
      PickWitnesses.push_back(PC);
    }
    auto Binding = effectBinding(s.choice, Streams, inputs, s.inputs, s.origins,
                                 s.nodes, left, s.FixChoices);
    if (!Binding.getAsObject())
      return gap("unresolved effect");
    if (!Interface)
      (*Binding.getAsObject())["entryPolicy"] = EntryPolicy;
    // AMDGPU code can read the aligned block of a load, see
    // MemoryEffect.block. Other targets do not have this rule. The binding of
    // the other direction keeps the key.
    if (IsAMDGCN &&
        (hasAlignedLoad(obj(Binding), 0) || hasAlignedLoad(obj(Binding), 1)))
      (*Binding.getAsObject())["alignedBlocks"] = true;
    if (s.OrderedStores) {
      auto &B = *Binding.getAsObject();
      B["storeFormat"] = s.Straight         ? "StraightMemory/v1"
                         : left == "memory" ? "OrderedStores/v1"
                                            : "OrderedStores/v2";
      if (s.Divided)
        B["divided"] = true;
      if (s.VolatilePrefix) {
        A Prefix;
        for (unsigned I = 0; I < s.VolatilePrefix; ++I)
          Prefix.push_back(O(old.mi(I)));
        B["volatilePrefix"] = std::move(Prefix);
        auto &Memory = *B.getObject("memory");
        Memory["model"] = "volatile-prefix/v1";
        Memory["prefixLength"] = s.VolatilePrefix;
      }
      B["regions"] = A{};
      return Binding;
    }
    if (Frexp) {
      if (!s.FixChoices)
        return gap("unresolved frexp choices");
      AttachFrexp(*Binding.getAsObject());
    }
    if (s.Wave) {
      AttachWave(*Binding.getAsObject());
      if (!s.FixChoices)
        return Binding;
      (*Binding.getAsObject())["fixExtensions"] = "paired";
    }
    // Different access requirements need separate memory programs, even
    // when the loaded values have the same width.
    // For a removed read, also check the continuation against the DAG.
    const auto &Effects = array(obj(Binding), "effects");
    bool SameWidth = s.Mixed && !s.RepeatedRead &&
                     arr(array(obj(Effects[0]), "loads")[0])[3] ==
                         arr(array(obj(Effects[1]), "loads")[0])[3];
    if (Binding.getAsObject()->get("separateReads") && NewLoads && !SameWidth) {
      (*Binding.getAsObject())["regions"] = A{};
      return Binding;
    }
    if (s.Workitem)
      AttachWorkitem(*Binding.getAsObject());
    if (s.SignWitness && (obj(Binding).getString("fixExtensions") == "zero" ||
                          obj(Binding).getString("fixChoices") == "freeze"))
      (*Binding.getAsObject())["fixExtensions"] = "sign";
    if (s.LoadChoice && s.SignWitness)
      (*Binding.getAsObject())["loadFix"] = "sign";
    if (s.Reads || s.FinalStore || s.FixChoices) {
      A Widths(s.inputs), Roots;
      for (auto &W : s.LoadedWidths)
        Widths.push_back(W);
      for (const auto &W : s.CoinWidths)
        Widths.push_back(W);
      for (unsigned Slot = 0; Slot < x.size(); ++Slot)
        Roots.push_back(A{x[Slot], y[Slot]});
      bool ReturnedVector =
          s.Vector && obj(Binding).getString("fixExtensions") == "return";
      bool SplitPlan = s.PairedChoices || ReturnedVector;
      // Target coins are independent of the live-in lanes. Keep both
      // bounded, including when the two input vectors fill all 32 slots.
      unsigned PlanLimit = SplitPlan ? 32 + s.CoinWidths.size() : 16;
      if (s.CoinWidths.size() > 32 || Widths.size() > PlanLimit ||
          x.size() > 64)
        return gap(s.FixChoices ? "choice rule budget" : "memory rule budget");
      // Each source freeze chooses one matching target coin for all uses.
      // Target instruction order can differ from source order.
      std::map<unsigned, V> Witnesses;
      if (!PickWitnesses.empty()) {
        for (unsigned I = 0; I < PickWitnesses.size(); ++I)
          Witnesses.emplace(s.inputs.size() + I, PickWitnesses[I]);
        (*Binding.getAsObject())["pickWitnesses"] = std::move(PickWitnesses);
      }
      A Sites;
      for (const auto &Arg : s.SourceFreezes) {
        auto It = llvm::find_if(s.FrozenOperands, [&](const auto &Site) {
          return Site.second == Arg;
        });
        if (It == s.FrozenOperands.end())
          return gap("unmatched source freeze");
        unsigned Mask = 1u << std::distance(s.FrozenOperands.begin(), It);
        Sites.push_back(A{It->first, Mask, Arg});
        Witnesses.emplace(s.inputs.size() + Witnesses.size(),
                          A{"in", It->first, Widths[It->first]});
      }
      if (!Sites.empty())
        (*Binding.getAsObject())["sourceFreezes"] = std::move(Sites);
      if (!s.FrozenOperands.empty() &&
          obj(Binding).getString("fixExtensions") == "return") {
        A FreezeInputs;
        for (const auto &[Coin, Arg] : s.FrozenOperands) {
          if (arr(Arg)[0] != "in" || integer(arr(Arg)[1]) >= s.inputs.size())
            return gap("expected a frozen input lane");
          FreezeInputs.push_back(A{Coin, arr(Arg)[1]});
        }
        (*Binding.getAsObject())["freezeInputs"] = std::move(FreezeInputs);
      }
      Canonical Encoder{s.nodes};
      auto Dag = Encoder.dag(Widths, Roots, s.FrozenOperands, Witnesses);
      if (!Encoder.FreezeMasks.empty())
        (*Binding.getAsObject())["freezeMasks"] =
            std::move(Encoder.FreezeMasks);
      // A read-modify-write can depend on both pairs of address words
      // plus the loaded value. Keep the poison case split bounded.
      unsigned Limit = s.Reads && s.FinalStore ? 5 : 4;
      // Returned extensions use planRule, which splits poison cases per
      // output. A target-only choice still splits on every input at once.
      if (s.Vector && s.FinalStore && !s.LoadChoice)
        Limit = 16;
      if (SplitPlan)
        Limit = PlanLimit;
      // Each independent wide target extension adds a resize, a mask
      // and an OR to the projected DAG.
      unsigned NodeLimit = s.FixChoices && WidePlan ? 128 : 64;
      if (s.Wave && s.PairedChoices)
        NodeLimit += 3 * s.CoinWidths.size();
      // Keep the original bound on each output's dependency cone. Two
      // independent cones can share one program and entry relation.
      const auto &Nodes = array(obj(Dag), "nodes");
      if (s.PairedChoices && Nodes.size() > NodeLimit && Nodes.size() <= 256 &&
          x.size() <= 64 && llvm::all_of(Roots, [&](const V &Root) {
            Canonical Cone{s.nodes};
            Cone.visit(arr(Root)[0]);
            Cone.visit(arr(Root)[1]);
            return Cone.nodes.size() <= NodeLimit;
          }))
        NodeLimit = 256;
      if (Nodes.size() > NodeLimit || referencedInputs(obj(Dag)).size() > Limit)
        return gap(s.FixChoices ? "choice rule budget" : "memory rule budget");
      (*Binding.getAsObject())["dag"] = std::move(Dag);
      if (s.FinalStore || s.Mixed || s.Vector || s.FixChoices || s.LoadChoice ||
          s.OneSidedRead) {
        (*Binding.getAsObject())["regions"] = A{};
        return Binding;
      }
    }
    auto records = projectRegions(old, now, Analysis, s.origins, s.nodes, true);
    A slices;
    for (auto &v : records)
      if (obj(v).getObject("dag"))
        slices.push_back(std::move(v));
    (*Binding.getAsObject())["regions"] = std::move(slices);
    return Binding;
  }
  Canonical encoder{s.nodes};
  A roots;
  V Reverse(nullptr);
  if (s.Division) {
    roots = s.Guards.roots(s.nodes, x, y, false);
    auto Back = s.Guards.roots(s.nodes, y, x, true);
    Reverse = Canonical{s.nodes}.dag(s.inputs, Back);
  } else {
    for (unsigned i = 0; i < x.size(); i++)
      roots.push_back(A{x[i], y[i]});
  }
  auto dag = encoder.dag(s.inputs, roots);
  auto LocalRegions =
      Interface || Frexp || s.Wave || s.Group || s.Workitem ||
              s.ThreadPointer || f.get("opaqueSlots") || !s.Ranged.empty()
          ? A{}
          : projectRegions(old, now, Analysis, s.origins, s.nodes,
                           array(obj(dag), "nodes").size() <= 64);
  auto budget = [&](StringRef why) -> V {
    return O{{"kind", "UNKNOWN"},  {"reason", why.str()},
             {"entry", A(inputs)}, {"exit", left},
             {"dag", dag},         {"regions", A(LocalRegions)}};
  };
  if (s.Division && (array(obj(dag), "nodes").size() > 64 ||
                     array(obj(Reverse), "nodes").size() > 64))
    return budget("division DAG limit");
  bool Sum = roots.size() == 1 && isModularSum(array(obj(dag), "nodes"));
  // Equal projections need no poison case split. The larger program
  // decoder still checks every input and the full regionRule link.
  bool Same = llvm::all_of(array(obj(dag), "outputs"), [](const V &Pair) {
    return arr(Pair)[0] == arr(Pair)[1];
  });
  // The program decoder accepts larger vector DAGs. Each observation
  // still needs a bounded poison split and a link to the complete program.
  // Equal lanes share one value proof. The bounds of that proof apply to the
  // rule of a lane. The kernel still executes each lane of both programs.
  // The rule of a lane has no entry facts, so an interface does not use it.
  std::optional<O> Lanes;
  if (!Interface && s.Vector && !s.Division && !s.Wave && !s.Group &&
      !s.Workitem && !s.ThreadPointer && s.NumberChoices.empty() &&
      array(obj(dag), "nodes").size() <= LaneNodeLimit)
    Lanes = laneRule(obj(dag));
  const O &Local = Lanes ? object(*Lanes, "dag") : obj(dag);
  bool VectorProgram =
      s.Vector && !s.Division && array(Local, "nodes").size() <= RuleNodeLimit;
  bool Packed = VectorProgram && (Lanes || hasPackedOutputs(obj(dag)));
  if (inputs.size() > (Lanes                          ? LaneInputLimit
                       : Sum || Same || VectorProgram ? 32
                                                      : 16) ||
      roots.size() > (Lanes ? 128 : RuleOutputLimit))
    return budget("rule interface limit");
  if (array(Local, "outputs").size() > RuleOutputLimit)
    return budget("more than 64 different lane statements");
  if (!Sum && !Same && referencedInputs(obj(dag)).size() > 4 &&
      !(VectorProgram && isConstantSelection(array(obj(dag), "nodes")))) {
    // Each output is a separate refinement goal. Bound its dependencies
    // without dropping any entry, output or cross-lane use from the rule.
    if (s.Division || (!Packed && roots.size() == 1) ||
        (!VectorProgram && array(obj(dag), "nodes").size() > 64))
      return budget("poison case split limit");
    for (const auto &Root : roots) {
      auto Pair = Canonical{s.nodes}.dag(s.inputs, A{Root});
      // The carry input of a chain of words is one more bit.
      bool Chain = llvm::any_of(array(obj(Pair), "nodes"), [](const V &Node) {
        auto Op = *arr(Node)[0].getAsString();
        return isOverflowPair(Op) && Op.ends_with("E");
      });
      if (referencedInputs(obj(Pair)).size() > (Packed ? 8u : 4u + Chain))
        return budget("poison case split limit");
    }
  }
  // Result slots can refer to unrelated nodes after a vector unmerge.
  for (auto &Side : s.origins)
    for (auto &Record : *Side.getAsArray()) {
      auto &Row = *Record.getAsArray();
      auto Remap = [&](V &Ref, unsigned Slot) {
        if (!Ref.getAsArray() || arr(Ref)[0] != "n")
          return;
        auto It = encoder.seen.find(integer(arr(Ref)[1]));
        Ref = It == encoder.seen.end()
                  ? V(A{"unobserved", Row[0], Slot})
                  : V(A{"n", arr(It->second)[1], arr(Ref)[2]});
      };
      for (unsigned J = 2; J < Row.size(); J += 2) {
        auto &Ref = Row[J];
        unsigned Slot = J / 2 - 1;
        if (Ref.getAsArray() && arr(Ref)[0] == "lanes") {
          for (auto &Lane : *(*Ref.getAsArray())[1].getAsArray())
            Remap(Lane, Slot);
        } else
          Remap(Ref, Slot);
      }
    }
  A programs{program(old, s.ports, left), program(now, s.ports, right)};
  for (auto &P : programs)
    if (array(obj(P), "insts").size() >= (1u << 20))
      return budget("program register limit");
  V slice = nullptr;
  // Prefer checked composition even for small file diffs. If the regions
  // cannot be separated, the complete DAG still needs a function theorem.
  bool Large = array(obj(dag), "nodes").size() > 64;
  auto SingleDef = [](const Graph &G) {
    return llvm::all_of(G.nodes,
                        [](const auto &N) { return N.defs.size() <= 1; });
  };
  if (!Large && ComposeRegions && LocalRegions.size() > 1 && !s.Vector &&
      !s.Wave && !s.Group && !s.Workitem && !s.Division && x.size() == 1 &&
      SingleDef(old) && SingleDef(now) &&
      !obj(programs[0]).get("observations") &&
      !obj(programs[1]).get("observations"))
    slice = splicePlan(programs, Analysis, LocalRegions);
  // Identical wave projections also fit the larger program decoder.
  // The program theorem still checks every read and output.
  bool SameWave = s.Wave && Same && array(obj(dag), "nodes").size() <= 256;
  if (Large && !VectorProgram && !SameWave) {
    if (s.Vector || s.Wave || s.Group || s.Workitem || s.ThreadPointer)
      return budget("vector or intrinsic DAG limit");
    if (!SingleDef(old) || !SingleDef(now))
      return gap("multi-result composition limit");
    slice = splicePlan(programs, Analysis, LocalRegions);
    if (!slice.getAsObject())
      return budget("large DAG without closed cuts");
    auto &plan = obj(slice);
    if (auto *local = plan.getObject("dag"))
      if (array(*local, "nodes").size() > 128)
        return budget("local DAG limit");
  }
  O Result{{"kind", "Rule"},
           {"profile",
            Interface ? "virtual-interface/v1"
            : s.Vector
                ? (gpu ? "amdgpu-fixed-vector/v1" : "aarch64-fixed-vector/v1")
            : s.ReturnOp == "SI_RETURN_TO_EPILOG" ? "amdgpu-scalar-epilog/v2"
            : XLen                                ? "riscv-scalar-ssa/v1"
            : gpu                                 ? "amdgpu-scalar/v2"
                                                  : "aarch64-scalar-ssa/v1"},
           {"direction", "new_refines_old"},
           {"entry", std::move(inputs)},
           {"exit", left},
           {"programs", std::move(programs)},
           {"slice", std::move(slice)},
           {"sourceMap", std::move(s.origins)},
           {"coverage", sha(bytes(V(O(Analysis))))},
           {"dag", std::move(dag)},
           {"regions", std::move(LocalRegions)}};
  if (s.ThreadPointer)
    Result["profile"] = "riscv-thread-pointer/v1";
  if (s.UndeclaredBits)
    Result["undeclaredBits"] = true;
  if (s.Wave) {
    Result["profile"] = "amdgpu-converged-read/v1";
    AttachWave(Result);
  }
  if (s.Workitem) {
    Result["profile"] = "amdgpu-workitem-x/v1";
    AttachWorkitem(Result);
  }
  if (s.Group) {
    Result["profile"] = "amdgpu-static-lds/v1";
    Result["ldsSize"] = num(object(f, "amdgpu"), "ldsSize");
  }
  if (!s.Ranged.empty()) {
    if (Result.getObject("slice"))
      return gap("operand ranges require the whole program");
    A Names;
    for (const auto &Name : s.Ranged)
      Names.push_back(Name);
    Result["ranged"] = std::move(Names);
  }
  if (!s.NumberChoices.empty()) {
    if (Result.getObject("slice"))
      return gap("minnum choice requires whole program");
    Result["sourceNumberChoices"] = std::move(s.NumberChoices);
  }
  if (Frexp)
    AttachFrexp(Result);
  if (s.Division)
    Result["reverseDag"] = std::move(Reverse);
  if (Interface) {
    if (Result.getObject("slice"))
      return gap("interface composition limit");
    // A fact names an input by its number. A reader of the facts can add one
    // unused input at the end.
    if (const auto *Widths = Interface->getArray("widths")) {
      const auto &Ports = array(object(Result, "dag"), "inputs");
      if (Widths->size() < Ports.size() ||
          !std::equal(Ports.begin(), Ports.end(), Widths->begin()))
        return gap("entry facts for a different input layout");
    }
    Result["interface"] = O(*Interface);
    // The names select the search that also tries a poison input.
    Result["inputs"] = A(array(*Interface, "names"));
    for (const auto *Key : {"dag", "reverseDag"})
      if (auto *Dag = Result.getObject(Key))
        (*Dag)["guard"] = field(*Interface, "guard");
  }
  return Result;
}

// Lean has no branch with more than two targets, and the snapshot does not have
// the blocks of a jump table.
static StringRef jumpTableUse(const Pair &P) {
  for (const auto *Endpoint : {&P.old, &P.now})
    for (const auto &Row : array(object(obj(*Endpoint), "facts"), "mi")) {
      auto Name = obj(Row).getString("mnemonic").value_or("");
      if (Name == "G_BRJT" || Name == "G_JUMP_TABLE")
        return Name;
    }
  return {};
}

// Give each program the list "accessRows": the numbers of the instructions
// whose accesses it has. IRFacts.cpp compares them with the accesses of the
// function, so an access that a program does not have cannot count.
static V recordAccesses(V Binding) {
  auto *Sides = Binding.getAsObject()->getArray("effects");
  if (!Sides)
    return Binding;
  for (auto &Side : *Sides) {
    auto *Program = Side.getAsObject();
    if (!Program)
      continue;
    std::set<uint64_t> Rows;
    if (const auto *Insts = Program->getArray("insts"))
      for (const auto &Inst : *Insts)
        if (arr(Inst)[3] == "G_LOAD" || arr(Inst)[3] == "G_STORE")
          Rows.insert(integer(arr(Inst)[0]));
    if (const auto *Loads = Program->getArray("loads"))
      for (const auto &Load : *Loads)
        Rows.insert(integer(arr(Load)[0]));
    if (const auto *Blocks = Program->getArray("blocks"))
      for (const auto &Block : *Blocks)
        if (const auto *Steps = obj(Block).getArray("steps"))
          for (const auto &Step : *Steps)
            if (obj(Step).get("access"))
              Rows.insert(num(obj(Step), "mi"));
    if (!Rows.empty())
      (*Program)["accessRows"] = A(Rows);
  }
  return Binding;
}

// An expansion gives the instructions other numbers. Origin has the numbers of
// the input for the old and the new side.
static void restoreAccesses(V &Binding,
                            const std::vector<unsigned> (&Origin)[2]) {
  auto *Sides = Binding.getAsObject()->getArray("effects");
  if (!Sides)
    return;
  require(Sides->size() == 2, "programs of the two sides");
  for (auto [Side, Item] : llvm::enumerate(*Sides))
    if (auto *Program = Item.getAsObject())
      if (const auto *Old = Program->getArray("accessRows")) {
        std::set<uint64_t> Rows;
        for (const auto &Row : *Old)
          Rows.insert(Origin[Side].at(integer(Row)));
        (*Program)["accessRows"] = A(Rows);
      }
}

// The model of functions with floating-point operations and with blocks or
// memory is the last one. So it changes no answer of another model.
static V bindPrograms(const Pair &P, const O &Analysis, O &Location,
                      StringRef Profile, bool ComposeRegions) {
  bool Flow = false;
  auto Binding =
      bindModel(P, Analysis, Location, Profile, ComposeRegions, Flow);
  requireRanges(Binding);
  if (!Flow || str(obj(Binding), "kind") != "UNSUPPORTED")
    return recordAccesses(std::move(Binding));
  Graph Old(P.old), Now(P.now);
  bool New = false;
  std::optional<unsigned> At;
  V Result = nullptr;
  if (hasFlaggedPhi(Old) || hasFlaggedPhi(Now)) {
    std::vector<unsigned> Origin[2];
    V Sides[] = {splitPhis(Old.facts, Origin[0]),
                 splitPhis(Now.facts, Origin[1])};
    Result = recordAccesses(
        bindFloatFlow(Graph(Sides[0]), Graph(Sides[1]), New, At));
    restoreAccesses(Result, Origin);
    if (At)
      At = Origin[New][*At];
  } else {
    Result = recordAccesses(bindFloatFlow(Old, Now, New, At));
  }
  Location = {};
  if (At) {
    const auto &G = New ? Now : Old;
    Location["side"] = New ? "new" : "old";
    Location["mi"] = *At;
    Location["block"] = "bb." + std::to_string(G.nodes[*At].bb);
    Location["opcode"] = G.nodes[*At].op;
    Location["instruction"] = O(G.mi(*At));
  }
  return Result;
}

// The first scalable vector type of the two programs and its instruction.
static std::string scalableUse(const Pair &P) {
  for (const auto *Endpoint : {&P.old, &P.now}) {
    const auto &Facts = object(obj(*Endpoint), "facts");
    const auto &Rows = array(Facts, "mi");
    for (const auto &Reg : array(Facts, "vregs")) {
      auto Type = obj(Reg).getString("llt").value_or("");
      auto Def = obj(Reg).getInteger("uniqueMI");
      if (Type.starts_with("<vscale") && Def && uint64_t(*Def) < Rows.size())
        return (obj(Rows[*Def]).getString("mnemonic").value_or("") +
                ": the scalable type " + Type + " has no model")
            .str();
    }
  }
  return {};
}

static V bindExpanded(const Pair &P, const O &Analysis, O &Location,
                      StringRef Profile, bool ComposeRegions) {
  O First;
  auto Binding = bindPrograms(P, Analysis, First, Profile, ComposeRegions);
  auto Kind = [](const V &B) { return str(obj(B), "kind"); };
  std::optional<OpaquePair> Opaque;
  // The preservation claim has no place for the entry facts of an interface.
  if (Kind(Binding) == "UNSUPPORTED" &&
      !object(obj(P.old), "facts").get("interface"))
    Opaque = bindOpaque(P);
  if (!Opaque) {
    Location = std::move(First);
    if (Kind(Binding) != "UNSUPPORTED")
      return Binding;
    // The usual lowering to a loop with G_ATOMIC_CMPXCHG is here.
    for (const auto *Endpoint : {&P.old, &P.now})
      if (auto Name = atomicUse(*Endpoint); !Name.empty())
        for (const auto *Side : {&P.old, &P.now})
          if (array(object(obj(*Side), "facts"), "blocks").size() != 1) {
            (*Binding.getAsObject())["reason"] =
                (Name + ": an atomic access in a function with more than one "
                        "block")
                    .str();
            return Binding;
          }
    auto Table = jumpTableUse(P);
    auto Reason = str(obj(Binding), "reason");
    if (!Table.empty() && (Reason == "requires single-block effect-free SSA" ||
                           Reason == "unsupported control or effect" ||
                           Reason == "incomplete coverage"))
      (*Binding.getAsObject())["reason"] =
          (Table + ": the branch through a jump table has no model").str();
    if (Reason == "requires integer LLT and modeled bank" ||
        Reason == "requires single-block effect-free SSA" ||
        Reason == "unsupported or aliased AArch64 live-in")
      if (auto Scalable = scalableUse(P); !Scalable.empty())
        (*Binding.getAsObject())["reason"] = Scalable;
    return Binding;
  }
  auto Gap = [](const char *Result, StringRef Why) -> V {
    return O{{"kind", Result}, {"reason", Why.str()}};
  };
  if (!Opaque->Unsupported.empty()) {
    Location = std::move(First);
    return Gap("UNSUPPORTED", Opaque->Unsupported);
  }
  Binding = bindPrograms(Opaque->Pairing, Analysis, Location, Profile,
                         ComposeRegions);
  auto Found = Kind(Binding);
  if (Found == "UNSUPPORTED" || Found == "UNKNOWN")
    return Binding;
  auto &Result = *Binding.getAsObject();
  auto Name = *Opaque->Operations.front().getAsString();
  // The claim of this tier is about each entry state. So do not permit a
  // proof that needs defined live-in registers.
  Result.erase("entryPolicy");
  bool Special = false;
  for (const auto *Key :
       {"wave", "frexp", "sourceNumberChoices", "reverseDag", "workitemX",
        "ldsSize", "memory", "ranged"})
    Special |= Result.get(Key) != nullptr;
  if (Special ||
      !(Found == "Rule" || (Found == "Choice" && isFPChoiceProgram(Result))))
    return Gap("UNSUPPORTED", Name.str() +
                                  " together with a choice, a trap or an "
                                  "operation of the target");
  if (!Opaque->Unproved.empty())
    return Gap("UNKNOWN", Opaque->Unproved);
  Result["opaque"] = std::move(Opaque->Operations);
  return Binding;
}

// Use the instructions of the input file in the binding and the report.
static void restoreLocation(V &Binding, O &Location,
                            const ExpandedPair &Expanded, const Pair &P) {
  restoreAccesses(Binding, Expanded.Origin);
  if (auto *Gaps = Location.getArray("gaps"))
    for (auto &Gap : *Gaps)
      if (auto *Item = Gap.getAsArray(); Item && Item->size() == 3)
        (*Item)[1] =
            Expanded.Origin[(*Item)[0] == "new"].at(integer((*Item)[1]));
  auto Row = Location.getInteger("mi");
  if (!Row)
    return;
  bool New = Location.getString("side") == "new";
  unsigned I = Expanded.Origin[New].at(*Row);
  const auto &MI =
      obj(array(object(obj(New ? P.now : P.old), "facts"), "mi")[I]);
  Location["mi"] = I;
  Location["opcode"] = str(MI, "mnemonic");
  Location["instruction"] = O(MI);
}

static V bindSteps(const Pair &P, const O &Analysis, O &Location,
                   StringRef Profile, bool ComposeRegions, bool Exact) {
  auto Expanded = expandOperations(P, Analysis, Exact);
  if (!Expanded)
    return bindExpanded(P, Analysis, Location, Profile, ComposeRegions);
  auto IsUnsupported = [](const V &B) {
    return str(obj(B), "kind") == "UNSUPPORTED";
  };
  // An atomic access outside the changed region needs no model.
  if (Expanded->Atomics) {
    O Whole;
    auto Binding = bindExpanded(P, Analysis, Whole, Profile, ComposeRegions);
    if (!IsUnsupported(Binding)) {
      Location = std::move(Whole);
      return Binding;
    }
  }
  if (!Expanded->Unsupported.empty()) {
    Location = std::move(Expanded->Location);
    return O{{"kind", "UNSUPPORTED"}, {"reason", Expanded->Unsupported}};
  }
  auto Binding = bindExpanded(Expanded->Pairing, Expanded->Analysis, Location,
                              Profile, ComposeRegions);
  restoreLocation(Binding, Location, *Expanded, P);
  if (!Expanded->Unproved.empty() && !IsUnsupported(Binding))
    return O{{"kind", "UNKNOWN"}, {"reason", Expanded->Unproved}};
  auto &Result = *Binding.getAsObject();
  if (Expanded->Atomics) {
    if (auto *Sides = Result.getArray("effects")) {
      const auto *Old = obj((*Sides)[0]).get("accesses");
      const auto *New = obj((*Sides)[1]).get("accesses");
      if (!Old || !New || *Old != *New)
        return O{{"kind", "UNSUPPORTED"},
                 {"reason", "unresolved atomic access"}};
      for (unsigned Side : {0u, 1u})
        (*(*Sides)[Side].getAsObject())["accessNames"] =
            std::move(Expanded->AccessNames[Side]);
    }
    Result["atomics"] = std::move(*Expanded->Atomics);
  }
  if (!Expanded->Launch.empty() && !IsUnsupported(Binding))
    Result["launch"] = std::move(Expanded->Launch);
  if (!Expanded->FreeOrder.empty())
    Result["freeOrder"] = std::move(Expanded->FreeOrder);
  if (Expanded->OpenRanges)
    Result["openRanges"] = A{"G_MEMCPY_INLINE"};
  if (Expanded->WideCopy)
    Result["copies"] =
        "a copy moves each part of its source as one value, so a "
        "part with an undefined byte is undefined";
  return Binding;
}

// If the steps of an exact intrinsic have no binding, the preservation tier can
// still compare the two functions. This needs no value of the intrinsic. The
// second attempt is a complete one for all other operations, with the same
// expansions, limits and notes.
static V bindIntrinsics(const Pair &P, const O &Analysis, O &Location,
                        StringRef Profile, bool ComposeRegions) {
  auto Binding = bindSteps(P, Analysis, Location, Profile, ComposeRegions,
                           /*Exact=*/true);
  if (str(obj(Binding), "kind") != "UNSUPPORTED")
    return Binding;
  auto Expanded = expandOperations(P, Analysis);
  if (!Expanded || !Expanded->Intrinsics)
    return Binding;
  O Place;
  auto Kept = bindSteps(P, Analysis, Place, Profile, ComposeRegions,
                        /*Exact=*/false);
  if (str(obj(Kept), "kind") == "UNSUPPORTED")
    return Binding;
  Location = std::move(Place);
  return Kept;
}

bool isLaunch(const O &Binding, const A &Inputs) {
  const auto *Launch = Binding.getArray("launch");
  if (!Launch)
    return true;
  const auto &Entry = array(Binding, "entry");
  if (Entry.size() != Inputs.size())
    return false;
  for (const auto &Input : *Launch) {
    auto Name = str(obj(Input), "reg");
    for (auto [Port, Value] : llvm::zip_equal(Entry, Inputs)) {
      const auto *Names = Port.getAsArray();
      auto Read = Names && !Names->empty() ? (*Names)[0].getAsString()
                                           : std::optional<StringRef>();
      if (!Read)
        return false;
      SmallVector<StringRef> Parts;
      Read->split(Parts, '_');
      if (!llvm::is_contained(Parts, Name))
        continue;
      // A part of a wider register has no number here.
      auto Word = Value.getAsUINT64();
      if (Parts.size() != 1 || !Word)
        return false;
      uint64_t Rest = *Word;
      for (const auto &Field : array(obj(Input), "fields")) {
        uint64_t Mask = integer(arr(Field)[0]);
        uint64_t Number = (*Word & Mask) >> llvm::countr_zero(Mask);
        if (Number > uint64_t(integer(arr(Field)[1])))
          return false;
        Rest &= ~Mask;
      }
      if (Rest)
        return false;
    }
  }
  return true;
}

// The smallest size of an object for a counterexample: it contains both ends of
// each sum with `inbounds`, and the accesses of the old side. With `Blocks`, it
// also contains the aligned block of each old load.
static uint64_t
neededObject(const std::array<ExpandedPair::ObjectRows, 2> &Sides, unsigned Old,
             unsigned Width, bool Blocks) {
  auto Ranges = Blocks ? Sides[Old].Blocks : Sides[Old].Accesses;
  for (const auto &Side : Sides)
    Ranges.insert(Ranges.end(), Side.Ends.begin(), Side.Ends.end());
  int64_t First = INT64_MAX, Last = INT64_MIN;
  for (auto [Offset, Bytes] : Ranges) {
    int64_t Start = SignExtend64(Offset, Width), End;
    if (AddOverflow<int64_t>(Start, Bytes, End))
      End = INT64_MAX;
    First = std::min(First, Start);
    Last = std::max(Last, End);
  }
  return std::min<uint64_t>(uint64_t(Last) - uint64_t(First), INT64_MAX);
}

// Put the object of the pointer into the binding: the register of the function
// entry with the pointer, and the registers of the sums. There is no object if
// the pointer is not one register of the function entry.
static bool stateObject(O &Binding, const ExpandedPair &Expanded) {
  A InBounds, Kept;
  std::optional<unsigned> Root, Width;
  for (unsigned Side : {0u, 1u}) {
    const auto &Rows = (*Expanded.Object)[Side];
    const auto &Insts = array(obj(array(Binding, "effects")[Side]), "insts");
    auto Find = [&](unsigned Row) -> const A * {
      const A *Found = nullptr;
      for (const auto &Inst : Insts)
        if (integer(arr(Inst)[0]) == Row) {
          if (Found)
            return nullptr;
          Found = &arr(Inst);
        }
      return Found;
    };
    const A *Define = Find(Rows.Root);
    if (!Define || (*Define)[3] != "COPY")
      return false;
    const auto &Read = arr(arr((*Define)[4])[0]);
    if (Read[0] != "read" || integer(Read[2]) < EntryBase ||
        Read[1] != (*Define)[1])
      return false;
    unsigned Input = integer(Read[2]) - EntryBase, Bits = integer(Read[1]);
    if (Root.value_or(Input) != Input || Width.value_or(Bits) != Bits)
      return false;
    Root = Input;
    Width = Bits;
    for (auto [List, Sums] :
         {std::pair(&InBounds, &Rows.InBounds), std::pair(&Kept, &Rows.Kept)}) {
      A Registers;
      for (unsigned Row : *Sums) {
        // A missing sum is an error and not a sum without a flag.
        const A *Sum = Find(Row);
        if (!Sum || ((*Sum)[3] != "G_ADD" && (*Sum)[3] != "G_ADD!u") ||
            integer((*Sum)[1]) != Bits)
          return false;
        Registers.push_back((*Sum)[2]);
      }
      List->push_back(std::move(Registers));
    }
  }
  bool Blocks = bool(Binding.get("alignedBlocks"));
  Binding["object"] =
      O{{"root", *Root},
        {"width", *Width},
        {"inbounds", std::move(InBounds)},
        {"kept", std::move(Kept)},
        {"needs", A{neededObject(*Expanded.Object, 0, *Width, Blocks),
                    neededObject(*Expanded.Object, 1, *Width, Blocks)}}};
  return true;
}

// The pointer flags change no answer of another model. Their expansion refuses
// a function with a register without a value, so splitUndefined does not change
// such a function.
static V bindFlags(const Pair &P, const O &Analysis, O &Location,
                   StringRef Profile, bool ComposeRegions) {
  auto Binding = bindIntrinsics(P, Analysis, Location, Profile, ComposeRegions);
  if (str(obj(Binding), "kind") != "UNSUPPORTED")
    return Binding;
  // The pair of the next call has no loaded pointer that is only a value.
  if (auto Values = selectPointerValues(P, Analysis)) {
    if (!Values->Unsupported.empty())
      return O{{"kind", "UNSUPPORTED"}, {"reason", Values->Unsupported}};
    Location = {};
    Binding = bindFlags(Values->Pairing, Values->Analysis, Location, Profile,
                        ComposeRegions);
    restoreLocation(Binding, Location, *Values, P);
    return Binding;
  }
  O Place;
  if (auto Divided = selectDivided(P, Analysis)) {
    auto Checked = bindExpanded(Divided->Pairing, Divided->Analysis, Place,
                                Profile, /*ComposeRegions=*/false);
    if (str(obj(Checked), "kind") == "UNSUPPORTED" ||
        (Divided->Object && !stateObject(*Checked.getAsObject(), *Divided)))
      return Binding;
    Location = std::move(Place);
    return Checked;
  }
  auto Expanded = expandPointerFlags(P, Analysis);
  if (!Expanded || !Expanded->Unsupported.empty())
    return Binding;
  auto Checked = bindExpanded(Expanded->Pairing, Expanded->Analysis, Place,
                              Profile, /*ComposeRegions=*/false);
  if (str(obj(Checked), "kind") == "UNSUPPORTED")
    return Binding;
  restoreLocation(Checked, Place, *Expanded, P);
  Location = std::move(Place);
  return Checked;
}

static V bindPointers(const Pair &P, const O &Analysis, O &Location,
                      StringRef Profile, bool ComposeRegions) {
  auto Expanded = expandShortPointers(P, Analysis);
  if (!Expanded)
    return bindFlags(P, Analysis, Location, Profile, ComposeRegions);
  auto Binding = bindFlags(Expanded->Pairing, Expanded->Analysis, Location,
                           Profile, /*ComposeRegions=*/false);
  restoreLocation(Binding, Location, *Expanded, P);
  return Binding;
}

// Are the two functions equal if each virtual register has the number of its
// first operand? This test is trusted: bindGMIR uses it to select a claim for
// two equal functions (docs/supported.md).
static bool equalFunctions(const Pair &P) {
  if (field(obj(P.old), "module") != field(obj(P.now), "module"))
    return false;
  O Sides[2];
  for (unsigned Side : {0u, 1u}) {
    const auto &Facts = object(obj(Side ? P.now : P.old), "facts");
    std::map<int64_t, unsigned> Number;
    A Rows, Registers;
    std::map<int64_t, const O *> Info;
    for (const auto &Item : array(Facts, "vregs"))
      Info.emplace(num(obj(Item), "vreg"), &obj(Item));
    for (const auto &Item : array(Facts, "mi")) {
      O MI = obj(Item);
      for (auto &Arg : *MI.getArray("operands")) {
        auto &Op = *Arg.getAsObject();
        auto Reg = Op.getInteger("vreg");
        if (!Reg)
          continue;
        auto [It, Fresh] = Number.try_emplace(*Reg, Number.size());
        Op["vreg"] = It->second;
        auto Known = Info.find(*Reg);
        if (Known == Info.end())
          return false;
        if (Fresh)
          Registers.push_back(A{field(*Known->second, "llt"),
                                field(*Known->second, "bank"),
                                field(*Known->second, "class")});
      }
      Rows.push_back(std::move(MI));
    }
    Sides[Side] = Facts;
    Sides[Side]["mi"] = std::move(Rows);
    Sides[Side]["vregs"] = std::move(Registers);
    Sides[Side].erase("properties");
  }
  return Sides[0] == Sides[1];
}

static bool isBound(const V &Binding) {
  auto Kind = str(obj(Binding), "kind");
  return Kind != "UNSUPPORTED" && Kind != "UNKNOWN" && Kind != "NO_GMIR_CHANGE";
}

// A proof must hold for the most behaviors of the new side and the fewest of
// the old side, and a counterexample for the opposite. If the readings of an
// undefined value differ, the binding has the program pair of the proof, and
// the pair of the counterexample in the key "refutation". "conclusions" names
// the answers that the binding can give.
V bindGMIR(const Pair &P, const O &Analysis, O &Location, StringRef Profile,
           bool ComposeRegions) {
  UndefinedReading Readings[2];
  auto Bind = [&](bool EveryOld, bool EveryNew, O &Place) -> V {
    UndefinedReading Again[2];
    auto Split = splitUndefined(P, Analysis, {EveryOld, EveryNew}, Again);
    if (!EveryOld && !EveryNew)
      for (unsigned Side : {0u, 1u})
        Readings[Side] = Again[Side];
    if (!Split)
      return bindPointers(P, Analysis, Place, Profile, ComposeRegions);
    if (!Split->Unsupported.empty()) {
      Place = std::move(Split->Location);
      return O{{"kind", "UNSUPPORTED"}, {"reason", Split->Unsupported}};
    }
    auto Binding = bindFlags(Split->Pairing, Split->Analysis, Place, Profile,
                             ComposeRegions);
    restoreLocation(Binding, Place, *Split, P);
    return Binding;
  };
  auto Locate = [&](bool New, unsigned Row) {
    const auto &MI =
        obj(array(object(obj(New ? P.now : P.old), "facts"), "mi")[Row]);
    Location = O{{"side", New ? "new" : "old"},
                 {"mi", Row},
                 {"block", "bb." + std::to_string(num(MI, "bb"))},
                 {"opcode", str(MI, "mnemonic")},
                 {"instruction", O(MI)}};
  };
  auto Binding = Bind(false, false, Location);
  if (!isBound(Binding))
    return Binding;
  // bindRegisterBytes counts the uses of each byte.
  if (const auto *Dag = obj(Binding).getObject("dag"))
    if (Dag->getString("model") == "registerBytes")
      return Binding;
  for (bool New : {false, true})
    if (auto Shared =
            sharedUndefined(object(obj(New ? P.now : P.old), "facts"))) {
      Locate(New, Shared->first);
      return O{{"kind", "UNSUPPORTED"},
               {"reason", str(object(Location, "instruction"), "mnemonic") +
                              ": " + Shared->second}};
    }
  auto Differs = [](const UndefinedReading &R) { return R.Every || R.Trap; };
  if (!Differs(Readings[0]) && !Differs(Readings[1]))
    return Binding;
  bool New = !Differs(Readings[0]);
  auto Reason = (New ? "new " : "old ") + Readings[New].Reason;
  auto Kind = str(obj(Binding), "kind");
  if (Kind != "Choice" && Kind != "Memory") {
    Locate(New, Readings[New].Row);
    return O{{"kind", "UNSUPPORTED"}, {"reason", Readings[New].Reason}};
  }
  auto Finish = [&](V Result, StringRef Conclusions) {
    auto &B = *Result.getAsObject();
    B["undefinedUses"] = Reason;
    B["conclusions"] = Conclusions.str();
    // The programs of a proof and of a counterexample are different, so a
    // region has no claim of its own.
    B["regions"] = A{};
    return Result;
  };
  // Each reading gives two equal functions the same behaviors.
  if (equalFunctions(P))
    return Finish(std::move(Binding), "equal");
  // Undefined behavior on the new side has no proof, and on the old side no
  // counterexample.
  std::optional<V> Pairs[2];
  for (bool Refute : {false, true}) {
    if (Readings[!Refute].Trap)
      continue;
    O Place;
    auto Found = Readings[!Refute].Every
                     ? Bind(/*EveryOld=*/Refute, /*EveryNew=*/!Refute, Place)
                     : Binding;
    if (isBound(Found) && str(obj(Found), "kind") == Kind)
      Pairs[Refute] = std::move(Found);
  }
  if (Pairs[0] && Pairs[1]) {
    auto Result = Finish(std::move(*Pairs[0]), "both");
    (*Result.getAsObject())["refutation"] =
        Finish(std::move(*Pairs[1]), "refutation");
    return Result;
  }
  if (Pairs[0])
    return Finish(std::move(*Pairs[0]), "proof");
  if (Pairs[1])
    return Finish(std::move(*Pairs[1]), "refutation");
  Locate(New, Readings[New].Row);
  return O{{"kind", "UNKNOWN"}, {"reason", undefinedReason(Reason)}};
}

std::string undefinedReason(StringRef Uses) {
  return ("no proof and no counterexample that is right in each LLVM reading "
          "of an undefined value: " +
          Uses)
      .str();
}

bool selectsSource(const O &Binding) {
  return Binding.getString("frexp") == "source-specialization" ||
         Binding.get("sourceNumberChoices") || Binding.get("freeOrder") ||
         Binding.get("openRanges") || Binding.get("approximate");
}

bool needsReverseBinding(const O &Binding) {
  // The proof of a removed load needs the rewrite of the other operations. The
  // binding of an added load does not have it.
  if (Binding.get("separateReads") &&
      !obj(array(Binding, "effects")[0]).get("loads"))
    return true;
  // The programs of the two directions are different.
  if (Binding.get("undefinedUses"))
    return true;
  auto Choices = Binding.getString("fixChoices");
  return Binding.getString("fixExtensions") == "paired" ||
         Choices == "paired" || Choices == "freeze";
}

void reverseEffects(O &Binding) {
  auto &Effects = *Binding.getArray("effects");
  std::swap(Effects[0], Effects[1]);
  if (auto *Object = Binding.getObject("object"))
    for (const char *Key : {"inbounds", "kept", "needs"}) {
      auto &Sums = *Object->getArray(Key);
      std::swap(Sums[0], Sums[1]);
    }
  if (auto *Cuts = Binding.getArray("cuts"))
    std::swap((*Cuts)[0], (*Cuts)[1]);
  if (const auto *Dag = Binding.getObject("dag")) {
    A Roots;
    for (const auto &Pair : array(*Dag, "outputs"))
      Roots.push_back(A{arr(Pair)[1], arr(Pair)[0]});
    auto Swapped =
        Canonical{array(*Dag, "nodes")}.dag(array(*Dag, "inputs"), Roots);
    Binding["dag"] = std::move(Swapped);
  }
}
} // namespace mir
