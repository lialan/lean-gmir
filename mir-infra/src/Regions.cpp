#include "Graph.h"
#include "llvm/ADT/BitVector.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/IntEqClasses.h"
#include "llvm/ADT/bit.h"
#include "llvm/CodeGen/MachineMemOperand.h"
#include "llvm/CodeGen/MachineOperand.h"
#include "llvm/CodeGen/TargetOpcodes.h"
#include "llvm/Support/Alignment.h"
#include "llvm/Support/MathExtras.h"
namespace mir {
// An opaque target pseudo can keep values live through implicit reads.
// Only anchor identical events with fully resolved virtual inputs. Their
// unmodeled effects and relative order remain obligations on both sides.
static bool isImplicitConsumer(const Graph &G, unsigned I) {
  const auto &MI = G.mi(I);
  const auto &N = G.nodes[I];
  if (!N.event || N.inputs.empty() || MI.getString("domain") != "target" ||
      G.facts.getString("format") == "MachineSnapshot/v1" ||
      !flag(MI, "pseudo") || !flag(MI, "sideEffects") || flag(MI, "call") ||
      flag(MI, "load") || flag(MI, "store") || flag(MI, "terminator") ||
      flag(MI, "branch") || flag(MI, "return") || flag(MI, "barrier") ||
      flag(MI, "debug") || flag(MI, "bundlePred") || flag(MI, "bundleSucc") ||
      flag(MI, "convergent") || flag(MI, "mayRaiseFPException") ||
      num(MI, "flags") || num(MI, "mmoCount"))
    return false;
  unsigned Reads = 0;
  for (const auto &Arg : array(MI, "operands")) {
    const auto &Op = obj(Arg);
    if (Op.get("imm") && !Op.get("def") && !num(Op, "targetFlags"))
      continue;
    if (!Op.get("vreg") || flag(Op, "def") || !flag(Op, "readsReg") ||
        !flag(Op, "implicit") || flag(Op, "debug") || flag(Op, "undef") ||
        flag(Op, "internal") || flag(Op, "earlyClobber") || num(Op, "sub") ||
        Op.get("tiedTo"))
      return false;
    ++Reads;
  }
  return Reads == N.inputs.size();
}

// Only pair complete, ordered assembly events. Legacy snapshots omit the
// template. Asm-goto also needs a relation between its outgoing edges.
static bool isInlineAsm(const Graph &G, unsigned I) {
  const auto &MI = G.mi(I);
  if ((G.facts.getString("format") != "MachineSnapshot/v8" &&
       G.facts.getString("format") != "MachineSnapshot/v9") ||
      num(MI, "opcode") != TargetOpcode::INLINEASM ||
      G.nodes[I].op != "INLINEASM" || flag(MI, "bundlePred") ||
      flag(MI, "bundleSucc") || flag(MI, "terminator") || flag(MI, "call") ||
      flag(MI, "branch") || num(MI, "mmoCount"))
    return false;
  unsigned Reads = 0;
  for (const auto &Arg : array(MI, "operands")) {
    const auto &Op = obj(Arg);
    if (Op.get("detail") || Op.get("preserved") || Op.get("liveOut"))
      return false;
    if (!Op.get("def"))
      continue;
    if (flag(Op, "undef") || flag(Op, "internal") || flag(Op, "debug"))
      return false;
    if (flag(Op, "readsReg")) {
      if (!Op.get("vreg"))
        return false;
      ++Reads;
    }
  }
  return Reads == G.nodes[I].inputs.size();
}

// Observations are consumer anchors only. They never acquire a common value
// number, and both effects or choices still need separate evidence.
static bool isObservation(const Graph &G, unsigned I) {
  const auto &N = G.nodes[I];
  const auto &MI = G.mi(I);
  if (N.op == "S_ENDPGM" && !N.uncertain && flag(MI, "return") &&
      flag(MI, "terminator") && flag(MI, "barrier") && !num(MI, "mmoCount"))
    return true;
  bool Store = N.op == "G_STORE" && num(MI, "opcode") == TargetOpcode::G_STORE;
  bool Load =
      (N.op == "G_LOAD" && num(MI, "opcode") == TargetOpcode::G_LOAD) ||
      (N.op == "G_ZEXTLOAD" && num(MI, "opcode") == TargetOpcode::G_ZEXTLOAD) ||
      (N.op == "G_SEXTLOAD" && num(MI, "opcode") == TargetOpcode::G_SEXTLOAD);
  bool Return = N.op == "S_SETPC_B64_return";
  if ((!Store && !Load && !Return) ||
      str(G.facts, "format") == "MachineSnapshot/v1" ||
      flag(MI, "bundlePred") || flag(MI, "bundleSucc") || flag(MI, "debug") ||
      flag(MI, "load") != Load || flag(MI, "call") || flag(MI, "sideEffects") ||
      flag(MI, "branch") || flag(MI, "convergent") || flag(MI, "phi") ||
      flag(MI, "mayRaiseFPException") || num(MI, "flags"))
    return false;
  const auto &Args = array(MI, "operands");
  if (Args.empty() || flag(MI, "store") != Store ||
      flag(MI, "return") != Return || flag(MI, "terminator") != Return ||
      flag(MI, "barrier") != Return ||
      num(MI, "mmoCount") != unsigned(!Return) ||
      array(MI, "memory").size() != unsigned(!Return))
    return false;
  for (unsigned K = 0; K < Args.size(); ++K) {
    const auto &Op = obj(Args[K]);
    bool Address = Return && !K;
    bool Def = Load && !K;
    if (!Op.get("def") || flag(Op, "def") != Def || flag(Op, "debug") ||
        flag(Op, "internal") || flag(Op, "earlyClobber") || num(Op, "sub") ||
        Op.get("tiedTo") || flag(Op, "implicit") != (Return && K) ||
        flag(Op, "undef") != Address ||
        flag(Op, "readsReg") == (Address || Def) ||
        bool(Op.get("vreg")) == Return || bool(Op.get("phys")) != Return)
      return false;
  }
  if (Return)
    return StringRef(str(obj(Args.front()), "phys")).starts_with("SGPR") &&
           array(obj(Args.front()), "units").size() == 2;
  const auto &Mem = obj(array(MI, "memory").front());
  unsigned Flags = num(Mem, "flags");
  if (Load)
    Flags &= ~(MachineMemOperand::MODereferenceable |
               MachineMemOperand::MOInvariant);
  return Args.size() == 2 && N.inputs.size() == (Load ? 1u : 2u) &&
         Flags ==
             (Load ? MachineMemOperand::MOLoad : MachineMemOperand::MOStore) &&
         !num(Mem, "success") && !num(Mem, "failure") && flag(Mem, "precise") &&
         Mem.getString("llt") && Mem.getBoolean("scalable") == false;
}

// A legalizer can repack values over the same bytes. Match the access
// footprint and pointer type, leaving both value types and register
// constraints as obligations. Exit operand types must still agree.
static bool matchesObservation(const Graph &G, unsigned I, const Graph &H,
                               unsigned J) {
  if (G.nodes[I].op != H.nodes[J].op || !isObservation(G, I) ||
      !isObservation(H, J))
    return false;
  auto Key = [](const Graph &Side, unsigned Index) -> V {
    O MI = Side.mi(Index);
    MI.erase("i");
    MI.erase("pos");
    bool Access = num(MI, "mmoCount");
    if (Access)
      MI.getArray("memory")->front().getAsObject()->erase("llt");
    for (auto &Arg : *MI.getArray("operands")) {
      auto &Op = *Arg.getAsObject();
      if (!Op.get("vreg"))
        continue;
      const V &Type = arr(Side.RegisterAttrs.at(num(Op, "vreg"))).front();
      if (Type == nullptr)
        return nullptr;
      Op.erase("vreg");
      if (!Access || num(Op, "operand") != 0)
        Op["llt"] = Type;
    }
    return MI;
  };
  V Left = Key(G, I);
  return Left != nullptr && Left == Key(H, J);
}

// LLVM excludes debug reads from usesNoDbg. Keep the location in the
// snapshot and account for the marker separately from executable effects.
static bool isDebugValue(const Graph &G, unsigned I) {
  const auto &N = G.nodes[I];
  const auto &MI = G.mi(I);
  if (N.op != "DBG_VALUE" || num(MI, "opcode") != TargetOpcode::DBG_VALUE ||
      !flag(MI, "debug") || N.event || !N.inputs.empty() || !N.defs.empty() ||
      flag(MI, "bundlePred") || flag(MI, "bundleSucc") || flag(MI, "phi") ||
      flag(MI, "terminator") || flag(MI, "branch") || flag(MI, "return") ||
      flag(MI, "barrier") || num(MI, "flags") || num(MI, "mmoCount") ||
      !array(MI, "memory").empty())
    return false;
  const auto &Ops = array(MI, "operands");
  if (Ops.size() != 4)
    return false;
  for (unsigned K = 0; K < Ops.size(); ++K) {
    const auto &Op = obj(Ops[K]);
    auto Kind = num(Op, "kind");
    if (Op.get("preserved") || Op.get("liveOut"))
      return false;
    if (Kind == MachineOperand::MO_Register) {
      if (K >= 2 || !flag(Op, "debug") || flag(Op, "def") ||
          flag(Op, "implicit") || Op.get("tiedTo"))
        return false;
    } else if (Op.get("def") ||
               (K >= 2 ? Kind != MachineOperand::MO_Metadata
                       : Kind != MachineOperand::MO_Immediate &&
                             Kind != MachineOperand::MO_CImmediate &&
                             Kind != MachineOperand::MO_FPImmediate))
      return false;
  }
  return true;
}

// Legalization can change the type of the branch condition. Anchor the
// observation only when the routes and all other operand details agree.
// The port still requires a proof about both typed predicates.
static bool matchesGuard(const Graph &G, unsigned I, const Graph &H,
                         unsigned J) {
  auto Branch = [](const Graph &Side, unsigned Index) -> V {
    const auto &N = Side.nodes[Index];
    const auto &MI = Side.mi(Index);
    if (N.uncertain || num(MI, "opcode") != TargetOpcode::G_BRCOND ||
        !flag(MI, "branch") || !flag(MI, "terminator") ||
        N.inputs.size() != 1 || N.inputs.front().operand != 0)
      return nullptr;
    const auto &Ops = array(MI, "operands");
    if (Ops.size() != 2 || !obj(Ops[1]).get("block"))
      return nullptr;
    const auto &Cond = obj(Ops[0]);
    if (!Cond.get("vreg") || flag(Cond, "implicit") || num(Cond, "sub") ||
        Cond.get("tiedTo"))
      return nullptr;
    O Key = MI;
    Key.erase("i");
    Key.erase("pos");
    Key.getArray("operands")->front().getAsObject()->erase("vreg");
    return Key;
  };
  V Left = Branch(G, I);
  return Left != nullptr && Left == Branch(H, J);
}

// A pair of explicit exits can reverse the polarity of the condition.
// Preserve both destinations and demand the complementary predicate, even
// when both branches happen to read the same aligned value.
static bool reversedExits(const Graph &G, const Ids &Left, const Graph &H,
                          const Ids &Right) {
  if (Left.size() != 2 || Right.size() != 2)
    return false;
  auto Routes = [](const Graph &Side, const Ids &Terms) -> V {
    const auto &Cond = Side.nodes[Terms[0]];
    const auto &Jump = Side.nodes[Terms[1]];
    if (Cond.uncertain || Jump.uncertain || Cond.inputs.size() != 1 ||
        !Jump.inputs.empty() ||
        num(Side.mi(Terms[0]), "opcode") != TargetOpcode::G_BRCOND ||
        num(Side.mi(Terms[1]), "opcode") != TargetOpcode::G_BR)
      return nullptr;
    const auto &Test = array(Side.mi(Terms[0]), "operands");
    const auto &Exit = array(Side.mi(Terms[1]), "operands");
    if (Test.size() != 2 || Exit.size() != 1 || !obj(Test[0]).get("vreg") ||
        !obj(Test[1]).get("block") || !obj(Exit[0]).get("block"))
      return nullptr;
    unsigned T = num(obj(Test[1]), "block"), F = num(obj(Exit[0]), "block");
    if (T == F)
      return nullptr;
    return A{T, F};
  };
  V Old = Routes(G, Left), New = Routes(H, Right);
  if (Old == nullptr || New == nullptr || arr(Old)[0] != arr(New)[1] ||
      arr(Old)[1] != arr(New)[0])
    return false;
  for (unsigned K : {0u, 1u}) {
    // Compare the full normalized shapes except for the swapped target.
    V Key = parse(H.nodes[Right[K]].shape);
    auto &Target = Key.getAsObject()->getArray("operands")->back();
    (*Target.getAsObject())["block"] = arr(Old)[K];
    if (bytes(Key) != G.nodes[Left[K]].shape)
      return false;
  }
  return true;
}

// A direct branch may change from a virtual predicate to a read of
// condition flags during selection. Match the destination and the role
// of the single read. The target opcode and immediate operands still
// require a separate interpretation by the consumer.
static bool matchesSelectedBranch(const Graph &G, unsigned I, const Graph &H,
                                  unsigned J) {
  auto IsGeneric = [](const O &MI) {
    unsigned Code = num(MI, "opcode");
    return Code == TargetOpcode::G_BRCOND || Code == TargetOpcode::G_BR;
  };
  if (!((IsGeneric(G.mi(I)) && H.mi(J).getString("domain") == "target") ||
        (IsGeneric(H.mi(J)) && G.mi(I).getString("domain") == "target")))
    return false;
  auto Destination = [](const Graph &Side, unsigned Index) -> const V * {
    const auto &N = Side.nodes[Index];
    const auto &MI = Side.mi(Index);
    if (N.uncertain || !flag(MI, "branch") || !flag(MI, "terminator") ||
        flag(MI, "return") || num(MI, "mmoCount") || num(MI, "flags") ||
        N.inputs.size() > 1 || flag(MI, "barrier") != N.inputs.empty())
      return nullptr;
    const V *Target = nullptr;
    unsigned Reads = 0;
    for (const auto &Arg : array(MI, "operands")) {
      const auto &Op = obj(Arg);
      if (Op.get("def")) {
        if (flag(Op, "def") || !flag(Op, "readsReg") || flag(Op, "debug") ||
            num(Op, "sub") || Op.get("tiedTo") || Op.get("noreg"))
          return nullptr;
        ++Reads;
      } else if (Op.get("block") && !Target)
        Target = Op.get("block");
      else if (!Op.get("imm"))
        return nullptr;
    }
    return Reads == N.inputs.size() ? Target : nullptr;
  };
  const V *Left = Destination(G, I), *Right = Destination(H, J);
  return Left && Right && *Left == *Right &&
         G.nodes[I].inputs.size() == H.nodes[J].inputs.size();
}

// A selected access can absorb an entire address expression. Keep the
// instruction inside the region even when both address modes are identical.
// Its value, effective address and ordering all need independent evidence.
static const O *selectedAccess(const Graph &G, unsigned I) {
  const auto &MI = G.mi(I);
  const auto *Mode = MI.getObject("addressMode");
  if (!Mode ||
      (G.facts.getString("format") != "MachineSnapshot/v7" &&
       G.facts.getString("format") != "MachineSnapshot/v8" &&
       G.facts.getString("format") != "MachineSnapshot/v9") ||
      flag(MI, "debug") || flag(MI, "call") || flag(MI, "sideEffects") ||
      flag(MI, "convergent") || flag(MI, "terminator") || flag(MI, "phi") ||
      flag(MI, "mayRaiseFPException") || num(MI, "flags"))
    return nullptr;
  const auto &Args = array(MI, "operands");
  bool Load = flag(MI, "load");
  for (unsigned K = 0; K < Args.size(); ++K) {
    const auto &Op = obj(Args[K]);
    if (Op.get("imm") && !Op.get("def")) {
      if (num(Op, "targetFlags"))
        return nullptr;
      continue;
    }
    bool Def = Load && K == num(*Mode, "value");
    bool Register = K == num(*Mode, "value") || K == num(*Mode, "base") ||
                    Mode->getInteger("index") == K;
    if ((Register ? !Op.get("vreg") : !Op.get("noreg")) ||
        flag(Op, "def") != Def || flag(Op, "readsReg") == Def ||
        flag(Op, "implicit") || flag(Op, "debug") || flag(Op, "undef") ||
        flag(Op, "internal") || flag(Op, "earlyClobber") || num(Op, "sub") ||
        Op.get("tiedTo"))
      return nullptr;
  }
  if (G.nodes[I].inputs.size() != 1u + !Load + bool(Mode->get("index")))
    return nullptr;
  const auto &Memory = array(MI, "memory");
  if (Memory.size() != num(MI, "mmoCount") || Memory.size() > 1)
    return nullptr;
  if (!Memory.empty()) {
    const auto &Mem = obj(Memory.front());
    if (num(Mem, "flags") !=
            (Load ? MachineMemOperand::MOLoad : MachineMemOperand::MOStore) ||
        num(Mem, "success") || num(Mem, "failure") || !flag(Mem, "precise") ||
        Mem.getBoolean("scalable") != false ||
        Mem.getString("bytes") != std::to_string(num(*Mode, "bytes")))
      return nullptr;
  }
  return Mode;
}

static bool matchesSelectedAccess(const Graph &G, unsigned I, const Graph &H,
                                  unsigned J) {
  const auto *Left = selectedAccess(G, I);
  if (!Left)
    return false;
  const auto *Right = selectedAccess(H, J);
  return Right && num(*Left, "bytes") == num(*Right, "bytes") &&
         flag(G.mi(I), "load") == flag(H.mi(J), "load") &&
         field(G.mi(I), "memory") == field(H.mi(J), "memory");
}

static O describeAccess(const Graph &Side, unsigned Index) {
  const auto &MI = Side.mi(Index);
  const auto &Args = array(MI, "operands");
  if (const auto *Mode = selectedAccess(Side, Index)) {
    const auto &Memory = array(MI, "memory");
    auto Attrs = [&](StringRef Role) -> const V & {
      return Side.RegisterAttrs.at(num(obj(Args[num(*Mode, Role)]), "vreg"));
    };
    O Access{{"mi", Index},
             {"opcode", Side.nodes[Index].op},
             {"load", flag(MI, "load")},
             {"memory", Memory.empty() ? V(nullptr) : Memory.front()},
             {"addressMode", O(*Mode)},
             {"operands", A(Args)},
             {"value", Attrs("value")},
             {"address", Attrs("base")}};
    if (Mode->get("index"))
      Access["index"] = Attrs("index");
    return Access;
  }
  return O{{"mi", Index},
           {"opcode", Side.nodes[Index].op},
           {"memory", array(MI, "memory").front()},
           {"value", Side.RegisterAttrs.at(num(obj(Args[0]), "vreg"))},
           {"address", Side.RegisterAttrs.at(num(obj(Args[1]), "vreg"))}};
}

// MMO offsets describe provenance. Check the actual address calculation
// separately, including the base result slot and the signed displacement.
static bool hasDisplacement(const Graph &G, const Read &Base, const Read &Ptr,
                            uint64_t Offset) {
  const auto &Add = G.nodes[Ptr.def];
  if (Ptr.slot || num(G.mi(Ptr.def), "opcode") != TargetOpcode::G_PTR_ADD ||
      Add.uncertain || Add.inputs.size() != 2 ||
      Add.inputs[0].def != Base.def || Add.inputs[0].slot != Base.slot ||
      Add.inputs[0].operand != 1 || Add.inputs[1].operand != 2 ||
      Add.inputs[1].slot)
    return false;
  unsigned Def = Add.inputs[1].def;
  const auto &Args = array(G.mi(Def), "operands");
  if (num(G.mi(Def), "opcode") != TargetOpcode::G_CONSTANT ||
      G.nodes[Def].uncertain || Args.size() != 2)
    return false;
  const auto &Imm = obj(Args[1]);
  auto Bits = Imm.getString("bits");
  uint64_t Value;
  return Bits && !Bits->getAsInteger(16, Value) && Value == Offset &&
         llvm::bit_width(Value) < num(Imm, "width");
}

static const O *getAccess(const Graph &G, unsigned I) {
  if (!num(G.mi(I), "mmoCount") || !isObservation(G, I))
    return nullptr;
  return &obj(array(G.mi(I), "memory").front());
}

static const V &getPointerType(const Graph &Side, unsigned Index) {
  const auto &Arg = obj(array(Side.mi(Index), "operands")[1]);
  return arr(Side.RegisterAttrs.at(num(Arg, "vreg"))).front();
}

// Widening a read or converting its pointer needs a relation on the two
// address calculations and the entire accessed ranges. Keep both loads
// inside the region. In particular, dereferenceable on the original MMO
// does not by itself authorize reading any extra bytes.
static bool matchesChangedLoad(const Graph &G, unsigned I, const Graph &H,
                               unsigned J) {
  if (G.nodes[I].op != H.nodes[J].op || !flag(G.mi(I), "load"))
    return false;
  const O *Left = getAccess(G, I), *Right = getAccess(H, J);
  if (!Left || !Right)
    return false;
  const auto &Old = getPointerType(G, I), &New = getPointerType(H, J);
  if (Old == nullptr || New == nullptr ||
      (Old == New && field(*Left, "bytes") == field(*Right, "bytes")))
    return false;
  O Expected = *Left;
  Expected["bytes"] = field(*Right, "bytes");
  Expected["llt"] = field(*Right, "llt");
  return Expected == *Right;
}

// Consume a complete, contiguous partition of a single ordinary access.
// Do not skip intervening events or use equal byte counts as a value proof.
static unsigned matchSplit(const Graph &G, unsigned I, const Graph &H,
                           ArrayRef<unsigned> Parts) {
  const O *Wide = getAccess(G, I);
  if (!Wide || Parts.size() < 2)
    return 0;
  uint64_t Size, Alignment;
  int64_t Start;
  if (StringRef(str(*Wide, "bytes")).getAsInteger(10, Size) ||
      StringRef(str(*Wide, "align")).getAsInteger(10, Alignment) ||
      StringRef(str(*Wide, "offset")).getAsInteger(10, Start) ||
      !isPowerOf2_64(Alignment) || Size > INT64_MAX ||
      Start > INT64_MAX - int64_t(Size))
    return 0;
  const V &Type = getPointerType(G, I);
  uint64_t Offset = 0;
  for (unsigned K = 0; K < Parts.size(); ++K) {
    unsigned J = Parts[K];
    const O *Piece = getAccess(H, J);
    uint64_t Width;
    // A split load may extend individual pieces differently. Each
    // descriptor retains the opcode and the full register result type.
    if (!Piece || flag(G.mi(I), "load") != flag(H.mi(J), "load") ||
        Type == nullptr || getPointerType(H, J) != Type ||
        StringRef(str(*Piece, "bytes")).getAsInteger(10, Width) || !Width ||
        Width >= Size || Width > Size - Offset)
      return 0;
    O Expected = *Wide;
    Expected["bytes"] = std::to_string(Width);
    Expected["offset"] = std::to_string(Start + int64_t(Offset));
    Expected["align"] =
        std::to_string(commonAlignment(Align(Alignment), Offset).value());
    Expected["llt"] = field(*Piece, "llt");
    if (Expected != *Piece ||
        (K && !hasDisplacement(H, H.nodes[Parts.front()].inputs.back(),
                               H.nodes[J].inputs.back(), Offset)))
      return 0;
    Offset += Width;
    if (Offset == Size)
      return K + 1;
  }
  return 0;
}

// For a changed source type, use the physical destination as the anchor.
// Exclude overlapping writes and register masks in the same block. A unit
// identifies overlap. The value relation still needs a separate check.
static std::map<std::pair<unsigned, std::string>, unsigned>
findUniqueWritebacks(const Graph &G) {
  DenseMap<std::pair<unsigned, unsigned>, unsigned> Writes;
  DenseSet<unsigned> Clobbered;
  for (unsigned I = 0; I < G.nodes.size(); ++I) {
    unsigned Block = G.nodes[I].bb;
    for (const auto &Arg : array(G.mi(I), "operands")) {
      const auto &Op = obj(Arg);
      if (Op.get("preserved"))
        Clobbered.insert(Block);
      if (Op.get("phys") && flag(Op, "def"))
        for (const auto &Unit : array(Op, "units"))
          ++Writes[{Block, integer(Unit)}];
    }
  }
  std::map<std::pair<unsigned, std::string>, unsigned> Result;
  for (unsigned I = 0; I < G.nodes.size(); ++I) {
    const auto &N = G.nodes[I];
    const auto &MI = G.mi(I);
    const auto &Args = array(MI, "operands");
    if (num(MI, "opcode") != TargetOpcode::COPY || N.op != "COPY" ||
        N.uncertain || Clobbered.count(N.bb) || Args.size() != 2 ||
        N.inputs.size() != 1 || N.inputs.front().operand != 1)
      continue;
    const auto &Dst = obj(Args[0]), &Src = obj(Args[1]);
    if (!Dst.get("phys") || !flag(Dst, "def") || flag(Dst, "implicit") ||
        flag(Dst, "readsReg") || num(Dst, "sub") || Dst.get("tiedTo") ||
        !Src.get("vreg") || flag(Src, "def") || flag(Src, "implicit") ||
        num(Src, "sub") || Src.get("tiedTo") || array(Dst, "units").empty() ||
        !llvm::all_of(array(Dst, "units"), [&](const V &Unit) {
          return Writes.lookup({N.bb, integer(Unit)}) == 1;
        }))
      continue;
    O Key = MI;
    Key.erase("i");
    Key.erase("pos");
    (*Key.getArray("operands"))[1].getAsObject()->erase("vreg");
    Result.emplace(std::make_pair(N.bb, bytes(std::move(Key))), I);
  }
  return Result;
}

Context observationPairs(const Graph &G, const Graph &H,
                         std::vector<AccessGroup> *Groups) {
  auto Events = [](const Graph &Side) {
    // Branches observe the ordered terminators. Splitting a preceding
    // load preserves the route but still needs separate effect checks.
    std::map<std::pair<unsigned, bool>, Ids> Blocks;
    for (unsigned I = 0; I < Side.nodes.size(); ++I) {
      bool Term = flag(Side.mi(I), "terminator");
      if (Side.nodes[I].event || Term)
        Blocks[{Side.nodes[I].bb, false}].push_back(I);
      if (Term)
        Blocks[{Side.nodes[I].bb, true}].push_back(I);
    }
    return Blocks;
  };
  const bool SameBlocks = field(G.facts, "blocks") == field(H.facts, "blocks");
  auto Right = Events(H);
  Context Result;
  if (SameBlocks) {
    auto Destinations = findUniqueWritebacks(H);
    for (const auto &[Key, I] : findUniqueWritebacks(G)) {
      auto It = Destinations.find(Key);
      if (It != Destinations.end() &&
          G.nodes[I].shape != H.nodes[It->second].shape)
        Result.emplace(I, It->second);
    }
  }
  for (const auto &[Key, Left] : Events(G)) {
    bool Terminators = Key.second;
    const auto &Other = Right[Key];
    if (Terminators && SameBlocks && reversedExits(G, Left, H, Other)) {
      Result.emplace(Left[0], Other[0]);
      Result.emplace(Left[1], Other[1]);
      continue;
    }
    ArrayRef<unsigned> L = Left, R = Other;
    Context Matched;
    std::vector<AccessGroup> Accesses;
    while (!L.empty() && !R.empty()) {
      unsigned I = L.front(), J = R.front();
      if (!Terminators && matchesSelectedAccess(G, I, H, J)) {
        Accesses.push_back({{I}, {J}});
        L = L.drop_front();
        R = R.drop_front();
        continue;
      }
      if (G.nodes[I].shape != H.nodes[J].shape &&
          !(!Terminators && matchesObservation(G, I, H, J)) &&
          !(Terminators && SameBlocks &&
            (matchesGuard(G, I, H, J) || matchesSelectedBranch(G, I, H, J)))) {
        if (Terminators)
          break;
        unsigned NewCount = matchSplit(G, I, H, R);
        unsigned OldCount = NewCount ? 1 : matchSplit(H, J, G, L);
        if (!OldCount) {
          if (!matchesChangedLoad(G, I, H, J))
            break;
          OldCount = 1;
        }
        if (!NewCount)
          NewCount = 1;
        Accesses.push_back(
            {L.take_front(OldCount).vec(), R.take_front(NewCount).vec()});
        L = L.drop_front(OldCount);
        R = R.drop_front(NewCount);
        continue;
      }
      L = L.drop_front();
      R = R.drop_front();
      if (!Terminators && G.nodes[I].shape == H.nodes[J].shape &&
          ((isImplicitConsumer(G, I) && isImplicitConsumer(H, J)) ||
           (isInlineAsm(G, I) && isInlineAsm(H, J)))) {
        Matched.emplace(I, J);
        continue;
      }
      bool Anchor = Terminators
                        ? flag(G.mi(I), "branch") && !G.nodes[I].uncertain &&
                              !H.nodes[J].uncertain
                        : isObservation(G, I) && isObservation(H, J);
      if (Terminators && SameBlocks && matchesSelectedBranch(G, I, H, J)) {
        Matched.emplace(I, J);
        continue;
      }
      if (Anchor && G.nodes[I].inputs.size() == H.nodes[J].inputs.size() &&
          std::equal(
              G.nodes[I].inputs.begin(), G.nodes[I].inputs.end(),
              H.nodes[J].inputs.begin(), [](const Read &A, const Read &B) {
                return A.operand == B.operand && A.location == B.location;
              }))
        Matched.emplace(I, J);
    }
    if (!L.empty() || !R.empty())
      continue;
    Result.insert(Matched.begin(), Matched.end());
    if (Groups)
      llvm::append_range(*Groups, std::move(Accesses));
  }
  return Result;
}

// Result indices must agree with LLVM definition ordinals. Physical writes
// and partial definitions need a state interface of their own.
static bool canCut(const Graph &G, unsigned I) {
  const auto &N = G.nodes[I];
  if (N.results.empty() || N.phi || N.constant || N.uncertain || N.event)
    return false;
  for (const auto &Arg : array(G.mi(I), "operands")) {
    const auto &Op = obj(Arg);
    if (Op.get("def") && flag(Op, "def") &&
        (!Op.get("vreg") || num(Op, "sub") || flag(Op, "implicit") ||
         Op.get("tiedTo")))
      return false;
  }
  return true;
}

bool canAlign(const Graph &G, const Graph &H, unsigned Budget) {
  if (!flag(G.facts, "ssa") || !flag(H.facts, "ssa") ||
      searchWork(G, H) > Budget)
    return false;
  for (const auto *Key : {"triple", "features", "layout", "cpu"})
    if (field(G.facts, Key) != field(H.facts, Key))
      return false;
  return true;
}

// Even aligned values need an explicit relation when their consumer
// changes the predicate or the representation of a physical write.
bool requiresPort(const Graph &G, unsigned I, const Graph &H, unsigned J) {
  return (flag(G.mi(I), "branch") || G.nodes[I].op == "COPY") &&
         G.nodes[I].shape != H.nodes[J].shape;
}

Plan demands(const Graph &g, const Graph &h, Context pairs, const A &joints,
             unsigned Budget) {
  if (!pairs.empty() || !joints.empty()) {
    require(flag(g.facts, "ssa") && flag(h.facts, "ssa"), "non SSA context");
    for (auto key : {"triple", "features", "layout", "cpu"})
      require(field(g.facts, key) == field(h.facts, key),
              "incompatible subtarget");
  }
  Plan p{std::move(pairs), {}, A(joints), {}};
  const auto Observations =
      canAlign(g, h, Budget) ? observationPairs(g, h, &p.Groups) : Context();
  std::set<unsigned> taken;
  std::map<unsigned, unsigned> Reversed;
  for (auto [i, j] : p.pairs) {
    require(i < g.nodes.size() && j < h.nodes.size() && taken.insert(j).second,
            "bad correspondence");
    auto &a = g.nodes[i], &b = h.nodes[j];
    require(a.inputs.size() == b.inputs.size() &&
                ((a.shape == b.shape && !a.uncertain && !b.uncertain) ||
                 (Observations.count(i) && Observations.at(i) == j)),
            "context shape");
    bool Demand = requiresPort(g, i, h, j);
    bool ChangedBranch = Demand && flag(g.mi(i), "branch");
    bool Selected = ChangedBranch && a.op != b.op;
    if (ChangedBranch && !Selected) {
      const auto &Dest = obj(array(g.mi(i), "operands").back());
      const auto &Mate = obj(array(h.mi(j), "operands").back());
      if (num(Dest, "block") != num(Mate, "block"))
        ++Reversed[a.bb];
    }
    for (unsigned k = 0; k < a.inputs.size(); k++) {
      auto &x = a.inputs[k], &y = b.inputs[k];
      if (a.phi) {
        const auto &Left = array(g.mi(i), "operands");
        const auto &Right = array(h.mi(j), "operands");
        require(num(obj(Left[x.operand + 1]), "block") ==
                    num(obj(Right[y.operand + 1]), "block"),
                "PHI predecessor");
      } else if (!Selected) {
        require(x.operand == y.operand && x.location == y.location,
                "context read");
      }
      if (auto It = p.pairs.find(x.def); !Demand && It != p.pairs.end() &&
                                         It->second == y.def &&
                                         x.slot == y.slot)
        continue;
      p.ports.push_back({x, y, i, j});
    }
  }
  for (const auto &Entry : Reversed)
    require(Entry.second == 2, "incomplete branch reversal");
  std::set<unsigned> lhs, rhs;
  for (auto &v : joints) {
    auto &a = arr(v);
    require(a.size() == 2, "joint pair");
    auto i = integer(a[0]), j = integer(a[1]);
    require(i < g.nodes.size() && j < h.nodes.size() && lhs.insert(i).second &&
                rhs.insert(j).second && !p.pairs.count(i) && !taken.count(j),
            "conflicting joint");
    auto &x = g.nodes[i], &y = h.nodes[j];
    require(canCut(g, i) && canCut(h, j) && x.results == y.results,
            "invalid joint interface");
    for (unsigned Slot = 0; Slot < x.results.size(); ++Slot)
      p.ports.push_back(
          {{0, i, Slot, ""}, {0, j, Slot, ""}, UINT32_MAX, UINT32_MAX});
  }
  return p;
}
static A list(const Ids &ids) {
  A a;
  for (unsigned x : ids)
    a.push_back(x);
  return a;
}
struct Component {
  Ids old, now, ports;
};
using Edges = std::vector<std::pair<unsigned, unsigned>>;

// Each side can be acyclic while the two proposed sets of assumptions
// form a cycle together. Check the union after grouping shared producers.
static void checkJointOrder(const Ids &Root, const Edges &Interfaces) {
  struct Region {
    unsigned Pending = 0;
    Ids Users;
  };
  std::map<unsigned, Region> Regions;
  for (auto [Producer, User] : Interfaces) {
    Regions[Root[Producer]].Users.push_back(Root[User]);
    ++Regions[Root[User]].Pending;
  }
  Ids Ready;
  for (const auto &[ID, R] : Regions)
    if (!R.Pending)
      Ready.push_back(ID);
  for (unsigned I = 0; I < Ready.size(); ++I)
    for (unsigned User : Regions.at(Ready[I]).Users)
      if (!--Regions.at(User).Pending)
        Ready.push_back(User);
  require(Ready.size() == Regions.size(), "cyclic joint dependencies");
}
static A groups(unsigned n, unsigned m, const Edges &edges,
                const Edges &Interfaces, const BitVector &live, bool audit) {
  const unsigned total = live.size();
  Ids root(total, UINT32_MAX);
  if (audit) {
    std::vector<Ids> adjacency(total);
    for (auto [a, b] : edges) {
      adjacency[a].push_back(b);
      adjacency[b].push_back(a);
    }
    for (unsigned i : live.set_bits()) {
      if (root[i] != UINT32_MAX)
        continue;
      root[i] = i;
      Ids work{i};
      while (!work.empty()) {
        auto u = work.back();
        work.pop_back();
        for (auto v : adjacency[u])
          if (root[v] == UINT32_MAX) {
            root[v] = i;
            work.push_back(v);
          }
      }
    }
  } else {
    IntEqClasses uf(total);
    for (auto [a, b] : edges)
      uf.join(a, b);
    uf.compress();
    for (unsigned i : live.set_bits())
      root[i] = uf[i];
  }
  checkJointOrder(root, Interfaces);
  std::map<unsigned, Component> parts;
  for (unsigned i : live.set_bits()) {
    auto &c = parts[root[i]];
    if (i < n)
      c.old.push_back(i);
    else if (i < n + m)
      c.now.push_back(i - n);
    else
      c.ports.push_back(i - n - m);
  }
  A result;
  for (auto &[id, c] : parts) {
    require(!c.ports.empty(), "orphan region");
    result.push_back(O{
        {"old", list(c.old)}, {"new", list(c.now)}, {"ports", list(c.ports)}});
  }
  return result;
}
// LLVM decides whether an instruction could be removed if all its results
// were dead. Count actual MRI uses of every result, including uses that did
// not resolve to graph edges. Only peel unmatched leaves and their producers.
static BitVector unusedValues(const Graph &G, unsigned Base,
                              const BitVector &Paired, const BitVector &Live) {
  BitVector Unused(G.nodes.size());
  auto Version = str(G.facts, "format");
  if ((Version != "MachineSnapshot/v6" && Version != "MachineSnapshot/v7" &&
       Version != "MachineSnapshot/v8" && Version != "MachineSnapshot/v9") ||
      !flag(G.facts, "ssa"))
    return Unused;

  Ids Uses(G.nodes.size()), Work;
  for (const auto &Reg : array(G.facts, "vregs")) {
    const auto &Defs = array(obj(Reg), "defs");
    if (Defs.size() == 1)
      Uses[integer(arr(Defs[0])[0])] += array(obj(Reg), "usesNoDbg").size();
  }
  for (unsigned I = 0; I < G.nodes.size(); ++I)
    if (!Uses[I])
      Work.push_back(I);
  while (!Work.empty()) {
    unsigned I = Work.back();
    Work.pop_back();
    const auto &N = G.nodes[I];
    const auto &MI = G.mi(I);
    if (Paired[Base + I] || Live[Base + I] || N.constant || N.uncertain ||
        N.event || N.defs.empty() || num(MI, "mmoCount") ||
        flag(MI, "terminator") || !flag(MI, "wouldBeTriviallyDead"))
      continue;
    const auto &Args = array(MI, "operands");
    bool Copy = num(MI, "opcode") == TargetOpcode::COPY && Args.size() == 2;
    if (llvm::any_of(Args, [Copy](const V &Arg) {
          const auto &Op = obj(Arg);
          if (!Op.get("def"))
            return false;
          if (flag(Op, "implicit") || num(Op, "sub") || Op.get("tiedTo"))
            return true;
          if (Op.get("vreg"))
            return false;
          return !Copy || num(Op, "operand") != 1 || !Op.get("phys") ||
                 flag(Op, "def") || !flag(Op, "readsReg");
        }))
      continue;
    Unused.set(I);
    // MRI counts virtual uses only. A physical source can reach a write
    // that also defines virtual results. Keep their counts intact.
    for (const auto &Read : N.inputs)
      if (Read.location.empty() && Uses[Read.def] && !--Uses[Read.def])
        Work.push_back(Read.def);
  }
  return Unused;
}
unsigned searchWork(const Graph &g, const Graph &h) {
  uint64_t cost = g.nodes.size() + h.nodes.size();
  for (auto *side : {&g, &h})
    for (auto &node : side->nodes)
      cost += node.inputs.size();
  require(cost <= UINT32_MAX, "graph size");
  return cost;
}
V summarize(const Graph &g, const Graph &h, const Plan &p, unsigned budget,
            bool audit) {
  auto work = searchWork(g, h);
  require(budget <= 2000000 && (work <= budget || p.pairs.empty()),
          "search budget");
  uint64_t keyBytes = 0;
  for (auto *side : {&g, &h})
    for (auto &node : side->nodes)
      keyBytes += node.shape.size();
  O stats{{"nodes", g.nodes.size() + h.nodes.size()},
          {"uses", work - g.nodes.size() - h.nodes.size()},
          {"shapeBytes", keyBytes},
          {"budget", budget},
          {"required", work},
          {"exhausted", work > budget}};
  unsigned n = g.nodes.size(), m = h.nodes.size();
  unsigned PortCount = p.ports.size() + p.Groups.size();
  require(PortCount < 10000000, "port budget");
  BitVector paired(n + m), live(n + m + PortCount);
  A pairs, ports, gaps, renames, placement;
  if (work > budget)
    gaps.push_back("search-budget");
  std::map<unsigned, Ids> byBlock;
  for (auto [i, j] : p.pairs) {
    paired.set(i);
    paired.set(n + j);
    pairs.push_back(A{i, j});
    auto &x = g.nodes[i], &y = h.nodes[j];
    for (unsigned k = 0; k < x.defs.size(); k++)
      if (x.defs[k] != y.defs[k])
        renames.push_back(A{x.defs[k], y.defs[k]});
    if (x.bb != y.bb)
      placement.push_back(A{i, j, "cross-block-candidate"});
    else
      byBlock[x.bb].push_back(i);
  }
  for (auto &[bb, ids] : byBlock) {
    Ids suffix(ids.size() + 1, UINT32_MAX);
    for (unsigned k = ids.size(); k > 0; k--)
      suffix[k - 1] = std::min(suffix[k], p.pairs.at(ids[k - 1]));
    unsigned high = 0;
    for (unsigned k = 0; k < ids.size(); k++) {
      unsigned i = ids[k], j = p.pairs.at(i);
      if (j < high || j > suffix[k + 1])
        placement.push_back(A{i, j, "reordered"});
      else if (g.nodes[i].pos != h.nodes[j].pos)
        placement.push_back(A{i, j, "drift"});
      high = std::max(high, j);
    }
  }
  A obligations;
  for (auto [I, J] : p.pairs) {
    // Object numbers are snapshot-local. Even identical descriptors
    // require a relation between addresses, memory states and values.
    if (num(g.mi(I), "mmoCount") && isObservation(g, I)) {
      obligations.push_back(O{{"class", "memory-access"},
                              {"old", describeAccess(g, I)},
                              {"new", describeAccess(h, J)}});
    }
    if (num(g.mi(I), "opcode") == TargetOpcode::INLINEASM)
      obligations.push_back(O{{"class", "inline-assembly"},
                              {"old", A{I, field(g.mi(I), "operands")}},
                              {"new", A{J, field(h.mi(J), "operands")}}});
    if (g.nodes[I].op == "S_ENDPGM" && g.nodes[I].shape != h.nodes[J].shape) {
      auto Exit = [](const Graph &Side, unsigned Index) {
        A Reads;
        for (const auto &Arg : array(Side.mi(Index), "operands")) {
          const auto &Op = obj(Arg);
          if (Op.get("vreg"))
            Reads.push_back(
                A{num(Op, "operand"), Side.RegisterAttrs.at(num(Op, "vreg"))});
        }
        return A{Index, std::move(Reads)};
      };
      obligations.push_back(O{{"class", "exit-registers"},
                              {"old", Exit(g, I)},
                              {"new", Exit(h, J)}});
    }
    if (g.nodes[I].op != h.nodes[J].op && flag(g.mi(I), "branch"))
      obligations.push_back(
          O{{"class", "branch-route"},
            {"old", A{I, g.nodes[I].op, field(g.mi(I), "operands")}},
            {"new", A{J, h.nodes[J].op, field(h.mi(J), "operands")}}});
  }
  if (field(g.facts, "blocks") != field(h.facts, "blocks"))
    obligations.push_back("control-or-live-in-contract");
  for (auto &v : placement) {
    auto &a = arr(v);
    if (a[2] != "drift")
      obligations.push_back(
          O{{"class", "execution-and-effect-order"}, {"pair", v}});
  }
  for (auto &q : p.ports) {
    if (q.user == UINT32_MAX) {
      ports.push_back(O{{"old", A{q.old.def, q.old.slot}},
                        {"new", A{q.now.def, q.now.slot}},
                        {"kind", "joint"}});
      continue;
    }
    O Output{{"old", A{q.old.def, q.old.slot}},
             {"new", A{q.now.def, q.now.slot}},
             {"consumers", A{q.user, q.mate}},
             {"operand", q.old.operand},
             {"location", q.old.location}};
    if (num(g.mi(q.user), "opcode") == TargetOpcode::COPY &&
        requiresPort(g, q.user, h, q.mate)) {
      auto Source = [](const Graph &Side, unsigned Index) -> const V & {
        const auto &Arg = obj(array(Side.mi(Index), "operands")[1]);
        return Side.RegisterAttrs.at(num(Arg, "vreg"));
      };
      const auto &Dst = obj(array(g.mi(q.user), "operands").front());
      obligations.push_back(O{{"class", "physical-write"},
                              {"port", ports.size()},
                              {"register", field(Dst, "phys")},
                              {"units", field(Dst, "units")},
                              {"old", Source(g, q.user)},
                              {"new", Source(h, q.mate)}});
    }
    if (g.nodes[q.user].phi) {
      Output["newOperand"] = q.now.operand;
      Output["predecessor"] = field(
          obj(array(g.mi(q.user), "operands")[q.old.operand + 1]), "block");
    }
    if (flag(g.mi(q.user), "branch")) {
      auto Guard = [](const Graph &Side, unsigned Index, const Read &R) -> V {
        const auto &Arg = obj(array(Side.mi(Index), "operands")[R.operand]);
        if (Arg.get("vreg"))
          return Side.RegisterAttrs.at(num(Arg, "vreg"));
        return field(Arg, "phys");
      };
      O Predicate{{"class", "branch-guard"},
                  {"port", ports.size()},
                  {"old", Guard(g, q.user, q.old)},
                  {"new", Guard(h, q.mate, q.now)}};
      if (g.nodes[q.user].op != h.nodes[q.mate].op) {
        Output["newOperand"] = q.now.operand;
        Output["newLocation"] = q.now.location;
        Predicate["relation"] = "same-destination";
      } else if (g.nodes[q.user].shape != h.nodes[q.mate].shape) {
        unsigned Old =
            num(obj(array(g.mi(q.user), "operands").back()), "block");
        unsigned New =
            num(obj(array(h.mi(q.mate), "operands").back()), "block");
        if (Old != New) {
          Predicate["relation"] = "complement";
          Predicate["oldTargets"] = A{Old, New};
          Predicate["newTargets"] = A{New, Old};
        }
      }
      obligations.push_back(std::move(Predicate));
    }
    ports.push_back(std::move(Output));
    if (!q.old.location.empty() || !q.now.location.empty())
      gaps.push_back("physical-state");
  }
  for (const auto &Group : p.Groups) {
    auto Describe = [](const Graph &Side, const Ids &Members) {
      A Accesses;
      for (unsigned Index : Members)
        Accesses.push_back(describeAccess(Side, Index));
      return Accesses;
    };
    if (Group.Old.size() == 1 && Group.New.size() == 1) {
      unsigned I = Group.Old.front(), J = Group.New.front();
      if (matchesChangedLoad(g, I, h, J)) {
        auto Range = [](const Graph &Side, unsigned Index) {
          return A{getPointerType(Side, Index),
                   field(*getAccess(Side, Index), "bytes")};
        };
        obligations.push_back(O{{"class", "load-range"},
                                {"port", ports.size()},
                                {"old", Range(g, I)},
                                {"new", Range(h, J)}});
      }
    }
    ports.push_back(O{{"kind", "memory-group"},
                      {"old", Describe(g, Group.Old)},
                      {"new", Describe(h, Group.New)}});
  }
  Edges edges, JointUses;
  auto side = [&](const Graph &graph, unsigned base, bool before) {
    Ids work;
    std::map<std::pair<unsigned, unsigned>, unsigned> Cuts;
    BitVector Used(p.ports.size());
    for (unsigned K = 0; K < p.ports.size(); ++K) {
      const auto &Q = p.ports[K];
      if (Q.user == UINT32_MAX) {
        const auto &R = before ? Q.old : Q.now;
        Cuts.emplace(std::make_pair(R.def, R.slot), K);
      }
    }
    A interfaces, events, dependencies;
    auto LinkNode = [&](unsigned User, unsigned Def) {
      auto &Producer = graph.nodes[Def];
      if (paired[base + Def] || Producer.constant ||
          (Producer.phi && Producer.uncertain))
        return;
      edges.emplace_back(User, base + Def);
      if (!live[base + Def]) {
        live.set(base + Def);
        work.push_back(Def);
      }
    };
    auto Link = [&](unsigned User, const Read &R) {
      unsigned Def = R.def;
      if (auto It = Cuts.find({Def, R.slot});
          It != Cuts.end() && User != n + m + It->second) {
        Used.set(It->second);
        JointUses.emplace_back(n + m + It->second, User);
        interfaces.push_back(A{User >= n + m ? "port" : "node",
                               User >= n + m ? User - n - m : User - base,
                               It->second});
        return;
      }
      LinkNode(User, Def);
    };
    for (unsigned i = 0; i < p.ports.size(); i++) {
      live.set(n + m + i);
      const auto &q = p.ports[i];
      Link(n + m + i, before ? q.old : q.now);
    }
    // A store has no scalar result. Root the entire effect group at a
    // dedicated port and follow every value and address read as usual.
    unsigned Output = n + m + p.ports.size();
    for (const auto &Group : p.Groups) {
      live.set(Output);
      for (unsigned Index : before ? Group.Old : Group.New)
        LinkNode(Output, Index);
      ++Output;
    }
    while (!work.empty()) {
      auto Def = work.back();
      work.pop_back();
      for (auto &r : graph.nodes[Def].inputs)
        Link(base + Def, r);
      auto Frame = graph.CallFrames.find(Def);
      if (Frame == graph.CallFrames.end())
        continue;
      auto [Setup, Destroy] = Frame->second;
      LinkNode(base + Def, Setup);
      LinkNode(base + Def, Destroy);
      obligations.push_back(O{{"class", "call-frame"},
                              {"side", before ? "old" : "new"},
                              {"setup", Setup},
                              {"call", Def},
                              {"destroy", Destroy},
                              {"operands", field(graph.mi(Def), "operands")}});
    }
    BitVector Unused = unusedValues(graph, base, paired, live);
    A owner;
    for (unsigned i = 0; i < graph.nodes.size(); ++i) {
      auto &node = graph.nodes[i];
      for (auto &read : node.inputs)
        dependencies.push_back(
            A{i, read.operand, read.def, read.slot, read.location});
      // A context pair aligns uses without equating arbitrary high bits.
      if ((paired[base + i] || live[base + i]) &&
          (node.op == "G_IMPLICIT_DEF" || node.op == "IMPLICIT_DEF" ||
           node.op == "G_FREEZE" || node.op == "G_ANYEXT"))
        obligations.push_back(A{before ? "old" : "new", i, "choice"});
      if (node.phi && live[base + i]) {
        A Incoming;
        const auto &Ops = array(graph.mi(i), "operands");
        for (const auto &R : node.inputs)
          Incoming.push_back(A{num(obj(Ops[R.operand + 1]), "block"), R.operand,
                               R.def, R.slot});
        obligations.push_back(O{{"class", "phi-transfer"},
                                {"side", before ? "old" : "new"},
                                {"mi", i},
                                {"bb", node.bb},
                                {"incoming", std::move(Incoming)}});
      }
      if (node.event || flag(graph.mi(i), "terminator") || node.uncertain) {
        events.push_back(A{i, node.bb, node.pos, node.op});
        if (paired[base + i] && node.uncertain && !node.event)
          obligations.push_back(
              A{before ? "old" : "new", i, "undef-return-address", 0,
                str(obj(array(graph.mi(i), "operands").front()), "phys")});
        if (node.event)
          obligations.push_back(
              A{before ? "old" : "new", i, "effect-state-and-order"});
      }
      if (paired[base + i])
        owner.push_back("context");
      else if (live[base + i])
        owner.push_back("region");
      else if (node.constant)
        owner.push_back("constant");
      else if (Unused[i])
        owner.push_back("unused");
      else if (isDebugValue(graph, i))
        owner.push_back("debug");
      else {
        owner.push_back("gap");
        gaps.push_back(A{before ? "old" : "new", i,
                         node.event ? "unpaired-event" : "unresolved"});
      }
    }
    require(Used.count() == Cuts.size(), "unused joint");
    return O{{"owner", std::move(owner)},
             {"interfaces", std::move(interfaces)},
             {"events", std::move(events)},
             {"dependencies", std::move(dependencies)},
             {"cfg", O(graph.cfg)},
             {"gaps", A(graph.gaps)}};
  };
  auto old = side(g, 0, true), now = side(h, n, false);
  auto regions = groups(n, m, edges, JointUses, live, audit);
  return O{{"scope", "structural-candidates"},
           {"search", std::move(stats)},
           {"joints", A(p.joints)},
           {"obligations", std::move(obligations)},
           {"context", std::move(pairs)},
           {"ports", std::move(ports)},
           {"placement", std::move(placement)},
           {"registerPairs", std::move(renames)},
           {"old", std::move(old)},
           {"new", std::move(now)},
           {"regions", std::move(regions)},
           {"gaps", std::move(gaps)}};
}
} // namespace mir
