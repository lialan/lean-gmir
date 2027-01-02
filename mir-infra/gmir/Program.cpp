#include "Licence.h"
#include "llvm/ADT/SmallSet.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/CodeGen/MachineMemOperand.h"
#include <numeric>
namespace mir {
std::vector<bool> usedTwice(const Graph &G, std::vector<bool> Result) {
  std::map<std::pair<unsigned, unsigned>, unsigned> Uses;
  for (const auto &N : G.nodes)
    for (auto [K, R] : llvm::enumerate(N.inputs)) {
      // A G_SELECT uses one of its two values.
      bool Same = N.op == "G_SELECT" && K && N.inputs[K - 1].operand == 2 &&
                  N.inputs[K - 1].def == R.def &&
                  N.inputs[K - 1].slot == R.slot;
      if (!Same)
        ++Uses[{R.def, R.slot}];
    }
  Result.resize(G.nodes.size());
  for (const auto &[Def, Count] : Uses)
    if (Count > 1)
      Result[Def.first] = true;
  for (bool Changed = true; Changed;) {
    Changed = false;
    for (unsigned I = G.nodes.size(); I--;)
      for (const auto &R : G.nodes[I].inputs)
        if (Result[I] && !Result[R.def])
          Changed = Result[R.def] = true;
  }
  return Result;
}

// G_EXTRACT and G_INSERT with a field that does not consist of complete lanes.
// Find the source of each result bit. Consecutive bits of one register lane
// are one run. Each result lane reads only the lanes of its own runs.
static void appendField(const O &MI, unsigned Start, unsigned I,
                        const std::map<unsigned, IntegerShape> &Shapes,
                        std::map<unsigned, unsigned> &Regs, A &Insts) {
  struct Run {
    unsigned Loc, Width, Low, Size;
  };
  const auto &Ops = array(MI, "operands");
  unsigned Dst = num(obj(Ops[0]), "vreg"), Src = num(obj(Ops[1]), "vreg");
  bool Insert = Ops.size() == 4;
  unsigned Part = Insert ? num(obj(Ops[2]), "vreg") : Src;
  unsigned Field = Shapes.at(Part).Count * Shapes.at(Part).Width;
  auto Result = Shapes.at(Dst);
  unsigned W = Result.Width;
  auto Emit = [&](unsigned Bits, StringRef Op, A Args) -> V {
    Insts.push_back(A{I, Bits, Insts.size(), Op, std::move(Args)});
    return A{"read", Bits, Insts.size() - 1};
  };
  auto Shift = [&](StringRef Op, unsigned Bits, V Value, unsigned Amount) {
    auto By = Emit(32, "G_CONSTANT", A{V(A{"lit", 32, utohexstr(Amount)})});
    return Emit(Bits, Op, A{std::move(Value), std::move(By)});
  };
  auto Take = [&](const Run &R) -> V {
    V Lane = A{"read", R.Width, R.Loc};
    if (R.Size == R.Width)
      return Lane;
    if (R.Size >= 8 && R.Width % R.Size == 0 && R.Low % R.Size == 0) {
      Emit(R.Size, "G_UNMERGE_VALUES", A{Lane});
      Insts.back().getAsArray()->push_back(R.Low / R.Size);
      return A{"read", R.Size, Insts.size() - 1};
    }
    if (R.Low)
      Lane = Shift("G_LSHR", R.Width, Lane, R.Low);
    return Emit(R.Size, "G_TRUNC", A{Lane});
  };
  A Lanes;
  for (unsigned K = 0; K < Result.Count; ++K) {
    SmallVector<Run, 4> Runs;
    for (unsigned Bit = K * W; Bit < (K + 1) * W; ++Bit) {
      bool Inside = Insert && Bit >= Start && Bit - Start < Field;
      unsigned Reg = Inside ? Part : Src;
      unsigned At = Inside ? Bit - Start : Insert ? Bit : Start + Bit;
      unsigned Width = Shapes.at(Reg).Width;
      unsigned Loc = Regs.at(Reg) + At / Width, Low = At % Width;
      if (!Runs.empty() && Runs.back().Loc == Loc &&
          Runs.back().Low + Runs.back().Size == Low)
        ++Runs.back().Size;
      else
        Runs.push_back({Loc, Width, Low, 1});
    }
    if (Runs.size() == 1) {
      Lanes.push_back(Take(Runs[0]));
      continue;
    }
    // The bits that stay in their places use one mask, if the runs are not
    // words of 32 bits. Other runs of whole bytes are words of one size.
    APInt Mask(W, 0);
    V Kept(nullptr);
    unsigned Unit = W, At = 0;
    for (const auto &R : Runs) {
      Unit = std::gcd(std::gcd(Unit, R.Width), std::gcd(R.Low, R.Size));
      if (R.Width == W && R.Low == At) {
        Mask.setBits(At, At + R.Size);
        Kept = A{"read", W, R.Loc};
      }
      At += R.Size;
    }
    if (Unit >= (Mask.isZero() ? 8 : 32)) {
      A Words;
      for (const auto &R : Runs)
        for (unsigned Low = R.Low; Low < R.Low + R.Size; Low += Unit)
          Words.push_back(Take({R.Loc, R.Width, Low, Unit}));
      Lanes.push_back(Emit(W, "G_MERGE_VALUES", std::move(Words)));
      continue;
    }
    V Value(nullptr);
    auto Join = [&](V Term) {
      Value = Value == V(nullptr) ? std::move(Term)
                                  : Emit(W, "G_OR", A{Value, std::move(Term)});
    };
    if (!Mask.isZero()) {
      SmallString<64> Text;
      Mask.toStringUnsigned(Text, 16);
      auto Bits = Emit(W, "G_CONSTANT", A{V(A{"lit", W, Text.str().str()})});
      Join(Emit(W, "G_AND", A{Kept, Bits}));
    }
    At = 0;
    for (const auto &R : Runs) {
      if (R.Width != W || R.Low != At) {
        auto Bits = Emit(W, "G_ZEXT", A{Take(R)});
        Join(At ? Shift("G_SHL", W, Bits, At) : Bits);
      }
      At += R.Size;
    }
    Lanes.push_back(std::move(Value));
  }
  // A vector value has consecutive locations.
  Regs.emplace(Dst, Insts.size());
  for (const auto &Lane : Lanes)
    Emit(W, "COPY", A{Lane});
}

// A second lowering retains all instruction boundaries and physical writes.
// Do not read the expression DAG here. Lean checks that executing this code
// returns the result of the DAG, via definitional equality on both sides.
V program(const Graph &g, const std::map<std::string, unsigned> &entry,
          StringRef Exit, bool Mixed, bool PickAddress, bool FP,
          unsigned VolatilePrefix) {
  constexpr unsigned first = 1 << 20;
  std::map<unsigned, unsigned> width, reg;
  std::map<unsigned, unsigned> PointerSpaces;
  std::map<unsigned, V> literals;
  std::set<unsigned> BFloatRegisters, Implicit;
  std::map<unsigned, IntegerShape> Shapes;
  for (auto &v : array(g.facts, "vregs")) {
    auto &o = obj(v);
    auto Type = str(o, "llt");
    if (Type == "bf16" || StringRef(Type).ends_with(" x bf16>"))
      BFloatRegisters.insert(num(o, "vreg"));
    const auto *Ptr = o.getObject("pointer");
    if (Ptr)
      PointerSpaces.emplace(num(o, "vreg"), num(*Ptr, "addressSpace"));
    unsigned PtrWidth = Ptr ? num(*Ptr, "width")
                            : pointerWidth(Type, str(g.facts, "layout"));
    unsigned Count = Ptr && Ptr->get("lanes") ? num(*Ptr, "lanes") : 1;
    auto Shape =
        PtrWidth ? IntegerShape{Count, PtrWidth}
                 : integerShape(Type, WideScalarLimit);
    require(Shape.Width, "register width");
    Shapes.emplace(num(o, "vreg"), Shape);
    width.emplace(num(o, "vreg"), Shape.Width);
  }
  A insts, observations, Opaque;
  A Loads, Store;
  // The registers that the claim compares for each access to memory.
  A Accesses;
  // Keep each load at its place. The address can be a computed value.
  bool Straight = g.facts.get("straightMemory") != nullptr;
  unsigned NextLoad = first + 512;
  std::map<unsigned, V> Addresses;
  std::string names;
  std::map<std::string, unsigned> Writes;
  unsigned End = g.executableEnd();
  require(End, "missing executable instruction");
  const auto &Last = g.nodes[End - 1];
  for (unsigned i = 0; i < g.nodes.size(); i++) {
    // The COPYs bind the continuation inputs after the shared prefix.
    if ((i < VolatilePrefix && g.nodes[i].op != "COPY") || isDebugValue(g, i))
      continue;
    auto &mi = g.mi(i);
    bool Nop = g.nodes[i].op == "S_NOP" && i + 1 == End;
    if (flag(mi, "return") || Nop) {
      if (g.nodes[i].op == "RET_ReallyLR") {
        const auto &Args = array(mi, "operands");
        if (Args.size() == 1) {
          auto Reg = str(obj(Args.front()), "phys");
          if (!Writes.count(Reg)) {
            names += "," + Reg;
            auto Word = Writes.find("W" + Reg.substr(1));
            if (Reg[0] == 'X' && Word != Writes.end()) {
              unsigned Loc = first + entry.size() + observations.size();
              insts.push_back(
                  A{i, 64, Loc, "G_ZEXT", A{V(A{"read", 32, Word->second})}});
              observations.push_back(A{64, Loc});
            } else {
              observations.push_back(
                  A{aarch64Width(Reg), first + entry.at(Reg)});
            }
          }
        }
      }
      bool Interface = g.nodes[i].op == InterfaceExit;
      if ((g.nodes[i].op == "S_ENDPGM" || Nop || Interface) &&
          observations.empty()) {
        // Copy each virtual value into a distinct observation register.
        // Observation locations are disjoint from both SSA and live-ins.
        auto &args = array(mi, "operands");
        for (unsigned j = !Interface; j < args.size(); j++) {
          unsigned Src = num(obj(args[j]), "vreg");
          auto Shape = Shapes.at(Src);
          auto Name = "virtual" + std::to_string(j - !Interface);
          if (PointerSpaces.count(Src))
            Name += ".p" + std::to_string(PointerSpaces.at(Src));
          for (unsigned K = 0; K < Shape.Count; ++K) {
            unsigned Loc = first + 257 + observations.size();
            if (!names.empty())
              names += ",";
            names += Shape.location(Name, K);
            insts.push_back(A{i, Shape.Width, Loc, "COPY",
                              A{V(A{"read", Shape.Width, reg.at(Src) + K})}});
            observations.push_back(A{Shape.Width, Loc});
          }
        }
      }
      continue;
    }
    if (const auto *Ranges = mi.getObject("ranges")) {
      // `CopyTest.program` of GMIR/MemoryBulkSpec.lean, and the test that each
      // range ends in the address space. The division is undefined exactly if
      // a test is not 1.
      unsigned Size = num(*Ranges, "size");
      auto Emit = [&](unsigned W, StringRef Op, A Args) -> V {
        insts.push_back(A{i, W, insts.size(), Op, std::move(Args)});
        return A{"read", W, insts.size() - 1};
      };
      auto Literal = [&](const APInt &Value) {
        unsigned W = Value.getBitWidth();
        SmallString<32> Text;
        Value.toString(Text, 16, false);
        std::string Bits = Text.str().lower();
        Bits.insert(0, (W + 3) / 4 - Bits.size(), '0');
        return Emit(W, "G_CONSTANT", A{V(A{"lit", W, Bits})});
      };
      std::vector<V> Tests, Pointers;
      for (const auto &Arg : array(mi, "operands")) {
        unsigned Reg = num(obj(Arg), "vreg");
        Pointers.push_back(A{"read", width.at(Reg), reg.at(Reg)});
      }
      if (flag(*Ranges, "overlap")) {
        unsigned W = integer(arr(Pointers[0])[1]);
        auto Distance = Emit(W, "G_SUB", A{Pointers[0], Pointers[1]});
        auto Shift = Literal(APInt(W, 0) - Size);
        auto Moved = Emit(W, "G_ADD", A{Distance, Shift});
        auto Bound = Literal(APInt(W, 0) - 2 * Size + 1);
        auto Apart = Emit(1, "G_ICMP:ult", A{Moved, Bound});
        auto Equal = Emit(1, "G_ICMP:eq", A{Pointers[0], Pointers[1]});
        Tests.push_back(Emit(1, "G_OR", A{Equal, Apart}));
      }
      if (flag(*Ranges, "wrap"))
        for (const auto &Pointer : Pointers) {
          unsigned W = integer(arr(Pointer)[1]);
          auto Bound = Literal(APInt(W, 0) - Size + 1);
          Tests.push_back(Emit(1, "G_ICMP:ult", A{Pointer, Bound}));
        }
      auto All = Tests.front();
      for (const auto &Test : llvm::drop_begin(Tests))
        All = Emit(1, "G_AND", A{All, Test});
      auto One = Literal(APInt(1, 1));
      Emit(1, "G_UDIV", A{One, All});
      continue;
    }
    if (mi.get("access")) {
      for (const auto &Arg : array(mi, "operands")) {
        unsigned Reg = num(obj(Arg), "vreg"), W = width.at(Reg);
        for (unsigned K = 0; K < Shapes.at(Reg).Count; ++K) {
          unsigned Loc = first + 8192 + Accesses.size();
          insts.push_back(
              A{i, W, Loc, "COPY", A{V(A{"read", W, reg.at(Reg) + K})}});
          Accesses.push_back(A{W, Loc});
        }
      }
      continue;
    }
    if (const auto *Operations = mi.getArray("opaque")) {
      appendOpaque(*Operations, i, entry, Shapes, reg, insts, Opaque);
      continue;
    }
    auto &ops = array(mi, "operands");
    auto &d = obj(ops[0]);
    if (FP && g.nodes[i].op == "IMPLICIT_DEF") {
      Implicit.insert(num(d, "vreg"));
      continue;
    }
    if (!Implicit.empty()) {
      // A register without a value is read once per original instruction,
      // even when G_FMAD expands into a multiply followed by an add.
      SmallSet<unsigned, 4> Seen;
      for (const auto &Arg : ops)
        if (auto R = obj(Arg).getInteger("vreg"))
          if (Implicit.count(*R) && Seen.insert(*R).second) {
            reg[*R] = insts.size();
            for (unsigned K = 0; K < Shapes.at(*R).Count; ++K)
              insts.push_back(
                  A{i, width.at(*R), insts.size(), "G_IMPLICIT_DEF", A{}});
          }
    }
    // The volatile transaction consumes this choice before the FP block.
    // The pointer has no other uses in the continuation.
    if (PickAddress && !i) {
      Addresses.emplace(num(d, "vreg"), "pick64");
      continue;
    }
    // Move accesses across nontrapping pure instructions only when all
    // operands come from entry registers. Record the exact store position
    // among the reads, even when their address registers differ.
    if (g.nodes[i].op == "COPY" && d.get("vreg") && obj(ops[1]).get("phys") &&
        Shapes.at(num(d, "vreg")).Count == 1)
      Addresses.emplace(num(d, "vreg"),
                        first + entry.at(str(obj(ops[1]), "phys")));
    // A copy has the value of its source, so it is the same entry register.
    if (g.nodes[i].op == "COPY" && d.get("vreg"))
      if (auto Src = obj(ops[1]).getInteger("vreg");
          Src && Addresses.count(*Src) && PointerSpaces.count(*Src))
        Addresses.emplace(num(d, "vreg"), Addresses.at(*Src));
    if (g.nodes[i].op == "G_MERGE_VALUES" && ops.size() == 3) {
      unsigned Lo = num(obj(ops[1]), "vreg"), Hi = num(obj(ops[2]), "vreg");
      if (Addresses.count(Lo) && Addresses.count(Hi))
        Addresses.emplace(num(d, "vreg"),
                          A{Addresses.at(Lo), Addresses.at(Hi)});
    }
    if (isPlainLoad(g.nodes[i].op)) {
      unsigned Dst = num(d, "vreg"), Ptr = num(obj(ops[1]), "vreg");
      const auto &Mem = obj(array(mi, "memory")[0]);
      auto Type = integerShape(str(Mem, "llt"));
      unsigned Bytes;
      require(!StringRef(str(Mem, "bytes")).getAsInteger(10, Bytes),
              "load size");
      unsigned LaneBits = Bytes * 8 / Type.Count;
      A Load{i,
             Straight ? V(reg.at(Ptr)) : Addresses.at(Ptr),
             NextLoad,
             LaneBits,
             Type.Count,
             str(Mem, "align"),
             num(Mem, "addressSpace"),
             width.at(Ptr)};
      if (num(Mem, "flags") & MachineMemOperand::MOVolatile)
        Load.push_back("volatile");
      if (Straight) {
        A Access{i,
                 LaneBits * Type.Count,
                 NextLoad,
                 "G_LOAD",
                 reg.at(Ptr),
                 str(Mem, "align"),
                 num(Mem, "addressSpace"),
                 width.at(Ptr)};
        if (Type.Count > 1)
          Access.push_back(Type.Count);
        insts.push_back(std::move(Access));
      } else {
        Loads.push_back(std::move(Load));
      }
      unsigned Raw = NextLoad;
      NextLoad += Type.Count;
      if (LaneBits != Type.Width) {
        // Preserve poison from nonzero padding even for an unextended load.
        unsigned Check = insts.size();
        insts.push_back(A{i, LaneBits, Check,
                          "G_ASSERT_ZEXT:" + std::to_string(Type.Width),
                          A{V(A{"read", LaneBits, Raw})}});
        Raw = insts.size();
        insts.push_back(
            A{i, Type.Width, Raw, "G_TRUNC", A{V(A{"read", LaneBits, Check})}});
      }
      if (Type.Width == width.at(Dst)) {
        reg.emplace(Dst, Raw);
        continue;
      }
      reg.emplace(Dst, insts.size());
      const auto *Op = g.nodes[i].op == "G_LOAD"       ? "G_ANYEXT"
                       : g.nodes[i].op == "G_SEXTLOAD" ? "G_SEXT"
                                                       : "G_ZEXT";
      for (unsigned K = 0; K < Type.Count; ++K)
        insts.push_back(A{i, width.at(Dst), insts.size(), Op,
                          A{V(A{"read", Type.Width, Raw + K})}});
      continue;
    }
    if (g.nodes[i].op == "G_STORE") {
      unsigned v = num(d, "vreg"), p = num(obj(ops[1]), "vreg");
      if (Mixed) {
        const auto &Mem = obj(array(mi, "memory")[0]);
        Store = A{i,
                  Addresses.at(p),
                  Addresses.at(v),
                  width.at(v),
                  Loads.size(),
                  str(Mem, "align"),
                  num(Mem, "addressSpace"),
                  width.at(p)};
        continue;
      }
      const auto &Mem = obj(array(mi, "memory")[0]);
      // No access stores a part of a pointer.
      unsigned Bits = PointerSpaces.count(v)
                          ? width.at(v)
                          : integerShape(str(Mem, "llt")).Width;
      unsigned Bytes;
      require(!StringRef(str(Mem, "bytes")).getAsInteger(10, Bytes),
              "store size");
      unsigned Payload = reg.at(v);
      auto Count = Shapes.at(v).Count;
      if (Count > 1) {
        // Each lane occupies its own register, starting at Payload.
        insts.push_back(A{i, Bytes * 8, Payload, "G_STORE", reg.at(p),
                          str(Mem, "align"), num(Mem, "addressSpace"),
                          width.at(p), Count});
        continue;
      }
      auto Convert = [&](StringRef Op, unsigned From, unsigned To) {
        unsigned Dst = insts.size();
        insts.push_back(A{i, To, Dst, Op, A{V(A{"read", From, Payload})}});
        Payload = Dst;
      };
      if (width.at(v) > Bits)
        Convert("G_TRUNC", width.at(v), Bits);
      if (Bytes * 8 > Bits)
        Convert("G_ZEXT", Bits, Bytes * 8);
      insts.push_back(A{i, Bytes * 8, Payload, "G_STORE", reg.at(p),
                        str(Mem, "align"), num(Mem, "addressSpace"),
                        width.at(p)});
      continue;
    }
    if (isWideMad(g.nodes[i].op)) {
      auto Source = [&](unsigned J) {
        unsigned Src = num(obj(ops[J]), "vreg");
        return V(A{"read", width.at(Src), reg.at(Src)});
      };
      auto Append = [&](StringRef Op, unsigned Width, A Args) {
        unsigned Dst = insts.size();
        insts.push_back(A{i, Width, Dst, Op, std::move(Args)});
        return Dst;
      };
      unsigned First = Append("G_ZEXT", 64, A{Source(2)});
      unsigned Second = Append("G_ZEXT", 64, A{Source(3)});
      unsigned Product =
          Append("G_MUL", 64, A{A{"read", 64, First}, A{"read", 64, Second}});
      for (unsigned Slot : {0u, 1u}) {
        reg.emplace(num(obj(ops[Slot]), "vreg"),
                    Append("G_UADDO", Slot ? 1 : 64,
                           A{A{"read", 64, Product}, Source(4)}));
        insts.back().getAsArray()->push_back(Slot);
      }
      continue;
    }
    if (isOverflowPair(g.nodes[i].op) || isDivRem(g.nodes[i].op) ||
        g.nodes[i].op == "G_FFREXP") {
      // Keep each result in its own contiguous lane range. Both projections
      // read the original operands, including the incoming carry or borrow.
      std::optional<unsigned> Carry;
      if (ops.size() == 5) {
        unsigned Src = num(obj(ops[4]), "vreg");
        if (width.at(Src) == 32) {
          Carry = insts.size();
          insts.push_back(
              A{i, 1, *Carry, "G_TRUNC", A{V(A{"read", 32, reg.at(Src)})}});
        }
      }
      for (unsigned Slot : {0u, 1u}) {
        unsigned Result = num(obj(ops[Slot]), "vreg");
        auto Shape = Shapes.at(Result);
        bool WideFlag =
            Slot && Shape.Width != 1 && isOverflowPair(g.nodes[i].op);
        unsigned Base = insts.size();
        reg.emplace(Result, Base + (WideFlag ? Shape.Count : 0));
        for (unsigned K = 0; K < Shape.Count; ++K) {
          A Args;
          for (unsigned J = 2; J < ops.size(); ++J) {
            unsigned Src = num(obj(ops[J]), "vreg");
            if (J == 4 && Carry)
              Args.push_back(A{"read", 1, *Carry});
            else
              Args.push_back(A{"read", width.at(Src), reg.at(Src) + K});
          }
          A MI{i,
               WideFlag ? 1u : Shape.Width,
               insts.size(),
               g.nodes[i].op,
               std::move(Args),
               Slot};
          if (g.nodes[i].op == "G_FFREXP" && !Slot)
            MI.push_back(width.at(num(obj(ops[1]), "vreg")));
          insts.push_back(std::move(MI));
        }
        // Keep the flag lanes contiguous after extending every bit.
        if (WideFlag)
          for (unsigned K = 0; K < Shape.Count; ++K)
            insts.push_back(A{i, Shape.Width, insts.size(),
                              Shape.Count == 1 ? "G_ZEXT" : "G_SEXT",
                              A{V(A{"read", 1, Base + K})}});
      }
      continue;
    }
    if (g.nodes[i].op == "G_UNMERGE_VALUES") {
      unsigned Src = num(obj(ops.back()), "vreg");
      for (unsigned Slot = 0; Slot + 1 < ops.size(); ++Slot) {
        unsigned Result = num(obj(ops[Slot]), "vreg");
        auto Shape = Shapes.at(Result);
        reg.emplace(Result, insts.size());
        if (Shapes.at(Src).Count == 1 || width.at(Src) > Shape.Width) {
          // Split each lane independently, low word first.
          unsigned Words = width.at(Src) / Shape.Width;
          unsigned Lane = reg.at(Src) + Slot / Words;
          insts.push_back(A{i, Shape.Width, insts.size(), "G_UNMERGE_VALUES",
                            A{V(A{"read", width.at(Src), Lane})},
                            Slot % Words});
          continue;
        }
        unsigned Base = reg.at(Src) + Slot * Shape.Count;
        for (unsigned K = 0; K < Shape.Count; ++K)
          insts.push_back(A{i, Shape.Width, insts.size(), "COPY",
                            A{V(A{"read", Shape.Width, Base + K})}});
      }
      continue;
    }
    if (g.nodes[i].op == "G_CONCAT_VECTORS") {
      reg.emplace(num(d, "vreg"), insts.size());
      for (unsigned J = 1; J < ops.size(); ++J) {
        unsigned Src = num(obj(ops[J]), "vreg");
        auto Shape = Shapes.at(Src);
        for (unsigned K = 0; K < Shape.Count; ++K)
          insts.push_back(A{i, Shape.Width, insts.size(), "COPY",
                            A{V(A{"read", Shape.Width, reg.at(Src) + K})}});
      }
      continue;
    }
    // A vector occupies consecutive locations. Each lane keeps its own
    // poison, including when only a single element overflows.
    bool Output = d.get("phys") != nullptr;
    auto Reg = num(Output ? obj(ops[1]) : d, "vreg");
    auto Shape = Shapes.at(Reg);
    if (g.nodes[i].op == "G_PTRMASK") {
      unsigned Ptr = num(obj(ops[1]), "vreg"), Mask = num(obj(ops[2]), "vreg");
      unsigned W = Shape.Width, M = width.at(Mask);
      unsigned Bits = reg.at(Mask);
      if (M != W) {
        Bits = insts.size();
        insts.push_back(A{i, W, Bits, M < W ? "G_ZEXT" : "G_TRUNC",
                          A{V(A{"read", M, reg.at(Mask)})}});
      }
      reg.emplace(Reg, insts.size());
      insts.push_back(A{i, W, insts.size(), "G_AND",
                        A{A{"read", W, reg.at(Ptr)}, A{"read", W, Bits}}});
      continue;
    }
    if (isNEONPermutation(g.nodes[i].op)) {
      StringRef Op = g.nodes[i].op;
      reg.emplace(Reg, insts.size());
      auto CopyLane = [&](unsigned Operand, unsigned Lane) {
        unsigned Src = reg.at(num(obj(ops[Operand]), "vreg"));
        insts.push_back(A{i, Shape.Width, insts.size(), "COPY",
                          A{V(A{"read", Shape.Width, Src + Lane})}});
      };
      unsigned Part = Op.ends_with("2");
      if (Op.starts_with("G_REV")) {
        unsigned Group = (Op == "G_REV32" ? 32 : 64) / Shape.Width;
        for (unsigned Base = 0; Base < Shape.Count; Base += Group)
          for (unsigned K = Group; K; --K)
            CopyLane(1, Base + K - 1);
      } else if (Op.starts_with("G_UZP")) {
        for (unsigned Operand : {1u, 2u})
          for (unsigned K = Part; K < Shape.Count; K += 2)
            CopyLane(Operand, K);
      } else {
        unsigned Half = Shape.Count / 2;
        for (unsigned K = 0; K < Half; ++K) {
          unsigned Lane =
              Op.starts_with("G_ZIP") ? Part * Half + K : 2 * K + Part;
          CopyLane(1, Lane);
          CopyLane(2, Lane);
        }
      }
      continue;
    }
    if (g.nodes[i].op == "G_EXT" ||
        StringRef(g.nodes[i].op).starts_with("G_DUPLANE")) {
      unsigned Control = reg.at(num(obj(ops.back()), "vreg"));
      unsigned Index;
      require(
          !arr(literals.at(Control))[2].getAsString()->getAsInteger(16, Index),
          "AArch64 shuffle control");
      reg.emplace(Reg, insts.size());
      for (unsigned K = 0; K < Shape.Count; ++K) {
        unsigned Operand = 1, Lane = Index;
        if (g.nodes[i].op == "G_EXT") {
          unsigned Bit = Index * 8 + K * Shape.Width;
          Operand += Bit / (Shape.Count * Shape.Width);
          Lane = Bit / Shape.Width % Shape.Count;
        }
        unsigned Src = reg.at(num(obj(ops[Operand]), "vreg"));
        insts.push_back(A{i, Shape.Width, insts.size(), "COPY",
                          A{V(A{"read", Shape.Width, Src + Lane})}});
      }
      continue;
    }
    if (g.nodes[i].op == "G_SHUFFLE_VECTOR") {
      unsigned Left = num(obj(ops[1]), "vreg"),
               Right = num(obj(ops[2]), "vreg");
      unsigned N = Shapes.at(Left).Count, W = Shape.Width;
      const auto &Mask = array(obj(ops[3]), "shuffleMask");
      // Materialize the overshift before assigning contiguous lane locations.
      unsigned Poison = insts.size();
      if (llvm::any_of(Mask,
                       [](const V &K) { return K.getAsInteger() == -1; })) {
        insts.push_back(A{i, W, Poison, "G_CONSTANT", A{V(A{"lit", W, "0"})}});
        insts.push_back(A{i, 32, Poison + 1, "G_CONSTANT",
                          A{V(A{"lit", 32, utohexstr(W)})}});
        insts.push_back(A{i, W, Poison + 2, "G_SHL",
                          A{A{"read", W, Poison}, A{"read", 32, Poison + 1}}});
      }
      reg.emplace(Reg, insts.size());
      for (const auto &Entry : Mask) {
        auto K = *Entry.getAsInteger();
        unsigned Loc =
            K < 0 ? Poison + 2 : reg.at(K < N ? Left : Right) + K % N;
        insts.push_back(A{i, W, insts.size(), "COPY", A{V(A{"read", W, Loc})}});
      }
      continue;
    }
    if (g.nodes[i].op == "G_EXTRACT" || g.nodes[i].op == "G_INSERT" ||
        g.nodes[i].op == "G_EXTRACT_SUBVECTOR" ||
        g.nodes[i].op == "G_INSERT_SUBVECTOR") {
      unsigned Start;
      require(!obj(ops.back()).getString("imm")->getAsInteger(10, Start),
              "vector offset");
      unsigned Src = num(obj(ops[1]), "vreg");
      if (g.nodes[i].op == "G_EXTRACT" && Shapes.at(Src).Count == 1 &&
          Shape.Count == 1) {
        unsigned Bits = width.at(Src), Input = reg.at(Src);
        if (Start) {
          unsigned Amount = insts.size();
          insts.push_back(A{i, 32, Amount, "G_CONSTANT",
                            A{V(A{"lit", 32, utohexstr(Start)})}});
          insts.push_back(A{i, Bits, Amount + 1, "G_LSHR",
                            A{A{"read", Bits, Input}, A{"read", 32, Amount}}});
          Input = Amount + 1;
        }
        reg.emplace(Reg, insts.size());
        insts.push_back(A{i, Shape.Width, insts.size(), "G_TRUNC",
                          A{V(A{"read", Bits, Input})}});
        continue;
      }
      bool Bits = g.nodes[i].op == "G_EXTRACT" || g.nodes[i].op == "G_INSERT";
      if (Bits && (Start % Shape.Width || width.at(Src) != Shape.Width ||
                   (ops.size() == 4 &&
                    width.at(num(obj(ops[2]), "vreg")) != Shape.Width))) {
        appendField(mi, Start, i, Shapes, reg, insts);
        continue;
      }
      if (Bits)
        Start /= Shape.Width;
      unsigned Base = reg.at(Src);
      bool Insert = ops.size() == 4;
      if (!Insert)
        Base += Start;
      reg.emplace(Reg, insts.size());
      for (unsigned K = 0; K < Shape.Count; ++K) {
        unsigned Loc = Base + K;
        if (Insert && K >= Start) {
          unsigned Part = num(obj(ops[2]), "vreg");
          if (K - Start < Shapes.at(Part).Count)
            Loc = reg.at(Part) + K - Start;
        }
        insts.push_back(A{i, Shape.Width, insts.size(), "COPY",
                          A{V(A{"read", Shape.Width, Loc})}});
      }
      continue;
    }
    if (g.nodes[i].op == "G_INTTOPTR" || g.nodes[i].op == "G_PTRTOINT") {
      unsigned Src = num(obj(ops[1]), "vreg"), W = width.at(Src);
      const auto *Op = W == Shape.Width  ? "COPY"
                       : W > Shape.Width ? "G_TRUNC"
                                         : "G_ZEXT";
      reg.emplace(Reg, insts.size());
      for (unsigned K = 0; K < Shape.Count; ++K)
        insts.push_back(A{i, Shape.Width, insts.size(), Op,
                          A{V(A{"read", W, reg.at(Src) + K})}});
      continue;
    }
    if (g.nodes[i].op == "G_UADDLP" || g.nodes[i].op == "G_SADDLP") {
      // Widen every input first so the pair sums occupy consecutive locations.
      unsigned Src = num(obj(ops[1]), "vreg"), Base = insts.size();
      unsigned W = Shape.Width;
      const auto *Extend = g.nodes[i].op == "G_UADDLP" ? "G_ZEXT" : "G_SEXT";
      for (unsigned K = 0; K < Shapes.at(Src).Count; ++K)
        insts.push_back(A{i, W, insts.size(), Extend,
                          A{V(A{"read", width.at(Src), reg.at(Src) + K})}});
      reg.emplace(Reg, insts.size());
      for (unsigned K = Base; K < Base + Shapes.at(Src).Count; K += 2)
        insts.push_back(A{i, W, insts.size(), "G_ADD",
                          A{A{"read", W, K}, A{"read", W, K + 1}}});
      continue;
    }
    if (auto Lane = reductionOp(g.nodes[i].op); !Lane.empty()) {
      unsigned Src = num(obj(ops[1]), "vreg"), Acc = reg.at(Src);
      for (unsigned K = 1; K < Shapes.at(Src).Count; ++K) {
        insts.push_back(A{i, Shape.Width, insts.size(), Lane,
                          A{A{"read", Shape.Width, Acc},
                            A{"read", Shape.Width, reg.at(Src) + K}}});
        Acc = insts.size() - 1;
      }
      reg.emplace(Reg, Acc);
      continue;
    }
    if (g.nodes[i].op == "G_BITCAST") {
      unsigned Src = num(obj(ops[1]), "vreg"), Base = reg.at(Src);
      unsigned W = width.at(Src);
      reg.emplace(Reg, insts.size());
      for (unsigned K = 0; K < Shape.Count; ++K) {
        unsigned Offset = K * Shape.Width;
        unsigned First = Base + Offset / W;
        if (W == Shape.Width) {
          insts.push_back(
              A{i, W, insts.size(), "COPY", A{V(A{"read", W, First})}});
        } else if (W < Shape.Width) {
          A Args;
          for (unsigned J = 0; J < Shape.Width / W; ++J)
            Args.push_back(A{"read", W, First + J});
          insts.push_back(A{i, Shape.Width, insts.size(), "G_MERGE_VALUES",
                            std::move(Args)});
        } else {
          insts.push_back(A{i, Shape.Width, insts.size(), "G_UNMERGE_VALUES",
                            A{V(A{"read", W, First})},
                            (Offset % W) / Shape.Width});
        }
      }
      continue;
    }
    if (g.nodes[i].op == "G_EXTRACT_VECTOR_ELT" ||
        g.nodes[i].op == "G_INSERT_VECTOR_ELT") {
      unsigned Src = num(obj(ops[1]), "vreg"),
               Index = num(obj(ops.back()), "vreg");
      unsigned W = Shape.Width, IndexWidth = width.at(Index);
      V Idx = A{"read", IndexWidth, reg.at(Index)};
      auto Emit = [&](unsigned Bits, StringRef Op, A Args) -> V {
        unsigned Loc = insts.size();
        insts.push_back(A{i, Bits, Loc, Op.str(), std::move(Args)});
        return A{"read", Bits, Loc};
      };
      auto Lit = [&](unsigned Bits, unsigned X) {
        return Emit(Bits, "G_CONSTANT", A{V(A{"lit", Bits, utohexstr(X)})});
      };
      unsigned Count = Shapes.at(Src).Count;
      if (auto Position = constantLane(g, i, Count)) {
        if (g.nodes[i].op == "G_EXTRACT_VECTOR_ELT") {
          // A copy, so that an undefined lane keeps its one choice.
          reg.emplace(Reg, insts.size());
          Emit(W, "COPY", A{V(A{"read", W, reg.at(Src) + *Position})});
          continue;
        }
        unsigned Elt = num(obj(ops[2]), "vreg");
        V Element = A{"read", width.at(Elt), reg.at(Elt)};
        if (width.at(Elt) > W)
          Element = Emit(W, "G_TRUNC", A{Element});
        reg.emplace(Reg, insts.size());
        for (unsigned K = 0; K < Count; ++K)
          Emit(W, "COPY",
               A{K == *Position ? Element : V(A{"read", W, reg.at(Src) + K})});
        continue;
      }
      auto Zero = Lit(W, 0);
      auto Amount = Lit(32, W);
      auto Value = Emit(W, "G_SHL", A{Zero, Amount});
      if (g.nodes[i].op == "G_INSERT_VECTOR_ELT") {
        unsigned Elt = num(obj(ops[2]), "vreg");
        V Element = A{"read", width.at(Elt), reg.at(Elt)};
        if (width.at(Elt) > W)
          Element = Emit(W, "G_TRUNC", A{Element});
        auto Valid =
            Emit(1, "G_ICMP:ult", A{Idx, Lit(IndexWidth, Shape.Count)});
        A Results;
        for (unsigned K = 0; K < Shape.Count; ++K) {
          auto Test = Emit(1, "G_ICMP:eq", A{Idx, Lit(IndexWidth, K)});
          auto Updated = Emit(W, "G_SELECT",
                              A{Test, Element, A{"read", W, reg.at(Src) + K}});
          Results.push_back(Emit(W, "G_SELECT", A{Valid, Updated, Value}));
        }
        // Keep the same consecutive layout as other vector definitions.
        reg.emplace(Reg, insts.size());
        for (auto &Lane : Results)
          Emit(W, "COPY", A{Lane});
        continue;
      }
      for (unsigned K = Shapes.at(Src).Count; K--;) {
        auto Lane = Lit(IndexWidth, K);
        auto Test = Emit(1, "G_ICMP:eq", A{Idx, Lane});
        Value =
            Emit(W, "G_SELECT", A{Test, A{"read", W, reg.at(Src) + K}, Value});
      }
      reg.emplace(Reg, insts.size() - 1);
      continue;
    }
    // The narrower type selects the format for a conversion. Equal
    // widths at an arithmetic site were checked by the binding.
    bool Compare = g.nodes[i].op == "G_ICMP" || g.nodes[i].op == "G_FCMP";
    auto NEONPred = neonFPredicate(g.nodes[i].op);
    bool Fixed = isFixedPoint(g.nodes[i].op);
    bool Immediate = Fixed || g.nodes[i].op == "G_SEXT_INREG" ||
                     g.nodes[i].op == "G_IS_FPCLASS" ||
                     isAssertion(g.nodes[i].op);
    // Keep both operands of an FP choice. The number-only specialization
    // is justified separately for the restricted median profile.
    auto Opcode = FP ? fpProgramOp(g, i) : scalarOp(g, i);
    if (auto Exact = exactProduct(mi); !Exact.empty())
      Opcode = std::move(Exact);
    if (NEONPred)
      Opcode = "G_FCMP:" + std::to_string(*NEONPred);
    auto Append = [&](unsigned Width, unsigned Dst, StringRef Op, A Args) {
      A Inst{i, Width, Dst, Op.str(), std::move(Args)};
      if (Op.starts_with("G_FCMP:") || Op.starts_with("G_IS_FPCLASS:") ||
          Op.starts_with("G_FNEG!") || Op.starts_with("G_FABS!")) {
        if (BFloatRegisters.count(num(obj(ops[Compare ? 2 : 1]), "vreg")))
          Inst.push_back("bf16");
      } else if ((Op == "G_FPEXT" || Op == "G_FPTRUNC" || Op == "G_FMA" ||
                  Op == "G_FCANONICALIZE" || Op == "G_FSQRT" ||
                  !fpRounding(Op).empty() || isIntToFP(Op.split('!').first) ||
                  isFPToInt(Op) || !fpArithmetic(Op).empty() ||
                  !fpExtreme(Op.split('!').first).empty()) &&
                 (BFloatRegisters.count(Reg) ||
                  BFloatRegisters.count(num(obj(ops[1]), "vreg"))))
        Inst.push_back("bf16");
      insts.push_back(std::move(Inst));
    };
    if (g.nodes[i].op == "G_FMAD") {
      // fmad_steps gives two separately rounded sites. Keep each group
      // contiguous and give every lane a fresh product register.
      auto Read = [&](unsigned Operand, unsigned Lane) {
        unsigned Src = num(obj(ops[Operand]), "vreg");
        return A{"read", Shape.Width, reg.at(Src) + Lane};
      };
      unsigned First = insts.size();
      for (unsigned K = 0; K < Shape.Count; ++K)
        Append(Shape.Width, insts.size(), "G_FMUL", A{Read(1, K), Read(2, K)});
      reg.emplace(Reg, insts.size());
      for (unsigned K = 0; K < Shape.Count; ++K)
        Append(Shape.Width, insts.size(), "G_FADD",
               A{A{"read", Shape.Width, First + K}, Read(3, K)});
      continue;
    }
    if (Shape.Count > 1) {
      // AArch64 true lanes are all ones. AMDGPU FP programs use zero
      // extension. Keep predicates and masks in separate contiguous groups.
      bool WideMask =
          NEONPred ||
          (Compare && Shape.Width != 1 &&
           (!FP || !g.facts.getObject("amdgpu") || g.nodes[i].op == "G_ICMP"));
      // Define the conditions first to keep the selected lanes contiguous.
      std::optional<unsigned> Conditions;
      if (g.nodes[i].op == "G_SELECT") {
        unsigned Cond = num(obj(ops[1]), "vreg");
        unsigned Bits = width.at(Cond);
        if (Bits != 1) {
          unsigned Zero = insts.size();
          Append(Bits, Zero, "G_CONSTANT", A{V(A{"lit", Bits, "0"})});
          Conditions = insts.size();
          for (unsigned K = 0; K < Shape.Count; ++K)
            Append(1, insts.size(), "G_ICMP:ne",
                   A{A{"read", Bits, reg.at(Cond) + K}, A{"read", Bits, Zero}});
        }
      }
      if (!Output)
        reg.emplace(Reg, insts.size());
      else
        Writes.emplace(str(d, "phys"),
                       first + entry.size() + observations.size());
      for (unsigned K = 0; K < Shape.Count; ++K) {
        unsigned Dst = insts.size();
        if (Output) {
          auto Name = Shape.location(str(d, "phys"), K);
          if (!names.empty())
            names += ",";
          names += Name;
          Dst =
              first + (entry.count(Name) ? entry.at(Name)
                                         : entry.size() + observations.size());
          observations.push_back(A{Shape.Width, Dst});
        }
        auto Op = Opcode;
        bool Build = Op == "G_BUILD_VECTOR" || Op == "G_BUILD_VECTOR_TRUNC";
        bool Splat = Op == "G_SPLAT_VECTOR";
        unsigned Begin = Build ? 1 + K : Compare ? 2 : 1;
        unsigned End = Build ? Begin + 1 : ops.size() - Immediate;
        A Args;
        for (unsigned J = Begin; J < End; ++J) {
          auto &Arg = obj(ops[J]);
          if (auto Phys = Arg.getString("phys")) {
            auto Loc = first + entry.at(Shape.location(*Phys, K));
            Args.push_back(A{"read", Shape.Width, Loc});
          } else {
            unsigned Src = num(Arg, "vreg");
            unsigned Loc = reg.at(Src) + (Shapes.at(Src).Count == 1 ? 0 : K);
            Args.push_back(A{"read", width.at(Src), Loc});
          }
        }
        if (Conditions)
          Args[0] = A{"read", 1, *Conditions + K};
        if (Fixed)
          Args.push_back(A{"lit", 1, "0"});
        if (Build || Splat)
          Op = integer(arr(Args[0])[1]) == Shape.Width ? "COPY" : "G_TRUNC";
        Append(WideMask ? 1 : Shape.Width, Dst, Op, std::move(Args));
      }
      if (WideMask) {
        unsigned First = reg.at(Reg);
        reg.at(Reg) = insts.size();
        for (unsigned K = 0; K < Shape.Count; ++K)
          Append(Shape.Width, insts.size(), "G_SEXT",
                 A{V(A{"read", 1, First + K})});
      }
      continue;
    }
    if (Opcode == "S_BFE_I32" || Opcode == "S_BFE_U32") {
      // Decode the two hardware fields from the copied control word,
      // independently of the expression projection.
      unsigned Src = reg.at(num(obj(ops[1]), "vreg"));
      unsigned Control = reg.at(num(obj(ops[2]), "vreg"));
      unsigned Packed;
      require(
          !arr(literals.at(Control))[2].getAsString()->getAsInteger(16, Packed),
          "scalar bitfield control");
      reg.emplace(Reg, insts.size());
      insts.push_back(
          A{i, 32, insts.size(), Opcode == "S_BFE_I32" ? "G_SBFX" : "G_UBFX",
            A{A{"read", 32, Src}, A{"lit", 32, utohexstr(Packed & 63)},
              A{"lit", 32, utohexstr((Packed >> 16) & 127)}}});
      continue;
    }
    // The three steps of AMDGPUGMIR.ubyte_steps.
    if (auto Byte = convertedByte(Opcode)) {
      unsigned Src = reg.at(num(obj(ops[1]), "vreg"));
      unsigned Shifted = insts.size();
      insts.push_back(
          A{i, 32, Shifted, "G_LSHR",
            A{A{"read", 32, Src}, A{"lit", 32, utohexstr(8 * *Byte)}}});
      insts.push_back(A{i, 32, Shifted + 1, "G_AND",
                        A{A{"read", 32, Shifted}, A{"lit", 32, "FF"}}});
      reg.emplace(Reg, Shifted + 2);
      insts.push_back(
          A{i, 32, Shifted + 2, "G_UITOFP", A{V(A{"read", 32, Shifted + 1})}});
      continue;
    }
    if (Opcode == "G_FCONSTANT")
      Opcode = "G_CONSTANT";
    if (Opcode == "G_INTRINSIC") {
      if (obj(ops[1]).getString("intrinsic") == "llvm.thread.pointer") {
        unsigned Bits = width.at(Reg);
        reg.emplace(Reg, insts.size());
        insts.push_back(A{i, Bits, insts.size(), "COPY",
                          A{V(A{"read", Bits, first + entry.at("X4")})}});
        continue;
      }
      if (obj(ops[1]).getString("intrinsic") == "llvm.amdgcn.workitem.id.x") {
        const auto &X = object(object(g.facts, "amdgpu"), "workitemX");
        unsigned Input = first + entry.at(str(X, "reg"));
        unsigned Temp = insts.size();
        insts.push_back(A{i, 32, Temp, "COPY", A{V(A{"read", 32, Input})}});
        reg.emplace(Reg, Temp + 1);
        insts.push_back(
            A{i, 32, Temp + 1, "G_AND",
              A{A{"read", 32, Temp}, A{"lit", 32, utohexstr(num(X, "mask"))}}});
        continue;
      }
      require(obj(ops[1]).getString("intrinsic") ==
                  "llvm.amdgcn.groupstaticsize",
              "unbound context read");
      auto Bytes = num(object(g.facts, "amdgpu"), "ldsSize");
      auto Temp = insts.size();
      insts.push_back(
          A{i, 32, Temp, "G_CONSTANT", A{V(A{"lit", 32, utohexstr(Bytes)})}});
      reg.emplace(Reg, Temp + 1);
      insts.push_back(A{i, 32, Temp + 1, "COPY", A{V(A{"read", 32, Temp})}});
      continue;
    }
    if (g.nodes[i].op == "G_INTRINSIC_CONVERGENT") {
      auto Src = num(obj(ops[2]), "vreg");
      reg.emplace(Reg, insts.size());
      insts.push_back(A{i, 32, insts.size(), str(obj(ops[1]), "intrinsic"),
                        A{V(A{"read", 32, reg.at(Src)})}});
      continue;
    }
    unsigned dst = 0, w = 0;
    if (d.get("vreg")) {
      unsigned v = num(d, "vreg");
      dst = insts.size();
      w = width.at(v);
      reg.emplace(v, dst);
    } else {
      w = width.at(num(obj(ops[1]), "vreg"));
      auto name = str(d, "phys");
      auto [It, Inserted] = Writes.try_emplace(
          name,
          first + (entry.count(name) ? entry.at(name)
                                     : entry.size() + observations.size()));
      dst = It->second;
      if (Inserted) {
        if (!names.empty())
          names += ",";
        names += name;
        observations.push_back(A{w, dst});
      }
    }
    A args;
    unsigned FirstArg = Compare || Opcode == "G_ORC_B" || Opcode == SignScan ||
                                StringRef(Opcode).starts_with(FrexpPrefix)
                            ? 2
                            : 1;
    for (unsigned K = FirstArg; K < ops.size() - Immediate; K++) {
      auto &Operand = obj(ops[K]);
      if (Operand.get("phys"))
        args.push_back(A{"read", w, first + entry.at(str(Operand, "phys"))});
      else if (Operand.get("vreg")) {
        unsigned VReg = num(Operand, "vreg");
        unsigned Loc = reg.at(VReg);
        args.push_back(A{"read", width.at(VReg), Loc});
      } else
        args.push_back(A{"lit", w, str(Operand, "bits")});
    }
    // The scale is a part of the opcode. An exact product rounds down.
    if (Fixed)
      args.push_back(A{"lit", 1, "0"});
    // Resolve the two constant register reads independently of the DAG.
    // Keep the defining instructions, including any intervening copies.
    auto &op = g.nodes[i].op;
    if (op == "G_CONSTANT")
      literals.emplace(dst, args[0]);
    else if (Opcode == "COPY" && literals.count(integer(arr(args[0])[2])))
      literals.emplace(dst, literals.at(integer(arr(args[0])[2])));
    else if ((op == "G_UBFX" || op == "G_SBFX") &&
             literals.count(integer(arr(args[1])[2])) &&
             literals.count(integer(arr(args[2])[2])))
      for (unsigned k : {1u, 2u})
        args[k] = literals.at(integer(arr(args[k])[2]));
    if (op == "G_SELECT" && integer(arr(args[0])[1]) != 1) {
      unsigned Bits = integer(arr(args[0])[1]);
      if (g.facts.getObject("amdgpu")) {
        // The binding restricts widened scalar conditions to masked flags.
        Append(1, dst, "G_TRUNC", A{args[0]});
      } else {
        unsigned Zero = insts.size();
        Append(Bits, Zero, "G_CONSTANT", A{V(A{"lit", Bits, "0"})});
        dst = insts.size();
        Append(1, dst, "G_ICMP:ne", A{args[0], A{"read", Bits, Zero}});
      }
      args[0] = A{"read", 1, dst};
      reg.at(Reg) = dst = insts.size();
    }
    if (w != 1 && (op == "G_ICMP" || (op == "G_FCMP" && !FP))) {
      insts.push_back(A{i, 1, dst, Opcode, std::move(args)});
      reg.at(num(d, "vreg")) = insts.size();
      insts.push_back(A{i, w, insts.size(), "G_ZEXT", A{V(A{"read", 1, dst})}});
      continue;
    }
    Append(w, dst, Opcode, std::move(args));
  }
  // The last instructions of an operation give its lanes.
  A Licences;
  if (FP) {
    std::map<unsigned, SmallVector<unsigned>> Steps;
    for (auto [I, Step] : llvm::enumerate(insts))
      if (rewriteFlags(g.mi(integer(arr(Step)[0]))))
        Steps[integer(arr(Step)[0])].push_back(I);
    std::vector<bool> Twice;
    std::vector<StringRef> Open;
    if (!Steps.empty()) {
      Twice = usedTwice(g);
      Open = openForms(g);
    }
    for (const auto &[I, List] : Steps) {
      const auto &Def = obj(array(g.mi(I), "operands")[0]);
      unsigned Lanes = Shapes.at(num(Def, "vreg")).Count;
      require(List.size() >= Lanes, "missing lanes of a flagged operation");
      for (unsigned Step : ArrayRef(List).take_back(Lanes))
        Licences.push_back(A{Step, rewriteFlags(g.mi(I)),
                             g.mi(I).get("phiValue") ? "G_PHI" : g.nodes[I].op,
                             bool(Twice[I]), Open[I]});
    }
  }
  if (Exit == "memory") {
    require(observations.empty() && !insts.empty() &&
                (Straight || arr(insts.back())[3] == "G_STORE"),
            "missing terminal store");
    O Result{{"insts", std::move(insts)},
             {"terminal", Last.op == "G_STORE" || g.mi(End - 1).get("access")
                              ? "fallthrough"
                              : Last.op},
             {"observations", A{}}};
    if (!Loads.empty())
      Result["loads"] = std::move(Loads);
    if (Straight)
      Result["straight"] = true;
    if (!Accesses.empty())
      Result["accesses"] = std::move(Accesses);
    return Result;
  }
  require(!observations.empty() && names == Exit, "physical write mismatch");
  O result{{"insts", std::move(insts)},
           {"width", arr(observations[0])[0]},
           {"location", arr(observations[0])[1]},
           {"terminal", Last.op == "S_NOP"              ? "S_NOP 0 fallthrough"
                        : flag(g.mi(End - 1), "return") ? Last.op
                                                        : "fallthrough"}};
  if (Mixed)
    result["store"] = std::move(Store);
  if (!Licences.empty())
    result["licences"] = std::move(Licences);
  if (!Loads.empty())
    result["loads"] = std::move(Loads);
  if (Last.op == "S_SETPC_B64_return") {
    // The explicit undef operand is a fresh choice at the return. Preserve
    // the jump target as an observation alongside the implicit register uses.
    const auto &Args = array(g.mi(End - 1), "operands");
    result["undefPC"] = str(obj(Args.front()), "phys");
    observations.push_back(A{64, first + 255});
  }
  if (observations.size() > 1)
    result["observations"] = std::move(observations);
  if (!Accesses.empty())
    result["accesses"] = std::move(Accesses);
  else if (g.facts.get("opaqueSlots"))
    result["opaque"] = std::move(Opaque);
  return result;
}
void emitInstruction(raw_ostream &s, const A &mi) {
  unsigned w = integer(mi[1]), dst = integer(mi[2]);
  auto [op, flags] = mi[3].getAsString()->split('!');
  s << "⟨" << w << "," << dst << ",";
  // Inside the selected source program the read extracts its operand.
  // WaveRead.observe selects the entry from the complete input wave.
  // Binding checks uniformity before allowing READANYLANE here.
  if (op == "llvm.amdgcn.readfirstlane" || op == "llvm.amdgcn.readlane" ||
      op == "G_AMDGPU_READANYLANE") {
    s << ".input " << arr(arr(mi[4])[0])[2] << "⟩";
    return;
  }
  if (isScan(op)) {
    const auto &Src = arr(arr(mi[4])[0]);
    auto Read = [&] { s << "(.input (n:=" << Src[1] << ") " << Src[2] << ")"; };
    s << ".select (.cmp .eq ";
    Read();
    s << " (.lit 0)) (.lit 0xffffffff) (.count ."
      << (op == "G_AMDGPU_FFBH_U32" ? "leading " : "trailing ");
    Read();
    s << ")⟩";
    return;
  }
  if (op == SignScan) {
    auto Count = ("(.count .sign (.input " +
                  Twine(integer(arr(arr(mi[4])[0])[2])) +
                  " : Expr 32) : Expr 32)")
                     .str();
    s << ".select (.cmp .eq " << Count
      << " (.lit 31)) (.lit 0xffffffff) (.bin .add " << Count
      << " (.lit 1))⟩";
    return;
  }
  if (StringRef Binary = extremeOfThree(op); !Binary.empty()) {
    auto &Args = arr(mi[4]);
    std::string Name = Binary.drop_front(2).lower();
    s << ".bin ." << Name << " (.bin ." << Name << " (.input "
      << arr(Args[0])[2] << ") (.input " << arr(Args[1])[2] << ")) (.input "
      << arr(Args[2])[2] << ")⟩";
    return;
  }
  if (isIntegerMedian(op)) {
    auto &Args = arr(mi[4]);
    StringRef Order = op == "G_AMDGPU_SMED3" ? "s" : "u";
    auto Pair = [&] {
      s << " (.input " << arr(Args[0])[2] << ") (.input " << arr(Args[1])[2]
        << ")";
    };
    s << ".bin ." << Order << "max (.bin ." << Order << "min";
    Pair();
    s << ") (.bin ." << Order << "min (.bin ." << Order << "max";
    Pair();
    s << ") (.input " << arr(Args[2])[2] << "))⟩";
    return;
  }
  if (op == "G_MERGE_VALUES") {
    const auto &Args = arr(mi[4]);
    s << ".merge ";
    for (unsigned J = 0; J < Args.size(); ++J) {
      s << (J + 1 == Args.size() ? "(.last " : "(.more ")
        << "(.input (n:=" << arr(Args[J])[1] << ") " << arr(Args[J])[2] << ")";
      if (J + 1 != Args.size())
        s << " ";
    }
    s << std::string(Args.size(), ')') << "⟩";
    return;
  }
  if (op == "G_UNMERGE_VALUES") {
    const auto &Src = arr(arr(mi[4])[0]);
    s << ".part (.input (n:=" << Src[1] << ") " << Src[2] << ") " << mi[5]
      << "⟩";
    return;
  }
  unsigned close = 0;
  if (op == "G_UBFX" || op == "G_SBFX") {
    auto &args = arr(mi[4]);
    // A field with an operand from a register has a result in its range only.
    bool Dynamic = arr(args[1])[0] == "read";
    s << (Dynamic ? ".field " : ".bfx ") << (op == "G_SBFX" ? "true" : "false")
      << (Dynamic ? " false" : "") << " (.input (n:=" << w << ") "
      << arr(args[0])[2] << ")";
    if (Dynamic) {
      for (unsigned k : {1u, 2u})
        s << " (.input (n:=" << arr(args[k])[1] << ") " << arr(args[k])[2]
          << ")";
      s << "⟩";
      return;
    }
    for (unsigned k : {1u, 2u}) {
      auto &lit = arr(args[k]);
      s << " (0x" << *lit[2].getAsString() << "#" << lit[1] << ")";
    }
    s << "⟩";
    return;
  }
  auto inputs = [&]() {
    for (auto &v : arr(mi[4])) {
      auto &x = arr(v);
      require(x[0] == "read", "expected flag operand");
      s << " (.input (n:=" << x[1] << ") " << x[2] << ")";
    }
  };
  auto [Name, Imm] = op.split(':');
  // A bf16 pattern in the high half of a binary32 word preserves its
  // class and ordering, including signaling NaNs. Use the same bits for
  // the nnan precondition as for the predicate (GMIR/FPCompare.lean).
  bool BFloat = mi.size() > 5 && mi[5] == "bf16";
  bool Test = Name == "G_FCMP" || Name == "G_IS_FPCLASS";
  auto EmitRead = [&](const A &Read, bool Guard = false) {
    bool Widen = BFloat && (Guard || Test);
    if (Widen)
      s << "(.shl (.resize (n:=32) false ";
    s << "(.input (n:=" << Read[1] << ") " << Read[2] << ")";
    if (Widen)
      s << ") (.lit 16#32))";
  };
  if (isAssertion(Name)) {
    s << ".requireBit (.cmp .eq";
    inputs();
    if (Name == "G_ASSERT_SEXT") {
      s << " (.sextInReg " << Imm;
      inputs();
    } else {
      s << " (.bin .and";
      inputs();
      s << " (.lit (BitVec.ofNat " << w << " (";
      if (Name == "G_ASSERT_ZEXT")
        s << "2^" << Imm << " - 1";
      else
        s << "2^" << w << " - " << Imm;
      s << ")))";
    }
    s << "))";
    inputs();
    s << "⟩";
    return;
  }
  if (op == "G_TRUNC") {
    for (char Kind : reverse(flags)) {
      s << ".requireBit (.cmp .eq";
      inputs();
      s << " (.resize " << (Kind == 's' ? "true" : "false")
        << " (.resize (n:=" << w << ") false";
      inputs();
      s << "))) (";
      ++close;
    }
  } else if (flags == "nneg") {
    s << ".requireBit (.cmp .sge";
    inputs();
    s << " (.lit 0)) (";
    ++close;
  } else if (op == "G_SHL" || op == "G_LSHR" || op == "G_ASHR") {
    auto &a = arr(mi[4]);
    for (auto it = flags.rbegin(); it != flags.rend(); ++it) {
      s << ".requireBit (.cmp .eq (."
        << (*it == 'e'   ? "shl"
            : *it == 's' ? "ashr"
                         : "lshr")
        << " (." << op.drop_front(2).lower();
      inputs();
      s << ") (.input (n:=" << arr(a[1])[1] << ") " << arr(a[1])[2]
        << ")) (.input (n:=" << arr(a[0])[1] << ") " << arr(a[0])[2] << ")) (";
      ++close;
    }
  } else if (isDivision(op) && flags == "e") {
    s << ".requireBit (.cmp .eq (.division "
      << (op == "G_SDIV" ? "true" : "false") << " false true";
    inputs();
    s << ") (.lit 0)) (";
    ++close;
  } else if (flags == "number0" || flags == "number1" ||
             (op == "G_AMDGPU_FMED3" && flags.empty())) {
    unsigned I = flags == "number1";
    const auto &Args = arr(mi[4]);
    s << ".select (.fpClass 1020 (.input (n:=" << w << ") " << arr(Args[I])[2]
      << ")) (";
  } else if (unsigned Mask = allowedFPClasses(flags)) {
    for (const V &Arg : reverse(arr(mi[4]))) {
      s << ".requireBit (.fpClass " << Mask << " ";
      EmitRead(arr(Arg), true);
      s << ") (";
      ++close;
    }
  } else if (flags == "disjoint" || flags == "nnan!disjoint") {
    s << ".requireBit (.cmp .eq (.bin .and";
    inputs();
    s << ") (.lit 0)) (";
    ++close;
    if (flags == "nnan!disjoint") {
      s << ".requireBit (.fpClass 1020 (.bin .or";
      inputs();
      s << ")) (";
      ++close;
    }
  } else if (flags == "same") {
    s << ".requireBit (.cmp .sge (.bin .xor";
    inputs();
    s << ") (.lit 0)) (";
    ++close;
  } else {
    for (auto it = flags.rbegin(); it != flags.rend(); ++it) {
      s << ".requireBit (.cmp .eq (.overflow ." << *it
        << op.drop_front(2).lower();
      inputs();
      s << ") (.lit 0)) (";
      ++close;
    }
  }
  if (op == "G_AMDGPU_FMED3") {
    const auto &Args = arr(mi[4]);
    s << ".bin .smax (.bin .smin (.input " << arr(Args[0])[2] << ") (.input "
      << arr(Args[2])[2] << ")) (.input " << arr(Args[1])[2] << ")";
    if (flags.empty())
      s << ") (.input " << arr(Args[1])[2] << ")";
    s << std::string(close, ')') << "⟩";
    return;
  }
  if (isFPBound(op)) {
    s << (op.starts_with("G_FMIN") ? ".bin .smin" : ".bin .smax");
  } else if (op == "G_FFREXP") {
    if (integer(mi[5]))
      s << ".frexpExp";
    else
      s << ".frexpMant " << mi[6];
  } else if (op.starts_with(FrexpPrefix)) {
    s << (op.ends_with(".exp") ? ".exponent " : ".fraction ") << mi[3];
  } else if (isOverflowPair(op)) {
    bool Flag = integer(mi[5]);
    if (op.ends_with("E"))
      s << (Flag ? ".carryOut ." : ".carryLow .");
    else
      s << (Flag ? ".overflow ." : ".wrapped .");
    s << op.drop_front(2).drop_back().lower();
  } else if (isDivRem(op)) {
    s << ".division " << (op.starts_with("G_S") ? "true" : "false") << " true "
      << (integer(mi[5]) ? "true" : "false");
  } else if (isDivision(op))
    s << ".division " << (op.starts_with("G_S") ? "true" : "false") << " false "
      << (op.ends_with("REM") ? "true" : "false");
  else if (Name == "G_FCMP" || Name == "G_IS_FPCLASS") {
    // Keep the widening inside each instruction so vector lanes retain
    // their consecutive register locations.
    if (w == 32) {
      s << ".resize false (";
      ++close;
    }
    s << (Name == "G_FCMP" ? ".fcmp " : ".fpClass ") << Imm;
  } else if (op.starts_with("G_ICMP:"))
    s << ".cmp ." << op.drop_front(7);
  else if (op == "G_ORC_B")
    s << ".orc";
  else if (op.starts_with("G_SEXT_INREG:"))
    s << ".sextInReg " << op.split(':').second;
  else if (op == "G_FNEG" || op == "G_FABS")
    s << ".fpSign " << (op == "G_FNEG" ? "true" : "false");
  else if (op == "G_FLDEXP")
    s << ".ldexp";
  else if (op == "G_FCOPYSIGN")
    s << ".copySign";
  else if (op == "G_SELECT")
    s << ".select";
  else if (op == "G_AMDGPU_COPY_SCC_VCC" || op == "G_AMDGPU_COPY_VCC_SCC")
    s << ".resize false";
  else if (const auto *Value = valueOpcode(op))
    s << Value->Term;
  else
    require(op == "COPY" || op == "G_CONSTANT" || op == "G_FCANONICALIZE",
            "no program term for " + op);
  for (auto &v : arr(mi[4])) {
    auto &a = arr(v);
    s << " ";
    if (a[0] == "lit") {
      s << "(.lit 0x" << *a[2].getAsString();
      // The width of a shift amount does not follow from the result.
      if (op == "G_LSHR")
        s << "#" << a[1];
      s << ")";
    } else
      EmitRead(a);
  }
  if (flags == "number0" || flags == "number1")
    s << ") (.input " << arr(arr(mi[4])[flags == "number0"])[2] << ")";
  s << std::string(close, ')') << "⟩";
}
void emitProgram(raw_ostream &s, StringRef name, const O &p) {
  s << "def " << name << " : Program := ⟨[⟨[\n";
  bool first = true;
  for (auto &v : array(p, "insts")) {
    if (!first)
      s << ",\n";
    first = false;
    emitInstruction(s, arr(v));
  }
  s << "], ";
  emitReturn(s, p);
}
void emitReturnJump(raw_ostream &OS, const O &Program) {
  OS << ".ret \"" << str(Program, "terminal") << "\" [";
  if (auto *list = Program.getArray("observations")) {
    unsigned k = 0;
    for (auto &v : *list) {
      if (k++)
        OS << ",";
      OS << "(" << arr(v)[0] << "," << arr(v)[1] << ")";
    }
  } else
    OS << "(" << num(Program, "width") << "," << num(Program, "location")
       << ")";
  OS << "]";
}
void emitReturn(raw_ostream &OS, const O &Program) {
  emitReturnJump(OS, Program);
  OS << "⟩], by decide⟩\n";
}
void emitWaveClaim(raw_ostream &S, const O &Wave, bool Choice, bool Negative) {
  const auto &Selector = array(Wave, "selectors").front();
  S << "def selector : Option Nat := ";
  if (Selector == V(nullptr))
    S << "none";
  else
    S << "some " << 1048576 + integer(Selector);
  StringRef Machine = Choice ? ".machine" : ".machine.nondet";
  S << "\ntheorem programVerified : " << (Negative ? "¬" : "")
    << "AMDGPU.WaveRead.Refines " << num(Wave, "width") << " selector beforeP"
    << Machine << " afterP" << Machine
    << " Program.init Program.init ObsRefines :=";
}
void emitWaveProof(raw_ostream &S, const O &Wave, bool Choice) {
  emitWaveClaim(S, Wave, Choice, /*Negative=*/false);
  S << "\n  AMDGPU.WaveRead.lift _ _ sourceVerified\n";
}
void emitBadReturn(raw_ostream &S, const O *Wave, StringRef Returns) {
  // The kernel checks that the counterexample satisfies the entry contract.
  S << R"(def zbad : Regs := fun w i => witness.env.read w (i - 1048576)
theorem legal : GMIR.EntryContract.Holds entryContract zbad :=
  GMIR.EntryContract.of_values (by decide +kernel)
)";
  if (Wave) {
    emitWaveClaim(S, *Wave, /*Choice=*/false, /*Negative=*/true);
    S << R"( by
  intro h
  have hr := AMDGPU.WaveRead.onSplat h (by decide) zbad (by decide +kernel)
  obtain ⟨x,hx,rel⟩ := (refines_nondet_iff.mp hr).1 _ ()";
  } else {
    S << R"(theorem programVerified : ¬beforeP.RefinesOn afterP (GMIR.EntryContract.Holds entryContract) := by
  intro h
  obtain ⟨x,hx,rel⟩ := h.returns zbad legal _ ()";
  }
  S << Returns << " zbad)\n";
}
// The binding and the program read the operands of a field independently. A
// program with an operation that has a result on a range of operands only needs
// the claim about ranges, so a binding without this claim is an internal error.
void requireRanges(const V &Value) {
  if (const auto *Object = Value.getAsObject()) {
    if (!Object->get("ranged"))
      for (const auto &Entry : *Object)
        requireRanges(Entry.second);
    return;
  }
  const auto *Row = Value.getAsArray();
  if (!Row)
    return;
  if (Row->size() >= 5)
    if (auto Op = (*Row)[3].getAsString()) {
      const auto *Args = (*Row)[4].getAsArray();
      bool Field = (*Op == "G_UBFX" || *Op == "G_SBFX") && Args &&
                   Args->size() == 3 &&
                   (arr((*Args)[1])[0] == "read" ||
                    arr((*Args)[2])[0] == "read");
      require(!Field && *Op != "G_SMULFIX:0" && *Op != "G_UMULFIX:0",
              *Op + ": the claim does not state the range of its operands");
      return;
    }
  for (const auto &Item : *Row)
    requireRanges(Item);
}
// The two programs and their inputs, for a claim that also says that each
// operation has operands in its range (GMIR/InRange.lean).
void emitRangedPrograms(raw_ostream &S, const A &Pair, const A &Inputs) {
  S << "open RegionCore\n";
  emitProgram(S, "beforeP", obj(Pair[0]));
  emitProgram(S, "afterP", obj(Pair[1]));
  S << "def beforeInsts := (beforeP.blocks[0]'(by decide)).insts\n"
       "def afterInsts := (afterP.blocks[0]'(by decide)).insts\n"
       "def ins : List (Nat × Nat × Nat) := [";
  for (auto [I, Width] : llvm::enumerate(Inputs))
    S << (I ? ",(" : "(") << Width << "," << 1048576 + I << "," << 1048576 + I
      << ")";
  S << "]\n";
}
void linkRangedProgram(raw_ostream &S, const A &Pair, const A &Inputs,
                       bool Refute) {
  const auto &Old = obj(Pair[0]), &New = obj(Pair[1]);
  for (auto Key : {"width", "location", "terminal", "observations"})
    require((Old.get(Key) ? *Old.get(Key) : V(nullptr)) ==
                (New.get(Key) ? *New.get(Key) : V(nullptr)),
            "incompatible observation");
  if (Refute) {
    emitEntryContract(S, Inputs);
    S << "def badValues : List (Nat × Nat × Nat) := [";
    for (auto [I, Width] : llvm::enumerate(Inputs))
      S << (I ? ",(" : "(") << Width << "," << 1048576 + I
        << ",nativeWitnessInputs[" << I << "]?.getD 0)";
    // The four readings of an operation without a result agree here, because
    // each such operation has defined operands in its range.
    S << R"(]
def zbad : Regs := entryRegs badValues
theorem programVerified : beforeP.RefutedInRangeOn afterP (GMIR.EntryContract.Holds entryContract) zbad :=
  ⟨GMIR.EntryContract.of_values (by decide +kernel),
    Program.not_refinesInSomeAt (eo:=.stop 32) (ends:=fun _ => .stop 32) (by decide +kernel),
    ChoiceProgram.decidedAt_of_decides (fuel:=32) (by decide +kernel),
    ChoiceProgram.decidedAt_of_decides (fuel:=32) (by decide +kernel)⟩
)";
    return;
  }
  S << "def outs : List (Nat × Nat × Nat) := [";
  if (const auto *List = Old.getArray("observations"))
    interleaveComma(*List, S, [&](const V &Value) {
      S << "(" << arr(Value)[0] << "," << arr(Value)[1] << "," << arr(Value)[1]
        << ")";
    });
  else
    S << "(" << num(Old, "width") << "," << num(Old, "location") << ","
      << num(Old, "location") << ")";
  // Each condition of the new side is the condition of the old side with the
  // same number, also with exchanged factors of a product. The
  // tactic asks the kernel at once, so a failure selects the next form.
  S << "]\ndef pre : Rel := {}\ndef post : Rel := {kill := 2^"
    << std::max(array(Old, "insts").size(), array(New, "insts").size())
    << R"(-1, pairs := outs}
theorem link : regionRule beforeInsts afterInsts ins [] [] outs = rewrite := by kernel_rfl
theorem bodySim : InstsSim pre beforeInsts afterInsts post :=
  InstsSim.region (ins:=ins) (ca:=[]) (cb:=[]) (outs:=outs) (link ▸ verified) (by decide +kernel)
def sameNeeds (exchanged : Bool) : List (Nat × Bool) :=
  (List.range (newNeeds afterInsts ins []).length).map fun k => (k, exchanged)
theorem eachSim : EachSim pre beforeInsts afterInsts post := by
  first
  | exact EachSim.plain bodySim (by decide +kernel)
  | exact EachSim.region (ins:=ins) (ca:=[]) (cb:=[]) (ks:=sameNeeds false) bodySim (by kernel_rfl_or_fail) (by decide +kernel)
  | exact EachSim.region (ins:=ins) (ca:=[]) (cb:=[]) (ks:=sameNeeds true) bodySim (by kernel_rfl_or_fail) (by decide +kernel)
theorem programVerified : beforeP.RefinesInRange afterP :=
  ⟨Program.refinesInEach_of_blocks (fun _ => pre) (by decide)
      (.cons (.mk eachSim (by decide +kernel)) (.nil 1)),
    ChoiceProgram.inRange_of_rangesOK (T:=definedRegisters beforeInsts) (Γ:=[]) (by decide +kernel),
    ChoiceProgram.inRange_of_rangesOK (T:=definedRegisters afterInsts) (Γ:=[]) (by decide +kernel)⟩
)";
}
void linkProgram(raw_ostream &s, const A &pair, const A &inputs, bool refute,
                 const O *plan, bool Division, const O *Wave) {
  auto &a = obj(pair[0]), &b = obj(pair[1]);
  for (auto key : {"width", "location", "terminal"})
    require(field(a, key) == field(b, key), "incompatible observation");
  auto w = num(a, "width");
  s << "\nopen RegionCore\n";
  bool large = plan && std::max(array(a, "insts").size(),
                                array(b, "insts").size()) > 512;
  if (!large) {
    emitProgram(s, "beforeP", a);
    emitProgram(s, "afterP", b);
  }
  if (plan) {
    auto first = num(*plan, "prefix"), last = num(*plan, "suffix");
    auto chunk = [&](StringRef name, const O &p, unsigned start, unsigned end) {
      auto &insts = array(p, "insts");
      s << "def " << name << " : List Inst := [\n";
      for (unsigned i = start; i < end; i++) {
        if (i > start)
          s << ",\n";
        emitInstruction(s, arr(insts[i]));
      }
      s << "]\n";
    };
    auto n = array(a, "insts").size(), m = array(b, "insts").size();
    if (!large)
      chunk("prefixCode", a, 0, first);
    chunk("oldBody", a, first, n - last);
    chunk("newBody", b, first, m - last);
    if (!large)
      chunk("suffixCode", a, n - last, n);
    s << "def ins : List (Nat × Nat × Nat) := [";
    unsigned k = 0;
    for (auto &v : array(*plan, "inputs")) {
      if (k++)
        s << ",";
      auto &t = arr(v);
      s << "(" << t[0] << "," << t[1] << "," << t[2] << ")";
    }
    auto &out = array(*plan, "output");
    s << "]\ndef outs : List (Nat × Nat × Nat) := [(" << out[0] << "," << out[1]
      << "," << out[2] << ")]\n"
      << "def pre : Rel := {}\ndef post : Rel := {kill := 0";
    for (auto &i : array(*plan, "kill"))
      s << " + 2^" << i;
    s << ", pairs := outs}\n";
    if (large) {
      auto &l = array(a, "insts"), &r = array(b, "insts");
      auto equal = [&](unsigned i, unsigned j) {
        auto &x = arr(l[i]), &y = arr(r[j]);
        require(x.size() == y.size() &&
                    std::equal(x.begin() + 1, x.end(), y.begin() + 1),
                "mismatched context");
      };
      for (unsigned k = 0; k < first; k++)
        equal(k, k);
      for (unsigned k = 0; k < last; k++)
        equal(n - k - 1, m - k - 1);
      emitContext(s, "prefix", "pre", l, 0, first);
      emitContext(s, "suffix", "post", l, n - last, n);
      for (bool Old : {true, false}) {
        s << "def " << (Old ? "beforeP" : "afterP")
          << " : Program := ⟨[⟨prefixCode ++ (" << (Old ? "oldBody" : "newBody")
          << " ++ suffixCode),";
        emitReturnJump(s, Old ? a : b);
        s << "⟩],by decide⟩\n";
      }
    }
    s << R"(theorem link : regionRule oldBody newBody ins [] [] outs = rewrite := rfl
)";
    if (!large)
      s << "theorem prefixSim : InstsSim pre prefixCode prefixCode pre :=\n  "
           "InstsSim.same (by decide +kernel)\n";
    s << R"(theorem bodySim : InstsSim pre oldBody newBody post :=
  InstsSim.region (ins:=ins) (ca:=[]) (cb:=[]) (outs:=outs) (link ▸ verified) (by decide +kernel)
)";
    if (!large)
      s << "theorem suffixSim : InstsSim post suffixCode suffixCode post :=\n  "
           "InstsSim.same (by decide +kernel)\n";
    if (large) {
      // Keep the final block proof parametric so Lean does not unfold a
      // multi-thousand instruction list while checking the terminal jump.
      s << "theorem closeProgram {a b : List Inst} (ok : InstsSim pre a b "
           "post) :\n";
      for (bool Old : {true, false}) {
        s << (Old ? "    Program.Refines " : "                    ") << "⟨[⟨"
          << (Old ? "a" : "b") << ",";
        emitReturnJump(s, Old ? a : b);
        s << "⟩],by rfl⟩" << (Old ? "\n" : " :=\n");
      }
      s << R"(  Program.refines_of_blocks (fun _ => pre) (by decide)
    (.cons (.mk ok (by decide +kernel)) (.nil 1))
theorem programVerified : beforeP.Refines afterP :=
  closeProgram (a := prefixCode ++ (oldBody ++ suffixCode))
    (b := prefixCode ++ (newBody ++ suffixCode))
    (prefixSim.append (bodySim.append suffixSim))
)";
      return;
    }
    s << R"(theorem programVerified : beforeP.Refines afterP :=
  Program.refines_of_blocks (fun _ => pre) (by decide)
    (.cons (.mk (prefixSim.append (bodySim.append suffixSim)) (by decide +kernel)) (.nil 1))
)";
    return;
  }

  if (!refute) {
    // Use GMIR's proved symbolic execution and lockstep composition. One
    // checked equality binds the complete instruction lists to the rule.
    s << R"(def beforeInsts := (beforeP.blocks[0]'(by decide)).insts
def afterInsts := (afterP.blocks[0]'(by decide)).insts
def ins : List (Nat × Nat × Nat) := [)";
    for (unsigned i = 0; i < inputs.size(); ++i) {
      if (i)
        s << ",";
      s << "(" << integer(inputs[i]) << "," << 1048576 + i << "," << 1048576 + i
        << ")";
    }
    s << "]\ndef outs : List (Nat × Nat × Nat) := [";
    if (auto *list = a.getArray("observations")) {
      require(field(a, "observations") == field(b, "observations"),
              "different return locations");
      unsigned k = 0;
      for (auto &v : *list) {
        if (k++)
          s << ",";
        s << "(" << arr(v)[0] << "," << arr(v)[1] << "," << arr(v)[1] << ")";
      }
    } else
      s << "(" << w << "," << num(a, "location") << "," << num(a, "location")
        << ")";
    s << "]\n"
      << "def pre : Rel := {}\ndef post : Rel := {kill := 2^"
      << std::max(array(a, "insts").size(), array(b, "insts").size())
      << "-1, pairs := outs}\n";
    if (Division)
      s << R"(def cs := oldConds beforeInsts ins []
def ct := newConds afterInsts ins []
theorem link : guardRule (pick cs (List.range cs.length)) ct
    (regionRule beforeInsts afterInsts ins [] [] outs) = rewrite := rfl
theorem bodySim : InstsSim pre beforeInsts afterInsts post :=
  InstsSim.traps (ins:=ins) (ca:=[]) (cb:=[]) (outs:=outs) (ct:=ct)
    (is:=List.range cs.length) (us:=[]) (ks:=List.range ct.length)
    (guardRule_valid.mp (link ▸ verified)) rfl (by decide +kernel)
)";
    else
      s << R"(theorem link : regionRule beforeInsts afterInsts ins [] [] outs = rewrite := by kernel_rfl
theorem bodySim : InstsSim pre beforeInsts afterInsts post :=
  InstsSim.region (ins:=ins) (ca:=[]) (cb:=[]) (outs:=outs) (link ▸ verified) (by decide +kernel)
)";
    s << "theorem " << (Wave ? "sourceVerified" : "programVerified")
      << R"( : beforeP.Refines afterP :=
  Program.refines_of_blocks (fun _ => pre) (by decide)
    (.cons (.mk bodySim (by decide +kernel)) (.nil 1))
)";
    if (Wave)
      emitWaveProof(s, *Wave, false);
    return;
  }
  emitEntryContract(s, inputs);
  if (a.getArray("observations"))
    return refuteTuple(s, a, Wave);
  s << "def observation (x : Value " << w << ") : Obs := ⟨\""
    << str(a, "terminal") << "\", [⟨" << w << "," << num(a, "location")
    << ",x⟩]⟩\n"
    << "def argsOf (z : Regs) : Env := Regs.env (fun w i => z w (1048576+i))\n"
    << "def output := rewrite.outputs[0]'(by decide)\n"
    << "def lhs (z : Regs) : Value " << w << " := output.src.eval (argsOf z)\n"
    << "def rhs (z : Regs) : Value " << w << " := output.dst.eval (argsOf z)\n"
    << R"(theorem leftReturns (z : Regs) :
    beforeP.machine.Returns (Program.init z) (observation (lhs z)) :=
  Machine.Returns.of_step (M := beforeP.machine) rfl
theorem rightReturns (z : Regs) :
    afterP.machine.Returns (Program.init z) (observation (rhs z)) :=
  Machine.Returns.of_step (M := afterP.machine) rfl
)";
  emitBadReturn(s, Wave, "leftReturns");
  s << R"(  cases Machine.Returns.unique hx (rightReturns zbad)
  obtain ⟨_, ⟨_, ⟨_, hval⟩⟩, _⟩ := rel
  change Refines (lhs zbad) (rhs zbad) at hval
  have bad : ((lhs zbad) != .poison && (lhs zbad) != (rhs zbad)) = true := by decide
  generalize lhs zbad = a, rhs zbad = b at hval bad
  cases a <;> cases b <;> simp_all [Refines]
)";
}
} // namespace mir
