#include "Licence.h"
#include "Preserved.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/CodeGen/MachineInstr.h"
#include "llvm/IR/IntrinsicsAMDGPU.h"
// Operations without a bit-exact meaning in LLVM. Each result becomes a read of
// a slot, an entry value of the ordinary function proof. GMIR/Opaque.lean
// proves the claim about the operations from that proof. Lean checks the match
// of the operations, their operands and the order of the events. A wrong slot
// here can lose a proof but cannot make one.
namespace mir {
bool isOpaqueFunction(StringRef Op) {
  static const std::set<StringRef> Names = {
      "G_FSIN", "G_FCOS", "G_FTAN", "G_FASIN", "G_FACOS", "G_FATAN", "G_FATAN2",
      "G_FSINH", "G_FCOSH", "G_FTANH", "G_FEXP", "G_FEXP2", "G_FEXP10",
      "G_FLOG", "G_FLOG2", "G_FLOG10", "G_FPOW", "G_FPOWI", "G_FSINCOS",
      // The order of the steps is free, so one operand has several results.
      "G_VECREDUCE_FADD", "G_VECREDUCE_FMUL", "G_VECREDUCE_FMAX",
      "G_VECREDUCE_FMIN", "G_VECREDUCE_FMAXIMUM", "G_VECREDUCE_FMINIMUM",
      "G_VECREDUCE_FMAXIMUMNUM", "G_VECREDUCE_FMINIMUMNUM"};
  return Names.count(Op) || Op == InBoundsCheck;
}

// Each intrinsic here is a PureIntrinsic in IntrinsicsAMDGPU.td: it does not
// access memory, has no side effect and is not convergent. Its result depends
// only on the operands, the CPU and the floating-point mode. Do not add an
// intrinsic that reads another state or another lane. Some have steps in
// Expand.cpp, and a function gets here only if these steps have no binding. The
// two sides are bound together, so both have the steps or neither has them.
static const O *opaqueIntrinsic(const O &MI) {
  if (str(MI, "mnemonic") != "G_INTRINSIC")
    return nullptr;
  const auto &Ops = array(MI, "operands");
  auto It = llvm::find_if(
      Ops, [](const V &Op) { return obj(Op).get("intrinsicID") != nullptr; });
  if (It == Ops.end())
    return nullptr;
  switch (num(obj(*It), "intrinsicID")) {
  case Intrinsic::amdgcn_cos:
  case Intrinsic::amdgcn_div_fixup:
  case Intrinsic::amdgcn_div_fmas:
  case Intrinsic::amdgcn_div_scale:
  case Intrinsic::amdgcn_exp2:
  case Intrinsic::amdgcn_fdiv_fast:
  case Intrinsic::amdgcn_fma_legacy:
  case Intrinsic::amdgcn_fmed3:
  case Intrinsic::amdgcn_fmul_legacy:
  case Intrinsic::amdgcn_fract:
  case Intrinsic::amdgcn_log:
  case Intrinsic::amdgcn_rcp:
  case Intrinsic::amdgcn_rcp_legacy:
  case Intrinsic::amdgcn_rsq:
  case Intrinsic::amdgcn_rsq_clamp:
  case Intrinsic::amdgcn_sin:
  case Intrinsic::amdgcn_sqrt:
    return &obj(*It);
  default:
    return nullptr;
  }
}
// G_FLDEXP: "If the first argument is NaN or infinite, the same value is
// returned" (LangRef, llvm.ldexp) does not say if the bits of the NaN stay.
// G_AMDGPU_RCP_IFLAG selects V_RCP_IFLAG_F32, which has no memory access, no
// side effect and no other operand, as llvm.amdgcn.rcp. So each is a function
// of its operands, the CPU and the floating-point mode.
static bool isOpaqueValue(const O &MI, bool Partial) {
  auto Op = str(MI, "mnemonic");
  return isOpaqueFunction(Op) || isApproximate(MI) || opaqueIntrinsic(MI) ||
         (Partial && isPartialOperation(Op));
}

// The instruction that computes the result is different for each CPU, and it
// reads the mode register.
static void printDeviceState(raw_ostream &OS, const O &Facts) {
  const auto &Mode = object(Facts, "amdgpu");
  OS << " " << str(Facts, "cpu");
  for (const auto *Key :
       {"fp32Input", "fp32Output", "fp64FP16Input", "fp64FP16Output"})
    OS << " " << str(Mode, Key);
  for (const auto *Key : {"ieee", "dx10Clamp"})
    OS << " " << Key << "=" << flag(Mode, Key);
}

// A named register can be the mode register, and a target intrinsic can write
// it. The legalizer of AMDGPU writes it with S_SETREG_IMM32_B32 or
// S_DENORM_MODE, which define $mode.
static bool changesFPMode(const O &MI) {
  auto Name = str(MI, "mnemonic");
  StringRef Op = Name;
  return Op.starts_with("G_SET_") || Op.starts_with("G_RESET_") ||
         Op == "G_WRITE_REGISTER" || Op == "G_INTRINSIC_W_SIDE_EFFECTS" ||
         Op == "G_INTRINSIC_CONVERGENT_W_SIDE_EFFECTS" ||
         llvm::any_of(array(MI, "operands"), [](const V &Arg) {
           return obj(Arg).getString("phys") == "MODE" && flag(obj(Arg), "def");
         });
}
// The other instructions run only in the active lanes. Some intrinsics write
// the execution mask, for example llvm.amdgcn.init.exec. Accept only the
// barriers, which keep it.
static bool keepsExecutionMask(StringRef Intrinsic) {
  return Intrinsic.starts_with("llvm.amdgcn.s.barrier") ||
         Intrinsic == "llvm.amdgcn.wave.barrier";
}
// Include each operation whose model or LLVM meaning takes the default mode.
static bool usesFPMode(StringRef Op) {
  if (Op == "G_FENCE" || Op == "G_FSHL" || Op == "G_FSHR" || Op == "G_FREEZE" ||
      Op == "G_FRAME_INDEX" || Op == "G_FCONSTANT" || Op == "G_FNEG" ||
      Op == "G_FABS" || Op == "G_FCOPYSIGN" || isOpaqueEvent(Op))
    return false;
  return Op.starts_with("G_F") || Op.starts_with("G_STRICT_") ||
         Op.starts_with("G_INTRINSIC") || Op.starts_with("G_AMDGPU_") ||
         Op.starts_with("G_VECREDUCE_") || Op.contains("TOFP");
}

namespace {
struct Unit {
  bool Event;
  std::string Name, Key;
  A Args, Dsts, Widths;
  unsigned MI, Slot = 0;
};
struct Side {
  const Graph &G;
  bool Partial;
  StringRef MIR, Module;
  std::string Error;
  std::map<unsigned, std::string> Types;
  std::map<unsigned, IntegerShape> Shapes;
  std::map<unsigned, std::vector<unsigned>> Values;
  std::vector<Unit> Units;

  bool fail(unsigned I, const Twine &Why) {
    Error = (G.nodes[I].op + ": " + Why).str();
    return false;
  }

  // The snapshot does not have the name of a register in metadata. Find the
  // text of the same instruction and the only definition of its operand.
  std::string registerName(unsigned I) const {
    const auto &Op = G.nodes[I].op;
    unsigned Skip = 0, Count = 0;
    for (unsigned K = 0; K < G.nodes.size(); ++K)
      if (G.nodes[K].op == Op) {
        Skip += K < I;
        ++Count;
      }
    SmallVector<StringRef> Lines;
    MIR.split(Lines, '\n');
    StringRef Operand;
    unsigned Found = 0;
    for (StringRef Line : Lines) {
      auto [Before, After] = Line.split(Op + " ");
      if (Before.size() == Line.size())
        continue;
      if (Found++ == Skip)
        Operand = After.take_until([](char C) { return C == ',' || C == ' '; });
    }
    unsigned ID;
    if (Found != Count || !Operand.consume_front("!") ||
        Operand.getAsInteger(10, ID))
      return {};
    auto Prefix = "!" + std::to_string(ID) + " = !{!\"";
    SmallVector<StringRef> Text;
    Module.split(Text, '\n');
    StringRef Name;
    for (StringRef Line : Text) {
      Line = Line.trim();
      if (!Line.consume_front(Prefix))
        continue;
      if (!Name.empty() || !Line.consume_back("\"}") || Line.empty() ||
          !llvm::all_of(Line, [](char C) { return isAlnum(C) || C == '_'; }))
        return {};
      Name = Line;
    }
    return Name.str();
  }

  bool operands(unsigned I, std::string &Name, std::vector<unsigned> &Defs,
                std::vector<unsigned> &Uses) {
    const auto &MI = G.mi(I);
    for (const auto *Key : {"bundlePred", "bundleSucc", "debug", "call",
                            "branch", "terminator", "return", "barrier"})
      if (flag(MI, Key))
        return fail(I, "unsupported instruction role");
    raw_string_ostream OS(Name);
    OS << G.nodes[I].op;
    for (auto [J, Arg] : llvm::enumerate(array(MI, "operands"))) {
      const auto &Op = obj(Arg);
      if (Op.get("def")) {
        auto Reg = Op.getInteger("vreg");
        if (!Reg || flag(Op, "implicit") || flag(Op, "undef") ||
            flag(Op, "internal") || flag(Op, "earlyClobber") ||
            flag(Op, "debug") || num(Op, "sub") || Op.get("tiedTo") ||
            !Shapes.count(*Reg) || !Shapes.at(*Reg).Width)
          return fail(I, "unsupported register operand");
        (flag(Op, "def") ? Defs : Uses).push_back(*Reg);
        if (isOpaqueEvent(G.nodes[I].op))
          OS << (flag(Op, "def") ? " def " : " ") << Types.at(*Reg);
        continue;
      }
      if (num(Op, "targetFlags"))
        return fail(I, "unsupported operand flags");
      if (auto Imm = Op.getString("imm"))
        OS << " " << *Imm;
      else if (auto Intrinsic = Op.getString("intrinsic")) {
        bool Pure = opaqueIntrinsic(MI);
        if (!Pure && !keepsExecutionMask(*Intrinsic))
          return fail(I, *Intrinsic + " can have an effect without a model");
        OS << " " << *Intrinsic << "#" << num(Op, "intrinsicID");
        // V_DIV_FIXUP_F16 also reads the bit FP16_OVFL, which the facts do not
        // have. Both sides start with an equal bit, and bindOpaque refuses a
        // function that writes the mode register.
        if (Pure)
          printDeviceState(OS, G.facts);
      } else if (G.nodes[I].op == "G_READ_REGISTER" ||
                 G.nodes[I].op == "G_WRITE_REGISTER") {
        auto Reg = registerName(I);
        if (Reg.empty())
          return fail(I, "the name of the register is not known");
        // The other instructions run only in the active lanes.
        if (G.nodes[I].op == "G_WRITE_REGISTER" &&
            StringRef(Reg).starts_with("exec"))
          return fail(I, "a write of the execution mask");
        OS << " " << Reg;
      } else
        return fail(I, "unsupported operand kind");
    }
    if (isReciprocal(G.nodes[I].op))
      printDeviceState(OS, G.facts);
    if (const auto *Extra = MI.getObject("extra")) {
      if (const auto *Other = Extra->getArray("other"))
        return fail(I,
                    "unsupported attribute " + *Other->front().getAsString());
      OS << " " << bytes(V(O(*Extra)));
    }
    if (num(MI, "mmoCount"))
      OS << " memory " << bytes(V(A(array(MI, "memory"))));
    if (unsigned Flags = num(MI, "flags"))
      OS << " flags " << Flags;
    return true;
  }

  bool read(std::map<std::string, unsigned> &Numbers) {
    for (const auto &Reg : array(G.facts, "vregs")) {
      const auto &R = obj(Reg);
      unsigned ID = num(R, "vreg");
      auto Type = R.getString("llt").value_or("").str();
      IntegerShape Shape = integerShape(Type, 1024);
      if (const auto *Ptr = R.getObject("pointer"))
        Shape = {Ptr->get("lanes") ? num(*Ptr, "lanes") : 1,
                 num(*Ptr, "width")};
      Types.emplace(ID, std::move(Type));
      Shapes.emplace(ID, Shape);
    }
    auto Number = [&](const Twine &Key) {
      return Numbers.emplace(Key.str(), Numbers.size()).first->second;
    };
    std::optional<unsigned> First, Last;
    std::set<std::string> Written;
    for (unsigned I = 0; I < G.nodes.size(); ++I) {
      if (isDebugValue(G, I))
        continue;
      const auto &N = G.nodes[I];
      const auto &MI = G.mi(I);
      const auto &Ops = array(MI, "operands");
      if (isOpaqueValue(MI, Partial) || isOpaqueEvent(N.op)) {
        if (isOpaqueEvent(N.op)) {
          First = First.value_or(I);
          Last = I;
          Written.clear();
        }
        if (!apply(I, Number))
          return false;
        continue;
      }
      for (const auto &Arg : Ops)
        if (auto Phys = obj(Arg).getString("phys"))
          if (flag(obj(Arg), "def"))
            Written.insert(Phys->str());
      number(I, Number);
    }
    if (!Last)
      return true;
    // An event can read or change a register. So each entry read is before the
    // events, each write is after them, and the return observes no other
    // register.
    unsigned End = G.executableEnd();
    for (unsigned I = 0; I < End; ++I)
      for (const auto &Arg : array(G.mi(I), "operands")) {
        const auto &Op = obj(Arg);
        auto Phys = Op.getString("phys");
        if (!Phys || flag(Op, "undef"))
          continue;
        bool Return = I + 1 == End && !flag(Op, "def");
        if (Return ? !Written.count(Phys->str())
                   : (flag(Op, "def") ? I < *Last : I > *First))
          return fail(*Last,
                      "an event can read or change the register " + *Phys);
      }
    return true;
  }

  // Equal numbers are a proposal that two values are equal. Lanes that keep
  // their value get the number of their source.
  template <typename T> void number(unsigned I, T Number) {
    const auto &N = G.nodes[I];
    const auto &Ops = array(G.mi(I), "operands");
    std::vector<unsigned> Defs, Uses;
    std::string Text = N.op + " " + std::to_string(num(G.mi(I), "flags"));
    std::string Phys;
    for (const auto &Arg : Ops) {
      const auto &Op = obj(Arg);
      if (auto Reg = Op.getInteger("vreg")) {
        if (flag(Op, "def"))
          Defs.push_back(*Reg);
        else
          Uses.push_back(*Reg);
        continue;
      }
      if (auto Reg = Op.getString("phys"))
        Phys = Reg->str();
      O Rest = Op;
      for (const auto *Key : {"kill", "dead", "defOrdinal"})
        Rest.erase(Key);
      Text += " " + bytes(V(std::move(Rest)));
    }
    std::vector<unsigned> All;
    bool LaneWise = N.op != "G_SHUFFLE_VECTOR";
    for (unsigned Reg : Uses) {
      const auto &Lanes = Values[Reg];
      All.insert(All.end(), Lanes.begin(), Lanes.end());
    }
    for (auto [R, Reg] : llvm::enumerate(Defs)) {
      auto Shape = Shapes.at(Reg);
      auto &Lanes = Values[Reg];
      bool Keeps = N.op == "G_BUILD_VECTOR" || N.op == "G_CONCAT_VECTORS" ||
                   (N.op == "COPY" && Uses.size() == 1);
      if (Keeps && All.size() == Shape.Count) {
        Lanes = All;
        continue;
      }
      if (N.op == "G_UNMERGE_VALUES" && Uses.size() == 1 &&
          Shapes.at(Uses[0]).Width == Shape.Width &&
          All.size() == Defs.size() * Shape.Count) {
        auto Start = All.begin() + R * Shape.Count;
        Lanes.assign(Start, Start + Shape.Count);
        continue;
      }
      for (unsigned K = 0; K < Shape.Count; ++K) {
        std::string Key =
            Text + " " + std::to_string(R) + " " + std::to_string(Shape.Width);
        bool ByLane = LaneWise && llvm::all_of(Uses, [&](unsigned Use) {
                        unsigned Count = Shapes.at(Use).Count;
                        return Count == 1 || Count == Shape.Count;
                      });
        for (unsigned Use : Uses) {
          const auto &From = Values[Use];
          Key += " [";
          if (ByLane && !From.empty())
            Key += std::to_string(From[From.size() == 1 ? 0 : K]);
          else
            for (unsigned X : From)
              Key += " " + std::to_string(X);
          Key += "]";
        }
        if (!ByLane || !Phys.empty())
          Key += " lane " + std::to_string(K);
        Lanes.push_back(Number(Key));
      }
    }
  }

  // The name has each immediate but not its place. So only div.scale can have
  // one, and it must be the last operand. IntrinsicsAMDGPU.td: div.scale has a
  // second result with one bit, and div.fmas a last operand with one bit.
  bool intrinsicOperands(unsigned I, unsigned ID, ArrayRef<unsigned> Defs,
                         ArrayRef<unsigned> Uses) const {
    const auto &Ops = array(G.mi(I), "operands");
    bool Scale = ID == Intrinsic::amdgcn_div_scale;
    if (Defs.size() != (Scale ? 2 : 1) ||
        Ops.size() != Defs.size() + 1 + Uses.size() + Scale)
      return false;
    auto IsFlag = [&](unsigned Reg) {
      return Shapes.at(Reg).Count == 1 && Shapes.at(Reg).Width == 1;
    };
    if (ID == Intrinsic::amdgcn_div_fmas)
      return Uses.size() == 4 && IsFlag(Uses[3]);
    auto Choice = obj(Ops.back()).getString("imm");
    return !Scale || (Uses.size() == 2 && IsFlag(Defs[1]) &&
                      (Choice == "0" || Choice == "1"));
  }

  template <typename T> bool apply(unsigned I, T Number) {
    std::string Name;
    std::vector<unsigned> Defs, Uses;
    if (!operands(I, Name, Defs, Uses))
      return false;
    bool Event = isOpaqueEvent(G.nodes[I].op);
    unsigned Lanes = 1;
    bool Reduction = StringRef(G.nodes[I].op).starts_with("G_VECREDUCE_");
    if (Reduction) {
      if (Defs.size() != 1 || Uses.size() != 1 ||
          Shapes.at(Uses[0]).Count < 2 ||
          Types.at(Uses[0]) != "<" + std::to_string(Shapes.at(Uses[0]).Count) +
                                   " x " + Types.at(Defs[0]) + ">")
        return fail(I, "unsupported operands");
      Name += " " + Types.at(Uses[0]);
    } else if (G.nodes[I].op == InBoundsCheck) {
      if (Defs.size() != 1 || Uses.size() != 2 ||
          Shapes.at(Uses[0]).Count != 1 || Shapes.at(Uses[1]).Count != 1)
        return fail(I, "unsupported operands");
      Name += " " + Types.at(Uses[0]) + " " + str(G.mi(I), "origin");
    } else if (!Event) {
      const auto *Target = opaqueIntrinsic(G.mi(I));
      unsigned ID = Target ? num(*Target, "intrinsicID") : 0;
      bool Scale = ID == Intrinsic::amdgcn_div_scale;
      bool Sum = ID == Intrinsic::amdgcn_div_fmas;
      // LLVM applies these operations to each lane. The exponent of G_FPOWI is
      // one scalar for all lanes.
      if (Defs.size() != (G.nodes[I].op == "G_FSINCOS" || Scale ? 2u : 1u) ||
          Uses.empty() || (Target && !intrinsicOperands(I, ID, Defs, Uses)))
        return fail(I, "unsupported operands");
      Lanes = Shapes.at(Defs[0]).Count;
      // IntrinsicsAMDGPU.td gives no meaning to a vector operand, and
      // V_RCP_IFLAG_F32 has one f32 operand.
      if (Lanes != 1 &&
          (G.nodes[I].op == "G_INTRINSIC" || isReciprocal(G.nodes[I].op)))
        return fail(I, "unsupported vector operand");
      for (unsigned Reg : Defs)
        if (!Scale && Types.at(Reg) != Types.at(Defs[0]))
          return fail(I, "unsupported operands");
      if (G.nodes[I].op == "G_FLDEXP" && Uses.size() != 2)
        return fail(I, "unsupported operands");
      for (auto [J, Reg] : llvm::enumerate(Uses)) {
        bool Single = (J && G.nodes[I].op == "G_FPOWI") || (J == 3 && Sum);
        // Each lane of G_FLDEXP has its own exponent.
        bool Exponent = J == 1 && G.nodes[I].op == "G_FLDEXP";
        if (Single     ? Shapes.at(Reg).Count != 1
            : Exponent ? Shapes.at(Reg).Count != Lanes
                       : Types.at(Reg) != Types.at(Defs[0]))
          return fail(I, "unsupported operands");
        StringRef Type = Types.at(Reg);
        if (Type.consume_front("<"))
          Type = Type.split(" x ").second.drop_back();
        Name += (" " + Type).str();
      }
    }
    for (unsigned K = 0; K < Lanes; ++K) {
      Unit U{Event, Name, Name, {}, {}, {}, I};
      auto Add = [&](unsigned Reg, unsigned Lane) {
        U.Args.push_back(A{Reg, Lane});
        const auto &From = Values[Reg];
        U.Key += " " + (Lane < From.size() ? std::to_string(From[Lane])
                                           : std::string("?"));
      };
      for (unsigned Reg : Uses) {
        unsigned Count = Shapes.at(Reg).Count;
        if (!Event && !Reduction)
          Add(Reg, Count == 1 ? 0 : K);
        else
          for (unsigned L = 0; L < Count; ++L)
            Add(Reg, L);
      }
      for (unsigned Reg : Defs)
        for (unsigned L = Event ? 0 : K,
                      E = Event ? Shapes.at(Reg).Count : K + 1;
             L < E; ++L) {
          U.Dsts.push_back(A{Reg, L});
          U.Widths.push_back(Shapes.at(Reg).Width);
        }
      // One unused bit gives an event without a result its place in the code.
      if (U.Dsts.empty())
        U.Widths.push_back(1);
      Units.push_back(std::move(U));
    }
    // Two events can give different results for equal operands. The same is
    // true for the NaN of two equal applications, but the result of an old one
    // can be the result of its partner. Number by occurrence only for events.
    unsigned Occurrence = 0;
    if (Event)
      for (const auto &U : Units)
        Occurrence += U.Event;
    for (auto [R, Reg] : llvm::enumerate(Defs))
      for (unsigned L = 0; L < Shapes.at(Reg).Count; ++L) {
        const auto &U = Units[Units.size() - Lanes + (Event ? 0 : L)];
        std::string Key = "result " + std::to_string(Occurrence) + " " +
                          std::to_string(R) + " " +
                          std::to_string(Event ? L : 0) + " " + U.Key;
        Values[Reg].push_back(Number(Key));
      }
    return true;
  }
};
} // namespace

static void annotate(V &Endpoint, const std::vector<Unit> &Units,
                     const A &Slots) {
  auto &Facts = *Endpoint.getAsObject()->getObject("facts");
  auto &Rows = *Facts.getArray("mi");
  for (const auto &U : Units) {
    auto &MI = *Rows[U.MI].getAsObject();
    if (!MI.getArray("opaque"))
      MI["opaque"] = A{};
    MI.getArray("opaque")->push_back(O{{"event", U.Event},
                                       {"name", U.Name},
                                       {"slot", U.Slot},
                                       {"args", A(U.Args)},
                                       {"dsts", A(U.Dsts)},
                                       {"widths", A(U.Widths)}});
  }
  Facts["opaqueSlots"] = A(Slots);
}

std::optional<OpaquePair> bindOpaque(const Pair &P, bool Partial) {
  Graph Old(P.old), New(P.now);
  OpaquePair Result{P, {}, {}, {}};
  bool Pure = false, Events = false, Target = false;
  std::string Writer, User, Access, Division;
  std::set<std::string> Names;
  for (const auto *G : {&Old, &New})
    for (auto [I, N] : llvm::enumerate(G->nodes)) {
      bool Approximate = isApproximate(G->mi(I));
      const auto *Intrinsic = opaqueIntrinsic(G->mi(I));
      Pure |= isOpaqueValue(G->mi(I), Partial);
      Events |= isOpaqueEvent(N.op);
      Target |= Intrinsic != nullptr || (Partial && isReciprocal(N.op));
      if (Approximate)
        Names.insert(N.op + " with the flag afn");
      else if (N.op == InBoundsCheck)
        Names.insert("G_PTR_ADD with the flag inbounds");
      else if (Intrinsic)
        Names.insert(N.op + " " + str(*Intrinsic, "intrinsic"));
      else if (isOpaqueFunction(N.op) || isOpaqueEvent(N.op) ||
               (Partial && isPartialOperation(N.op)))
        Names.insert(N.op);
      else if (flag(G->mi(I), "load") || flag(G->mi(I), "store") ||
               flag(G->mi(I), "call"))
        Access = N.op;
      else if (isDivision(N.op) || isDivRem(N.op) || isFixedDivision(N.op))
        Division = N.op;
      if (changesFPMode(G->mi(I)))
        Writer = N.op;
      if (usesFPMode(N.op))
        User = N.op;
    }
  if (!Pure && !Events)
    return std::nullopt;
  for (const auto &Name : Names)
    Result.Operations.push_back(Name);
  auto Refuse = [&](const Twine &Why) {
    Result.Unsupported = Why.str();
    return Result;
  };
  if (!Writer.empty() && !User.empty())
    return Refuse(Writer + " can change the floating-point mode that " + User +
                  " uses");
  // The claim has no memory. So the order of an event and an access to memory
  // would not be checked.
  if (!Access.empty())
    return Refuse(*Names.begin() +
                  " together with a memory access or a call: " + Access);
  if (!Division.empty())
    return Refuse(*Names.begin() + " together with a division: " + Division);
  const auto &A0 = obj(P.old), &B0 = obj(P.now);
  const auto &F = object(A0, "facts"), &H = object(B0, "facts");
  // The MIR parser accepts an intrinsic of AMDGPU on each target.
  if (Target && (!F.getObject("amdgpu") || !H.getObject("amdgpu")))
    return Refuse("an intrinsic of AMDGPU on another target");
  // An older snapshot does not record each attribute of an instruction.
  if (snapshotVersion(F) < 17 || snapshotVersion(H) < 17)
    return Refuse("snapshot without the attributes of " + *Names.begin());
  // The meaning can depend on the function attributes. Do not compare two
  // different contexts.
  if (field(A0, "module") != field(B0, "module"))
    return Refuse(*Names.begin() + " in two different modules");
  if (field(F, "amdgpu") != field(H, "amdgpu"))
    return Refuse(*Names.begin() + " with two different AMDGPU states");
  if (StringRef(str(A0, "module")).contains("strictfp"))
    return Refuse(*Names.begin() + " in a module that contains strictfp");
  if (array(F, "blocks").size() != 1 || array(H, "blocks").size() != 1)
    return Refuse(*Names.begin() + " in a function with more than one block");
  if (Old.nodes.size() > 256 || New.nodes.size() > 256)
    return Refuse("function too large for " + *Names.begin());
  auto OldText = str(A0, "mir"), NewText = str(B0, "mir");
  auto Module = str(A0, "module");
  Side Left{Old, Partial, OldText, Module};
  Side Right{New, Partial, NewText, Module};
  std::map<std::string, unsigned> Numbers;
  for (auto *S : {&Left, &Right})
    if (!S->read(Numbers))
      return Refuse(S->Error);
  // Each new operation has its own slot. An old operation can share the slot of
  // an equal new one. Several old applications can share one slot.
  A Slots;
  auto Place = [&](Unit &U) {
    U.Slot = Slots.size();
    for (const auto &W : U.Widths)
      Slots.push_back(W);
  };
  std::map<std::string, std::vector<unsigned>> Partners;
  std::vector<const Unit *> Order;
  for (auto &U : Right.Units) {
    Place(U);
    if (U.Event)
      Order.push_back(&U);
    else
      Partners[U.Key].push_back(U.Slot);
  }
  // An equal check of the old side has equal operands, and Lean compares them.
  // Without one, the result of the new side depends on an unknown object.
  auto IsCheck = [](const Graph &G, const Unit &U) {
    return G.nodes[U.MI].op == InBoundsCheck;
  };
  std::set<std::string> Checked;
  for (const auto &U : Left.Units)
    if (IsCheck(Old, U))
      Checked.insert(U.Key);
  for (const auto &U : Right.Units)
    if (IsCheck(New, U) && !Checked.count(U.Key)) {
      Result.Unproved =
          Checked.empty()
              ? "G_PTR_ADD: the new side adds inbounds, and the model has no "
                "object bounds"
              : "G_PTR_ADD: the new side has inbounds with another base or "
                "offset, and the model has no object bounds";
      break;
    }
  std::map<std::string, unsigned> Used;
  unsigned Event = 0;
  for (auto &U : Left.Units) {
    if (U.Event) {
      const Unit *Mate = Event < Order.size() ? Order[Event] : nullptr;
      ++Event;
      if (Mate && Mate->Key == U.Key && Mate->Widths == U.Widths) {
        U.Slot = Mate->Slot;
        continue;
      }
      if (Result.Unproved.empty())
        Result.Unproved = Old.nodes[U.MI].op +
                          ": the order, the operands or the number of "
                          "the ordered effects is different";
    } else if (auto It = Partners.find(U.Key); It != Partners.end()) {
      unsigned &Next = Used[U.Key];
      U.Slot = It->second[std::min<size_t>(Next++, It->second.size() - 1)];
      continue;
    }
    Place(U);
  }
  if (Event < Order.size() && Result.Unproved.empty())
    Result.Unproved = New.nodes[Order[Event]->MI].op +
                      ": the order, the operands or the number of the ordered "
                      "effects is different";
  if (Slots.size() > 64)
    return Refuse("too many results of " + *Names.begin());
  annotate(Result.Pairing.old, Left.Units, Slots);
  annotate(Result.Pairing.now, Right.Units, Slots);
  return Result;
}

const A *opaquePrograms(const O &Binding) {
  if (!Binding.get("opaque"))
    return nullptr;
  const auto *Programs = Binding.getArray("programs");
  return Programs ? Programs : Binding.getArray("effects");
}

void appendOpaque(const A &Operations, unsigned MI,
                  const std::map<std::string, unsigned> &Entry,
                  const std::map<unsigned, IntegerShape> &Shapes,
                  std::map<unsigned, unsigned> &Registers, A &Insts, A &Table) {
  constexpr unsigned First = 1 << 20;
  unsigned Next = Insts.size();
  for (const auto &Item : Operations)
    for (const auto &Dst : array(obj(Item), "dsts")) {
      unsigned Reg = integer(arr(Dst)[0]);
      if (Registers.emplace(Reg, Next).second)
        Next += Shapes.at(Reg).Count;
    }
  for (const auto &Item : Operations) {
    const auto &Op = obj(Item);
    const auto &Dsts = array(Op, "dsts");
    auto Location = [&](const V &Lane) {
      return Registers.at(integer(arr(Lane)[0])) + integer(arr(Lane)[1]);
    };
    A Args;
    for (const auto &Arg : array(Op, "args"))
      Args.push_back(A{Shapes.at(integer(arr(Arg)[0])).Width, Location(Arg)});
    unsigned Slot = num(Op, "slot");
    unsigned Dst = Dsts.empty() ? Insts.size() : Location(Dsts.front());
    const auto &Widths = array(Op, "widths");
    for (auto [J, Width] : llvm::enumerate(Widths))
      Insts.push_back(
          A{MI, Width, Dsts.empty() ? Dst : Location(Dsts[J]), "COPY",
            A{V(A{"read", Width,
                  First + Entry.at("opaque." + std::to_string(Slot + J))})}});
    Table.push_back(O{{"dst", Dst},
                      {"count", Widths.size()},
                      {"event", flag(Op, "event")},
                      {"name", str(Op, "name")},
                      {"args", std::move(Args)}});
  }
}

std::string opaqueClaim(const O &Binding) {
  std::string Source;
  raw_string_ostream OS(Source);
  const auto &Programs = *opaquePrograms(Binding);
  bool Pure = Binding.getArray("programs");
  for (auto [Side, Program] : llvm::enumerate(Programs)) {
    StringRef Name = Side ? "after" : "before";
    OS << "\ndef " << Name << "Ops : List GMIR.Opaque.Entry := [";
    ListSeparator Comma(",\n");
    for (const auto &Row : array(obj(Program), "opaque")) {
      const auto &Op = obj(Row);
      OS << Comma << "⟨" << num(Op, "dst") << "," << num(Op, "count") << ","
         << (flag(Op, "event") ? "true" : "false") << ",\"";
      for (char C : str(Op, "name")) {
        if (C == '"' || C == '\\')
          OS << '\\';
        OS << C;
      }
      OS << "\",[";
      interleaveComma(array(Op, "args"), OS, [&](const V &Arg) {
        OS << "(" << arr(Arg)[0] << "," << arr(Arg)[1] << ")";
      });
      OS << "]⟩";
    }
    OS << "]\ndef " << Name << "Code : GMIR.FPProgram := " << Name << "P"
       << (Pure ? ".withFP" : "") << "\ndef " << Name
       << "Slots := GMIR.Opaque.slotsOf " << Name << "Code " << Name << "Ops";
  }
  OS << R"(
theorem opaqueComplete : (GMIR.Opaque.complete beforeCode beforeOps &&
    GMIR.Opaque.complete afterCode afterOps) = true := by decide +kernel
theorem opaqueVerified : GMIR.Opaque.Refines (GMIR.Opaque.code beforeCode beforeOps)
    (GMIR.Opaque.code afterCode afterOps) :=
  GMIR.Opaque.lift (la := beforeSlots) (lb := afterSlots) (ks := GMIR.Opaque.partners beforeSlots afterSlots)
    (da := by decide +kernel) (db := by decide +kernel) )"
     << (Pure ? "(GMIR.fpProgram_det.2 programVerified)" : "programVerified")
     << R"( (by decide +kernel)
    (by opaque_refl) (by opaque_refl)
open Lean in
run_cmd do
)";
  emitAxiomCheck(OS, "``opaqueVerified", /*Indent=*/2);
  OS << "  IO.println \"KERNEL_CHECKED\"\n";
  return Source;
}
} // namespace mir
