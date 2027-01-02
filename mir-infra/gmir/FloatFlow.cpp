//===- FloatFlow.cpp - Floating-point operations with blocks and memory ---===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#include "FloatFlow.h"
#include "Licence.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/CodeGen/MachineInstr.h"
#include "llvm/CodeGen/MachineMemOperand.h"
#include "llvm/CodeGen/TargetOpcodes.h"
// Each block is a list of parts and accesses. A part has no effect, so it gets
// the lowering of a function with a virtual interface. Its inputs are the
// values from other parts, and its results are the values that something
// outside the part reads. GMIR/FPMemory.lean gives the complete list its
// meaning, and GMIR/MatchFlow.lean has the theorem.
namespace mir {
static constexpr unsigned FirstEntry = 1u << 20;

static bool isConstant(StringRef Op) {
  return Op == "G_CONSTANT" || Op == "G_FCONSTANT";
}

static std::string flagText(unsigned Flags) {
  std::string Text;
  for (auto [Flag, Name] : {std::pair(MachineInstr::FmNoNans, "nnan"),
                            std::pair(MachineInstr::FmNoInfs, "ninf"),
                            std::pair(MachineInstr::FmNsz, "nsz"),
                            std::pair(MachineInstr::FmArcp, "arcp"),
                            std::pair(MachineInstr::FmContract, "contract"),
                            std::pair(MachineInstr::FmAfn, "afn"),
                            std::pair(MachineInstr::FmReassoc, "reassoc")})
    if (Flags & Flag) {
      Text += (Text.empty() ? "" : " ") + std::string(Name);
      Flags &= ~unsigned(Flag);
    }
  // The other flags have no name here.
  if (Flags)
    Text += (Text.empty() ? "" : " ") + std::to_string(Flags);
  return Text;
}

bool hasFlaggedPhi(const Graph &G) {
  return llvm::any_of(llvm::enumerate(G.nodes), [&](auto Item) {
    return Item.value().op == "G_PHI" && num(G.mi(Item.index()), "flags");
  });
}

bool needsFloatFlow(const Graph &G) {
  bool Memory = false, Float = hasFlaggedPhi(G);
  for (auto [I, N] : llvm::enumerate(G.nodes)) {
    Memory |= isPlainLoad(N.op) || N.op == "G_STORE";
    Float |= rewriteFlags(G.mi(I)) || !fpArithmetic(N.op).empty() ||
             !fpRounding(N.op).empty() || !fpExtreme(N.op).empty() ||
             N.op == "G_FMA" || N.op == "G_FSQRT";
  }
  bool Blocks = array(G.facts, "blocks").size() > 1;
  // Another model has the volatile read of an arbitrary address.
  bool Picked = !Blocks && G.nodes.size() > 1 &&
                G.nodes[0].op == "G_IMPLICIT_DEF" && G.nodes[1].op == "G_LOAD";
  return Float && (Blocks || Memory) && !Picked;
}

namespace {
struct Part {
  SmallVector<unsigned> Rows;
  // A register of the function, and the first register for its lanes.
  std::vector<std::pair<unsigned, unsigned>> Results;
  unsigned Block = 0;
};

class Lowering {
  const Graph &G;
  const std::map<std::string, unsigned> &Entry;
  std::map<unsigned, const O *> Registers;
  std::map<unsigned, IntegerShape> Shapes;
  // The instruction that defines a register, and the part of an instruction.
  std::map<unsigned, unsigned> Def, PartOf;
  std::map<unsigned, unsigned> Shared;
  std::vector<Part> Parts;
  // The items of each block: a part, or the number of an access.
  struct Item {
    bool Access;
    unsigned Index;
  };
  struct Block {
    std::vector<Item> Items;
    SmallVector<unsigned> Phis, Targets;
    std::optional<unsigned> Condition;
    std::vector<std::pair<std::string, unsigned>> Writes;
    std::optional<unsigned> Return;
    // The last block can end the function without a return.
    bool End = false;
  };
  std::vector<Block> Blocks;
  // The position of a block in the function, for its number.
  std::map<unsigned, unsigned> Position;
  // The blocks that can run after each block.
  std::vector<std::set<unsigned>> Later;
  // The instructions whose value has more than one use.
  std::vector<bool> Twice;
  unsigned Next;

  bool fail(const Twine &Why, std::optional<unsigned> I = std::nullopt) {
    Error = Why.str();
    At = I;
    return false;
  }
  static std::optional<unsigned> reg(const V &Operand) {
    if (auto R = obj(Operand).getInteger("vreg"))
      return unsigned(*R);
    return std::nullopt;
  }
  const A &operands(unsigned I) const { return array(G.mi(I), "operands"); }
  bool isLiteral(unsigned Reg) const {
    auto It = Def.find(Reg);
    return It != Def.end() && isConstant(G.nodes[It->second].op);
  }
  unsigned number(unsigned Lanes) {
    unsigned First = Next;
    Next += Lanes;
    return First;
  }
  // The registers of a value outside its part.
  unsigned share(unsigned Reg) {
    auto [It, Fresh] = Shared.emplace(Reg, 0);
    if (Fresh) {
      It->second = number(Shapes.at(Reg).Count);
      if (auto P = PartOf.find(Def.at(Reg)); P != PartOf.end())
        Parts[P->second].Results.emplace_back(Reg, It->second);
    }
    return It->second;
  }
  // A constant has no register outside a part. Each reader gets its own copy.
  unsigned read(unsigned Reg, unsigned Reader) {
    if (!isLiteral(Reg))
      return share(Reg);
    unsigned To = number(Shapes.at(Reg).Count);
    Parts[Reader].Results.emplace_back(Reg, To);
    return To;
  }
  bool registers();
  bool classify();
  bool access(unsigned I, A &Row, unsigned Before);
  bool lower(const Part &P, A Observations, StringRef Tag, O &Result);
  static bool target(const A &Ops, const Block &Info, std::string &Tag);
  void findUses();
  bool runsLater(unsigned I, unsigned J) const;
  std::string openReason() const;
  // The opcode in the text of a reason.
  std::string name(unsigned I) const {
    return G.mi(I).get("phiValue") ? "G_PHI" : G.nodes[I].op;
  }

public:
  std::string Error;
  std::optional<unsigned> At;
  Lowering(const Graph &G, const std::map<std::string, unsigned> &Entry,
           bool New)
      : G(G), Entry(Entry), Next(FirstShared + (New ? SharedSide : 0)) {}
  bool run(O &Result);
};
} // namespace

// lower() reads one register and writes one register. With one more operand,
// for example `COPY %a, implicit $vgpr3`, it cannot know which register is the
// source. Return the reason, or an empty string for a COPY of two operands.
static std::string extraCopyOperand(const O &MI) {
  const auto &Ops = array(MI, "operands");
  if (Ops.size() == 2 && llvm::none_of(Ops, [](const V &Arg) {
        return flag(obj(Arg), "implicit");
      }))
    return {};
  std::string Why = "COPY with an extra operand";
  if (Ops.size() > 2)
    if (auto Phys = obj(Ops.back()).getString("phys"))
      Why += " " + Phys->str();
  return Why;
}

bool Lowering::registers() {
  for (const auto &Item : array(G.facts, "vregs")) {
    const auto &R = obj(Item);
    unsigned Reg = num(R, "vreg");
    if (field(R, "class") != V(nullptr) || field(R, "bank") != V(nullptr))
      return fail("a register class or bank in a function with more than one "
                  "block, a load or a store");
    IntegerShape Shape;
    if (const auto *Ptr = R.getObject("pointer")) {
      if (!flag(*Ptr, "integral") || Ptr->get("lanes"))
        return fail("unsupported pointer type");
      Shape = {1, num(*Ptr, "width")};
    } else {
      Shape = integerShape(R.getString("llt").value_or(""));
    }
    if (!Shape.Width)
      return fail("unsupported register type");
    Registers.emplace(Reg, &R);
    Shapes.emplace(Reg, Shape);
  }
  for (auto [I, N] : llvm::enumerate(G.nodes))
    for (unsigned Reg : N.defs)
      if (!Def.emplace(Reg, I).second)
        return fail("a register with two definitions", I);
  return true;
}

bool Lowering::classify() {
  const auto &List = array(G.facts, "blocks");
  if (List.size() > 64 || G.nodes.size() > 1024)
    return fail("more than 64 blocks or 1024 instructions");
  Blocks.resize(List.size());
  for (auto [B, Info] : llvm::enumerate(List))
    Position.emplace(num(obj(Info), "bb"), B);
  auto Open = [&](unsigned B) {
    Blocks[B].Items.push_back({false, unsigned(Parts.size())});
    Parts.emplace_back();
    Parts.back().Block = B;
  };
  for (unsigned B = 0; B < List.size(); ++B) {
    const auto &Info = obj(List[B]);
    if (Position.size() != List.size() || flag(Info, "eh") ||
        (B ? !array(Info, "live").empty() : !array(Info, "pred").empty()))
      return fail("unsupported block");
    Open(B);
  }
  for (unsigned I = 0; I < G.nodes.size(); ++I) {
    if (isDebugValue(G, I))
      continue;
    const auto &N = G.nodes[I];
    const auto &MI = G.mi(I);
    const auto &Ops = operands(I);
    auto &B = Blocks[Position.at(N.bb)];
    // An indirect branch, a terminator and a barrier (SOPInstructions.td). The
    // successors of a block are its complete control flow. So the branch leaves
    // the function if there is none, and it can go to a block if there is one.
    bool Leaves = N.op == "S_SETPC_B64";
    if (Leaves && !array(obj(List[Position.at(N.bb)]), "succ").empty())
      return fail("S_SETPC_B64: an indirect branch without a resolved target",
                  I);
    if (B.Return || (!B.Targets.empty() && N.op != "G_BR"))
      return fail("unexpected terminator", I);
    if (MI.get("opaque") || isApproximate(MI))
      return fail(N.op + ": a value that is not known, in a function with more "
                         "than one block, a load or a store",
                  I);
    for (const auto *Key : {"call", "sideEffects", "convergent", "bundlePred",
                            "bundleSucc", "mayRaiseFPException"})
      if (flag(MI, Key) && N.op != "S_ENDPGM")
        return fail("unexpected effect of " + N.op, I);
    for (auto [K, Operand] : llvm::enumerate(Ops)) {
      const auto &Arg = obj(Operand);
      if (!Arg.get("def"))
        continue;
      bool Undefined = flag(Arg, "undef") && !(Leaves && !K && Arg.get("phys"));
      if (Arg.get("noreg") || num(Arg, "sub") || Undefined ||
          flag(Arg, "internal") || flag(Arg, "earlyClobber") ||
          Arg.get("tiedTo"))
        return fail("unsupported operand of " + N.op, I);
    }
    if (N.op == "G_PHI") {
      if (!(Ops.size() & 1) || !reg(Ops[0]))
        return fail("unsupported G_PHI", I);
      // The MIR verifier accepts two entries for one predecessor, also with
      // different values. Then the edge has no one value.
      auto Value = [&](unsigned K) {
        return std::make_tuple(reg(Ops[K]), num(obj(Ops[K]), "sub"),
                               flag(obj(Ops[K]), "undef"));
      };
      std::map<unsigned, unsigned> Entries;
      for (unsigned K = 1; K + 1 < Ops.size(); K += 2) {
        unsigned First =
            Entries.try_emplace(num(obj(Ops[K + 1]), "block"), K).first->second;
        if (Value(First) != Value(K))
          return fail("a G_PHI with two values for one predecessor", I);
      }
      B.Phis.push_back(I);
      continue;
    }
    if (N.op == "G_BR" || N.op == "G_BRCOND") {
      bool Conditional = N.op == "G_BRCOND";
      if (Ops.size() != 1u + Conditional || !obj(Ops.back()).get("block"))
        return fail("unsupported branch", I);
      if (Conditional) {
        auto Reg = reg(Ops[0]);
        if (!Reg || Shapes.at(*Reg).Count != 1 || Shapes.at(*Reg).Width != 1)
          return fail("unsupported branch condition", I);
        B.Condition = *Reg;
      }
      B.Targets.push_back(Position.at(num(obj(Ops.back()), "block")));
      continue;
    }
    if (flag(MI, "return") || Leaves) {
      if (N.op != "S_ENDPGM" && N.op != "SI_RETURN" && !Leaves)
        return fail("unsupported return", I);
      B.Return = I;
      continue;
    }
    if (flag(MI, "terminator") || flag(MI, "branch"))
      return fail("unsupported " + N.op, I);
    if (isPlainLoad(N.op) || N.op == "G_STORE") {
      B.Items.push_back({true, I});
      Open(Position.at(N.bb));
      continue;
    }
    if (flag(MI, "load") || flag(MI, "store") || num(MI, "mmoCount"))
      return fail("unsupported access of " + N.op, I);
    if (N.op == "COPY") {
      if (auto Why = extraCopyOperand(MI); !Why.empty())
        return fail(Why, I);
      if (auto Phys = obj(Ops[1]).getString("phys")) {
        auto Reg = reg(Ops[0]);
        // A later definition of a physical register would change the value.
        if (!Reg || Position.at(N.bb) || !Entry.count(Phys->str()) ||
            !B.Writes.empty())
          return fail("unsupported physical input", I);
        auto Shape = Shapes.at(*Reg);
        if (Shape.Count * Shape.Width != 32 * registerUnits(*Phys).size())
          return fail("unsupported width of a physical input", I);
        if (Shape.Count == 1) {
          Shared.emplace(*Reg, FirstEntry + Entry.at(Phys->str()));
          continue;
        }
      } else if (auto Write = obj(Ops[0]).getString("phys")) {
        auto Reg = reg(Ops[1]);
        auto Units = registerUnits(*Write);
        if (!Reg || Units.empty())
          return fail("unsupported physical output", I);
        auto Shape = Shapes.at(*Reg);
        if (Shape.Count * Shape.Width != 32 * Units.size())
          return fail("unsupported width of a physical output", I);
        for (const auto &[Name, Other] : B.Writes)
          for (const auto &Unit : registerUnits(Name))
            if (Units.count(Unit))
              return fail("overlapping output registers", I);
        B.Writes.emplace_back(Write->str(), *Reg);
        continue;
      }
    }
    for (const auto &Operand : Ops)
      if (obj(Operand).get("phys") && N.op != "COPY")
        return fail("physical register of " + N.op, I);
    if (isConstant(N.op))
      continue;
    if (!fpExtreme(N.op).empty() && !(G.facts.getObject("amdgpu") &&
                                      flag(object(G.facts, "amdgpu"), "ieee")))
      return fail("unsupported " + N.op, I);
    PartOf[I] = B.Items.back().Index;
    Parts[B.Items.back().Index].Rows.push_back(I);
  }
  // Only an instruction that lower() copies into a part keeps its flags, and
  // lowerFloatPart refuses a flag that has no meaning there. This test is for
  // all other instructions, so a new opcode cannot lose a flag.
  for (unsigned I = 0; I < G.nodes.size(); ++I)
    if (unsigned Flags = num(G.mi(I), "flags"); Flags && !isDebugValue(G, I)) {
      bool Physical = llvm::any_of(
          operands(I), [](const V &Arg) { return obj(Arg).get("phys"); });
      if (!PartOf.count(I) || Physical)
        return fail("the flag " + flagText(Flags) + " of " + G.nodes[I].op +
                        " has no model in a function with more than one block, "
                        "a load or a store",
                    I);
    }
  for (unsigned B = 0; B < Blocks.size(); ++B) {
    auto &Info = Blocks[B];
    // A function with one block has the same exit (Program.cpp): a caller sees
    // the physical registers that the block writes.
    Info.End = !Info.Return && Info.Targets.empty() && B + 1 == Blocks.size() &&
               array(obj(List[B]), "succ").empty();
    if (Info.End)
      continue;
    if (Info.Return) {
      if (!Info.Targets.empty())
        return fail("unexpected terminator", *Info.Return);
    } else if (!Info.Writes.empty()) {
      return fail("a physical register that a block passes to another one");
    } else if (Info.Targets.size() == (Info.Condition ? 1u : 0u)) {
      Info.Targets.push_back(B + 1);
    }
    if (Info.Targets.size() != (Info.Return ? 0u : Info.Condition ? 2u : 1u))
      return fail("unexpected branch");
    // MIR lists a successor one time.
    std::set<unsigned> Expected(Info.Targets.begin(), Info.Targets.end()), Real;
    for (const auto &Next : array(obj(List[B]), "succ"))
      Real.insert(Position.at(integer(Next)));
    if (Expected != Real)
      return fail("successors that differ from the branch");
  }
  return true;
}

// The conditions of MemoryEffect.supported, and the facts of the memory
// operand that the model has.
bool Lowering::access(unsigned I, A &Row, unsigned Before) {
  const auto &MI = G.mi(I);
  const auto &Ops = operands(I);
  bool Store = G.nodes[I].op == "G_STORE";
  if (Ops.size() != 2 || !reg(Ops[0]) || !reg(Ops[1]) ||
      array(MI, "memory").size() != 1)
    return fail("unsupported access", I);
  unsigned Value = *reg(Ops[0]), Address = *reg(Ops[1]);
  const auto &Mem = obj(array(MI, "memory")[0]);
  const auto *Pointer = Registers.at(Address)->getObject("pointer");
  auto Type = integerShape(Mem.getString("llt").value_or(""));
  auto Shape = Shapes.at(Value);
  if (num(Mem, "flags") & MachineMemOperand::MOVolatile)
    return fail("a volatile access next to a floating-point operation", I);
  if (num(Mem, "success") || num(Mem, "failure"))
    return fail("an atomic access next to a floating-point operation", I);
  if (Shape.Count != 1 || Type.Count != 1 || Type.Width != Shape.Width ||
      Type.Width % 8)
    return fail("a vector access or an access with another width than its "
                "register, next to a floating-point operation",
                I);
  auto Kind = Store ? MachineMemOperand::MOStore : MachineMemOperand::MOLoad;
  const auto &Object = field(Mem, "object");
  unsigned Align;
  if (!Pointer || num(Mem, "flags") != Kind || !flag(Mem, "precise") ||
      flag(Mem, "scalable") ||
      num(Mem, "addressSpace") != num(*Pointer, "addressSpace") ||
      !isMemorySpace(num(Mem, "addressSpace")) ||
      (Store && num(Mem, "addressSpace") == 4) ||
      (Object != V(nullptr) && obj(Object).getString("kind") != "ir") ||
      str(Mem, "bytes") != std::to_string(Type.Width / 8) ||
      StringRef(str(Mem, "align")).getAsInteger(10, Align) ||
      !isPowerOf2_32(Align) ||
      !StringRef(str(G.facts, "layout")).starts_with("e-"))
    return fail("unsupported access", I);
  Row = A{Store ? "store" : "load",
          num(Mem, "addressSpace"),
          Shapes.at(Address).Width,
          read(Address, Before),
          Type.Width / 8,
          Align,
          Type.Width,
          Store ? read(Value, Before) : share(Value)};
  return true;
}

static O registerOperand(unsigned Index, bool Def, StringRef Phys,
                         unsigned Reg) {
  O Op{{"operand", Index}, {"kind", 0}, {"sub", 0}, {"readsReg", !Def}};
  for (const auto *Key : {"def", "implicit", "undef", "internal", "kill",
                          "dead", "debug", "earlyClobber"})
    Op[Key] = false;
  Op["def"] = Def;
  if (Def)
    Op["defOrdinal"] = 0;
  if (Phys.empty()) {
    Op["vreg"] = Reg;
  } else {
    Op["phys"] = Phys.str();
    Op["units"] = A{};
  }
  return Op;
}

static O emptyInstruction(StringRef Op, unsigned Opcode, bool Exit) {
  O MI{{"mnemonic", Op.str()},
       {"opcode", Opcode},
       {"domain", "target-independent"},
       {"flags", 0},
       {"mmoCount", 0},
       {"descriptorFlags", "0"},
       {"targetBits", "0"},
       {"memory", A{}}};
  for (const auto *Key :
       {"phi", "call", "load", "store", "sideEffects", "debug", "branch",
        "pseudo", "mayRaiseFPException", "convergent", "notDuplicable",
        "wouldBeTriviallyDead", "bundlePred", "bundleSucc"})
    MI[Key] = false;
  for (const auto *Key : {"return", "terminator", "barrier"})
    MI[Key] = Exit;
  return MI;
}

// Make a function of one block from the part, and lower it.
bool Lowering::lower(const Part &P, A Observations, StringRef Tag, O &Result) {
  Result = O{{"insts", A{}},
             {"terminal", Tag.str()},
             {"observations", std::move(Observations)}};
  std::set<unsigned> Own(P.Rows.begin(), P.Rows.end());
  // The other values that the part reads, in their order.
  std::vector<unsigned> Inputs, Literals;
  auto Need = [&](unsigned Reg) {
    if (Own.count(Def.at(Reg)))
      return;
    auto &List = isLiteral(Reg) ? Literals : Inputs;
    if (!llvm::is_contained(List, Reg))
      List.push_back(Reg);
  };
  auto Results = P.Results;
  std::map<unsigned, unsigned> Physical;
  for (unsigned I : P.Rows)
    for (const auto &Arg : operands(I)) {
      if (obj(Arg).get("phys"))
        Physical[I] = FirstEntry + Entry.at(str(obj(Arg), "phys"));
      else if (auto Reg = reg(Arg); Reg && !flag(obj(Arg), "def"))
        Need(*Reg);
    }
  for (const auto &[Reg, To] : Results)
    Need(Reg);
  if (Results.empty()) {
    if (P.Rows.empty())
      return true;
    // Keep a computation without a reader.
    unsigned Dead = *reg(operands(P.Rows.back())[0]);
    Results.emplace_back(Dead, number(Shapes.at(Dead).Count));
  }
  A Rows, Types;
  std::vector<std::optional<unsigned>> Origin;
  std::map<unsigned, O> Regs;
  // The register of each input port.
  std::map<std::string, unsigned> Sources;
  auto Add = [&](O MI, std::optional<unsigned> From) {
    unsigned Index = Rows.size();
    MI["i"] = Index;
    MI["bb"] = 0;
    MI["pos"] = Index;
    for (auto [K, Arg] : llvm::enumerate(*MI.getArray("operands"))) {
      auto Reg = reg(Arg);
      if (!Reg)
        continue;
      auto &R = Regs[*Reg];
      if (R.empty()) {
        R = O(*Registers.at(*Reg));
        R["defs"] = A{};
        R["usesNoDbg"] = A{};
      }
      bool IsDef = flag(obj(Arg), "def");
      R.getArray(IsDef ? "defs" : "usesNoDbg")->push_back(A{Index, K});
      if (IsDef)
        R["uniqueMI"] = Index;
    }
    Rows.push_back(std::move(MI));
    Origin.push_back(From);
  };
  auto Port = [&](unsigned Reg, IntegerShape Shape, unsigned From) {
    unsigned K = Types.size();
    auto Name = (K < 10 ? "in00" : K < 100 ? "in0" : "in") + std::to_string(K);
    for (unsigned Lane = 0; Lane < Shape.Count; ++Lane)
      Sources.emplace(Shape.location(Name, Lane), From + Lane);
    Types.push_back(str(*Registers.at(Reg), "llt"));
    auto MI = emptyInstruction("COPY", TargetOpcode::COPY, false);
    MI["operands"] = A{registerOperand(0, true, "", Reg),
                       registerOperand(1, false, Name, 0)};
    Add(std::move(MI), std::nullopt);
  };
  // A vector input of the function is one scalar with the same bits.
  std::map<unsigned, O> Words;
  unsigned Fresh = Registers.empty() ? 0 : Registers.rbegin()->first + 1;
  std::map<unsigned, unsigned> Word;
  for (auto [I, From] : Physical) {
    unsigned Reg = Fresh++;
    unsigned Dst = *reg(operands(I)[0]);
    auto Shape = Shapes.at(Dst);
    IntegerShape Bits{1, Shape.Count * Shape.Width};
    Words[Reg] = O{{"vreg", Reg},
                   {"class", nullptr},
                   {"bank", nullptr},
                   {"llt", "s" + std::to_string(Bits.Width)}};
    Registers.emplace(Reg, &Words[Reg]);
    Word[I] = Reg;
    Port(Reg, Bits, From);
  }
  for (unsigned Reg : Inputs)
    Port(Reg, Shapes.at(Reg), share(Reg));
  for (unsigned Reg : Literals)
    Add(O(G.mi(Def.at(Reg))), Def.at(Reg));
  for (unsigned I : P.Rows) {
    O MI = G.mi(I);
    if (auto It = Word.find(I); It != Word.end()) {
      MI = emptyInstruction("G_BITCAST", TargetOpcode::G_BITCAST, false);
      MI["domain"] = "pre-isel-generic";
      MI["operands"] = A{registerOperand(0, true, "", *reg(operands(I)[0])),
                         registerOperand(1, false, "", It->second)};
    } else if (G.nodes[I].op == "G_FCMP") {
      // These flags have no effect on a comparison (fpProgramOp).
      MI["flags"] =
          num(MI, "flags") & ~(MachineInstr::FmNsz | MachineInstr::FmArcp |
                               MachineInstr::FmContract | MachineInstr::FmAfn);
    }
    Add(std::move(MI), I);
  }
  auto Exit = emptyInstruction(InterfaceExit, TargetOpcode::FAKE_USE, true);
  A Uses;
  for (const auto &[Reg, To] : Results)
    Uses.push_back(registerOperand(Uses.size(), false, "", Reg));
  Exit["operands"] = std::move(Uses);
  Add(std::move(Exit), std::nullopt);

  O Facts;
  for (const auto &Item : G.facts)
    if (Item.first != "mi" && Item.first != "vregs" && Item.first != "blocks" &&
        Item.first != "amdgpu")
      Facts[Item.first] = Item.second;
  Facts["triple"] = "aarch64";
  Facts["blocks"] = A{
      O{{"bb", 0}, {"pred", A{}}, {"succ", A{}}, {"live", A{}}, {"eh", false}}};
  Facts["mi"] = std::move(Rows);
  A List;
  for (auto &[Reg, R] : Regs)
    List.push_back(std::move(R));
  Facts["vregs"] = std::move(List);
  Facts["interface"] = O{{"inputs", std::move(Types)}};
  for (const auto &[Reg, R] : Words)
    Registers.erase(Reg);

  O Program;
  std::map<std::string, unsigned> Ports;
  std::optional<unsigned> Row;
  auto Why =
      lowerFloatPart(O{{"facts", std::move(Facts)}}, Program, Ports, Row);
  if (!Why.empty())
    return fail(Why, Row ? Origin[*Row] : std::nullopt);
  // Give the inputs and the results the registers of the function.
  std::map<unsigned, unsigned> Rename;
  for (const auto &[Name, K] : Ports) {
    auto It = Sources.find(Name);
    if (It == Sources.end())
      return fail("an input that no instruction of the part reads");
    Rename[FirstEntry + K] = It->second;
  }
  unsigned Slot = FirstEntry + 257;
  for (const auto &[Reg, To] : Results)
    for (unsigned Lane = 0; Lane < Shapes.at(Reg).Count; ++Lane)
      if (!Rename.emplace(Slot++, To + Lane).second)
        return fail("more than 256 input lanes of a part");
  auto &Insts = *Program.getArray("insts");
  if (Insts.size() > 128)
    return fail("more than 128 operations on lanes in a part of a block");
  for (auto &Step : Insts) {
    auto &MI = *Step.getAsArray();
    if (auto It = Rename.find(integer(MI[2])); It != Rename.end())
      MI[2] = It->second;
    for (auto &Operand : *MI[4].getAsArray()) {
      auto &Arg = *Operand.getAsArray();
      if (Arg[0] != "read")
        continue;
      if (auto It = Rename.find(integer(Arg[2])); It != Rename.end())
        Arg[2] = It->second;
    }
  }
  Result["insts"] = std::move(Insts);
  if (auto *Licences = Program.getArray("licences")) {
    // The part does not have the uses in the other parts.
    for (auto &Item : *Licences) {
      auto &Row = *Item.getAsArray();
      const auto &Step = arr(array(Result, "insts")[integer(Row[0])]);
      Row[3] = bool(Twice[*Origin[integer(Step[0])]]);
      // Lowering::openReason has the tests of the complete function.
      Row[4] = "";
    }
    Result["licences"] = std::move(*Licences);
  }
  return true;
}

// Can the instruction J run after the instruction I?
bool Lowering::runsLater(unsigned I, unsigned J) const {
  unsigned From = Position.at(G.nodes[I].bb), To = Position.at(G.nodes[J].bb);
  return (From == To && I < J) || Later[From].count(To);
}

// Find the values with more than one use. A compiler can copy the instruction
// and rewrite one copy. It can also move an instruction into a loop and unroll
// the loop, and it can replace a load by the stored value. So these are also
// second uses:
// * A use in a block that can run again before the definition runs again.
// * A load that can read the value of a store.
void Lowering::findUses() {
  Later.resize(Blocks.size());
  for (bool Changed = true; Changed;) {
    Changed = false;
    for (unsigned B = 0; B < Blocks.size(); ++B)
      for (unsigned To : Blocks[B].Targets) {
        size_t Size = Later[B].size();
        Later[B].insert(To);
        Later[B].insert(Later[To].begin(), Later[To].end());
        Changed |= Later[B].size() != Size;
      }
  }
  unsigned N = G.nodes.size();
  std::vector<bool> Known(N);
  // Can the block User run two times without a run of the block Def between?
  auto Repeats = [&](unsigned User, unsigned Def) {
    if (User == Def)
      return false;
    std::vector<bool> Seen(Blocks.size());
    SmallVector<unsigned> Work{User};
    while (!Work.empty())
      for (unsigned To : Blocks[Work.pop_back_val()].Targets) {
        if (To == User)
          return true;
        if (To == Def || Seen[To])
          continue;
        Seen[To] = true;
        Work.push_back(To);
      }
    return false;
  };
  for (unsigned I = 0; I < N; ++I) {
    const auto &Node = G.nodes[I];
    bool Loaded = false;
    if (Node.op == "G_STORE")
      for (unsigned J = 0; J < N; ++J)
        Loaded |= isPlainLoad(G.nodes[J].op) && runsLater(I, J);
    const auto &Ops = operands(I);
    for (unsigned K = 0; K < Ops.size(); ++K) {
      auto Reg = reg(Ops[K]);
      if (!Reg || flag(obj(Ops[K]), "def") || isDebugValue(G, I))
        continue;
      unsigned J = Def.at(*Reg), User = Node.bb;
      // A G_PHI reads its operand at the end of the other block.
      if (Node.op == "G_PHI")
        User = num(obj(Ops[K + 1]), "block");
      if (Loaded || Repeats(Position.at(User), Position.at(G.nodes[J].bb)))
        Known[J] = true;
    }
  }
  Twice = usedTwice(G, std::move(Known));
}

// LangRef permits a rewrite of an expression with instructions of several
// blocks or iterations. No program of the claim has such a form, so there is no
// counterexample if one instruction depends on another one with a common flag
// on a path that leaves its part. Each execution is a finite graph of values,
// and each path in it is a path here:
// * A part has no cycle, and one run of a part has all values of a path that
//   stays in it. Expander::findOpen has the rule for these paths.
// * Each other path goes through a G_PHI, an access or another part. This
//   includes each path to a later iteration, also from an instruction to
//   itself. A loaded value depends on each value that a store before the load
//   writes.
std::string Lowering::openReason() const {
  unsigned N = G.nodes.size();
  // The instructions with a flag on a path to each instruction.
  std::vector<std::set<unsigned>> Inside(N), Across(N);
  std::vector<bool> FromConstant(N);
  bool Changed;
  auto Part = [&](unsigned I) {
    auto It = PartOf.find(I);
    return It == PartOf.end() ? ~0u : It->second;
  };
  auto Add = [&](std::set<unsigned> &To, const std::set<unsigned> &From) {
    size_t Size = To.size();
    To.insert(From.begin(), From.end());
    Changed |= To.size() != Size;
  };
  auto Merge = [&](unsigned I, unsigned J, bool Value) {
    auto &To = Part(I) == ~0u || Part(I) != Part(J) ? Across[I] : Inside[I];
    Add(Across[I], Across[J]);
    Add(To, Inside[J]);
    if (rewriteFlags(G.mi(J)))
      Changed |= To.insert(J).second;
    if (Value && FromConstant[J] && !FromConstant[I])
      FromConstant[I] = Changed = true;
  };
  auto IsLiteral = [&](unsigned Reg) {
    unsigned J = Def.at(Reg);
    while (G.nodes[J].op == "COPY" && G.nodes[J].inputs.size() == 1)
      J = G.nodes[J].inputs[0].def;
    return isConstant(G.nodes[J].op);
  };
  // Lowering::lower copies a constant to each reader, so only a value that an
  // instruction computes from constants is of interest.
  Changed = true;
  while (Changed) {
    Changed = false;
    for (unsigned I = 0; I < N; ++I) {
      const auto &MI = G.nodes[I];
      if (isConstant(MI.op) && !FromConstant[I])
        FromConstant[I] = Changed = true;
      // The condition of a G_SELECT can be a literal, as for the value of a
      // G_PHI. Then no operand depends on it.
      for (auto [K, Arg] : llvm::enumerate(operands(I)))
        if (auto Reg = reg(Arg); Reg && !flag(obj(Arg), "def"))
          Merge(I, Def.at(*Reg),
                !(MI.op == "G_SELECT" && K == 1 && IsLiteral(*Reg)));
      if (!isPlainLoad(MI.op))
        continue;
      // Each store that can run before the load can write the loaded value.
      for (unsigned J = 0; J < N; ++J)
        if (G.nodes[J].op == "G_STORE" && runsLater(J, I))
          Merge(I, J, true);
    }
  }
  for (unsigned I = 0; I < N; ++I) {
    unsigned Flags = rewriteFlags(G.mi(I));
    if (!Flags)
      continue;
    if (!isClosedOperation(G.nodes[I].op, Flags))
      return "a flag of " + name(I) + " " + UnlistedForms.str();
    for (const auto &Arg : operands(I)) {
      auto Reg = reg(Arg);
      if (!Reg || flag(obj(Arg), "def"))
        continue;
      // Expander::findOpen has the rule for constants. It does not see a
      // constant of another part. The two patterns of the model with a second
      // instruction are not constants.
      unsigned J = Def.at(*Reg);
      if (isLiteral(*Reg) || !FromConstant[J])
        continue;
      if (Part(J) == Part(I) && G.nodes[J].op == "G_FMUL" &&
          (rewriteFlags(G.mi(J)) & MachineInstr::FmContract))
        continue;
      return "the flag contract of " + G.nodes[I].op +
             " permits a rewrite with a constant";
    }
    for (unsigned J : Across[I])
      if (Flags & rewriteFlags(G.mi(J)))
        return "a common flag of " + name(J) + " and " + name(I) +
               " permits a rewrite across blocks, iterations or accesses";
  }
  auto Open = openForms(G);
  for (unsigned I = 0; I < N; ++I)
    if (!Open[I].empty())
      return "a flag of " + G.nodes[I].op + " " + Open[I].str();
  return {};
}

// The claim is about the executions that leave the function at S_SETPC_B64. The
// two sides must go to the same address, so the tag has the register:
// * An undefined target is a free choice on each side, as for
//   S_SETPC_B64_return. No other value depends on it, so for each choice of the
//   new side the old side can have the same one.
// * The block must write a target with a value. Then it is an observation,
//   because this exit observes each register that the block writes.
bool Lowering::target(const A &Ops, const Block &Info, std::string &Tag) {
  if (Ops.empty())
    return false;
  const auto &Arg = obj(Ops[0]);
  auto Phys = Arg.getString("phys");
  if (!Phys || flag(Arg, "def") || flag(Arg, "implicit") ||
      registerUnits(*Phys).size() != 2)
    return false;
  bool Undefined = flag(Arg, "undef");
  Tag += (Undefined ? " undef " : " ") + Phys->str();
  return Undefined || llvm::any_of(Info.Writes, [&](const auto &Write) {
           return Write.first == *Phys;
         });
}

bool Lowering::run(O &Result) {
  if (!registers() || !classify())
    return false;
  findUses();
  // Find the values that leave their part.
  auto Outside = [&](unsigned Reg, unsigned Reader) {
    if (isLiteral(Reg))
      return;
    auto P = PartOf.find(Def.at(Reg));
    if (P == PartOf.end() || P->second != Reader)
      share(Reg);
  };
  for (auto [K, P] : llvm::enumerate(Parts))
    for (unsigned I : P.Rows)
      for (const auto &Arg : operands(I))
        if (auto Reg = reg(Arg); Reg && !flag(obj(Arg), "def"))
          Outside(*Reg, K);
  struct Return {
    A Observations;
    std::string Tag;
  };
  std::vector<Return> Returns(Blocks.size());
  std::vector<A> Accesses(G.nodes.size());
  A Edges;
  for (auto [B, Info] : llvm::enumerate(Blocks)) {
    unsigned Last = Info.Items.back().Index;
    for (auto [K, Item] : llvm::enumerate(Info.Items))
      if (Item.Access &&
          !access(Item.Index, Accesses[Item.Index], Info.Items[K - 1].Index))
        return false;
    O Jump;
    if (Info.Return || Info.End) {
      static const A None;
      const auto &Ops = Info.End ? None : operands(*Info.Return);
      auto &R = Returns[B];
      R.Tag = Info.End ? "fallthrough" : G.nodes[*Info.Return].op;
      unsigned Loc = FirstEntry + 257;
      auto Observe = [&](unsigned Reg, StringRef Name) {
        if (!isLiteral(Reg))
          Outside(Reg, Last);
        auto Shape = Shapes.at(Reg);
        Parts[Last].Results.emplace_back(Reg, Loc);
        for (unsigned Lane = 0; Lane < Shape.Count; ++Lane) {
          R.Tag += (Lane || !R.Observations.empty() ? "," : " ") +
                   Shape.location(Name, Lane);
          R.Observations.push_back(A{Shape.Width, Loc++});
        }
      };
      bool End = R.Tag == "S_ENDPGM", Leaves = R.Tag == "S_SETPC_B64";
      if (End && (Ops.empty() || obj(Ops[0]).getString("imm") != "0"))
        return fail("unsupported return", *Info.Return);
      if (Leaves && !target(Ops, Info, R.Tag))
        return fail("S_SETPC_B64: unsupported target", *Info.Return);
      // The first operand is not an output.
      unsigned First = End || Leaves;
      if (Info.Writes.empty()) {
        for (unsigned K = First; K < Ops.size(); ++K) {
          auto Reg = reg(Ops[K]);
          if (!Reg)
            return fail("unsupported return operand", *Info.Return);
          std::string Name = "virtual" + std::to_string(K - First);
          if (const auto *Ptr = Registers.at(*Reg)->getObject("pointer"))
            Name += ".p" + std::to_string(num(*Ptr, "addressSpace"));
          Observe(*Reg, Name);
        }
      } else {
        std::set<std::string> Used, Written;
        for (unsigned K = First; K < Ops.size(); ++K)
          Used.insert(obj(Ops[K]).getString("phys").value_or("").str());
        for (const auto &[Name, Reg] : Info.Writes)
          Written.insert(Name);
        // The code at the target of S_SETPC_B64 can read each register, also
        // one that is not an operand.
        if (Leaves)
          Used.insert(Written.begin(), Written.end());
        if (!Info.End && Used != Written)
          return fail("different return operands and output registers",
                      *Info.Return);
        // The order of the copies has no meaning.
        llvm::sort(Info.Writes);
        for (const auto &[Name, Reg] : Info.Writes)
          Observe(Reg, Name);
      }
      if (Loc > FirstEntry + 512)
        return fail("more than 255 output lanes", Info.Return);
      Jump["return"] = R.Tag;
    } else {
      A Targets;
      for (unsigned To : Info.Targets) {
        A Copies;
        for (unsigned I : Blocks[To].Phis) {
          const auto &Ops = operands(I);
          std::optional<unsigned> Source;
          for (unsigned K = 1; K + 1 < Ops.size(); K += 2)
            if (Position.at(num(obj(Ops[K + 1]), "block")) == B)
              Source = reg(Ops[K]);
          if (!Source)
            return fail("a G_PHI without a value for a predecessor", I);
          auto Shape = Shapes.at(*Source);
          unsigned Dst = share(*reg(Ops[0]));
          // Program.cpp gives a literal its bits. A vector has no literal.
          bool Literal = isLiteral(*Source);
          unsigned From = Literal ? 0 : share(*Source);
          for (unsigned Lane = 0; Lane < Shape.Count; ++Lane)
            if (Literal)
              Copies.push_back(
                  A{I, Shape.Width, Dst, "G_CONSTANT",
                    A{V(A{"lit", Shape.Width,
                          str(obj(operands(Def.at(*Source))[1]), "bits")})}});
            else
              Copies.push_back(A{I, Shape.Width, Dst + Lane, "COPY",
                                 A{V(A{"read", Shape.Width, From + Lane})}});
        }
        Targets.push_back(A{To, std::move(Copies)});
      }
      Jump["edges"] = std::move(Targets);
      if (Info.Condition)
        Jump["condition"] = read(*Info.Condition, Last);
    }
    Edges.push_back(std::move(Jump));
  }
  A Out;
  bool Licensed = false;
  for (auto [B, Info] : llvm::enumerate(Blocks)) {
    A Steps;
    for (auto [K, Item] : llvm::enumerate(Info.Items)) {
      if (Item.Access) {
        Steps.push_back(
            O{{"access", std::move(Accesses[Item.Index])}, {"mi", Item.Index}});
        continue;
      }
      bool Last = K + 1 == Info.Items.size();
      O Program;
      if (!lower(Parts[Item.Index],
                 Last ? std::move(Returns[B].Observations) : A{},
                 Returns[B].Tag, Program))
        return false;
      Licensed |= Program.get("licences") != nullptr;
      Steps.push_back(O{{"part", std::move(Program)}});
    }
    Out.push_back(
        O{{"steps", std::move(Steps)}, {"jump", std::move(Edges[B])}});
  }
  if (Next >= FirstShared + SharedSide * 2)
    return fail("too many values between the parts");
  Result["blocks"] = std::move(Out);
  if (Licensed) {
    Result["licences"] = true;
    if (auto Open = openReason(); !Open.empty())
      Result["open"] = std::move(Open);
  }
  return true;
}

V bindFloatFlow(const Graph &Old, const Graph &Now, bool &New,
                std::optional<unsigned> &At) {
  auto Gap = [](const Twine &Why) -> V {
    return O{{"kind", "UNSUPPORTED"}, {"reason", Why.str()}};
  };
  if (!flag(Old.facts, "ssa"))
    return Gap("requires SSA");
  // The search for the inputs reads only a COPY of two operands. So do this
  // test before each limit of the inputs.
  for (const auto *G : {&Old, &Now})
    for (unsigned I = 0; I < G->nodes.size(); ++I)
      if (G->nodes[I].op == "COPY")
        if (auto Why = extraCopyOperand(G->mi(I)); !Why.empty()) {
          New = G == &Now;
          At = I;
          return Gap(Why);
        }
  // Expand.cpp gives the result of an atomic operation a slot, an entry value
  // of both sides. A part of a block has no slots. Test both sides first,
  // because the other side also has the list of the slots.
  for (const auto *G : {&Old, &Now})
    for (unsigned I = 0; I < G->nodes.size(); ++I)
      if (G->mi(I).get("opaque") && G->nodes[I].op == MemoryValue) {
        New = G == &Now;
        At = I;
        return Gap("an atomic access next to a floating-point operation");
      }
  // Both sides have the same physical inputs. A register has one view.
  std::map<std::string, unsigned> Ports;
  std::map<std::string, std::string> Views;
  std::set<unsigned> Spaces;
  for (const auto *G : {&Old, &Now}) {
    std::set<std::string> Live;
    for (const auto &Item : array(obj(array(G->facts, "blocks")[0]), "live"))
      for (const auto &Unit : registerUnits(str(obj(Item), "reg")))
        Live.insert(Unit);
    for (unsigned I = 0; I < G->nodes.size(); ++I) {
      for (const auto &Mem : array(G->mi(I), "memory"))
        Spaces.insert(num(obj(Mem), "addressSpace"));
      const auto &Ops = array(G->mi(I), "operands");
      if (G->nodes[I].op != "COPY" || Ops.size() != 2)
        continue;
      auto Phys = obj(Ops[1]).getString("phys");
      if (!Phys)
        continue;
      auto Units = registerUnits(*Phys);
      bool Known = !Units.empty();
      for (const auto &Unit : Units)
        Known &= Live.count(Unit) &&
                 Views.emplace(Unit, Phys->str()).first->second == *Phys;
      if (!Known) {
        New = G == &Now;
        At = I;
        return Gap("unbound input or overlapping views of an input");
      }
      Ports.emplace(Phys->str(), 0);
    }
  }
  for (unsigned AS : {3u, 5u})
    if (Spaces.count(0) && Spaces.count(AS))
      return Gap("address spaces 0 and " + Twine(AS) +
                 " can name the same memory");
  if (Ports.size() > 256)
    return Gap("more than 256 inputs");
  A Inputs, Widths;
  for (auto &[Name, Index] : Ports) {
    Index = Widths.size();
    Inputs.push_back(A{Name, Index});
    Widths.push_back(32 * registerUnits(Name).size());
  }
  O Sides[2];
  for (unsigned K : {0u, 1u}) {
    Lowering L(K ? Now : Old, Ports, K);
    if (!L.run(Sides[K])) {
      New = K;
      At = L.At;
      return Gap(L.Error);
    }
  }
  // The proof and the query compare the blocks in their order.
  const auto &Before = array(Sides[0], "blocks"),
             &After = array(Sides[1], "blocks");
  auto Shape = [](const V &Block) {
    const auto &Jump = object(obj(Block), "jump");
    A Targets;
    if (const auto *Edges = Jump.getArray("edges"))
      for (const auto &Edge : *Edges)
        Targets.push_back(arr(Edge)[0]);
    return std::pair(Jump.getString("return"), std::move(Targets));
  };
  if (Before.size() != After.size())
    return Gap("different control flow");
  for (auto [L, R] : llvm::zip_equal(Before, After))
    if (Shape(L) != Shape(R))
      return Gap("different control flow or return registers");
  unsigned Count = Before.size();
  std::string Exit;
  for (const auto &Block : Before)
    if (auto Tag = object(obj(Block), "jump").getString("return"))
      Exit += (Exit.empty() ? "" : "; ") + Tag->str();
  O Binding{{"kind", "Memory"},
            {"profile", "amdgpu-fp-flow/v1"},
            {"environment", "ieee-preserve"},
            {"memory", O{{"model", FloatFlowModel}, {"blocks", Count}}},
            {"entry", std::move(Inputs)},
            {"widths", std::move(Widths)},
            {"exit", std::move(Exit)},
            {"effects", A{std::move(Sides[0]), std::move(Sides[1])}}};
  if (auto Problem = licenceProblem(Binding); !Problem.empty())
    return Gap(Problem);
  return Binding;
}
} // namespace mir
