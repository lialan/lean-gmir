#include "Control.h"
#include "llvm/CodeGen/MachineInstr.h"
#include "llvm/CodeGen/TargetOpcodes.h"
// Instructions that LLVM defines by other generic instructions. Replace each
// one with these instructions in the facts, before the binding reads them. So
// the independent program, the proof and the search for a counterexample use
// the semantics that the Lean library has for the steps. This file is trusted
// for the replacement. Each function names its source in LLVM.
namespace mir {
// LegalizerHelper and LangRef give each step of a reduction the operation of
// the matching scalar opcode.
static StringRef reductionStep(StringRef Op) {
  return llvm::StringSwitch<StringRef>(Op)
      .Case("G_VECREDUCE_SEQ_FADD", "G_FADD")
      .Case("G_VECREDUCE_SEQ_FMUL", "G_FMUL")
      .Case("G_VECREDUCE_FMAX", "G_FMAXNUM")
      .Case("G_VECREDUCE_FMIN", "G_FMINNUM")
      .Case("G_VECREDUCE_FMAXIMUM", "G_FMAXIMUM")
      .Case("G_VECREDUCE_FMINIMUM", "G_FMINIMUM")
      .Case("G_VECREDUCE_FMAXIMUMNUM", "G_FMAXIMUMNUM")
      .Case("G_VECREDUCE_FMINIMUMNUM", "G_FMINIMUMNUM")
      .Default({});
}
static bool isSequential(StringRef Op) {
  return Op.starts_with("G_VECREDUCE_SEQ_");
}
// The order of the steps is free. G_VECREDUCE_FADD and G_VECREDUCE_FMUL are not
// here. Their result depends on the order for ordinary numbers.
static bool isUnorderedExtreme(StringRef Op) {
  return !reductionStep(Op).empty() && !isSequential(Op);
}
static bool isIndexed(StringRef Op) {
  return Op == "G_INDEXED_LOAD" || Op == "G_INDEXED_SEXTLOAD" ||
         Op == "G_INDEXED_ZEXTLOAD" || Op == "G_INDEXED_STORE";
}

namespace {
struct Expander {
  const O &Facts;
  const O *Other = nullptr;
  A Rows, Regs;
  // The original number of each row, and the new number of each original row.
  std::vector<unsigned> Origin;
  std::map<unsigned, unsigned> Moved;
  std::map<unsigned, O> Types;
  unsigned NextReg = 0, Current = 0;
  std::string Error;

  explicit Expander(const O &Facts) : Facts(Facts) {
    for (const auto &Reg : array(Facts, "vregs")) {
      unsigned ID = num(obj(Reg), "vreg");
      Types.emplace(ID, obj(Reg));
      NextReg = std::max(NextReg, ID + 1);
    }
  }
  bool fail(const Twine &Why) {
    Error = Why.str();
    return false;
  }
  StringRef type(unsigned Reg) const {
    return Types.at(Reg).getString("llt").value_or("");
  }
  // A new register with the type and the bank of another one.
  unsigned clone(unsigned Reg) {
    O Copy = Types.at(Reg);
    Copy["vreg"] = NextReg;
    Types.emplace(NextReg, std::move(Copy));
    return NextReg++;
  }
  static O reg(unsigned Reg, bool Def) {
    O Op{{"kind", 0},
         {"vreg", Reg},
         {"def", Def},
         {"readsReg", !Def},
         {"sub", 0}};
    for (const auto *Key : {"implicit", "undef", "internal", "kill", "dead",
                            "debug", "earlyClobber"})
      Op[Key] = false;
    return Op;
  }
  void push(O MI) {
    MI["i"] = Rows.size();
    Origin.push_back(Current);
    Rows.push_back(std::move(MI));
  }
  // An instruction without an effect.
  void emit(unsigned Opcode, StringRef Name, unsigned Flags,
            ArrayRef<unsigned> Defs, ArrayRef<unsigned> Uses) {
    const auto &From = obj(array(Facts, "mi")[Current]);
    O MI{{"opcode", Opcode},
         {"mnemonic", Name.str()},
         {"bb", num(From, "bb")},
         {"domain", "pre-isel-generic"},
         {"flags", Flags},
         {"mmoCount", 0},
         {"memory", A{}},
         {"descriptorFlags", field(From, "descriptorFlags")},
         {"targetBits", field(From, "targetBits")},
         {"wouldBeTriviallyDead", true}};
    for (const auto *Key :
         {"phi", "call", "load", "store", "sideEffects", "terminator", "debug",
          "return", "branch", "barrier", "mayRaiseFPException", "convergent",
          "notDuplicable", "bundlePred", "bundleSucc"})
      MI[Key] = false;
    MI["pseudo"] = true;
    A Ops;
    for (unsigned Reg : Defs) {
      auto Op = reg(Reg, true);
      Op["defOrdinal"] = Ops.size();
      Op["operand"] = Ops.size();
      Ops.push_back(std::move(Op));
    }
    for (unsigned Reg : Uses) {
      auto Op = reg(Reg, false);
      Op["operand"] = Ops.size();
      Ops.push_back(std::move(Op));
    }
    MI["operands"] = std::move(Ops);
    push(std::move(MI));
  }
  std::optional<std::vector<unsigned>> registers(const O &MI, unsigned Defs) {
    std::vector<unsigned> Regs;
    for (auto [I, Arg] : llvm::enumerate(array(MI, "operands"))) {
      const auto &Op = obj(Arg);
      auto Reg = Op.getInteger("vreg");
      if (!Reg || flag(Op, "implicit") || flag(Op, "undef") || num(Op, "sub") ||
          Op.get("tiedTo") || flag(Op, "def") != (I < Defs))
        return std::nullopt;
      Regs.push_back(*Reg);
    }
    return Regs;
  }

  // GenericOpcode.md "G_INDEXED_LOAD": "Combines a GEP with a load. $newaddr is
  // set to $base + $offset. If $am is 0 (post-indexed), then the value is
  // loaded from $base; if $am is 1 (pre-indexed) then the value is loaded from
  // $newaddr." The other loads extend as G_SEXTLOAD and G_ZEXTLOAD do, and
  // G_INDEXED_STORE has the same indexing. The address has no flag, so it wraps
  // as G_PTR_ADD without a flag does. The memory operand stays with the access.
  bool indexed(const O &MI, bool Store) {
    auto Name = str(MI, "mnemonic");
    const auto &Args = array(MI, "operands");
    auto Mode = Args.empty() ? std::optional<StringRef>()
                             : obj(Args.back()).getString("imm");
    A Kept(Args);
    if (Mode)
      Kept.pop_back();
    auto Regs = registers(O{{"operands", std::move(Kept)}}, Store ? 1 : 2);
    if (!Regs || Regs->size() != 4 || !Mode || (*Mode != "0" && *Mode != "1"))
      return fail("unsupported operands");
    unsigned Next = (*Regs)[!Store], Base = (*Regs)[2], Offset = (*Regs)[3];
    emit(TargetOpcode::G_PTR_ADD, "G_PTR_ADD", 0, Next, {Base, Offset});
    unsigned Address = *Mode == "1" ? Next : Base;
    std::string Plain = "G_" + Name.substr(StringRef("G_INDEXED_").size());
    unsigned Opcode = llvm::StringSwitch<unsigned>(Plain)
                          .Case("G_LOAD", TargetOpcode::G_LOAD)
                          .Case("G_SEXTLOAD", TargetOpcode::G_SEXTLOAD)
                          .Case("G_ZEXTLOAD", TargetOpcode::G_ZEXTLOAD)
                          .Case("G_STORE", TargetOpcode::G_STORE);
    if (Store)
      emit(Opcode, Plain, num(MI, "flags"), {}, {(*Regs)[1], Address});
    else
      emit(Opcode, Plain, num(MI, "flags"), (*Regs)[0], Address);
    auto &Access = *Rows.back().getAsObject();
    for (const auto *Key :
         {"mmoCount", "memory", "load", "store", "wouldBeTriviallyDead"})
      Access[Key] = field(MI, Key);
    return true;
  }

  // LangRef "llvm.modf.*": two results. GMIR/FPIntegral.lean has one
  // operation for each result, with the name after the colon.
  bool modf(const O &MI) {
    auto Regs = registers(MI, 2);
    if (!Regs || Regs->size() != 3)
      return fail("unsupported operands");
    for (unsigned I : {0u, 1u})
      emit(TargetOpcode::G_FMODF, I ? "G_FMODF:integer" : "G_FMODF:fraction",
           num(MI, "flags"), (*Regs)[I], (*Regs)[2]);
    return true;
  }

  // Does the other side join two results of `Step`, and with which lanes does
  // it apply `Step` to a vector? Both answers only select an order.
  std::pair<bool, unsigned> shapeOf(StringRef Step) const {
    std::map<unsigned, bool> Results;
    std::map<unsigned, StringRef> Seen;
    for (const auto &Reg : array(*Other, "vregs"))
      Seen.emplace(num(obj(Reg), "vreg"),
                   obj(Reg).getString("llt").value_or(""));
    bool Tree = false;
    unsigned Lanes = 0;
    for (const auto &Row : array(*Other, "mi")) {
      if (str(obj(Row), "mnemonic") != Step)
        continue;
      unsigned Joined = 0;
      for (const auto &Arg : array(obj(Row), "operands"))
        if (auto Reg = obj(Arg).getInteger("vreg")) {
          if (flag(obj(Arg), "def")) {
            Results[*Reg] = true;
            if (unsigned Count = integerShape(Seen[*Reg]).Count; Count > 1)
              Lanes = Lanes ? std::min(Lanes, Count) : Count;
          } else {
            Joined += Results.count(*Reg);
          }
        }
      Tree |= Joined > 1;
    }
    return {Tree, Lanes};
  }

  // GenericOpcode.md: "The SEQ variants perform reductions in sequential
  // order", from the start value and the first lane. LangRef
  // "llvm.vector.reduce.fadd.*" and "llvm.vector.reduce.fmul.*" give the loop.
  // LangRef "llvm.vector.reduce.fmax.*" and the related intrinsics: the steps
  // have the semantics of the scalar intrinsic, and their order is not
  // deterministic. So each order gives a permitted result, but a result of
  // one order is not each permitted result. The caller uses such an expansion
  // only for the old side of a refinement.
  bool reduce(const O &MI) {
    auto Name = str(MI, "mnemonic");
    bool Sequential = isSequential(Name);
    auto Regs = registers(MI, 1);
    if (!Regs || Regs->size() != (Sequential ? 3u : 2u))
      return fail("unsupported operands");
    unsigned Dst = Regs->front(), Vector = Regs->back();
    StringRef Element = type(Dst), Source = type(Vector);
    unsigned Count = integerShape(Source).Count;
    if (Count < 2 || !Element.contains("f") ||
        Source != ("<" + Twine(Count) + " x " + Element + ">").str())
      return fail("unsupported vector type " + Source);
    if (Sequential && type((*Regs)[1]) != Element)
      return fail("unsupported operands");
    unsigned Flags = num(MI, "flags");
    // The promise of a flag is about the operands and the result. A NaN of one
    // step is a NaN of the result. An infinity of one step is an infinity or a
    // NaN of the result only if no operand is a NaN.
    if (Sequential && (Flags & MachineInstr::FmNoInfs) &&
        !(Flags & MachineInstr::FmNoNans))
      return fail("the flag ninf without nnan");
    auto StepName = reductionStep(Name);
    unsigned Step = llvm::StringSwitch<unsigned>(StepName)
                        .Case("G_FADD", TargetOpcode::G_FADD)
                        .Case("G_FMUL", TargetOpcode::G_FMUL)
                        .Case("G_FMAXNUM", TargetOpcode::G_FMAXNUM)
                        .Case("G_FMINNUM", TargetOpcode::G_FMINNUM)
                        .Case("G_FMAXIMUM", TargetOpcode::G_FMAXIMUM)
                        .Case("G_FMINIMUM", TargetOpcode::G_FMINIMUM)
                        .Case("G_FMAXIMUMNUM", TargetOpcode::G_FMAXIMUMNUM)
                        .Case("G_FMINIMUMNUM", TargetOpcode::G_FMINIMUMNUM);
    std::vector<unsigned> Lanes;
    for (unsigned K = 0; K < Count; ++K)
      Lanes.push_back(clone(Dst));
    emit(TargetOpcode::G_UNMERGE_VALUES, "G_UNMERGE_VALUES", 0, Lanes, Vector);
    unsigned Left = Count - !Sequential;
    auto Join = [&](unsigned X, unsigned Y) {
      unsigned Result = --Left ? clone(Dst) : Dst;
      emit(Step, StepName, Flags, Result, {X, Y});
      return Result;
    };
    if (Sequential) {
      unsigned Result = (*Regs)[1];
      for (unsigned Lane : Lanes)
        Result = Join(Result, Lane);
      return true;
    }
    auto [Tree, Part] = shapeOf(StepName);
    // Join neighbors, each with `Size` lanes, until one part is left.
    auto Halve = [&](unsigned Size) {
      while (Lanes.size() > Size) {
        std::vector<unsigned> Next;
        for (unsigned First = 0; First < Lanes.size(); First += 2 * Size)
          for (unsigned K = 0; K < Size; ++K)
            Next.push_back(Join(Lanes[First + K], Lanes[First + K + Size]));
        Lanes = std::move(Next);
      }
    };
    if (isPowerOf2_32(Count)) {
      if (Part > 1 && Part < Count && isPowerOf2_32(Part))
        Halve(Part);
      if (Tree)
        Halve(1);
    }
    unsigned Result = Lanes.front();
    for (unsigned Lane : llvm::drop_begin(Lanes))
      Result = Join(Result, Lane);
    return true;
  }

  bool run(bool Unordered) {
    for (const auto &Row : array(Facts, "mi")) {
      const auto &MI = obj(Row);
      auto Name = str(MI, "mnemonic");
      Moved[Current] = Rows.size();
      bool Done = true;
      if (Name == "G_FMODF")
        Done = modf(MI);
      else if (isIndexed(Name))
        Done = indexed(MI, Name == "G_INDEXED_STORE");
      else if (isSequential(Name) || (Unordered && isUnorderedExtreme(Name)))
        Done = reduce(MI);
      else
        push(MI);
      if (!Done)
        return false;
      if (Rows.size() > 4096)
        return fail("too many steps");
      ++Current;
    }
    return true;
  }

  // Number the rows and make the register index of the snapshot again.
  O finish() {
    std::map<unsigned, unsigned> Position;
    std::map<unsigned, A> Defs, Uses;
    std::map<unsigned, unsigned> Unique;
    for (auto [I, Row] : llvm::enumerate(Rows)) {
      auto &MI = *Row.getAsObject();
      MI["pos"] = Position[num(MI, "bb")]++;
      for (auto [K, Arg] : llvm::enumerate(array(MI, "operands"))) {
        const auto &Op = obj(Arg);
        auto Reg = Op.getInteger("vreg");
        if (!Reg)
          continue;
        if (flag(Op, "def")) {
          Defs[*Reg].push_back(A{I, K});
          Unique[*Reg] = I;
        } else if (!flag(Op, "debug"))
          Uses[*Reg].push_back(A{I, K});
      }
    }
    for (auto &[ID, Reg] : Types) {
      if (field(Reg, "uniqueMI") != V(nullptr) || Defs[ID].size() == 1)
        Reg["uniqueMI"] = Unique.at(ID);
      Reg["defs"] = std::move(Defs[ID]);
      Reg["usesNoDbg"] = std::move(Uses[ID]);
      Regs.push_back(std::move(Reg));
    }
    O Result = Facts;
    Result["mi"] = std::move(Rows);
    Result["vregs"] = std::move(Regs);
    return Result;
  }
};
} // namespace

std::optional<ExpandedPair> expandOperations(const Pair &P, const O &Analysis) {
  const V *Endpoints[] = {&P.old, &P.now};
  bool Any = false, NewUnordered = false, Straight = false;
  std::set<std::string> Free;
  for (unsigned Side : {0u, 1u})
    for (const auto &Row :
         array(object(obj(*Endpoints[Side]), "facts"), "mi")) {
      auto Name = str(obj(Row), "mnemonic");
      Straight |= isIndexed(Name);
      Any |= Name == "G_FMODF" || isSequential(Name) || Straight;
      if (!isUnorderedExtreme(Name))
        continue;
      if (Side)
        NewUnordered = true;
      else
        Free.insert(std::move(Name));
    }
  // The new side can use each order. So the old side also keeps the reduction,
  // and the preservation tier compares the two.
  bool Unordered = !Free.empty() && !NewUnordered;
  if (!Any && !Unordered)
    return std::nullopt;
  ExpandedPair Result{P, {}, {}, {}, {}, {}};
  if (Unordered)
    for (const auto &Name : Free)
      Result.FreeOrder.push_back(Name);
  A Gaps;
  for (unsigned Side : {0u, 1u}) {
    const auto &Facts = object(obj(*Endpoints[Side]), "facts");
    Expander E(Facts);
    E.Other = &object(obj(*Endpoints[!Side]), "facts");
    if (!E.run(Unordered && !Side)) {
      const auto &MI = obj(array(Facts, "mi")[E.Current]);
      Result.Unsupported = str(MI, "mnemonic") + ": " + E.Error;
      Result.Location = O{{"side", Side ? "new" : "old"},
                          {"mi", E.Current},
                          {"block", "bb." + std::to_string(num(MI, "bb"))},
                          {"opcode", str(MI, "mnemonic")},
                          {"instruction", O(MI)}};
      return Result;
    }
    // A gap of the structural analysis stays, except for an instruction that
    // is not there now.
    for (const auto &Gap : array(Analysis, "gaps")) {
      const auto *Item = Gap.getAsArray();
      if (!Item || Item->size() != 3) {
        if (!Side)
          Gaps.push_back(Gap);
        continue;
      }
      if ((*Item)[0] != (Side ? "new" : "old"))
        continue;
      unsigned I = integer((*Item)[1]), J = E.Moved.at(I);
      if (field(obj(array(Facts, "mi")[I]), "mnemonic") ==
          field(obj(E.Rows[J]), "mnemonic"))
        Gaps.push_back(A{(*Item)[0], J, (*Item)[2]});
    }
    Result.Origin[Side] = E.Origin;
    V &Endpoint = Side ? Result.Pairing.now : Result.Pairing.old;
    auto Steps = E.finish();
    if (Straight)
      Steps["straightMemory"] = true;
    (*Endpoint.getAsObject())["facts"] = std::move(Steps);
  }
  Result.Analysis = O{{"context", A{}},
                      {"joints", A{}},
                      {"ports", A{}},
                      {"regions", A{}},
                      {"gaps", std::move(Gaps)}};
  return Result;
}
} // namespace mir
