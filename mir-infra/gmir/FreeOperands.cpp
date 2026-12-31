#include "Licence.h"
#include "llvm/CodeGen/MachineInstr.h"
// A counterexample needs each permitted form of an expression with a rewrite
// flag. The program does not have the forms that a compiler gets when an
// operand is a constant: it can be the value of a product or of a quotient that
// the compiler folded. A compiler can find such a constant in many ways: from a
// comparison on the path, from the result of an operation (`x / x`, or `x * x`
// for a large `x`), from a flag that excludes each other value, or from memory.
//
// So each operand counts as a possible constant, except a free value. Free is
// a statement about all executions: for each value of the type there is an
// execution with this value, and nothing in the function makes one of these
// executions different from the others. The list of the free values has a
// reason for each entry:
//
// 1. A register that is an input of the function. The caller gives each value.
// 2. A floating-point G_LOAD in the entry block, before each write to memory,
//    from an address that depends on inputs and offsets only. The caller gives
//    the bytes.
// 3. COPY, G_BITCAST and G_TRUNC of a free value. For each result there is an
//    operand.
// 4. G_MERGE_VALUES and G_BUILD_VECTOR of free values that have no common
//    input. For each result there is a list of operands.
//
// In addition, each instruction that depends on the value, directly or through
// other instructions, is in the list isHarmless. The list has no comparison, no
// condition, no address and no instruction that can give poison. Nothing else
// can make a difference between the executions.
//
// There is one exception for nnan and ninf (isAlone). They exclude executions.
// Many of them together can leave one value, but one sum, product or quotient
// of independent free values cannot. With 0 or 1 for the other operands, each
// operand can have each finite value, and a divisor each such value but 0. The
// instruction can have a partner (see below). No other instruction with nnan or
// ninf can depend on a value of the expression.
//
// Two computed operands are not possible constants. They are the partners of
// the shapes 2 and 3 of Expander::findOpen:
//
// * The product `a * b` of a sum, for two free values without a common input.
//   With `a = 1` the product can have each value of `b`.
// * The reciprocal `1 / b` of a product, for a free `b`. It is 1 for `b = 1`
//   and 0.5 for `b = 2`.
namespace mir {
namespace {
constexpr unsigned AnyValue = MachineInstr::FmNsz | MachineInstr::FmArcp |
                              MachineInstr::FmContract | MachineInstr::FmAfn |
                              MachineInstr::FmReassoc;
constexpr unsigned NoValue = MachineInstr::FmNoNans | MachineInstr::FmNoInfs;

class Values {
  const Graph &G;
  unsigned N;
  // The nodes after the instructions are the memory after a write, the memory
  // at the entry and the register units at the entry.
  unsigned Memory, EntryMemory, Count;
  std::map<unsigned, unsigned> Units;
  std::map<unsigned, StringRef> Types;
  std::set<StringRef> Inputs;
  // The instructions that a result depends on.
  std::vector<std::set<unsigned>> Sources;
  // The values that an instruction outside the list of isHarmless reads.
  std::set<unsigned> Observed;
  // The instructions with nnan or ninf that do not observe their operands.
  std::set<unsigned> Alone;
  // The first instruction that can write memory.
  unsigned FirstWrite;

  const A &operands(unsigned I) const { return array(G.mi(I), "operands"); }
  StringRef op(unsigned I) const {
    return I < N ? StringRef(G.nodes[I].op) : "";
  }
  bool isConstant(unsigned I) const {
    return op(I) == "G_CONSTANT" || op(I) == "G_FCONSTANT";
  }
  unsigned throughCopies(unsigned I) const {
    while (op(I) == "COPY" && G.nodes[I].inputs.size() == 1)
      I = G.nodes[I].inputs[0].def;
    return I;
  }
  bool isEntry(unsigned I) const {
    return !G.nodes[I].bb &&
           array(obj(array(G.facts, "blocks")[0]), "pred").empty();
  }
  std::set<unsigned> sources(unsigned I, unsigned Operand) const;
  std::set<unsigned> path(const std::set<unsigned> &From) const;
  bool isHarmless(unsigned I, unsigned Operand) const;
  bool isInput(unsigned I) const;
  bool isLoaded(unsigned I) const;
  bool isFree(unsigned I) const;
  bool areFree(unsigned I) const;
  bool areIndependent(unsigned I) const;
  bool isPartner(unsigned I, unsigned J) const;
  bool isAlone(unsigned I) const;

public:
  explicit Values(const Graph &G);
  bool opens(unsigned I) const;
};
} // namespace

std::set<unsigned> Values::sources(unsigned I, unsigned Operand) const {
  std::set<unsigned> Result;
  for (const auto &R : G.nodes[I].inputs)
    if (R.operand == Operand)
      Result.insert(R.def);
  const auto &Arg = obj(operands(I)[Operand]);
  if (Arg.get("phys") && !flag(Arg, "def"))
    for (const auto &Unit : array(Arg, "units"))
      Result.insert(Units.at(integer(Unit)));
  return Result;
}

std::set<unsigned> Values::path(const std::set<unsigned> &From) const {
  std::set<unsigned> Seen;
  SmallVector<unsigned> Work(From.begin(), From.end());
  while (!Work.empty()) {
    unsigned I = Work.pop_back_val();
    if (Seen.insert(I).second)
      Work.append(Sources[I].begin(), Sources[I].end());
  }
  return Seen;
}

// The instruction has a defined result for each value of the operand, and it
// does not select an execution.
bool Values::isHarmless(unsigned I, unsigned Operand) const {
  unsigned Flags = num(G.mi(I), "flags");
  if (Alone.count(I))
    Flags &= ~NoValue;
  if (Flags & ~AnyValue)
    return false;
  StringRef Op = op(I);
  if (Op == "G_SELECT")
    return Operand != 1;
  if (Op == "G_STORE")
    return Operand == 0;
  if (flag(G.mi(I), "return"))
    return true;
  return llvm::StringSwitch<bool>(Op)
      .Cases({"COPY", "G_BITCAST", "G_TRUNC", "G_ZEXT", "G_ANYEXT"}, true)
      .Cases({"G_MERGE_VALUES", "G_UNMERGE_VALUES", "G_BUILD_VECTOR"}, true)
      .Cases({"G_PHI", "G_FNEG", "G_FABS", "G_FPEXT", "G_FPTRUNC"}, true)
      .Cases({"G_FADD", "G_FSUB", "G_FMUL", "G_FDIV", "G_FREM"}, true)
      .Cases({"G_FMA", "G_FSQRT", "G_FCANONICALIZE"}, true)
      .Default(false);
}

Values::Values(const Graph &G)
    : G(G), N(G.nodes.size()), Memory(N), EntryMemory(N + 1) {
  Count = N + 2;
  for (const auto &Item : array(G.facts, "vregs"))
    if (auto Type = obj(Item).getString("llt"))
      Types.emplace(num(obj(Item), "vreg"), *Type);
  for (const auto &Item : array(obj(array(G.facts, "blocks")[0]), "live"))
    if (auto Reg = obj(Item).getString("reg"))
      Inputs.insert(*Reg);
  for (unsigned I = 0; I < N; ++I)
    for (const auto &Arg : operands(I))
      if (obj(Arg).get("phys") && !flag(obj(Arg), "def"))
        for (const auto &Unit : array(obj(Arg), "units"))
          if (Units.emplace(integer(Unit), Count).second)
            ++Count;
  Sources.resize(Count);
  FirstWrite = N;
  Sources[Memory].insert(EntryMemory);
  std::vector<std::vector<std::set<unsigned>>> From(N);
  std::set<unsigned> Read;
  for (unsigned I = 0; I < N; ++I) {
    if (isDebugValue(G, I))
      continue;
    const auto &MI = G.mi(I);
    bool Write = flag(MI, "store") || flag(MI, "call");
    if (Write)
      FirstWrite = std::min(FirstWrite, I);
    if (Write || flag(MI, "load"))
      Sources[I].insert(isEntry(I) && FirstWrite == N ? EntryMemory : Memory);
    for (unsigned K = 0; K < operands(I).size(); ++K) {
      const auto &List = From[I].emplace_back(sources(I, K));
      Sources[I].insert(List.begin(), List.end());
      if (Write)
        Sources[Memory].insert(List.begin(), List.end());
    }
  }
  // Observed is empty here, so isFree tests only the form of a value.
  for (unsigned I = 0; I < N; ++I)
    if (isAlone(I)) {
      Alone.insert(I);
      for (const auto &R : G.nodes[I].inputs)
        if (isPartner(I, R.def))
          Alone.insert(R.def);
    }
  for (unsigned I = 0; I < N; ++I)
    for (unsigned K = 0; K < From[I].size(); ++K)
      if (!isHarmless(I, K))
        Read.insert(From[I][K].begin(), From[I][K].end());
  Observed = path(Read);
}

bool Values::isInput(unsigned I) const {
  if (op(I) != "COPY" || !G.nodes[I].inputs.empty() || !isEntry(I))
    return false;
  auto Name = obj(operands(I)[1]).getString("phys");
  if (!Name)
    return false;
  // The live-in list has the 32-bit parts of a wide register.
  SmallVector<StringRef> Parts;
  Name->split(Parts, '_');
  return Inputs.count(*Name) || llvm::all_of(Parts, [&](StringRef Part) {
           return Inputs.count(Part);
         });
}

bool Values::isLoaded(unsigned I) const {
  if (op(I) != "G_LOAD" || !isEntry(I) || I > FirstWrite)
    return false;
  // An integer load can have a list of the possible values.
  auto Type = Types.find(G.nodes[I].defs[0]);
  if (Type == Types.end() || !Type->second.contains('f'))
    return false;
  // A pseudo object can be the constant pool. IRFacts.cpp has the rule for a
  // constant of the module.
  for (const auto &Item : array(G.mi(I), "memory"))
    if (const auto *Object = obj(Item).getObject("object"))
      if (str(*Object, "kind") != "ir")
        return false;
  return llvm::all_of(path(sources(I, 1)), [&](unsigned J) {
    return J >= N || isInput(J) || isConstant(J) || op(J) == "COPY" ||
           op(J) == "G_PTR_ADD";
  });
}

bool Values::isFree(unsigned I) const {
  if (I >= N || Observed.count(I))
    return false;
  // Another COPY or G_LOAD can read the same input.
  if (isInput(I))
    return llvm::none_of(Sources[I],
                         [&](unsigned J) { return Observed.count(J); });
  if (isLoaded(I))
    return !Observed.count(EntryMemory);
  return llvm::StringSwitch<bool>(op(I))
             .Cases({"COPY", "G_BITCAST", "G_TRUNC"}, true)
             .Cases({"G_MERGE_VALUES", "G_BUILD_VECTOR"}, true)
             .Default(false) &&
         areFree(I);
}

// No two operands have a common input.
bool Values::areIndependent(unsigned I) const {
  std::set<unsigned> Seen;
  for (const auto &R : G.nodes[I].inputs)
    for (unsigned J : path({R.def}))
      if (!isConstant(J) && !Seen.insert(J).second)
        return false;
  return !G.nodes[I].inputs.empty();
}

bool Values::areFree(unsigned I) const {
  return areIndependent(I) &&
         llvm::all_of(G.nodes[I].inputs,
                      [&](const Read &R) { return isFree(R.def); });
}

bool Values::isAlone(unsigned I) const {
  bool Shape = llvm::StringSwitch<bool>(op(I))
                   .Cases({"G_FADD", "G_FSUB", "G_FMUL", "G_FDIV"}, true)
                   .Default(false);
  if (!Shape || !areIndependent(I))
    return false;
  std::set<unsigned> Expression{I};
  for (const auto &R : G.nodes[I].inputs) {
    if (isPartner(I, R.def))
      Expression.insert(R.def);
    else if (!isFree(R.def))
      return false;
  }
  auto Path = path({I});
  return llvm::none_of(llvm::seq(0u, N), [&](unsigned J) {
    return (num(G.mi(J), "flags") & NoValue) && !Expression.count(J) &&
           llvm::any_of(path({J}), [&](unsigned K) {
             return !isConstant(K) && Path.count(K);
           });
  });
}

// J is an operand of I. Expander::findOpen has the rule for the flags that the
// two instructions have in common.
bool Values::isPartner(unsigned I, unsigned J) const {
  if ((op(I) == "G_FADD" || op(I) == "G_FSUB") && op(J) == "G_FMUL")
    return areFree(J);
  // Expander::findOpen compares the numerator with 1.
  if (op(I) == "G_FMUL" && op(J) == "G_FDIV" && G.nodes[J].inputs.size() == 2)
    return (rewriteFlags(G.mi(I)) & rewriteFlags(G.mi(J)) &
            MachineInstr::FmArcp) &&
           isConstant(throughCopies(G.nodes[J].inputs[0].def)) &&
           isFree(G.nodes[J].inputs[1].def);
  return false;
}

bool Values::opens(unsigned I) const {
  unsigned Licence = rewriteFlags(G.mi(I));
  StringRef Op = op(I);
  // These operations are not a sum, a product or a quotient. So no flag permits
  // a rewrite with the value of an operand.
  bool Other =
      llvm::StringSwitch<bool>(Op)
          .Cases({"G_FMA", "G_FNEG", "G_FABS", "G_SELECT", "G_PHI"}, true)
          .Cases({"G_FPEXT", "G_FPTRUNC", "G_FCANONICALIZE"}, true)
          .Default(false);
  bool Product = Op == "G_FMUL" || Op == "G_FDIV";
  bool Sum = Op == "G_FADD" || Op == "G_FSUB";
  if (((Licence & MachineInstr::FmContract) && !Other && !Product) ||
      ((Licence & MachineInstr::FmArcp) && !Other && !Sum))
    return llvm::any_of(G.nodes[I].inputs, [&](const Read &R) {
      unsigned J = throughCopies(R.def);
      // Expander::findOpen has the rule for a literal.
      return !isConstant(J) && !isFree(R.def) && !isPartner(I, J);
    });
  // An equality can put another expression in the place of an operand. Nothing
  // compares a free value.
  if (llvm::none_of(llvm::seq(0u, N), [&](unsigned J) {
        return J != I && (rewriteFlags(G.mi(J)) & Licence);
      }))
    return false;
  std::set<unsigned> Seen;
  SmallVector<unsigned> Work(Sources[I].begin(), Sources[I].end());
  while (!Work.empty()) {
    unsigned J = Work.pop_back_val();
    if (isFree(J) || !Seen.insert(J).second)
      continue;
    if (Observed.count(J))
      return true;
    Work.append(Sources[J].begin(), Sources[J].end());
  }
  return false;
}

std::vector<bool> hasOpenOperand(const Graph &G) {
  std::vector<bool> Result(G.nodes.size());
  Values V(G);
  for (unsigned I = 0; I < Result.size(); ++I)
    Result[I] = rewriteFlags(G.mi(I)) && V.opens(I);
  return Result;
}
} // namespace mir
