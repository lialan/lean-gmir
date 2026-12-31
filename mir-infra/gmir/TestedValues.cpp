#include "Licence.h"
#include "llvm/ADT/APFloat.h"
#include "llvm/CodeGen/MachineInstr.h"
#include "llvm/IR/InstrTypes.h"
// A test can give a compiler the exact value of a register on one path. Then
// the compiler can put this value in an expression with a rewrite flag. The
// claim has no form for the new expression, so there is no counterexample.
//
//   %b = G_FCMP oeq %x, 0.1        On the path with %b = 1 this is
//   %r = arcp G_FDIV %x, %z        arcp G_FDIV 0.1, %z
//
// The rule does not look for the path. A test anywhere in the function counts.
// The default is that a test fixes each value that it depends on:
//
// * Each value on a data path to a test that depends on a constant counts as a
//   constant. This is also true for a value that a compiler can compute back,
//   for example %x in `%x + 1 == 5`.
// * An equality without a constant can replace one operand by the other one. So
//   it adds the instructions with a flag on the paths to one operand to the
//   paths of the other operand.
// * A value of one bit, and the result of a comparison, is a constant on each
//   side of a branch or G_SELECT.
//
// Only one shape is no such test: an ordered or unordered G_FCMP for less or
// greater, when both results of the test permit two or more values for each
// operand (Tests::isRange). No other test depends on its operands.
namespace mir {
namespace {
class Tests {
  const Graph &G;
  unsigned N;
  // The nodes after the instructions are the memory and the register units at
  // the entry.
  unsigned Memory, Count;
  std::map<unsigned, unsigned> Units;
  std::map<unsigned, StringRef> Types;
  // The data operands. `Conditions` has the condition of each G_SELECT.
  std::vector<std::set<unsigned>> Data, Conditions;
  std::vector<bool> Fixed;
  std::vector<unsigned> Flags;

  struct Test {
    std::set<unsigned> Values;
    bool Constant, Range;
  };
  std::vector<Test> List;

  const A &operands(unsigned I) const { return array(G.mi(I), "operands"); }
  StringRef op(unsigned I) const {
    return I < N ? StringRef(G.nodes[I].op) : "";
  }
  bool isConstant(unsigned I) const {
    return op(I) == "G_CONSTANT" || op(I) == "G_FCONSTANT";
  }
  static bool isComparison(StringRef Op) {
    return Op == "G_ICMP" || Op == "G_FCMP" || Op == "G_IS_FPCLASS";
  }
  // The type of the first result.
  StringRef type(unsigned I) const {
    if (I >= N || G.nodes[I].defs.empty())
      return "";
    auto It = Types.find(G.nodes[I].defs[0]);
    return It == Types.end() ? "" : It->second;
  }
  bool isBit(unsigned I) const {
    auto Type = type(I);
    return isComparison(op(I)) || Type == "i1" || Type == "s1" ||
           Type.ends_with(" x i1>") || Type.ends_with(" x s1>");
  }
  std::set<unsigned> sources(unsigned I, unsigned Operand) const {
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
  // The nodes on the data paths to `From`. The condition of a G_SELECT selects
  // a value but is not a part of it.
  std::set<unsigned> path(const std::set<unsigned> &From, bool WithConditions,
                          bool StopAtComparison = false) const {
    std::set<unsigned> Seen;
    SmallVector<unsigned> Work(From.begin(), From.end());
    while (!Work.empty()) {
      unsigned I = Work.pop_back_val();
      if ((StopAtComparison && isComparison(op(I))) || !Seen.insert(I).second)
        continue;
      Work.append(Data[I].begin(), Data[I].end());
      if (WithConditions)
        Work.append(Conditions[I].begin(), Conditions[I].end());
    }
    return Seen;
  }
  bool overlap(const std::set<unsigned> &X, const std::set<unsigned> &Y) const {
    return llvm::any_of(
        X, [&](unsigned I) { return !isConstant(I) && Y.count(I); });
  }
  bool isFree(unsigned I) const;
  bool isRange(unsigned I) const;
  void collect();
  void spread();

public:
  explicit Tests(const Graph &G);
  bool opens(unsigned I) const;
};
} // namespace

Tests::Tests(const Graph &G) : G(G), N(G.nodes.size()), Memory(N) {
  Count = N + 1;
  for (const auto &Item : array(G.facts, "vregs"))
    if (auto Type = obj(Item).getString("llt"))
      Types.emplace(num(obj(Item), "vreg"), *Type);
  for (unsigned I = 0; I < N; ++I)
    for (const auto &Arg : operands(I))
      if (obj(Arg).get("phys") && !flag(obj(Arg), "def"))
        for (const auto &Unit : array(obj(Arg), "units"))
          if (Units.emplace(integer(Unit), Count).second)
            ++Count;
  Data.resize(Count);
  Conditions.resize(Count);
  Fixed.resize(Count);
  Flags.resize(Count);
  for (unsigned I = 0; I < N; ++I) {
    if (isDebugValue(G, I))
      continue;
    StringRef Op = G.nodes[I].op;
    const auto &MI = G.mi(I);
    // The address of a load selects a cell. It is not a part of the value.
    bool Load = isPlainLoad(Op), Store = Op == "G_STORE";
    if (Load || flag(MI, "load") || flag(MI, "call"))
      Data[I].insert(Memory);
    if (Load)
      continue;
    for (unsigned K = 0; K < operands(I).size(); ++K) {
      auto From = sources(I, K);
      auto &To = Op == "G_SELECT" && K == 1 ? Conditions[I] : Data[I];
      To.insert(From.begin(), From.end());
      if (Store ? K == 0 : flag(MI, "store") || flag(MI, "call"))
        Data[Memory].insert(From.begin(), From.end());
    }
  }
  collect();
  spread();
}

// The value can be each value of its type, and no two of its parts depend on
// each other.
bool Tests::isFree(unsigned I) const {
  StringRef Op = op(I);
  if (Op == "G_LOAD")
    return true;
  if (Op == "COPY" && G.nodes[I].inputs.empty())
    return true;
  bool Joins = Op == "G_MERGE_VALUES" || Op == "G_BUILD_VECTOR";
  if (!Joins && Op != "COPY" && Op != "G_BITCAST" && Op != "G_TRUNC")
    return false;
  std::set<unsigned> Seen;
  for (const auto &R : G.nodes[I].inputs) {
    auto Values = path({R.def}, /*WithConditions=*/true);
    if (!isFree(R.def) || overlap(Seen, Values))
      return false;
    Seen.insert(Values.begin(), Values.end());
  }
  return true;
}

// A comparison of two free values, or of a free value and a constant with two
// or more numbers on each side of it.
bool Tests::isRange(unsigned I) const {
  if (op(I) != "G_FCMP")
    return false;
  const auto &Ops = operands(I);
  switch (num(obj(Ops[1]), "predicate")) {
  default:
    return false;
  case CmpInst::FCMP_OGT:
  case CmpInst::FCMP_OGE:
  case CmpInst::FCMP_OLT:
  case CmpInst::FCMP_OLE:
  case CmpInst::FCMP_UGT:
  case CmpInst::FCMP_UGE:
  case CmpInst::FCMP_ULT:
  case CmpInst::FCMP_ULE:
    break;
  }
  bool Free = false;
  std::set<unsigned> Seen;
  for (unsigned K : {2u, 3u}) {
    auto From = sources(I, K);
    if (From.size() != 1)
      return false;
    unsigned J = *From.begin();
    if (op(J) == "G_FCONSTANT") {
      const auto &Literal = obj(operands(J)[1]);
      auto Format = Literal.getString("fpFormat").value_or("");
      if (Format != "half" && Format != "bfloat" && Format != "float" &&
          Format != "double")
        return false;
      const auto &Semantics = Format == "half"     ? APFloat::IEEEhalf()
                              : Format == "bfloat" ? APFloat::BFloat()
                              : Format == "float"  ? APFloat::IEEEsingle()
                                                   : APFloat::IEEEdouble();
      unsigned Width = APFloat::getSizeInBits(Semantics);
      APInt Bits;
      if (StringRef(str(Literal, "bits")).getAsInteger(16, Bits) ||
          Bits.getActiveBits() > Width)
        return false;
      APFloat Value(Semantics, Bits.zextOrTrunc(Width));
      if (!Value.isFinite() || Value.isLargest() || (-Value).isLargest())
        return false;
      continue;
    }
    auto Values = path(From, /*WithConditions=*/true);
    if (!isFree(J) || overlap(Seen, Values))
      return false;
    Seen.insert(Values.begin(), Values.end());
    Free = true;
  }
  return Free;
}

void Tests::collect() {
  auto Condition = [&](const std::set<unsigned> &From) {
    // The operands of a comparison have their own test.
    auto Values = path(From, /*WithConditions=*/true,
                       /*StopAtComparison=*/true);
    if (!Values.empty())
      List.push_back({std::move(Values), /*Constant=*/true, false});
  };
  for (unsigned I = 0; I < N; ++I) {
    StringRef Op = G.nodes[I].op;
    if (isComparison(Op)) {
      Test T{path(Data[I], /*WithConditions=*/true), true, isRange(I)};
      unsigned Predicate = 0;
      if (Op != "G_IS_FPCLASS")
        Predicate = num(obj(operands(I)[1]), "predicate");
      switch (Predicate) {
      default:
        break;
      case CmpInst::ICMP_EQ:
      case CmpInst::ICMP_NE:
      case CmpInst::FCMP_OEQ:
      case CmpInst::FCMP_UEQ:
      case CmpInst::FCMP_ONE:
      case CmpInst::FCMP_UNE:
        // Two values that depend on each other can have one solution only.
        T.Constant =
            llvm::any_of(T.Values, [&](unsigned J) { return isConstant(J); }) ||
            overlap(path(sources(I, 2), true), path(sources(I, 3), true));
      }
      List.push_back(std::move(T));
    } else if (Op == "G_SELECT") {
      Condition(Conditions[I]);
    } else if (Op == "G_BRCOND" || Op == "G_BRJT" || Op == "G_BRINDIRECT") {
      Condition(Data[I]);
    }
  }
  // Two tests of one value can leave only one value.
  std::vector<bool> Alone(List.size(), true);
  for (unsigned I = 0; I < List.size(); ++I)
    for (unsigned J = 0; J < List.size(); ++J)
      if (I != J && overlap(List[I].Values, List[J].Values))
        Alone[I] = false;
  for (unsigned I = 0; I < List.size(); ++I)
    List[I].Range = List[I].Range && Alone[I];
}

void Tests::spread() {
  for (bool Changed = true; Changed;) {
    Changed = false;
    for (const auto &T : List) {
      if (T.Range)
        continue;
      bool Constant = T.Constant;
      unsigned Mask = 0;
      for (unsigned I : T.Values) {
        Constant |= Fixed[I];
        Mask |= Flags[I] | (I < N ? rewriteFlags(G.mi(I)) : 0);
      }
      for (unsigned I : T.Values) {
        if (isConstant(I) || (Fixed[I] >= Constant && !(Mask & ~Flags[I])))
          continue;
        Changed = true;
        Fixed[I] = Fixed[I] || Constant;
        Flags[I] |= Mask;
      }
    }
  }
}

bool Tests::opens(unsigned I) const {
  unsigned Licence = rewriteFlags(G.mi(I));
  StringRef Op = G.nodes[I].op;
  bool Sum = (Op == "G_FADD" || Op == "G_FSUB") &&
             (Licence & MachineInstr::FmContract);
  bool Quotient =
      (Op == "G_FMUL" || Op == "G_FDIV") && (Licence & MachineInstr::FmArcp);
  auto Known = [&](const std::set<unsigned> &Values) {
    return llvm::any_of(Values,
                        [&](unsigned J) { return Fixed[J] || isBit(J); });
  };
  for (const auto &R : G.nodes[I].inputs) {
    auto Values = path({R.def}, /*WithConditions=*/false);
    if (llvm::any_of(Values, [&](unsigned J) { return Flags[J] & Licence; }))
      return true;
    if (!Sum && !Quotient)
      continue;
    // One constant factor of the product of a sum permits no other fusion. Two
    // constant factors are a constant product.
    unsigned J = R.def;
    while (op(J) == "COPY" && G.nodes[J].inputs.size() == 1 && !Fixed[J])
      J = G.nodes[J].inputs[0].def;
    if (Sum && op(J) == "G_FMUL" && !Fixed[J] &&
        (rewriteFlags(G.mi(J)) & MachineInstr::FmContract)) {
      if (llvm::all_of(G.nodes[J].inputs, [&](const Read &Factor) {
            auto Factors = path({Factor.def}, /*WithConditions=*/false);
            return Known(Factors) || llvm::any_of(Factors, [&](unsigned K) {
                     return isConstant(K);
                   });
          }))
        return true;
      continue;
    }
    if (Known(Values))
      return true;
  }
  return false;
}

std::vector<bool> openedByTest(const Graph &G) {
  std::vector<bool> Result(G.nodes.size());
  Tests T(G);
  for (unsigned I = 0; I < Result.size(); ++I)
    Result[I] = rewriteFlags(G.mi(I)) && T.opens(I);
  return Result;
}
} // namespace mir
