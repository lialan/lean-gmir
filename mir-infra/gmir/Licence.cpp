//===- Licence.cpp - Rewrites that a fast-math flag permits ---------------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#include "Licence.h"
#include "FloatFlow.h"
#include "llvm/ADT/APFloat.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/CodeGen/MachineInstr.h"
#include <deque>
// The flags contract, reassoc, arcp and afn permit another expression for the
// same value. A program gets the second expression, one choice and a select for
// each rewrite that the model knows, and a mark for each flag.
// GMIR/Licence.lean has the theorem for the set of results, and GMIR/Match.lean
// checks the selection and the links that this file proposes. A wrong proposal
// can lose a proof but cannot make one.
// GMIR/Permit.lean checks that a flag permits each second expression of a
// proof. A counterexample needs more: this file must know each permitted form
// of the old side. findOpen makes this decision, and Lean does not check it.
namespace mir {
static constexpr unsigned Contract = MachineInstr::FmContract;
static constexpr unsigned Arcp = MachineInstr::FmArcp;
static constexpr unsigned Reassoc = MachineInstr::FmReassoc;
static constexpr unsigned Afn = MachineInstr::FmAfn;
// Temporary registers are above the ones of expandSites.
static constexpr unsigned FirstTemp = 8192, FirstEntry = 1u << 20;
// The operations of a second grouping are instructions of the program.
static constexpr unsigned FirstGrouped = 1u << 16;
// The other added registers. expandSites uses the ones from FirstAdded.
static constexpr unsigned FirstSecond = 1u << 17;
// A register that the function returns gets its own name. So its entry value
// stays readable.
static constexpr unsigned OutputShift = 1u << 21;

unsigned rewriteFlags(const O &MI) {
  unsigned Flags = num(MI, "flags");
  auto Op = str(MI, "mnemonic");
  if (fpArithmetic(Op).empty() && fpRounding(Op).empty() &&
      fpExtreme(Op).empty() && !isIntToFP(Op) && Op != "G_FABS" &&
      Op != "G_FNEG" && Op != "G_FMA" && Op != "G_FSQRT" && Op != "G_FPEXT" &&
      Op != "G_FPTRUNC" && Op != "G_FCANONICALIZE" && Op != "G_SELECT")
    return 0;
  // The name of an operation without a known value contains its flags.
  if (isApproximate(MI))
    return 0;
  return Flags & (Contract | Arcp | Reassoc | Afn);
}

bool isApproximate(const O &MI) {
  auto Op = str(MI, "mnemonic");
  return (num(MI, "flags") & Afn) &&
         (Op == "G_FDIV" || Op == "G_FREM" || Op == "G_FSQRT");
}

static std::string flagNames(unsigned Flags, StringRef Separator = " ",
                             StringRef Prefix = "") {
  std::string Text;
  for (auto [Flag, Name] :
       {std::pair(Contract, "contract"), std::pair(Reassoc, "reassoc"),
        std::pair(Arcp, "arcp"), std::pair(Afn, "afn")})
    if (Flags & Flag)
      Text += (Twine(Text.empty() ? "" : Separator) + Prefix + Name).str();
  return Text;
}

std::string licenceList(unsigned Flags) { return flagNames(Flags, ",", "."); }

bool isLicensed(const O &Binding) {
  const auto *Sides = Binding.getArray("effects");
  return Sides && llvm::any_of(*Sides, [](const V &Side) {
           const auto *P = Side.getAsObject();
           return P && P->get("licences");
         });
}

namespace {
struct Operation {
  StringRef Base;
  bool NNaN = false, NInf = false, NSZ = false;
  explicit Operation(const A &MI) {
    auto [Op, Flags] = MI[3].getAsString()->split('!');
    Base = Op;
    SmallVector<StringRef> Parts;
    Flags.split(Parts, '!');
    NNaN = llvm::is_contained(Parts, "nnan");
    NInf = llvm::is_contained(Parts, "ninf");
    NSZ = llvm::is_contained(Parts, "nsz");
  }
};

std::string withFlags(StringRef Op, bool NNaN, bool NInf, bool NSZ) {
  return (Op + (NNaN ? "!nnan" : "") + (NInf ? "!ninf" : "") +
          (NSZ ? "!nsz" : ""))
      .str();
}

// One rewrite in the expanded program.
struct Choice {
  // The register of the choice, the flag that permits the rewrite, and the
  // register of the select.
  unsigned Reg, Flag, Result;
  // The instruction, and the number of its rewrite.
  std::pair<unsigned, unsigned> Key;
  // The rewrite moves a negation into or out of a sum. It needs nsz.
  bool MovesSign = false;
};
using ChoiceKeys = std::set<std::pair<unsigned, unsigned>>;

struct Side {
  // The opcode of each instruction with a rewrite flag. A G_PHI has its flags
  // on a G_SELECT.
  std::map<unsigned, std::string> Opcodes;
  // Each side has its outputs, its choices and the instructions to print.
  O Program;
  A Code;
  std::vector<Choice> Choices;
  // Why the set of permitted results is not complete.
  std::string Open;
  std::string Unsupported;
};

// The rounded result, if it does not depend on a mode or on a choice.
std::optional<APInt> constantResult(StringRef Op, const fltSemantics &Format,
                                    const APInt &X, const APInt &Y) {
  APFloat Value(Format, X), Other(Format, Y);
  auto Near = APFloat::rmNearestTiesToEven;
  if (Op == "G_FADD")
    Value.add(Other, Near);
  else if (Op == "G_FSUB")
    Value.subtract(Other, Near);
  else if (Op == "G_FMUL")
    Value.multiply(Other, Near);
  else
    Value.divide(Other, Near);
  if (!Value.isNormal())
    return std::nullopt;
  return Value.bitcastToAPInt();
}

bool isSum(StringRef Op) { return Op == "G_FADD" || Op == "G_FSUB"; }

APInt literal(const A &Arg) {
  return APInt(integer(Arg[1]), *Arg[2].getAsString(), 16);
}

unsigned readReg(const V &Arg) {
  const auto &Read = arr(Arg);
  return Read[0] == "read" ? integer(Read[2]) : ~0u;
}

const fltSemantics &semantics(const A &MI, unsigned Width) {
  if (Width == 16)
    return MI.size() > 5 && MI[5] == "bf16" ? APFloat::BFloat()
                                            : APFloat::IEEEhalf();
  return Width == 32 ? APFloat::IEEEsingle() : APFloat::IEEEdouble();
}

// The instruction that defines the operand of the instruction \p Use, without
// the copies. An output of a function can have the same physical register as an
// input, so a definition after the use is a definition of another value.
std::optional<unsigned>
definitionBefore(const A &Insts, const std::map<unsigned, unsigned> &Def,
                 unsigned Reg, unsigned Use, bool ThroughCopies = true) {
  while (true) {
    auto It = Def.find(Reg);
    if (It == Def.end() || It->second >= Use)
      return std::nullopt;
    Use = It->second;
    const auto &MI = arr(Insts[Use]);
    if (!ThroughCopies || MI[3] != "COPY")
      return Use;
    Reg = readReg(arr(MI[4])[0]);
  }
}

class Expander {
  Side &S;
  const A Insts;
  std::map<unsigned, unsigned> Def, Flags;
  std::map<unsigned, std::string> Names;
  // The instructions whose value has more than one use.
  std::set<unsigned> UsedTwice;
  // The reasons of openForms (FreeOperands.cpp).
  std::map<unsigned, std::string> OpenForms;
  // The register of the second grouping of an instruction, and if it moves a
  // negation.
  std::map<unsigned, std::pair<unsigned, bool>> Grouped;
  // The products whose factors have the other order in a G_FMA.
  std::set<unsigned> Factors;
  unsigned Next = FirstTemp, NextAdded = FirstSecond;
  // Without a value, the program gets each rewrite.
  const ChoiceKeys *Only = nullptr;
  A Out;

  std::optional<unsigned> definition(const V &Arg, unsigned Use) const {
    return definitionBefore(Insts, Def, readReg(Arg), Use);
  }
  std::optional<APInt> constant(const V &Arg, unsigned Use) const {
    auto I = definition(Arg, Use);
    if (!I || arr(Insts[*I])[3] != "G_CONSTANT")
      return std::nullopt;
    return literal(arr(arr(arr(Insts[*I])[4])[0]));
  }
  // Is the first operand of the instruction the number one?
  bool isInverse(unsigned I) const {
    const auto &MI = arr(Insts[I]);
    auto C = constant(arr(MI[4])[0], I);
    return C &&
           APFloat(semantics(MI, C->getBitWidth()), *C).isExactlyValue(1.0);
  }
  unsigned flags(unsigned I) const {
    auto It = Flags.find(I);
    return It == Flags.end() ? 0 : It->second;
  }

  V emit(const A &Like, const Twine &Op, A Args) {
    A MI{Like[0], Like[1], NextAdded, Op.str(), std::move(Args)};
    if (Like.size() > 5)
      MI.push_back(Like[5]);
    Out.push_back(std::move(MI));
    return A{"read", Like[1], NextAdded++};
  }
  V mark(const A &Like, V Value, StringRef Name, unsigned Licence,
         bool Added = true) {
    if (!Licence)
      return Value;
    unsigned Reg = Added ? NextAdded++ : Next++;
    Out.push_back(A{Like[0], Like[1], Reg, "mark", A{std::move(Value)},
                    Like.size() > 5 ? Like[5] : V(""), Name.str(), Licence});
    return A{"read", Like[1], Reg};
  }

  struct Rewrite {
    V Value;
    unsigned Flag, Number;
  };
  std::vector<Rewrite> rewrites(unsigned I) {
    std::vector<Rewrite> Result;
    const auto &MI = arr(Insts[I]);
    const auto &Args = arr(MI[4]);
    Operation Op(MI);
    bool Sub = Op.Base == "G_FSUB";
    unsigned Number = 0;
    auto Skip = [&] { return Only && !Only->count({I, Number++}); };
    auto Add = [&](V Value, unsigned Flag) {
      Result.push_back({std::move(Value), Flag, Only ? Number - 1 : Number++});
    };
    if ((Op.Base == "G_FADD" || Sub) && (flags(I) & Contract))
      for (unsigned Slot : {0u, 1u}) {
        auto J = definition(Args[Slot], I);
        if (!J || !(flags(*J) & Contract) || arr(Insts[*J])[1] != MI[1])
          continue;
        const auto &Mul = arr(Insts[*J]);
        Operation Product(Mul);
        if (Product.Base != "G_FMUL" || Skip())
          continue;
        V X = arr(Mul[4])[0], Y = arr(Mul[4])[1], Z = Args[1 - Slot];
        if (Factors.count(integer(Mul[2])))
          std::swap(X, Y);
        if (Sub)
          (Slot ? X : Z) = emit(MI, "G_FNEG", A{Slot ? X : Z});
        // The fused result can be infinite when the two separate results are
        // finite. So the second expression has no ninf.
        auto Value = emit(MI,
                          withFlags("G_FMA", Op.NNaN && Product.NNaN, false,
                                    Op.NSZ && Product.NSZ),
                          A{X, Y, Z});
        Add(mark(MI, Value, "G_FMA", flags(I) & flags(*J)), Contract);
      }
    if (Op.Base == "G_FDIV" && (flags(I) & Arcp) && !isInverse(I) && !Skip()) {
      unsigned Width = integer(MI[1]);
      APFloat One(semantics(MI, Width), 1), Inverse = One;
      SmallString<32> Bits;
      One.bitcastToAPInt().toStringUnsigned(Bits, 16);
      auto Unit =
          emit(MI, "G_CONSTANT", A{V(A{"lit", Width, Bits.str().str()})});
      bool Normal = false;
      if (auto C = constant(Args[1], I)) {
        Inverse.divide(APFloat(One.getSemantics(), *C),
                       APFloat::rmNearestTiesToEven);
        Normal = Inverse.isNormal();
      }
      auto R = emit(
          MI, withFlags("G_FDIV", !Normal && Op.NNaN, false, !Normal && Op.NSZ),
          A{Unit, Args[1]});
      R = mark(MI, R, "G_FDIV", flags(I));
      // Zero times an infinite reciprocal is a NaN. A normal reciprocal gives a
      // NaN or a zero for the same operands as the division.
      bool Small = Normal && !(abs(Inverse) > One);
      auto Value = emit(MI,
                        withFlags("G_FMUL", Normal && Op.NNaN, Small && Op.NInf,
                                  Normal && Op.NSZ),
                        A{Args[0], R});
      Add(mark(MI, Value, "G_FMUL", flags(I)), Arcp);
    }
    if (Op.Base == "G_FMUL" && (flags(I) & Arcp))
      for (unsigned Slot : {1u, 0u}) {
        auto J = definition(Args[Slot], I);
        if (!J || !(flags(*J) & Arcp) || arr(Insts[*J])[1] != MI[1])
          continue;
        const auto &Div = arr(Insts[*J]);
        Operation Inverse(Div);
        if (Inverse.Base != "G_FDIV" || !isInverse(*J) || Skip())
          continue;
        auto Value = emit(MI,
                          withFlags("G_FDIV", Op.NNaN && Inverse.NNaN, false,
                                    Op.NSZ && Inverse.NSZ),
                          A{Args[1 - Slot], arr(Div[4])[1]});
        Add(mark(MI, Value, "G_FDIV", flags(I) & flags(*J)), Arcp);
      }
    if (auto It = Grouped.find(I); It != Grouped.end() && !Skip())
      Add(A{"read", MI[1], It->second.first}, Reassoc);
    return Result;
  }

  // A counterexample is sound only if the program has every form that the
  // flags permit. The Lean theorem is about the forms of the program, so it
  // cannot find a missing one. Each expression is open by default. It is closed
  // only for the instructions of isClosedOperation (FreeOperands.cpp), in the
  // shapes below. LangRef, "Rewrite-based flags": "When multiple instructions
  // are involved in an expression, it is necessary that all of the instructions
  // have the necessary rewrite-based flag present on them".
  //
  // 1. One instruction whose value does not depend, on any path, on another
  //    instruction with contract.
  // 2. G_FADD or G_FSUB with one operand from a G_FMUL.
  //
  // A constant operand opens the expression.
  //
  // The program has one choice for each instruction. A compiler can copy an
  // instruction and rewrite one copy, so a second use opens the expression.
  // This also holds if the second use is a use of a value that depends on it.
  //
  // An operand that is not a free value can have another form
  // (FreeOperands.cpp).
  void findOpen(const O *Env) {
    // The instructions with a flag, and the constants, that reach each
    // instruction. The path can have operations of all kinds.
    std::vector<std::set<unsigned>> Reach(Insts.size());
    std::vector<bool> FromConstant(Insts.size());
    auto At = [&](const V &Arg, unsigned Use) {
      return definitionBefore(Insts, Def, readReg(Arg), Use,
                              /*ThroughCopies=*/false);
    };
    for (auto [I, Step] : llvm::enumerate(Insts)) {
      const auto &MI = arr(Step);
      FromConstant[I] = MI[3] == "G_CONSTANT";
      // The condition of a G_SELECT can be a literal, as for the value of a
      // G_PHI. Then no operand depends on it.
      bool Select = Operation(MI).Base == "G_SELECT";
      if (Select) {
        auto J = definition(arr(MI[4])[0], I);
        Select = J && arr(Insts[*J])[3] == "G_CONSTANT";
      }
      for (auto [K, Arg] : llvm::enumerate(arr(MI[4])))
        if (auto J = At(Arg, I)) {
          Reach[I].insert(Reach[*J].begin(), Reach[*J].end());
          if (flags(*J))
            Reach[I].insert(*J);
          if (K || !Select)
            FromConstant[I] = FromConstant[I] || FromConstant[*J];
        }
    }
    for (auto [I, Licence] : Flags)
      if (Licence & Reassoc) {
        S.Open = "the flag reassoc of " + Names.at(I) +
                 " permits rewrites that have no model";
        return;
      }
    for (const auto &Entry : Flags) {
      // Clang 14 rejects a structured binding in a lambda.
      unsigned I = Entry.first, Licence = Entry.second;
      const auto &MI = arr(Insts[I]);
      const auto &Args = arr(MI[4]);
      Operation Op(MI);
      auto Constant = [&](const V &Arg) {
        auto J = At(Arg, I);
        return J && FromConstant[*J];
      };
      auto Set = [&](const Twine &Why) { S.Open = Why.str(); };
      auto Alone = [&](unsigned Flag, const Twine &Why) {
        Set("the flag " + flagNames(Flag) + " of " + Names.at(I) + " " + Why);
      };
      if (Licence & Afn)
        return Alone(Afn, "permits an approximation that has no model");
      if (!isClosedOperation(Op.Base, Licence))
        return Alone(Licence, UnlistedForms);
      SmallVector<unsigned> Others;
      for (unsigned J : Reach[I])
        if (Licence & flags(J))
          Others.push_back(J);
      if (!Others.empty()) {
        unsigned J = Others.front();
        auto Open = [&](const Twine &Why) {
          Set("the flag contract of " + Names.at(J) + " and " + Names.at(I) +
              " " + Why);
        };
        Operation Inner(arr(Insts[J]));
        unsigned Direct = 0;
        bool Other = false, OtherConstant = false;
        for (const auto &Arg : Args) {
          if (definition(Arg, I) == J) {
            ++Direct;
            continue;
          }
          auto K = At(Arg, I);
          Other |= K && Reach[*K].count(J);
          OtherConstant |= Constant(Arg);
        }
        bool Pair = Others.size() == 1 && Direct == 1 && !Other &&
                    arr(Insts[J])[1] == MI[1];
        if (!Pair || !isSum(Op.Base) || Inner.Base != "G_FMUL")
          return Open("permits a rewrite that has no model");
        // The second form has nsz only if both instructions have it.
        if (Op.NSZ != Inner.NSZ)
          return Open("permits a rewrite with a part of the nsz flags");
        // The other operand of the sum can be the value of a second product.
        if (OtherConstant)
          return Alone(Contract, "permits a fusion with a constant product");
        // The fused difference has a negation, and the zero of a negated
        // subnormal value has the sign of the value or is positive.
        if (Op.Base == "G_FSUB" && Env &&
            flushMode(*Env, integer(MI[1]), /*Input=*/true) == ".positiveZero")
          return Alone(Contract, "permits another negation in this denormal "
                                 "mode");
        if (UsedTwice.count(I))
          return Alone(Contract, "permits a different rewrite for each use");
        continue;
      }
      // A constant can be the value of a product that a compiler folded. The
      // program does not have that expression.
      if (isSum(Op.Base) && llvm::any_of(Args, Constant))
        return Alone(Contract, "permits a fusion with a constant product");
    }
    if (!OpenForms.empty()) {
      const auto &[I, Why] = *OpenForms.begin();
      S.Open = "the flag " + flagNames(Flags.at(I)) + " of " + Names.at(I) +
               " " + Why;
    }
  }

public:
  Expander(Side &S, const O &P) : S(S), Insts(array(P, "insts")) {
    S.Program = P;
    if (const auto *Rows = P.getArray("licences"))
      for (const auto &Row : *Rows) {
        unsigned I = integer(arr(Row)[0]);
        Flags[I] = integer(arr(Row)[1]);
        Names[I] = arr(Row)[2].getAsString()->str();
        S.Opcodes[integer(arr(Insts[I])[0])] = Names[I];
        if (*arr(Row)[3].getAsBoolean())
          UsedTwice.insert(I);
        if (auto Why = *arr(Row)[4].getAsString(); !Why.empty())
          OpenForms.emplace(I, Why.str());
      }
    if (const auto *Rows = P.getArray("grouped"))
      for (const auto &Row : *Rows)
        Grouped[integer(arr(Row)[0])] = {integer(arr(Row)[1]),
                                         *arr(Row)[2].getAsBoolean()};
    if (const auto *Regs = P.getArray("factors"))
      for (const auto &Reg : *Regs)
        Factors.insert(integer(Reg));
    for (auto [I, Step] : llvm::enumerate(Insts))
      if (!Def.emplace(integer(arr(Step)[2]), I).second)
        S.Unsupported = "a register with two definitions";
  }

  // With `Expand` the program has the marks and the rewrites, or only the
  // rewrites `Keys`. Without it the rewrite flags have no effect.
  void run(const O *Env, bool Expand, const ChoiceKeys *Keys = nullptr) {
    Only = Keys;
    std::map<unsigned, unsigned> Moved;
    if (S.Program.get("undefPC") || S.Program.get("loads") ||
        S.Program.get("accesses"))
      S.Unsupported = "a rewrite flag together with an effect";
    for (auto [I, Step] : llvm::enumerate(Insts)) {
      A MI = arr(Step);
      unsigned Dst = integer(MI[2]), Licence = Expand ? flags(I) : 0;
      for (const auto &Arg : arr(MI[4]))
        if (readReg(Arg) != ~0u && Moved.count(readReg(Arg)))
          S.Unsupported = "a read of a returned register";
      if (Dst >= FirstEntry) {
        Moved[Dst] = Dst + OutputShift;
        MI[2] = Dst + OutputShift;
      }
      unsigned Width = integer(MI[1]);
      if (!Licence) {
        Out.push_back(std::move(MI));
        continue;
      }
      if (Width != 16 && Width != 32 && Width != 64) {
        S.Unsupported = "a rewrite flag on a value without a format";
        continue;
      }
      auto Mnemonic = Operation(arr(Insts[I])).Base.str();
      bool Added = isAdded(Dst);
      unsigned Raw = Added ? NextAdded++ : Next++;
      MI[2] = Raw;
      V Value = A{"read", Width, Raw};
      A Like = MI;
      // The type of the registers selects the format of a sign operation.
      Out.push_back(std::move(MI));
      Value = mark(Like, std::move(Value), Mnemonic, Licence, Added);
      auto Others = rewrites(I);
      // The site of a rewrite is in the position of this copy.
      if (Others.empty())
        Out.push_back(A{Like[0], Width, Dst, "COPY", A{V(std::move(Value))}});
      for (auto [K, Other] : llvm::enumerate(Others)) {
        unsigned Pick = NextAdded++;
        Out.push_back(A{Like[0], 1, Pick, "pick", A{}});
        unsigned To = K + 1 == Others.size() ? Dst : NextAdded++;
        S.Choices.push_back({Pick,
                             Other.Flag,
                             To,
                             {I, Other.Number},
                             Other.Flag == Reassoc && Grouped.at(I).second});
        Out.push_back(A{Like[0], Width, To, "G_SELECT",
                        A{A{"read", 1, Pick}, Other.Value, Value}});
        Value = A{"read", Width, To};
      }
    }
    // The table of the operations without a known value has the old names.
    if (const auto *Ops = S.Program.getArray("opaque"))
      for (const auto &Row : *Ops)
        for (const auto &Arg : array(obj(Row), "args"))
          if (Moved.count(integer(arr(Arg)[1])))
            S.Unsupported = "a read of a returned register";
    auto Rename = [&](V &Loc) {
      if (auto It = Moved.find(integer(Loc)); It != Moved.end())
        Loc = It->second;
    };
    if (auto *List = S.Program.getArray("observations")) {
      for (auto &Item : *List)
        Rename((*Item.getAsArray())[1]);
    } else {
      Rename(S.Program["location"]);
    }
    findOpen(Env);
    S.Program["insts"] = std::move(Out);
    S.Program.erase("licences");
    S.Program.erase("grouped");
    S.Program.erase("factors");
    S.Code = expandSites(S.Program, Env, /*Single=*/true);
  }
};

A observed(const O &P) {
  if (const auto *List = P.getArray("observations"))
    return *List;
  return A{V(A{field(P, "width"), field(P, "location")})};
}

// The new side of a comparison. The lists of Lean have the same meaning:
// a root is the first register with the value of a copy or of a literal.
struct Target {
  const A &Code;
  std::map<unsigned, unsigned> Def, Root;
  std::map<unsigned, std::pair<unsigned, APInt>> Constant;
  std::set<unsigned> Live;
  std::multimap<std::string, unsigned> Keys;

  unsigned root(unsigned Reg) const {
    auto It = Root.find(Reg);
    return It == Root.end() ? Reg : It->second;
  }
  static std::string key(const A &MI, ArrayRef<unsigned> Args) {
    A Key{MI[1], MI[3]};
    unsigned K = 0;
    for (const auto &Arg : arr(MI[4])) {
      A Item = arr(Arg);
      if (Item[0] == "read")
        Item[2] = Args[K++];
      else if (Item[0] == "lit")
        Item[2] = toString(literal(Item), 16, /*Signed=*/false);
      Key.push_back(std::move(Item));
    }
    for (unsigned I = 5; I < MI.size(); ++I)
      Key.push_back(MI[I]);
    return bytes(V(std::move(Key)));
  }
  static SmallVector<unsigned> reads(const A &MI) {
    SmallVector<unsigned> Regs;
    for (const auto &Arg : arr(MI[4]))
      if (readReg(Arg) != ~0u)
        Regs.push_back(readReg(Arg));
    return Regs;
  }
  // The operand that the instruction copies.
  std::optional<unsigned> source(const A &MI) const {
    const auto &Args = arr(MI[4]);
    if (MI[3] == "COPY")
      return readReg(Args[0]);
    if (MI[3] == "G_SELECT")
      if (auto It = Constant.find(readReg(Args[0])); It != Constant.end())
        return readReg(Args[It->second.second.isZero() ? 2 : 1]);
    return std::nullopt;
  }

  Target(const A &Code, const A &Outputs) : Code(Code) {
    for (auto [I, Step] : llvm::enumerate(Code)) {
      const auto &MI = arr(Step);
      unsigned Dst = integer(MI[2]), Width = integer(MI[1]);
      Def[Dst] = I;
      if (auto From = source(MI)) {
        Root[Dst] = root(*From);
      } else if (MI[3] == "G_CONSTANT") {
        APInt Bits = literal(arr(arr(MI[4])[0]));
        for (const auto &[Reg, Other] : Constant)
          if (Other.first == Width && Other.second == Bits &&
              Def.at(Reg) < Def.at(root(Dst)))
            Root[Dst] = Reg;
        Constant.emplace(Dst, std::pair(Width, Bits));
      }
      SmallVector<unsigned> Args;
      for (unsigned Reg : reads(MI))
        Args.push_back(root(Reg));
      Keys.emplace(key(MI, Args), I);
    }
    SmallVector<unsigned> Work;
    for (const auto &Item : Outputs)
      Work.push_back(root(integer(arr(Item)[1])));
    while (!Work.empty()) {
      unsigned Reg = Work.pop_back_val();
      auto It = Def.find(Reg);
      if (!Live.insert(Reg).second || It == Def.end())
        continue;
      for (unsigned Arg : reads(arr(Code[It->second])))
        Work.push_back(root(Arg));
    }
  }
};

struct Match {
  bool Complete = false;
  // Only the flags of the new side prevent a proof. The values are equal, so
  // there is no counterexample.
  bool SameValues = false;
  bool PreferRewrite = false;
  // An operation of the new side has its operands in the other order.
  bool Exchanged = false;
  std::string Fixes, Links;
  unsigned Used = 0;
  std::set<unsigned> Marks;
  // The choices for which the old side takes the second expression.
  std::set<unsigned> Taken;
  // The new register that each old register has as its value.
  std::map<unsigned, unsigned> Value;
};

// The other order of the operands of a commutative operation, of the factors of
// G_FMA, or of the tests of these operands (FPInst.exchange).
static std::optional<A> exchanged(const A &MI) {
  StringRef Op = *MI[3].getAsString();
  if (Op != "G_FADD" && Op != "G_FMUL" && Op != "G_FMA" &&
      fpExtreme(Op).empty() && (Op != "guard" || arr(MI[4]).size() < 3))
    return std::nullopt;
  A Other = MI;
  auto &Args = *Other[4].getAsArray();
  std::swap(Args[0], Args[1]);
  return Other;
}

// Without `Start` the two sides have the same registers before the first
// instruction. `Start` gives the new register for each old one.
Match match(const Side &Old, const Target &New, const A &Outputs,
            bool PreferRewrite, const std::set<unsigned> &Ordinary = {},
            const std::map<unsigned, unsigned> *Start = nullptr) {
  Match Result;
  Result.PreferRewrite = PreferRewrite;
  if (Start)
    Result.Value = *Start;
  raw_string_ostream Fixes(Result.Fixes), Links(Result.Links);
  ListSeparator FixComma(","), LinkComma(",");
  auto &Value = Result.Value;
  std::map<unsigned, APInt> Constant;
  std::map<unsigned, const A *> Select;
  std::map<unsigned, unsigned> Flag;
  std::set<unsigned> OldDefs;
  for (const auto &C : Old.Choices)
    Flag[C.Reg] = C.Flag;
  for (const auto &Step : Old.Code) {
    const auto &MI = arr(Step);
    OldDefs.insert(integer(MI[2]));
    if (MI[3] == "G_SELECT" && Flag.count(readReg(arr(MI[4])[0])))
      Select[readReg(arr(MI[4])[0])] = &MI;
  }
  auto Find = [&](unsigned Reg) -> std::optional<unsigned> {
    if (auto It = Value.find(Reg); It != Value.end())
      return It->second;
    if (!Start && !OldDefs.count(Reg) && !New.Def.count(Reg))
      return Reg;
    return std::nullopt;
  };
  auto Same = [&](const A &MI) -> bool {
    SmallVector<unsigned> Args;
    auto Reads = Target::reads(MI);
    for (unsigned Reg : Reads) {
      auto Found = Find(Reg);
      if (!Found)
        return false;
      Args.push_back(*Found);
    }
    std::optional<unsigned> Best;
    std::map<unsigned, unsigned> Names;
    auto [Begin, End] = New.Keys.equal_range(Target::key(MI, Args));
    for (auto It = Begin; It != End; ++It) {
      const auto &Other = arr(New.Code[It->second]);
      unsigned Dst = integer(Other[2]);
      std::map<unsigned, unsigned> Map;
      bool Ok = true;
      for (auto [From, To] : llvm::zip_equal(Reads, Target::reads(Other))) {
        Ok &= Map.emplace(From, To).first->second == To;
        auto Later = New.Def.find(To);
        Ok &= Later == New.Def.end() || Later->second < It->second;
      }
      Ok &= Map.emplace(integer(MI[2]), Dst).second;
      if (!Ok || (Best && !New.Live.count(New.root(Dst))))
        continue;
      bool Live = New.Live.count(New.root(Dst));
      Best = It->second;
      Names = std::move(Map);
      if (Live)
        break;
    }
    if (!Best)
      return false;
    unsigned Dst = integer(arr(New.Code[*Best])[2]);
    Links << LinkComma << ".same " << *Best << " [";
    ListSeparator Comma(",");
    for (auto [From, To] : Names)
      Links << Comma << "(" << From << "," << To << ")";
    Links << "]";
    Value[integer(MI[2])] = New.root(Dst);
    if (arr(New.Code[*Best])[3] == "mark")
      Result.Marks.insert(Dst);
    return true;
  };
  auto Copy = [&](unsigned Dst, unsigned From) {
    if (auto It = Constant.find(From); It != Constant.end())
      Constant.emplace(Dst, It->second);
    auto Found = Find(From);
    if (!Found) {
      Links << LinkComma << ".skip";
      return;
    }
    Links << LinkComma << ".copy " << *Found;
    Value[Dst] = *Found;
  };
  // An operation on two constants gives a constant of the new side: the
  // reciprocal of a second expression, or a part of a second grouping.
  auto Fold = [&](const A &MI) -> bool {
    auto Op = *MI[3].getAsString();
    if (Op != "G_FDIV" && Op != "G_FMUL" && !isSum(Op))
      return false;
    auto X = Constant.find(readReg(arr(MI[4])[0]));
    auto Y = Constant.find(readReg(arr(MI[4])[1]));
    if (X == Constant.end() || Y == Constant.end())
      return false;
    unsigned Width = integer(MI[1]);
    auto Quotient =
        constantResult(Op, semantics(MI, Width), X->second, Y->second);
    if (!Quotient)
      return false;
    for (const auto &[Reg, C] : New.Constant)
      if (C.first == Width && C.second == *Quotient && New.root(Reg) == Reg) {
        Links << LinkComma << ".fold 0 " << New.Def.at(Reg);
        Value[integer(MI[2])] = Reg;
        Constant.emplace(integer(MI[2]), C.second);
        return true;
      }
    return false;
  };
  for (const auto &Step : Old.Code) {
    const auto &MI = arr(Step);
    unsigned Dst = integer(MI[2]);
    if (MI[3] == "pick") {
      const auto &Args = arr((*Select.at(Dst))[4]);
      auto IsLive = [&](unsigned Slot) {
        auto Found = Find(readReg(Args[Slot]));
        return Found && New.Live.count(*Found);
      };
      unsigned First = PreferRewrite ? 1 : 2;
      bool Take = IsLive(First) ? First == 1 : IsLive(3 - First) && First == 2;
      Take &= !Ordinary.count(Dst);
      Fixes << FixComma << ".pick " << unsigned(Take);
      if (Take) {
        Result.Used |= Flag.at(Dst);
        Result.Taken.insert(Dst);
      }
      Constant.emplace(Dst, APInt(1, Take));
      A Literal{MI[0], 1, Dst, "G_CONSTANT",
                A{V(A{"lit", 1, Take ? "1" : "0"})}};
      if (!Same(Literal))
        Links << LinkComma << ".skip";
      continue;
    }
    if (MI[3] == "mark") {
      // Keep the largest part of the flags that one new instruction has.
      unsigned Own = integer(MI[7]), From = readReg(arr(MI[4])[0]);
      bool Done = false;
      if (auto Found = Find(From))
        for (const auto &[Reg, I] : New.Def) {
          const auto &Other = arr(New.Code[I]);
          if (Other[3] != "mark" || !New.Live.count(Reg) || Other[6] != MI[6] ||
              Other[5] != MI[5] || Other[1] != MI[1] ||
              (integer(Other[7]) & ~Own) ||
              New.root(readReg(arr(Other[4])[0])) != *Found)
            continue;
          A Lower = MI;
          Lower[7] = Other[7];
          if (!Same(Lower))
            continue;
          if (Lower[7] == MI[7])
            Fixes << FixComma << ".keep";
          else
            Fixes << FixComma << ".lower ⟨\"" << *MI[6].getAsString() << "\",["
                  << licenceList(integer(Lower[7])) << "]⟩";
          Done = true;
          break;
        }
      if (!Done) {
        Fixes << FixComma << ".drop";
        Copy(Dst, From);
      }
      continue;
    }
    if (MI[3] == "flip" && !Same(MI)) {
      // The instruction can also keep the sign of a zero operand.
      Fixes << FixComma << ".drop";
      Copy(Dst, readReg(arr(MI[4])[0]));
      continue;
    }
    if (auto Other = exchanged(MI)) {
      bool Kept = Same(MI);
      if (Kept || Same(*Other)) {
        Fixes << FixComma << (Kept ? ".keep" : ".exchange");
        Result.Exchanged |= !Kept;
        continue;
      }
    }
    Fixes << FixComma << ".keep";
    if (MI[3] == "flip")
      continue;
    if (MI[3] == "G_CONSTANT")
      Constant.emplace(Dst, literal(arr(arr(MI[4])[0])));
    if (MI[3] == "COPY") {
      Copy(Dst, readReg(arr(MI[4])[0]));
      continue;
    }
    if (MI[3] == "G_SELECT")
      if (auto It = Constant.find(readReg(arr(MI[4])[0]));
          It != Constant.end()) {
        Copy(Dst, readReg(arr(MI[4])[It->second.isZero() ? 2 : 1]));
        continue;
      }
    if (Same(MI))
      continue;
    // The new side can drop a test of nnan or ninf. The last operand is the
    // value that the test returns.
    if (MI[3] == "guard")
      if (auto Found = Find(readReg(arr(MI[4]).back()))) {
        Links << LinkComma << ".test " << *Found;
        Value[Dst] = *Found;
        continue;
      }
    if (!Fold(MI))
      Links << LinkComma << ".skip";
  }
  Result.Complete = llvm::all_of(Outputs, [&](const V &Item) {
    unsigned Reg = integer(arr(Item)[1]);
    auto Found = Find(Reg);
    return Found && *Found == New.root(Reg);
  });
  return Result;
}

// The first selection has the ordinary form of each instruction.
constexpr unsigned MaxNewChoices = 4, MaxOldChoices = 6;

struct LicencePlan {
  Side Old, New;
  std::string Unsupported, Uncovered;
  std::vector<Match> Matches;
  // Every form of the new side has equal expressions on the old side.
  bool Equal = false;
  // The new side has no rewrite flag.
  bool PlainNew = false;
  // The two functions without a second expression, and the old one with the
  // rewrites that the proof uses.
  Side Before, After, Extended;
  Match Direct;
};
} // namespace

static A fixChoices(const Side &S, unsigned Selection) {
  A Code = S.Code;
  for (auto &Step : Code) {
    auto &MI = *Step.getAsArray();
    if (MI[3] != "pick")
      continue;
    MI[3] = "G_CONSTANT";
    MI[4] = A{V(A{"lit", 1, Selection & 1 ? "1" : "0"})};
    Selection >>= 1;
  }
  return Code;
}

// Name a new instruction with a flag that no old instruction is known to have.
static std::string uncoveredFlag(const A &Code, const Target &New,
                                 const Match &M, const Side &S) {
  for (const auto &Step : Code) {
    const auto &MI = arr(Step);
    if (MI[3] == "mark" && New.Live.count(integer(MI[2])) &&
        !M.Marks.count(integer(MI[2]))) {
      auto Name = S.Opcodes.find(integer(MI[0]));
      return "no equal instruction of the old side is known to have each "
             "rewrite flag of the new " +
             (Name == S.Opcodes.end() ? MI[6].getAsString()->str()
                                      : Name->second) +
             ": " + flagNames(integer(MI[7]));
    }
  }
  return {};
}

// The choices of which no result of the function depends.
static std::set<unsigned> deadChoices(const Side &S, const Match &M,
                                      const A &Outputs) {
  std::map<unsigned, const A *> Def;
  std::set<unsigned> Dead, Live;
  for (const auto &Step : S.Code)
    Def[integer(arr(Step)[2])] = &arr(Step);
  for (const auto &C : S.Choices)
    Dead.insert(C.Reg);
  SmallVector<unsigned> Work;
  for (const auto &Item : Outputs)
    Work.push_back(integer(arr(Item)[1]));
  while (!Work.empty()) {
    unsigned Reg = Work.pop_back_val();
    auto It = Def.find(Reg);
    if (!Live.insert(Reg).second || It == Def.end())
      continue;
    const auto &MI = *It->second;
    if (MI[3] == "G_SELECT") {
      const auto &Args = arr(MI[4]);
      if (unsigned Pick = readReg(Args[0]); Dead.erase(Pick)) {
        Work.push_back(readReg(Args[M.Taken.count(Pick) ? 1 : 2]));
        continue;
      }
    }
    append_range(Work, Target::reads(MI));
  }
  return Dead;
}

static Match bestMatch(const Side &Old, const A &NewCode, const A &Outputs) {
  Target New(NewCode, Outputs);
  Match First;
  for (bool PreferRewrite : {false, true}) {
    auto Result = match(Old, New, Outputs, PreferRewrite);
    if (Result.Complete) {
      // A rewrite of a dead value is no part of the proof.
      auto Dead = deadChoices(Old, Result, Outputs);
      if (llvm::any_of(Result.Taken,
                       [&](unsigned Reg) { return Dead.count(Reg); })) {
        auto Other = match(Old, New, Outputs, PreferRewrite, Dead);
        if (Other.Complete)
          return Other;
      }
      return Result;
    }
    if (Old.Choices.empty())
      return Result;
    if (!PreferRewrite)
      First = std::move(Result);
  }
  return First;
}

namespace {
// The flag reassoc permits each grouping and each order of a chain of G_FADD
// and G_FSUB, or of G_FMUL. This class looks for the grouping of the new side.
// It adds the operations to the old side as instructions with the common flags
// of the chain, and Lean checks that the two groupings have the same operands
// (GMIR/Reassoc.lean).
class Regrouping {
  struct Leaf {
    V Arg;
    // The value that the chain subtracts.
    bool Negative;
    std::optional<unsigned> Root;
    std::optional<APInt> Constant;
    // The new registers of the two factors, if the value is a product that can
    // become a part of a G_FMA.
    std::optional<std::pair<unsigned, unsigned>> Factors;
  };
  struct Chain {
    SmallVector<Leaf> Leaves;
    unsigned Flags = ~0u;
    bool NSZ = true;
    // The chain subtracts a sum.
    bool SubtractsSum = false;
  };

  const O &Program;
  const A &Insts;
  std::map<unsigned, unsigned> Def, Flags;
  std::map<unsigned, A> Names;
  // The second grouping of an instruction, and the flags of its operations. An
  // operation is A{opcode, left, right}, and an operand is A{"read", ...}.
  struct Grouping {
    V Tree = nullptr;
    unsigned Flags = 0;
    bool NSZ = false, MovesSign = false;
  };
  std::map<unsigned, Grouping> Found;

  std::optional<unsigned> definition(const V &Arg, unsigned Use) const {
    return definitionBefore(Insts, Def, readReg(Arg), Use);
  }
  static StringRef base(const A &MI) {
    return MI[3].getAsString()->split('!').first;
  }
  // A new operation that can be a part of a sum or of a product.
  static bool extends(StringRef Op, bool Sum) {
    return Sum ? isSum(Op) || Op == "G_FMA" : Op == "G_FMUL";
  }
  // The same kind of a chain: a sum or a product of one format.
  bool joins(unsigned I, const A &Like) const {
    auto It = Flags.find(I);
    const auto &MI = arr(Insts[I]);
    auto Op = base(MI);
    return It != Flags.end() && (It->second & Reassoc) &&
           (isSum(Op) || Op == "G_FMUL") && isSum(Op) == isSum(base(Like)) &&
           MI[1] == Like[1] && MI.size() == Like.size();
  }
  // The definition J of an operand is a part of the chain of MI. A subtracted
  // sum without nsz is not: its negation cannot move, so it has its own chain.
  bool isInner(std::optional<unsigned> J, const A &MI, unsigned Slot) const {
    return J && joins(*J, MI) &&
           (!Slot || base(MI) != "G_FSUB" ||
            (Operation(MI).NSZ && Operation(arr(Insts[*J])).NSZ));
  }
  // The new register that has the value of the operand.
  std::optional<unsigned> root(const V &Arg, unsigned Use,
                               const Match &M) const {
    unsigned Reg = readReg(Arg);
    if (auto It = M.Value.find(Reg); It != M.Value.end())
      return It->second;
    auto It = Def.find(Reg);
    return It != Def.end() && It->second < Use ? std::nullopt
                                               : std::optional(Reg);
  }
  void collect(unsigned I, bool Negative, const Match &M, Chain &C) const {
    const auto &MI = arr(Insts[I]);
    C.Flags &= Flags.at(I);
    C.NSZ &= Operation(MI).NSZ;
    for (auto [Slot, Arg] : llvm::enumerate(arr(MI[4]))) {
      bool Sign = Negative != (Slot && base(MI) == "G_FSUB");
      auto J = definition(Arg, I);
      if (isInner(J, MI, Slot)) {
        C.SubtractsSum |= Slot && base(MI) == "G_FSUB";
        collect(*J, Sign, M, C);
        continue;
      }
      Leaf L{Arg, Sign, root(Arg, I, M), std::nullopt, std::nullopt};
      if (J && isSum(base(MI)) && base(arr(Insts[*J])) == "G_FMUL" &&
          Flags.count(*J) && (Flags.at(*J) & Contract)) {
        const auto &Args = arr(arr(Insts[*J])[4]);
        auto X = root(Args[0], *J, M), Y = root(Args[1], *J, M);
        if (X && Y)
          L.Factors = {*X, *Y};
      }
      if (J && arr(Insts[*J])[3] == "G_CONSTANT")
        L.Constant = literal(arr(arr(arr(Insts[*J])[4])[0]));
      C.Leaves.push_back(std::move(L));
    }
  }

  // The register without the marks, the tests and the zero signs of the flags.
  static unsigned bare(const Target &New, unsigned Reg) {
    while (true) {
      Reg = New.root(Reg);
      auto It = New.Def.find(Reg);
      if (It == New.Def.end())
        return Reg;
      const auto &MI = arr(New.Code[It->second]);
      if (MI[3] == "guard")
        Reg = readReg(arr(MI[4]).back());
      else if (MI[3] == "mark" || MI[3] == "flip")
        Reg = readReg(arr(MI[4])[0]);
      else
        return Reg;
    }
  }
  // Read the new expression until each leaf has one use.
  static std::optional<V> build(const Target &New, unsigned Reg, bool Negative,
                                const A &Like, SmallVector<Leaf> &Leaves) {
    Reg = New.root(Reg);
    if (auto It = New.Def.find(Reg);
        It != New.Def.end() && arr(New.Code[It->second])[3] == "flip")
      return build(New, readReg(arr(arr(New.Code[It->second])[4])[0]), Negative,
                   Like, Leaves);
    auto Use = [&](SmallVector<Leaf>::iterator L) {
      V Arg = L->Arg;
      Leaves.erase(L);
      return Arg;
    };
    for (auto L = Leaves.begin(); L != Leaves.end(); ++L)
      if (L->Root == Reg && L->Negative == Negative)
        return Use(L);
    bool Sum = isSum(base(Like));
    unsigned Width = integer(Like[1]);
    if (auto C = New.Constant.find(Reg);
        C != New.Constant.end() && C->second.first == Width)
      return fold(C->second.second, Negative, Like, Leaves);
    auto It = New.Def.find(bare(New, Reg));
    if (It == New.Def.end())
      return std::nullopt;
    const auto &MI = arr(New.Code[It->second]);
    auto Op = base(MI);
    if (!extends(Op, Sum) || MI[1] != Like[1])
      return std::nullopt;
    const auto &Args = arr(MI[4]);
    if (Op == "G_FMA") {
      // The flag contract permits this form of the sum of a product.
      unsigned X = New.root(readReg(Args[0])), Y = New.root(readReg(Args[1]));
      auto L = llvm::find_if(Leaves, [&](const Leaf &L) {
        return L.Factors && L.Negative == Negative &&
               (L.Factors == std::pair(X, Y) || L.Factors == std::pair(Y, X));
      });
      if (L == Leaves.end())
        return std::nullopt;
      V Product = Use(L);
      auto Rest = build(New, readReg(Args[2]), Negative, Like, Leaves);
      if (!Rest)
        return std::nullopt;
      return A{"G_FADD", std::move(Product), std::move(*Rest)};
    }
    auto Left = build(New, readReg(Args[0]), Negative, Like, Leaves);
    if (!Left)
      return std::nullopt;
    auto Right = build(New, readReg(Args[1]), Negative != (Op == "G_FSUB"),
                       Like, Leaves);
    if (!Right)
      return std::nullopt;
    return A{Op.str(), std::move(*Left), std::move(*Right)};
  }
  static bool subtractsSum(const V &Tree) {
    const auto &Node = arr(Tree);
    return Node[0] != "read" &&
           ((Node[0] == "G_FSUB" && arr(Node[2])[0] != "read") ||
            subtractsSum(Node[1]) || subtractsSum(Node[2]));
  }
  // All constants of the chain together give one constant of the new side.
  static std::optional<V> fold(const APInt &Result, bool Negative,
                               const A &Like, SmallVector<Leaf> &Leaves) {
    SmallVector<Leaf> Constants, Others;
    for (const auto &L : Leaves)
      (L.Constant ? Constants : Others).push_back(L);
    auto First = llvm::find_if(
        Constants, [&](const Leaf &L) { return L.Negative == Negative; });
    if (Constants.size() < 2 || First == Constants.end())
      return std::nullopt;
    const auto &Format = semantics(Like, integer(Like[1]));
    V Tree = First->Arg;
    APInt Value = *First->Constant;
    for (auto L = Constants.begin(); L != Constants.end(); ++L) {
      if (L == First)
        continue;
      StringRef Op = !isSum(base(Like))        ? "G_FMUL"
                     : L->Negative == Negative ? "G_FADD"
                                               : "G_FSUB";
      auto Next = constantResult(Op, Format, Value, *L->Constant);
      if (!Next)
        return std::nullopt;
      Value = *Next;
      Tree = A{Op.str(), std::move(Tree), L->Arg, /*Folded=*/true};
    }
    if (Value != Result)
      return std::nullopt;
    Leaves = std::move(Others);
    return Tree;
  }

public:
  explicit Regrouping(const O &P) : Program(P), Insts(array(P, "insts")) {
    for (auto [I, Step] : llvm::enumerate(Insts))
      Def[integer(arr(Step)[2])] = I;
    if (const auto *Rows = P.getArray("licences"))
      for (const auto &Row : *Rows) {
        Flags[integer(arr(Row)[0])] = integer(arr(Row)[1]);
        Names[integer(arr(Row)[0])] = arr(Row);
      }
  }

  // Find one more chain that has another grouping on the new side.
  bool find(const Match &M, const Target &New) {
    std::set<unsigned> Inner;
    for (auto [I, Step] : llvm::enumerate(Insts))
      for (auto [Slot, Arg] : llvm::enumerate(arr(arr(Step)[4])))
        if (auto J = definition(Arg, I);
            joins(I, arr(Step)) && isInner(J, arr(Step), Slot))
          Inner.insert(*J);
    std::set<unsigned> Matched;
    for (const auto &[Old, Root] : M.Value)
      Matched.insert(Root);
    for (const auto &[I, Licence] : Flags) {
      const auto &MI = arr(Insts[I]);
      auto Known = M.Value.find(integer(MI[2]));
      if (!joins(I, MI) || Inner.count(I) || Found.count(I) ||
          (Known != M.Value.end() && New.Live.count(Known->second)))
        continue;
      Chain C;
      collect(I, /*Negative=*/false, M, C);
      for (const auto &[Reg, At] : New.Def) {
        auto Op = base(arr(New.Code[At]));
        if (!New.Live.count(Reg) || Matched.count(Reg) ||
            !extends(Op, isSum(base(MI))))
          continue;
        auto Leaves = C.Leaves;
        auto Tree = build(New, Reg, /*Negative=*/false, MI, Leaves);
        if (!Tree || !Leaves.empty())
          continue;
        // `-(a + b)` and `-a - b` have different signs for a zero.
        bool MovesSign = C.SubtractsSum || subtractsSum(*Tree);
        if (MovesSign && !C.NSZ)
          continue;
        Found[I] = Grouping{std::move(*Tree), C.Flags, C.NSZ, MovesSign};
        return true;
      }
    }
    return false;
  }

  // The program with the operations of each second grouping.
  O program() const {
    O Result = Program;
    A Code, Licences, Grouped;
    unsigned Next = FirstGrouped;
    for (auto [I, Step] : llvm::enumerate(Insts)) {
      const auto &MI = arr(Step);
      if (auto It = Found.find(I); It != Found.end()) {
        const auto &G = It->second;
        std::function<V(const V &)> Emit = [&](const V &Tree) -> V {
          const auto &Node = arr(Tree);
          if (Node[0] == "read")
            return Tree;
          A Args{Emit(Node[1]), Emit(Node[2])};
          auto Op = Node[0].getAsString()->str();
          // A new sum can be infinite if the old sums are finite. So the new
          // operations have no nnan and no ninf.
          // An operation of constants has no nsz. So its value is the constant
          // of the new side.
          A New{MI[0], MI[1], Next,
                withFlags(Op, false, false, G.NSZ && Node.size() == 3),
                std::move(Args)};
          if (MI.size() > 5)
            New.push_back(MI[5]);
          Licences.push_back(A{Code.size(), G.Flags, Op, false, ""});
          Code.push_back(std::move(New));
          return A{"read", MI[1], Next++};
        };
        V Root = Emit(G.Tree);
        Grouped.push_back(A{Code.size(), arr(Root)[2], G.MovesSign});
      }
      if (auto It = Names.find(I); It != Names.end())
        Licences.push_back(A{Code.size(), It->second[1], It->second[2],
                             It->second[3], It->second[4]});
      Code.push_back(Step);
    }
    Result["insts"] = std::move(Code);
    Result["licences"] = std::move(Licences);
    Result["grouped"] = std::move(Grouped);
    return Result;
  }
};
} // namespace

// A product and the same product with exchanged factors have the same fusions.
// Give each fusion of the old side the order of the G_FMA of the new side.
static std::optional<O> orderFactors(const O &Program, const Match &M,
                                     const Side &NewSide, const Target &New) {
  const auto *Rows = Program.getArray("licences");
  if (!Rows)
    return std::nullopt;
  std::map<unsigned, unsigned> Negated;
  std::set<std::pair<unsigned, unsigned>> Fused;
  for (const auto &Step : array(NewSide.Program, "insts")) {
    const auto &MI = arr(Step);
    auto Op = Operation(MI).Base;
    auto Reads = Target::reads(MI);
    if (Op == "G_FNEG")
      Negated[integer(MI[2])] = Reads[0];
    if (Op != "G_FMA")
      continue;
    if (auto It = Negated.find(Reads[0]); It != Negated.end())
      Fused.emplace(New.root(It->second), New.root(Reads[1]));
    Fused.emplace(New.root(Reads[0]), New.root(Reads[1]));
  }
  A Factors;
  for (const auto &Row : *Rows) {
    const auto &MI = arr(array(Program, "insts")[integer(arr(Row)[0])]);
    if (!(integer(arr(Row)[1]) & Contract) || Operation(MI).Base != "G_FMUL")
      continue;
    auto Value = [&](unsigned Reg) {
      auto It = M.Value.find(Reg);
      return New.root(It == M.Value.end() ? Reg : It->second);
    };
    auto Reads = Target::reads(MI);
    unsigned X = Value(Reads[0]), Y = Value(Reads[1]);
    if (Fused.count({Y, X}) && !Fused.count({X, Y}))
      Factors.push_back(MI[2]);
  }
  const auto *Known = Program.getArray("factors");
  if (Known ? *Known == Factors : Factors.empty())
    return std::nullopt;
  O Result = Program;
  Result["factors"] = std::move(Factors);
  return Result;
}
// Each step can give a value to the factors of the next product.
static constexpr unsigned MaxFactorSteps = 4;

static LicencePlan makePlan(const O &Binding) {
  LicencePlan P;
  const auto &Programs = array(Binding, "effects");
  const auto *Env = Binding.getObject("environment");
  for (bool New : {false, true}) {
    auto &S = New ? P.New : P.Old;
    Expander(S, obj(Programs[New])).run(Env, /*Expand=*/true);
    if (P.Unsupported.empty())
      P.Unsupported = S.Unsupported;
  }
  P.PlainNew = !obj(Programs[1]).get("licences");
  if (P.New.Choices.size() > MaxNewChoices ||
      P.Old.Choices.size() > MaxOldChoices * 4)
    P.Unsupported = "too many rewrites under fast-math flags";
  if (!P.Unsupported.empty())
    return P;
  auto Outputs = observed(P.New.Program);
  if (Outputs != observed(P.Old.Program)) {
    P.Unsupported = "different outputs under fast-math flags";
    return P;
  }
  O OldProgram = obj(Programs[0]);
  if (OldProgram.get("licences")) {
    A Code = fixChoices(P.New, 0);
    Target New(Code, Outputs);
    for (unsigned Step = 0; Step < MaxFactorSteps; ++Step) {
      auto Next =
          orderFactors(OldProgram, bestMatch(P.Old, Code, Outputs), P.New, New);
      if (!Next)
        break;
      OldProgram = std::move(*Next);
      P.Old = {};
      Expander(P.Old, OldProgram).run(Env, /*Expand=*/true);
    }
    const O Ordered = OldProgram;
    Regrouping R(Ordered);
    while (R.find(bestMatch(P.Old, Code, Outputs), New)) {
      P.Old = {};
      OldProgram = R.program();
      Expander(P.Old, OldProgram).run(Env, /*Expand=*/true);
      if (P.Old.Choices.size() > MaxOldChoices * 4)
        P.Unsupported = "too many rewrites under fast-math flags";
      if (!P.Unsupported.empty())
        return P;
    }
  }
  P.Equal = true;
  for (unsigned K = 0; K < 1u << P.New.Choices.size(); ++K) {
    auto Code = fixChoices(P.New, K);
    P.Matches.push_back(bestMatch(P.Old, Code, Outputs));
    auto &M = P.Matches.back();
    if (!M.Complete) {
      A Plain = Code;
      for (auto &Step : Plain)
        if (auto &MI = *Step.getAsArray(); MI[3] == "mark")
          MI = A{MI[0], MI[1], MI[2], "COPY", MI[4]};
      M.SameValues = bestMatch(P.Old, Plain, Outputs).Complete;
    }
    P.Equal &= M.Complete;
    if (!M.SameValues || !P.Uncovered.empty())
      continue;
    P.Uncovered = uncoveredFlag(Code, Target(Code, Outputs), M, P.New);
  }
  const ChoiceKeys None;
  Expander(P.Before, obj(Programs[0])).run(Env, /*Expand=*/true, &None);
  Expander(P.After, obj(Programs[1])).run(Env, /*Expand=*/true, &None);
  if (!P.Equal)
    return P;
  // Remove each rewrite that the proof does not use. So the claim names only
  // the flags that the change needs.
  P.Extended = P.Old;
  while (true) {
    P.Direct = bestMatch(P.Extended, P.After.Code, Outputs);
    if (!P.Direct.Complete) {
      P.Equal = false;
      return P;
    }
    ChoiceKeys Keys;
    for (const auto &C : P.Extended.Choices)
      if (P.Direct.Taken.count(C.Reg))
        Keys.insert(C.Key);
    if (Keys.size() == P.Extended.Choices.size())
      break;
    P.Extended = {};
    Expander(P.Extended, OldProgram).run(Env, /*Expand=*/true, &Keys);
  }
  if (P.Extended.Choices.empty()) {
    P.Extended = P.Before;
    P.Direct = bestMatch(P.Before, P.After.Code, Outputs);
    P.Equal = P.Direct.Complete;
  }
  return P;
}

static unsigned siteFlags(const Side &S) {
  unsigned Flags = 0;
  for (const auto &C : S.Choices)
    Flags |= C.Flag;
  return Flags;
}

static bool movesSign(const Side &S) {
  return llvm::any_of(S.Choices, [](const Choice &C) { return C.MovesSign; });
}

unsigned licensedRow(const O &Binding) {
  auto P = makePlan(Binding);
  return P.New.Code.size();
}

static void emitMask(raw_ostream &OS, const Side &S) {
  std::set<unsigned> Regs;
  for (const auto &C : S.Choices)
    Regs.insert(C.Reg);
  OS << "[";
  if (!Regs.empty())
    interleaveComma(S.Code, OS, [&](const V &Step) {
      OS << (Regs.count(integer(arr(Step)[2])) ? "true" : "false");
    });
  OS << "]";
}

// What each instruction of a program with rewrites is.
static void emitActs(raw_ostream &OS, const Twine &Name, const Side &S) {
  std::map<unsigned, unsigned> Sites;
  for (const auto &C : S.Choices)
    Sites[C.Result] = C.Flag;
  OS << "def " << Name << " : List GMIR.Permit.Act := [";
  interleaveComma(S.Code, OS, [&](const V &Step) {
    unsigned Reg = integer(arr(Step)[2]);
    if (auto It = Sites.find(Reg); It != Sites.end())
      OS << ".site " << licenceList(It->second)
         << (isAdded(Reg) ? " false" : " true");
    else
      OS << (isAdded(Reg) ? ".new" : ".keep");
  });
  OS << "]\n";
}

// GMIR/Permit.lean checks that the program extends the function \p Original
// with permitted rewrites. \p Acts gets the list that describes the program.
static void emitExtends(raw_ostream &OS, StringRef Theorem, StringRef Acts,
                        StringRef Original, StringRef Name, const Side &S,
                        StringRef Outputs) {
  emitActs(OS, Acts, S);
  OS << "theorem " << Theorem << " : GMIR.Permit.Extends ["
     << licenceList(siteFlags(S)) << "] " << Outputs << " " << Original << "A "
     << Name << "A :=\n  GMIR.Permit.extends_of_check " << Acts
     << " (by kernel_rfl) (by decide +kernel)\n";
}

static std::string outputList(const Side &S) {
  std::string Text;
  raw_string_ostream OS(Text);
  OS << "[";
  interleaveComma(observed(S.Program), OS, [&](const V &Item) {
    OS << "(" << arr(Item)[0] << "," << arr(Item)[1] << ")";
  });
  OS << "]";
  return Text;
}

namespace {
// A width, an old register and a new register with the value of the old one.
using Relation = std::tuple<unsigned, unsigned, unsigned>;
using Relations = std::set<Relation>;

struct FlowStep {
  // An access has a row for each side, and a part has a program.
  const A *Access[2] = {nullptr, nullptr};
  const O *Program[2] = {nullptr, nullptr};
  Side Old, New;
  // The program of the old side with other orders of factors.
  std::unique_ptr<O> Ordered;
  std::unique_ptr<Regrouping> Groups;
};
struct FlowBlock {
  std::vector<FlowStep> Steps;
  const O *Jump[2];
};
// The certificate of one step.
struct StepProof {
  std::vector<Match> Matches;
  Relations Used;
  std::vector<Relations> Made;
  // The pairs after the step.
  Relations After;
};

// The proof of a function with blocks and accesses (GMIR/MatchFlow.lean). Two
// blocks with the same number have the same steps. A part of the new side can
// use a rewrite only of the same part of the old side.
struct FlowProof {
  const O &Binding;
  std::vector<FlowBlock> Blocks;
  std::vector<std::vector<StepProof>> Proofs;
  // The pairs at the start of each block. A block that no path reaches yet has
  // no value.
  std::vector<std::optional<Relations>> Start;
  unsigned Banned = 0;
  bool SameSteps = true;

  static bool isShared(unsigned Reg) { return Reg >= FirstShared; }
  static std::map<unsigned, unsigned> definitions(const A &Code) {
    std::map<unsigned, unsigned> Defs;
    for (const auto &Step : Code)
      Defs[integer(arr(Step)[2])] = integer(arr(Step)[1]);
    return Defs;
  }
  static A outputs(const std::map<unsigned, unsigned> &Defs) {
    A Result;
    for (auto [Reg, Width] : Defs)
      if (isShared(Reg))
        Result.push_back(A{Width, Reg});
    return Result;
  }
  static bool related(const Relations &D, unsigned Width, unsigned Old,
                      unsigned New) {
    return D.count({Width, Old, New});
  }

  // Find the certificate for one form of the new side.
  Match best(const FlowStep &S, const Target &New, const A &Results,
             const std::map<unsigned, unsigned> &From) const {
    std::set<unsigned> Ordinary;
    for (const auto &C : S.Old.Choices)
      if (C.Flag & Banned)
        Ordinary.insert(C.Reg);
    auto Missing = [&](const Match &M) {
      std::set<unsigned> Values;
      for (auto [Old, Reg] : M.Value)
        Values.insert(Reg);
      return llvm::count_if(Results, [&](const V &Item) {
        return !Values.count(New.root(integer(arr(Item)[1])));
      });
    };
    auto M = match(S.Old, New, Results, false, Ordinary, &From);
    if (!S.Old.Choices.empty() && Missing(M)) {
      auto Other = match(S.Old, New, Results, true, Ordinary, &From);
      if (Missing(Other) < Missing(M))
        M = std::move(Other);
    }
    // A rewrite of a value without a pair is no part of the proof.
    std::set<unsigned> Roots;
    for (const auto &Item : Results)
      Roots.insert(New.root(integer(arr(Item)[1])));
    A Paired;
    for (const auto &Item : outputs(definitions(S.Old.Code)))
      if (auto It = M.Value.find(integer(arr(Item)[1]));
          It != M.Value.end() && Roots.count(It->second))
        Paired.push_back(Item);
    auto Dead = deadChoices(S.Old, M, Paired);
    if (llvm::any_of(M.Taken, [&](unsigned Reg) { return Dead.count(Reg); })) {
      Dead.insert(Ordinary.begin(), Ordinary.end());
      auto Other = match(S.Old, New, Results, M.PreferRewrite, Dead, &From);
      if (Missing(Other) <= Missing(M))
        M = std::move(Other);
    }
    return M;
  }

  StepProof provePart(FlowStep &S, const Relations &D) {
    StepProof P;
    auto NewDefs = definitions(S.New.Code);
    auto Results = outputs(NewDefs);
    auto IsMissing = [&](const Match &M, const Target &New) {
      std::set<unsigned> Values;
      for (auto [Old, Reg] : M.Value)
        Values.insert(Reg);
      return llvm::any_of(Results, [&](const V &Item) {
        return !Values.count(New.root(integer(arr(Item)[1])));
      });
    };
    std::map<unsigned, unsigned> OldDefs, From;
    auto Prepare = [&] {
      OldDefs = definitions(S.Old.Code);
      From.clear();
      for (auto [Width, Old, New] : D)
        if (!OldDefs.count(Old) && !NewDefs.count(New))
          From.emplace(Old, New);
    };
    Prepare();
    if (S.Groups && !(Banned & Contract)) {
      A Code = fixChoices(S.New, 0);
      Target New(Code, Results);
      for (unsigned Step = 0; Step < MaxFactorSteps; ++Step) {
        auto Next = orderFactors(*S.Program[0], best(S, New, Results, From),
                                 S.New, New);
        if (!Next)
          break;
        auto Program = std::make_unique<O>(std::move(*Next));
        S.Groups = std::make_unique<Regrouping>(*Program);
        S.Program[0] = Program.get();
        S.Ordered = std::move(Program);
        S.Old = {};
        Expander(S.Old, *S.Ordered).run(nullptr, /*Expand=*/true);
        Prepare();
      }
    }
    if (S.Groups && !(Banned & Reassoc)) {
      A Code = fixChoices(S.New, 0);
      Target New(Code, Results);
      while (S.Old.Choices.size() <= MaxOldChoices * 4) {
        auto M = best(S, New, Results, From);
        if (!IsMissing(M, New) || !S.Groups->find(M, New))
          break;
        S.Old = {};
        Expander(S.Old, S.Groups->program()).run(nullptr, /*Expand=*/true);
        Prepare();
      }
    }
    std::set<unsigned> Read, Copied;
    for (const auto &Step : S.Old.Code)
      for (unsigned Reg : Target::reads(arr(Step)))
        Read.insert(Reg);
    // The new side can also give a value of another part a second register.
    for (const auto &Step : S.New.Code)
      for (unsigned Reg : Target::reads(arr(Step)))
        if (arr(Step)[3] == "COPY" || arr(Step)[3] == "G_SELECT")
          Copied.insert(Reg);
    for (auto [Width, Old, New] : D)
      if (auto It = From.find(Old); It != From.end() && It->second == New &&
                                    (Read.count(Old) || Copied.count(New)))
        P.Used.insert({Width, Old, New});
    for (unsigned K = 0; K < 1u << S.New.Choices.size(); ++K) {
      A Code = fixChoices(S.New, K);
      Target New(Code, Results);
      auto M = best(S, New, Results, From);
      Relations Made;
      std::multimap<unsigned, std::pair<unsigned, unsigned>> ByRoot;
      for (const auto &Item : Results)
        ByRoot.emplace(New.root(integer(arr(Item)[1])),
                       std::pair(unsigned(integer(arr(Item)[0])),
                                 unsigned(integer(arr(Item)[1]))));
      for (auto [Old, Value] : M.Value) {
        if (!isShared(Old))
          continue;
        auto Def = OldDefs.find(Old);
        auto [Begin, End] = ByRoot.equal_range(Value);
        for (auto It = Begin; It != End; ++It)
          if (Def == OldDefs.end() || Def->second == It->second.first)
            Made.insert({It->second.first, Old, It->second.second});
        // The old side makes a value that the new side has before the part.
        if (Def != OldDefs.end() && !New.Def.count(Value))
          Made.insert({Def->second, Old, Value});
      }
      P.Made.push_back(std::move(Made));
      P.Matches.push_back(std::move(M));
    }
    for (const auto &Item : D)
      if (!OldDefs.count(std::get<1>(Item)) &&
          !NewDefs.count(std::get<2>(Item)))
        P.After.insert(Item);
    for (const auto &Item : P.Made.front())
      if (llvm::all_of(P.Made,
                       [&](const Relations &Made) { return Made.count(Item); }))
        P.After.insert(Item);
    return P;
  }

  static StepProof proveAccess(const FlowStep &S, const Relations &D,
                               bool &Ok) {
    StepProof P;
    const auto &X = *S.Access[0], &Y = *S.Access[1];
    bool Same = X[0] == Y[0] && X[1] == Y[1] && X[2] == Y[2] && X[4] == Y[4] &&
                X[6] == Y[6] && integer(X[5]) % integer(Y[5]) == 0;
    unsigned Width = integer(X[6]);
    unsigned Old = integer(X[7]), New = integer(Y[7]);
    Relation Address{integer(X[2]), integer(X[3]), integer(Y[3])};
    P.Used = {Address};
    Same &= D.count(Address);
    P.After = D;
    if (X[0] == "store") {
      P.Used.insert({Width, Old, New});
      Same &= related(D, Width, Old, New);
    } else {
      for (auto It = P.After.begin(); It != P.After.end();)
        It = std::get<1>(*It) == Old || std::get<2>(*It) == New
                 ? P.After.erase(It)
                 : std::next(It);
      P.Made = {{{Width, Old, New}}};
      P.After.insert({Width, Old, New});
    }
    Ok &= Same;
    return P;
  }

  // The pairs of a PHI, and the pairs of its operands.
  static std::map<Relation, std::optional<Relation>>
  edgePairs(const Relations &D, const A &Old, const A &New) {
    std::map<Relation, std::optional<Relation>> Result;
    for (const auto &L : arr(Old[1]))
      for (const auto &R : arr(New[1])) {
        const auto &X = arr(L), &Y = arr(R);
        const auto &From = arr(arr(X[4])[0]), &To = arr(arr(Y[4])[0]);
        if (X[1] != Y[1] || From[0] != To[0])
          continue;
        Relation Dst{integer(X[1]), integer(X[2]), integer(Y[2])};
        if (From[0] == "lit") {
          if (literal(From) == literal(To))
            Result.emplace(Dst, std::nullopt);
          continue;
        }
        Relation Src{integer(X[1]), integer(From[2]), integer(To[2])};
        if (D.count(Src))
          Result.emplace(Dst, Src);
      }
    return Result;
  }
  static bool isWritten(const Relation &P, const A &Old, const A &New) {
    auto Has = [](const A &Edge, unsigned Reg) {
      return llvm::any_of(arr(Edge[1]), [&](const V &Copy) {
        return integer(arr(Copy)[2]) == Reg;
      });
    };
    return Has(Old, std::get<1>(P)) || Has(New, std::get<2>(P));
  }

  // The pairs that the end of the block needs.
  std::optional<Relations> jumpPairs(unsigned B, const Relations &D) const {
    Relations Needs;
    const auto &Block = Blocks[B];
    if (auto Condition = Block.Jump[0]->getInteger("condition"))
      Needs.insert({1, *Condition, num(*Block.Jump[1], "condition")});
    if (Block.Jump[0]->get("return")) {
      const auto &S = Block.Steps.back();
      const auto &X = array(S.Old.Program, "observations"),
                 &Y = array(S.New.Program, "observations");
      if (X.size() != Y.size())
        return std::nullopt;
      for (auto [L, R] : llvm::zip_equal(X, Y)) {
        if (arr(L)[0] != arr(R)[0])
          return std::nullopt;
        Needs.insert(
            {integer(arr(L)[0]), integer(arr(L)[1]), integer(arr(R)[1])});
      }
    }
    if (!llvm::all_of(Needs, [&](const Relation &P) { return D.count(P); }))
      return std::nullopt;
    return Needs;
  }
  static ArrayRef<V> edges(const O &Jump) {
    const auto *Edges = Jump.getArray("edges");
    return Edges ? ArrayRef<V>(Edges->data(), Edges->size()) : ArrayRef<V>();
  }

  // Compute the pairs of each block, and look for the proof.
  bool prove() {
    if (!SameSteps)
      return false;
    Start.assign(Blocks.size(), std::nullopt);
    Start[0].emplace();
    for (auto [I, W] : llvm::enumerate(array(Binding, "widths")))
      Start[0]->insert({integer(W), FirstEntry + I, FirstEntry + I});
    Proofs.assign(Blocks.size(), {});
    bool Changed = true, Ok = true;
    while (Changed) {
      Changed = false;
      Ok = true;
      for (unsigned B = 0; B < Blocks.size(); ++B) {
        if (!Start[B]) {
          Ok = false;
          continue;
        }
        Proofs[B].clear();
        Relations D = *Start[B];
        for (auto &S : Blocks[B].Steps) {
          Proofs[B].push_back(S.Access[0] ? proveAccess(S, D, Ok)
                                          : provePart(S, D));
          D = Proofs[B].back().After;
        }
        Ok &= jumpPairs(B, D).has_value();
        for (auto [L, R] : llvm::zip_equal(edges(*Blocks[B].Jump[0]),
                                           edges(*Blocks[B].Jump[1]))) {
          Relations Next;
          for (const auto &P : D)
            if (!isWritten(P, arr(L), arr(R)))
              Next.insert(P);
          for (const auto &[Dst, Src] : edgePairs(D, arr(L), arr(R)))
            Next.insert(Dst);
          auto &To = Start[integer(arr(L)[0])];
          if (To)
            for (auto It = Next.begin(); It != Next.end();)
              It = To->count(*It) ? std::next(It) : Next.erase(It);
          if (!To || Next != *To) {
            To = std::move(Next);
            Changed = true;
          }
        }
      }
    }
    return Ok;
  }

  // Keep only the pairs that the proof uses.
  void reduce() {
    std::vector<Relations> Needs(Blocks.size());
    std::vector<std::vector<Relations>> After(Blocks.size());
    bool Changed = true;
    while (Changed) {
      Changed = false;
      for (unsigned B = Blocks.size(); B-- > 0;) {
        const auto &D = Proofs[B].back().After;
        Relations Live = *jumpPairs(B, D);
        for (auto [L, R] : llvm::zip_equal(edges(*Blocks[B].Jump[0]),
                                           edges(*Blocks[B].Jump[1]))) {
          auto Copies = edgePairs(D, arr(L), arr(R));
          for (const auto &P : Needs[integer(arr(L)[0])]) {
            auto It = Copies.find(P);
            if (It == Copies.end())
              Live.insert(P);
            else if (It->second)
              Live.insert(*It->second);
          }
        }
        After[B].assign(Proofs[B].size(), {});
        for (unsigned I = Proofs[B].size(); I-- > 0;) {
          const auto &P = Proofs[B][I];
          After[B][I] = Live;
          if (!P.Made.empty())
            for (const auto &Item : P.Made.front())
              Live.erase(Item);
          Live.insert(P.Used.begin(), P.Used.end());
        }
        if (Live != Needs[B]) {
          Needs[B] = std::move(Live);
          Changed = true;
        }
      }
    }
    for (unsigned B = 0; B < Blocks.size(); ++B) {
      Start[B] = Needs[B];
      for (unsigned I = 0; I < Proofs[B].size(); ++I) {
        auto &P = Proofs[B][I];
        P.After = After[B][I];
        for (auto &Made : P.Made)
          for (auto It = Made.begin(); It != Made.end();)
            It = P.After.count(*It) ? std::next(It) : Made.erase(It);
      }
    }
  }

  unsigned used() const {
    unsigned Flags = 0;
    for (const auto &Block : Proofs)
      for (const auto &P : Block)
        if (!P.Matches.empty())
          Flags |= P.Matches.front().Used;
    return Flags;
  }

  explicit FlowProof(const O &Binding) : Binding(Binding) {}
  void emit(raw_ostream &OS, StringRef Extended) const;
};

// A flow with all rewrites, and the proof of the change with only the rewrites
// that it needs.
struct FlowPlan {
  const O &Binding;
  // `Direct` has the original new side, and an extension of the old side.
  FlowProof Full, Direct;
  std::string Unsupported, Open, Uncovered;
  bool Equal = false, SameValues = false;
  unsigned Used = 0, OldChoices = 0, NewChoices = 0;

  explicit FlowPlan(const O &Binding);

private:
  bool proveDirect();
  static std::string uncovered(const FlowStep &S, const StepProof &P) {
    for (auto [K, M] : llvm::enumerate(P.Matches)) {
      A Code = fixChoices(S.New, K);
      Target New(Code, FlowProof::outputs(FlowProof::definitions(Code)));
      if (auto Why = uncoveredFlag(Code, New, M, S.New); !Why.empty())
        return Why;
    }
    return {};
  }
};
} // namespace

static unsigned partFlags(const std::vector<FlowBlock> &Blocks, bool New) {
  unsigned Flags = 0;
  for (const auto &Block : Blocks)
    for (const auto &Step : Block.Steps)
      Flags |= siteFlags(New ? Step.New : Step.Old);
  return Flags;
}

FlowPlan::FlowPlan(const O &Binding)
    : Binding(Binding), Full(Binding), Direct(Binding) {
  const auto &Sides = array(Binding, "effects");
  const auto &Old = array(obj(Sides[0]), "blocks"),
             &New = array(obj(Sides[1]), "blocks");
  if (auto Why = obj(Sides[0]).getString("open"))
    Open = Why->str();
  for (auto [L, R] : llvm::zip_equal(Old, New)) {
    Full.Blocks.emplace_back();
    auto &Block = Full.Blocks.back();
    Block.Jump[0] = &object(obj(L), "jump");
    Block.Jump[1] = &object(obj(R), "jump");
    const auto &X = array(obj(L), "steps"), &Y = array(obj(R), "steps");
    Full.SameSteps &= X.size() == Y.size();
    Block.Steps.resize(std::max(X.size(), Y.size()));
    for (bool IsNew : {false, true})
      for (auto [I, Item] : llvm::enumerate(IsNew ? Y : X)) {
        auto &Step = Block.Steps[I];
        if (const auto *Row = obj(Item).getArray("access")) {
          Step.Access[IsNew] = Row;
          continue;
        }
        const auto &Program = object(obj(Item), "part");
        Step.Program[IsNew] = &Program;
        auto &S = IsNew ? Step.New : Step.Old;
        Expander(S, Program).run(nullptr, /*Expand=*/true);
        if (Unsupported.empty())
          Unsupported = S.Unsupported;
        if (S.Choices.size() > (IsNew ? MaxNewChoices : MaxOldChoices * 4))
          Unsupported = "too many rewrites under fast-math flags";
        if (IsNew) {
          NewChoices += S.Choices.size();
          continue;
        }
        OldChoices += S.Choices.size();
        if (Open.empty())
          Open = S.Open;
        if (Program.get("licences"))
          Step.Groups = std::make_unique<Regrouping>(Program);
      }
  }
  if (!Unsupported.empty())
    return;
  Equal = Full.prove();
  if (Equal) {
    // Use as few flags as possible.
    for (unsigned Flag : {Reassoc, Contract, Arcp}) {
      if (!(Full.used() & Flag))
        continue;
      Full.Banned |= Flag;
      if (!Full.prove())
        Full.Banned &= ~Flag;
    }
    Equal = Full.prove() && proveDirect();
    // The values are equal, so there is no counterexample.
    SameValues = !Equal;
    Used = partFlags(Direct.Blocks, /*New=*/false);
    if (Equal)
      Full.reduce();
    return;
  }
  if (!Full.SameSteps)
    return;
  auto &Blocks = Full.Blocks;
  for (unsigned B = 0; B < Blocks.size() && Uncovered.empty(); ++B)
    for (unsigned I = 0; I < Full.Proofs[B].size(); ++I)
      if (!Blocks[B].Steps[I].Access[0] && Uncovered.empty())
        Uncovered = uncovered(Blocks[B].Steps[I], Full.Proofs[B][I]);
  // Compare the values without the flags of the new side.
  std::vector<A> Codes;
  for (auto &Block : Blocks)
    for (auto &Step : Block.Steps) {
      Codes.push_back(Step.New.Code);
      for (auto &Item : Step.New.Code)
        if (auto &MI = *Item.getAsArray(); MI[3] == "mark")
          MI = A{MI[0], MI[1], MI[2], "COPY", MI[4]};
    }
  SameValues = Full.prove();
  auto Code = Codes.begin();
  for (auto &Block : Blocks)
    for (auto &Step : Block.Steps)
      Step.New.Code = std::move(*Code++);
  if (!SameValues)
    Uncovered.clear();
}

static Side expanded(const O &Program, const ChoiceKeys &Keys) {
  Side S;
  Expander(S, Program).run(nullptr, /*Expand=*/true, &Keys);
  return S;
}

// Remove each rewrite that the proof does not use, as in makePlan.
bool FlowPlan::proveDirect() {
  const ChoiceKeys None;
  Direct.Banned = Full.Banned;
  for (const auto &Block : Full.Blocks) {
    Direct.Blocks.emplace_back();
    auto &To = Direct.Blocks.back();
    std::copy(std::begin(Block.Jump), std::end(Block.Jump), To.Jump);
    To.Steps.resize(Block.Steps.size());
    for (auto [From, Step] : llvm::zip_equal(Block.Steps, To.Steps)) {
      std::copy(std::begin(From.Access), std::end(From.Access), Step.Access);
      if (From.Access[0])
        continue;
      std::copy(std::begin(From.Program), std::end(From.Program), Step.Program);
      Step.Old = From.Old;
      Step.New = expanded(*From.Program[1], None);
    }
  }
  while (true) {
    if (!Direct.prove())
      return false;
    bool Changed = false;
    for (unsigned B = 0; B < Direct.Blocks.size(); ++B)
      for (auto [I, Step] : llvm::enumerate(Direct.Blocks[B].Steps)) {
        if (Step.Access[0] || Step.Old.Choices.empty())
          continue;
        ChoiceKeys Keys;
        for (const auto &C : Step.Old.Choices)
          if (Direct.Proofs[B][I].Matches.front().Taken.count(C.Reg))
            Keys.insert(C.Key);
        if (Keys.size() == Step.Old.Choices.size())
          continue;
        const auto &Groups = Full.Blocks[B].Steps[I].Groups;
        Step.Old = Keys.empty() || !Groups ? expanded(*Step.Program[0], Keys)
                                           : expanded(Groups->program(), Keys);
        Changed = true;
      }
    if (!Changed)
      break;
  }
  Direct.reduce();
  return true;
}

static void emitPairs(raw_ostream &OS, const Relations &D) {
  OS << "[";
  interleaveComma(D, OS, [&](const Relation &P) {
    OS << "(" << std::get<0>(P) << "," << std::get<1>(P) << ","
       << std::get<2>(P) << ")";
  });
  OS << "]";
}

static std::string place(unsigned Block, unsigned Step) {
  return std::to_string(Block) + "_" + std::to_string(Step);
}

// The name of a part without a rewrite is `Plain`, and the name of another part
// is `Changed`.
struct PartNames {
  const std::vector<FlowBlock> &Blocks;
  bool New;
  StringRef Plain, Changed;

  const Side &side(unsigned B, unsigned I) const {
    const auto &Step = Blocks[B].Steps[I];
    return New ? Step.New : Step.Old;
  }
  std::string name(unsigned B, unsigned I) const {
    return ((side(B, I).Choices.empty() ? Plain : Changed) + place(B, I)).str();
  }
};

// The accesses and the ends of the blocks. A rewrite does not change them.
static void emitFrame(raw_ostream &OS, const O &Binding,
                      const std::vector<FlowBlock> &Blocks, const A &Hidden) {
  for (bool New : {false, true})
    for (auto [B, Block] : llvm::enumerate(Blocks)) {
      StringRef Prefix = New ? "n" : "o";
      const auto &Item =
          obj(array(obj(array(Binding, "effects")[New]), "blocks")[B]);
      for (auto [I, Step] : llvm::enumerate(Block.Steps))
        if (const auto *Row = Step.Access[New]) {
          const auto &X = *Row;
          OS << "def " << Prefix << place(B, I)
             << " : MemoryEffect := {kind := ." << *X[0].getAsString()
             << ", place := .space " << X[1] << ", aw := " << X[2]
             << ", addr := " << X[3] << ", size := " << X[4]
             << ", align := " << X[5] << ", w := " << X[6]
             << ", reg := " << X[7] << ", origin := " << I << "}\n";
        }
      const auto &Jump = *Block.Jump[New];
      std::string End;
      raw_string_ostream JumpOS(End);
      if (auto Tag = Jump.getString("return")) {
        const auto &Last = Block.Steps[array(Item, "steps").size() - 1];
        JumpOS << ",.ret \"" << *Tag << "\" "
               << outputList(New ? Last.New : Last.Old);
      } else {
        emitJump(JumpOS, array(Jump, "edges"),
                 Jump.getInteger("condition").value_or(0), nullptr, nullptr);
      }
      OS << "def " << Prefix << "j" << B
         << " : Jump := " << StringRef(End).drop_front() << "\n";
    }
  emitContract(OS, Hidden);
}

static void emitFlowProgram(raw_ostream &OS, const O &Binding, StringRef Name,
                            const PartNames &Parts) {
  StringRef Prefix = Parts.New ? "n" : "o";
  const auto &Side = obj(array(Binding, "effects")[Parts.New]);
  OS << "def " << Name << " : FPMemoryProgram := ⟨[";
  ListSeparator BlockComma(",\n  ");
  // The two sides can have a different number of steps.
  for (auto [B, Item] : llvm::enumerate(array(Side, "blocks"))) {
    OS << BlockComma << "⟨";
    ListSeparator Plus(" ++ ");
    for (unsigned I = 0; I < array(obj(Item), "steps").size(); ++I)
      if (Parts.Blocks[B].Steps[I].Access[Parts.New])
        OS << Plus << "[.access " << Prefix << place(B, I) << "]";
      else
        OS << Plus << Parts.name(B, I) << "A.map .fp";
    OS << ", " << Prefix << "j" << B << "⟩";
  }
  OS << "], by decide +kernel, by decide +kernel⟩\n";
}

// GMIR/PermitFlow.lean checks that the program \p Extended is \p Original with
// permitted rewrites.
static void emitFlowExtends(raw_ostream &OS, const O &Binding,
                            StringRef Theorem, StringRef Original,
                            StringRef Extended, const PartNames &Parts) {
  StringRef Prefix = Parts.New ? "n" : "o";
  const auto &Side = obj(array(Binding, "effects")[Parts.New]);
  OS << "theorem " << Theorem << " : GMIR.Permit.FlowExtends ["
     << licenceList(partFlags(Parts.Blocks, Parts.New)) << "] " << Original
     << " " << Extended << " :=\n  GMIR.Permit.flowExtends_of_check [";
  ListSeparator BlockComma(",\n    ");
  for (auto [B, Item] : llvm::enumerate(array(Side, "blocks"))) {
    OS << BlockComma << "([";
    ListSeparator Comma;
    for (unsigned I = 0; I < array(obj(Item), "steps").size(); ++I) {
      if (Parts.Blocks[B].Steps[I].Access[Parts.New]) {
        OS << Comma << ".access " << Prefix << place(B, I);
        continue;
      }
      auto Name = Parts.name(B, I);
      OS << Comma << ".part " << Name << "A ";
      if (Parts.side(B, I).Choices.empty())
        OS << "(.replicate " << Name << "A.length .keep)";
      else
        OS << Name << "Acts";
    }
    OS << "], " << Prefix << "j" << B << ")";
  }
  OS << "]\n    (by kernel_rfl) (by kernel_rfl) (by decide +kernel)\n";
}

// The parts with a rewrite, or the other parts.
static void emitParts(raw_ostream &OS, const PartNames &Parts, bool Changed) {
  for (unsigned B = 0; B < Parts.Blocks.size(); ++B)
    for (auto [I, Step] : llvm::enumerate(Parts.Blocks[B].Steps)) {
      const auto &S = Parts.side(B, I);
      if (!Step.Program[Parts.New] || S.Choices.empty() == Changed)
        continue;
      auto Name = Parts.name(B, I);
      emitSites(OS, Name, S.Code, nullptr);
      if (Changed)
        emitActs(OS, Name + "Acts", S);
    }
}

// The original function for the parts with a rewrite.
static void emitOriginals(raw_ostream &OS, const PartNames &Parts) {
  const ChoiceKeys None;
  for (unsigned B = 0; B < Parts.Blocks.size(); ++B)
    for (auto [I, Step] : llvm::enumerate(Parts.Blocks[B].Steps))
      if (Step.Program[Parts.New] && !Parts.side(B, I).Choices.empty())
        emitSites(OS, Parts.name(B, I),
                  expanded(*Step.Program[Parts.New], None).Code, nullptr);
}

void FlowProof::emit(raw_ostream &OS, StringRef Extended) const {
  PartNames Old{Blocks, false, "o", Extended}, New{Blocks, true, "n", "n"};
  OS << "def rel (pairs : List (Nat × Nat × Nat)) : Rel := {kill := 2^(2^22) - "
        "1, pairs := pairs}\ndef starts : List Rel := [";
  interleave(
      Start, OS,
      [&](const std::optional<Relations> &D) {
        OS << "rel ";
        emitPairs(OS, *D);
      },
      ",\n  ");
  OS << "]\ndef flow : List FlowBlock := [";
  ListSeparator BlockComma(",\n  ");
  for (unsigned B = 0; B < Blocks.size(); ++B) {
    OS << BlockComma << "⟨[";
    ListSeparator StepComma(",\n   ");
    for (unsigned I = 0; I < Blocks[B].Steps.size(); ++I) {
      const auto &P = Proofs[B][I];
      OS << StepComma << "(";
      if (Blocks[B].Steps[I].Access[0]) {
        OS << ".access o" << place(B, I) << " n" << place(B, I);
      } else {
        OS << ".sites " << Old.name(B, I) << "A " << New.name(B, I) << "A ";
        emitMask(OS, New.side(B, I));
        OS << " [";
        ListSeparator Comma(",\n    ");
        for (auto [M, Made] : llvm::zip_equal(P.Matches, P.Made)) {
          OS << Comma << "⟨[" << M.Fixes << "],\n     [" << M.Links
             << "],\n     ";
          emitPairs(OS, P.Used);
          OS << ", ";
          emitPairs(OS, Made);
          OS << "⟩";
        }
        OS << "]";
      }
      OS << ", rel ";
      emitPairs(OS, P.After);
      OS << ")";
    }
    OS << "], oj" << B << ", nj" << B << "⟩";
  }
  OS << "]\n";
}

// The sites of the old side in a counterexample (expandSites).
static void addResultSigns(Side &S, const O *Env,
                           const std::set<unsigned> &Signs = {}) {
  S.Code = expandSites(S.Program, Env, /*Single=*/true, &Signs);
}

namespace {
// The same for a function with blocks. A register between the parts has a free
// sign if a part, a PHI or a load gives it one. Its reads in a part have the
// flip there. A PHI passes the free sign on. A store reads the register between
// the parts, so the part before it has the flip.
struct FlowSigns {
  // The changed accesses of the old side.
  std::deque<A> Rows;

  explicit FlowSigns(std::vector<FlowBlock> &Blocks) {
    // A block can read a register of a block with a larger number.
    for (size_t Size = ~size_t(0); Size != Signs.size() + Stored.size();) {
      Size = Signs.size() + Stored.size();
      for (const auto &Block : Blocks) {
        // With one block, a load before the store does not read its value.
        if (Blocks.size() == 1)
          Stored.clear();
        for (const auto &Step : Block.Steps)
          if (Step.Program[0])
            addPart(array(Step.Old.Program, "insts"));
          else if (Step.Access[0])
            addAccess(*Step.Access[0]);
        if (const auto *Edges = Block.Jump[0]->getArray("edges"))
          for (const auto &Edge : *Edges)
            for (const auto &Copy : arr(arr(Edge)[1]))
              if (hasFreeSign(arr(Copy), Signs))
                Signs.insert(integer(arr(Copy)[2]));
      }
    }
    unsigned Next = FirstShared + 2 * SharedSide;
    for (auto &Block : Blocks) {
      A *Code = nullptr;
      for (auto &Step : Block.Steps) {
        if (Step.Program[0]) {
          addResultSigns(Step.Old, nullptr, Signs);
          Code = &Step.Old.Code;
        } else if (Step.Access[0] && isFreeStore(*Step.Access[0])) {
          require(Code && Next < FirstEntry, "no part for the sign of a zero");
          auto &Row = Rows.emplace_back(*Step.Access[0]);
          Code->push_back(
              A{0, Row[6], Next, "flip", A{V(A{"read", Row[6], Row[7]})}});
          Row[7] = Next++;
          Step.Access[0] = &Row;
        }
      }
    }
  }

private:
  std::set<unsigned> Signs;
  // The widths of the stored values with a free sign. LLVM can replace a load
  // by such a value. The addresses are not compared, so a load of another
  // object can also have a free sign.
  std::set<unsigned> Stored;

  bool isFreeStore(const A &Row) const {
    return Row[0] == "store" && isFloatWidth(Row[6]) &&
           Signs.count(integer(Row[7]));
  }
  void addAccess(const A &Row) {
    if (isFreeStore(Row))
      Stored.insert(integer(Row[6]));
    else if (Row[0] == "load" && Stored.count(integer(Row[6])))
      Signs.insert(integer(Row[7]));
  }
  void addPart(const A &Insts) {
    auto Local = Signs;
    for (const auto &Step : Insts)
      if (hasFreeSign(arr(Step), Local))
        Local.insert(integer(arr(Step)[2]));
    for (unsigned Reg : Local)
      if (FlowProof::isShared(Reg))
        Signs.insert(Reg);
  }
};
} // namespace

bool emitFloatFlow(raw_ostream &OS, const O &Binding, bool Negative) {
  FlowPlan P(Binding);
  if (!P.Unsupported.empty())
    return false;
  if (!Negative && !P.Equal) {
    // The expressions are not equal. Try one local rule for each block.
    std::vector<FlowCode> Code;
    for (const auto &Block : P.Full.Blocks) {
      const auto &Step = Block.Steps.front();
      if (Block.Steps.size() != 1 || Step.Access[0] || Step.Access[1] ||
          !Step.Program[0] || !Step.Program[1] || !Step.Old.Choices.empty() ||
          !Step.New.Choices.empty())
        return false;
      Code.push_back({{&Step.Old.Program, &Step.New.Program},
                      {Block.Jump[0], Block.Jump[1]}});
    }
    auto Regions = planFlowRegions(Code);
    if (!Regions)
      return false;
    emitFrame(OS, Binding, P.Full.Blocks, {});
    for (bool New : {false, true}) {
      StringRef Name = New ? "n" : "o";
      PartNames Parts{P.Full.Blocks, New, Name, Name};
      emitParts(OS, Parts, /*Changed=*/false);
      emitFlowProgram(OS, Binding, New ? "afterP" : "beforeP", Parts);
    }
    emitFlowRegions(OS, Code, *Regions);
    return true;
  }
  const StringRef Proof =
      "FPMemoryProgram.refines_of_flow starts flow (by kernel_rfl) (by "
      "kernel_rfl)\n    (by decide +kernel) (by kernel_rfl)";
  PartNames FullOld{P.Full.Blocks, false, "o", "o"},
      FullNew{P.Full.Blocks, true, "n", "n"};
  if (!Negative) {
    emitFrame(OS, Binding, P.Full.Blocks, {});
    PartNames Old{P.Direct.Blocks, false, "o", "x"},
        New{P.Direct.Blocks, true, "n", "n"};
    PartNames Before{P.Direct.Blocks, false, "o", "o"};
    emitParts(OS, Old, /*Changed=*/false);
    emitOriginals(OS, Before);
    emitParts(OS, New, /*Changed=*/false);
    emitFlowProgram(OS, Binding, "beforeP", Before);
    emitFlowProgram(OS, Binding, "afterP", New);
    emitParts(OS, Old, /*Changed=*/true);
    P.Direct.emit(OS, "x");
    if (P.Used) {
      emitFlowProgram(OS, Binding, "extendedP", Old);
      emitFlowExtends(OS, Binding, "rewritesPermitted", "beforeP", "extendedP",
                      Old);
      OS << "-- This proof uses a rewrite that these flags of the old side "
            "permit: "
         << flagNames(P.Used, ", ")
         << ".\ntheorem programVerified : GMIR.Permit.FlowLicensed ["
         << licenceList(P.Used)
         << "] contract beforeP afterP :=\n  ⟨extendedP, rewritesPermitted, "
         << Proof << "⟩\n";
    } else {
      OS << "theorem programVerified : beforeP.Refines contract afterP :=\n  "
         << Proof << "\n";
    }
    if (!P.NewChoices)
      return true;
    // The new side keeps flags that permit a rewrite. The old side permits each
    // of its forms.
    OS << "namespace Kept\n";
    for (const auto &Parts : {FullOld, FullNew}) {
      StringRef Name = Parts.New ? "afterP" : "beforeP";
      emitParts(OS, Parts, /*Changed=*/true);
      emitFlowProgram(OS, Binding, Name, Parts);
      emitFlowExtends(OS, Binding, Parts.New ? "newPermitted" : "oldPermitted",
                      ("_root_." + Name).str(), Name, Parts);
    }
    P.Full.emit(OS, "o");
    OS << "end Kept\ntheorem flagsKept : GMIR.Permit.FlowKept ["
       << licenceList(partFlags(P.Full.Blocks, false)) << "] ["
       << licenceList(partFlags(P.Full.Blocks, true))
       << "] contract beforeP afterP :=\n  ⟨Kept.beforeP, "
          "Kept.afterP, Kept.oldPermitted, Kept.newPermitted,\n    "
          "FPMemoryProgram.refines_of_flow Kept.starts Kept.flow (by "
          "kernel_rfl) (by kernel_rfl)\n    (by decide +kernel) (by "
          "kernel_rfl)⟩\n";
    return true;
  }
  if (!P.Open.empty() || P.OldChoices > MaxOldChoices || P.Equal ||
      P.SameValues || shortObjects(Binding))
    return false;
  FlowSigns Signs(P.Full.Blocks);
  auto Hidden = hiddenSpaces(Binding);
  emitFrame(OS, Binding, P.Full.Blocks, Hidden);
  for (const auto &Parts : {FullOld, FullNew}) {
    emitParts(OS, Parts, /*Changed=*/false);
    emitParts(OS, Parts, /*Changed=*/true);
    emitFlowProgram(OS, Binding, Parts.New ? "afterP" : "beforeP", Parts);
  }
  // The counterexample can use a rewrite of the new side.
  if (P.NewChoices) {
    PartNames Original{P.Full.Blocks, true, "n", "p"};
    emitOriginals(OS, Original);
    emitFlowProgram(OS, Binding, "originalP", Original);
    emitFlowExtends(OS, Binding, "addedPermitted", "originalP", "afterP",
                    FullNew);
  }
  // The query follows each path without a second run of a block.
  std::string Entry;
  raw_string_ostream EntryOS(Entry);
  ListSeparator Comma(",");
  for (auto [I, W] : llvm::enumerate(array(Binding, "widths")))
    EntryOS << Comma << "(" << W << "," << (FirstEntry + I) << ")";
  auto Premise = inputPremise(Binding, "inputs", /*Entries=*/true);
  OS << "def inputs : GMIR.EntryContract := ⟨[" << Entry
     << "]⟩\nrun_cmd GMIR.Separate.solveFloatingMemory contract beforeP afterP "
        "["
     << Entry << "] " << num(object(Binding, "memory"), "blocks")
     << Premise.Query << signSearch(Binding)
     << "\ntheorem programVerified : beforeP.RefutedIdleOn contract afterP ("
     << Premise.Holds << R"() :=
  FPMemoryProgram.refutedOn_of_refutes (w:=witness) (trap:=false)
    ()"
     << Premise.Evidence << R"() (by decide +kernel)
def result (p : FPMemoryProgram) (coins : List (List Nat)) :=
  (p.at .none).follow coins (MemoryProgram.init (witness.entry contract))
def observed : Step MemoryConfig MemoryObs → List (Option Nat)
  | .done o => o.seen.values.map fun v => match v.value with
    | .val bits => some bits.toNat
    | .poison => none
  | _ => []
def byteAt (k : Nat × Nat) : Step MemoryConfig MemoryObs → Option Nat
  | .done o => match o.mem.bytes k.1 k.2 with
    | .val b => some b.toNat
    | .poison => none
  | _ => none
def left := result beforeP (List.replicate witness.fuel [])
def right := result afterP witness.coins
def finalBytes := witness.probes.map fun k => (k, byteAt k left, byteAt k right)
#eval IO.println ("WITNESS " ++ (GMIR.witnessJson ((witness.regs, witness.rows, witness.cells, finalBytes),
  (observed left, observed right))).compress)
)";
  if (!Hidden.empty())
    OS << R"(#eval IO.println ("ENDS " ++ (Lean.toJson ["returns", "returns"]).compress)
)";
  return true;
}

std::string licenceProblem(const O &Binding) {
  if (isFloatFlow(Binding))
    return FlowPlan(Binding).Unsupported;
  return isLicensed(Binding) ? makePlan(Binding).Unsupported : std::string();
}

A licenceFlags(const O &Binding) {
  A Names;
  if (!isLicensed(Binding))
    return Names;
  unsigned Used = 0;
  bool Signs = false;
  if (isFloatFlow(Binding)) {
    FlowPlan P(Binding);
    Used = P.Used;
    for (const auto &Block : P.Direct.Blocks)
      for (const auto &Step : Block.Steps)
        Signs |= movesSign(Step.Old);
  } else if (auto P = makePlan(Binding); P.Equal) {
    Used = P.Matches.front().Used;
    Signs = movesSign(P.Extended);
  }
  for (unsigned Flag : {Contract, Reassoc, Arcp})
    if (Used & Flag)
      Names.push_back(flagNames(Flag));
  // In the claim this is a condition of reassoc (Rewrites in GMIR/Permit.lean).
  if (Signs)
    Names.push_back("nsz");
  return Names;
}

std::string licenceReason(const O &Binding) {
  std::string Open, Uncovered;
  if (isFloatFlow(Binding)) {
    FlowPlan P(Binding);
    Open = std::move(P.Open);
    Uncovered = std::move(P.Uncovered);
  } else {
    auto P = makePlan(Binding);
    Open = std::move(P.Old.Open);
    Uncovered = std::move(P.Uncovered);
  }
  std::string Reason;
  if (!Open.empty())
    Reason = "no proof, and no counterexample because " + Open;
  if (!Uncovered.empty())
    Reason += (Reason.empty() ? "" : "; ") + Uncovered;
  return Reason;
}

static void emitCertificates(raw_ostream &OS, StringRef Name,
                             ArrayRef<Match> Matches) {
  OS << "def " << Name << " : Certificates := [";
  interleave(
      Matches, OS,
      [&](const Match &M) {
        OS << "([" << M.Fixes << "],\n  [" << M.Links << "])";
      },
      ",\n ");
  OS << "]\n";
}

bool isPlainProgram(const O &Program) {
  return !Program.get("loads") &&
         none_of(array(Program, "insts"), [](const V &Step) {
           StringRef Op = *arr(Step)[3].getAsString();
           return Op.contains('!') && !isDeviceReciprocal(Op);
         });
}

bool emitExchanged(raw_ostream &OS, const O &Binding) {
  const auto &Programs = array(Binding, "effects");
  const auto *Env = Binding.getObject("environment");
  Side Sides[2];
  for (auto [S, Program] : llvm::zip_equal(Sides, Programs)) {
    // A function can return its result in the register of an argument, so the
    // outputs get their own names. The certificate has no place for a memory
    // read.
    Expander(S, obj(Program)).run(Env, /*Expand=*/false);
    if (!S.Unsupported.empty())
      return false;
    std::set<unsigned> Defs;
    for (const auto &Step : S.Code)
      if (!Defs.insert(integer(arr(Step)[2])).second)
        return false;
  }
  auto &[Old, New] = Sides;
  auto Outputs = observed(Old.Program);
  if (Outputs != observed(New.Program) ||
      str(Old.Program, "terminal") != str(New.Program, "terminal"))
    return false;
  auto M = bestMatch(Old, New.Code, Outputs);
  if (!M.Complete || !M.Exchanged)
    return false;
  emitBlock(OS, "before", Old.Program, Old.Code, Env);
  emitBlock(OS, "after", New.Program, New.Code, Env);
  emitCertificates(OS, "certificates", M);
  OS << "theorem programVerified : beforeP.Refines afterP :=\n"
        "  refines_of_matches [] certificates (by decide +kernel) (by "
        "kernel_rfl)\n";
  return true;
}

bool emitLicensed(raw_ostream &OS, const O &Binding, bool Negative,
                  const A *Inputs, const A *Choices) {
  auto P = makePlan(Binding);
  if (!P.Unsupported.empty())
    return false;
  const auto *Env = Binding.getObject("environment");
  auto Print = [&](StringRef Name, const Side &S) {
    emitBlock(OS, Name, S.Program, S.Code, Env);
    OS << "def " << Name << "Choices : List Bool := ";
    emitMask(OS, S);
    OS << "\n";
  };
  auto Tag = str(P.Old.Program, "terminal");
  require(Tag == str(P.New.Program, "terminal"), "different terminals");
  if (!Negative) {
    bool Compose = !P.Equal && P.PlainNew;
    if (!P.Equal && !Compose)
      return false;
    if (Compose) {
      // The old function without its rewrite flags is one permitted form. The
      // ordinary proof compares it with the new function.
      O Plain = Binding;
      for (auto &Program : *Plain.getArray("effects")) {
        Side S;
        Expander(S, obj(Program)).run(Env, /*Expand=*/false);
        Program = std::move(S.Program);
      }
      Plain["singleDefinitions"] = true;
      const auto &Middle = obj(array(Plain, "effects")[0]);
      auto Outputs = observed(Middle);
      auto M = bestMatch(P.Before, expandSites(Middle, Env, true), Outputs);
      if (!M.Complete)
        return false;
      OS << "namespace Plain\n";
      emitCanonicalization(OS, Plain, false, nullptr, nullptr);
      OS << "end Plain\n";
      emitBlock(OS, "before", P.Before.Program, P.Before.Code, Env);
      OS << "abbrev afterP := Plain.afterP\n";
      emitCertificates(OS, "certificates", M);
      bool Defined = Plain.getString("entryPolicy") == EntryPolicy;
      OS << "theorem withoutFlags : beforeP.Refines Plain.beforeP :=\n"
            "  refines_of_matches [] certificates (by decide +kernel) (by "
            "kernel_rfl)\n"
         << "theorem programVerified : beforeP.Refines"
         << (Defined
                 ? "On afterP (GMIR.EntryContract.Holds Plain.inputs) :=\n  "
                   "withoutFlags.transOn"
                 : " afterP :=\n  withoutFlags.trans")
         << " Plain.programVerified\n";
      return true;
    }
    auto Outputs = outputList(P.Before);
    emitBlock(OS, "before", P.Before.Program, P.Before.Code, Env);
    emitBlock(OS, "after", P.After.Program, P.After.Code, Env);
    emitCertificates(OS, "certificates", P.Direct);
    StringRef Proof = "refines_of_matches [] certificates (by decide +kernel) "
                      "(by kernel_rfl)";
    if (unsigned Used = siteFlags(P.Extended)) {
      emitBlock(OS, "extended", P.Extended.Program, P.Extended.Code, Env);
      emitExtends(OS, "rewritesPermitted", "extendedActs", "before", "extended",
                  P.Extended, Outputs);
      OS << "-- This proof uses a rewrite that these flags of the old side "
            "permit: "
         << flagNames(Used, ", ")
         << ".\ntheorem programVerified : GMIR.Permit.Licensed ["
         << licenceList(Used)
         << "] (fun _ => True) beforeP afterP :=\n"
            "  GMIR.Permit.licensed rewritesPermitted\n    (dA := by decide "
            "+kernel) ("
         << Proof << ")\n";
    } else {
      OS << "theorem programVerified : beforeP.Refines afterP :=\n  " << Proof
         << "\n";
    }
    if (P.New.Choices.empty())
      return true;
    // The new side keeps flags that permit a rewrite. The old side permits each
    // of its forms.
    OS << "namespace Kept\n";
    Print("before", P.Old);
    Print("after", P.New);
    emitExtends(OS, "oldPermitted", "oldActs", "_root_.before", "before", P.Old,
                Outputs);
    emitExtends(OS, "newPermitted", "newActs", "_root_.after", "after", P.New,
                Outputs);
    emitCertificates(OS, "certificates", P.Matches);
    OS << "end Kept\ntheorem flagsKept : GMIR.Permit.Kept ["
       << licenceList(siteFlags(P.Old)) << "] ["
       << licenceList(siteFlags(P.New)) << "] \"" << Tag << "\" " << Outputs
       << " beforeA afterA :=\n  ⟨Kept.beforeA, Kept.afterA, by decide "
          "+kernel, by decide +kernel, Kept.oldPermitted, Kept.newPermitted,\n"
          "    refines_of_matches Kept.afterChoices Kept.certificates (by "
          "decide +kernel) (by kernel_rfl)⟩\n";
    return true;
  }
  if (!P.Old.Open.empty() || P.Old.Choices.size() > MaxOldChoices ||
      llvm::all_of(P.Matches,
                   [](const Match &M) { return M.Complete || M.SameValues; }))
    return false;
  addResultSigns(P.Old, Env);
  Print("before", P.Old);
  Print("after", P.New);
  // The counterexample can use a rewrite of the new side.
  if (!P.New.Choices.empty()) {
    emitBlock(OS, "original", P.After.Program, P.After.Code, Env);
    emitExtends(OS, "addedPermitted", "addedActs", "original", "after", P.New,
                outputList(P.New));
  }
  const auto &Widths = array(Binding, "widths");
  auto Entry = [&] {
    interleaveComma(llvm::seq<unsigned>(0, Widths.size()), OS, [&](unsigned I) {
      OS << "(" << Widths[I] << "," << (FirstEntry + I) << ")";
    });
  };
  bool Defined = str(Binding, "profile") != "interface-fp-choice/v1";
  auto Premise = inputPremise(Binding, "inputs", /*Entries=*/true);
  auto Outputs = observed(P.Old.Program);
  OS << "def outputs : List (Nat × Nat) := [";
  interleaveComma(Outputs, OS, [&](const V &Item) {
    OS << "(" << arr(Item)[0] << "," << arr(Item)[1] << ")";
  });
  OS << "]\ndef inputs : GMIR.EntryContract := ⟨[";
  Entry();
  OS << "]⟩\n";
  if (Inputs) {
    require(Choices, "floating witness: missing choices");
    emitAssignment(OS, Widths, *Inputs, *Choices);
  } else {
    OS << "run_cmd GMIR.Separate.solveLicensed \"" << Tag
       << "\" outputs beforeA afterA beforeChoices afterChoices [";
    ListSeparator Comma(",");
    for (auto [K, M] : llvm::enumerate(P.Matches))
      if (!M.Complete && !M.SameValues)
        OS << Comma << K;
    OS << "] [";
    Entry();
    OS << "]" << (Defined ? Premise.Query : "") << signSearch(Binding) << "\n";
  }
  OS << "theorem programVerified : beforeP.RefutedOn afterP ("
     << (Defined ? Premise.Holds : "fun _ => True") << ")"
     << " :=\n  refutedOn_of_variants (z:=regs) (fuel:=1) (coins:=coins)\n    "
        "(db':=by decide +kernel) "
     << (Defined ? "(" + Premise.Evidence + ")" : "trivial")
     << " beforeChoices (fixesOf afterChoices (coins.headD [])) rfl (by decide "
        "+kernel)\n";
  OS << R"(#eval IO.println ("WITNESS " ++ (GMIR.witnessJson (regs,
  ((beforeP.at .none).traceEnd [[]] (entryRegs regs), (afterP.at .none).traceEnd coins (entryRegs regs)))).compress)
#eval IO.println ("CHOICES " ++ (Lean.toJson (coins.map fun row => row.map (toString ·))).compress)
)";
  return true;
}
} // namespace mir
