//===- Licence.cpp - Rewrites that a fast-math flag permits ---------------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#include "Licence.h"
#include "llvm/ADT/APFloat.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/CodeGen/MachineInstr.h"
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
};
using ChoiceKeys = std::set<std::pair<unsigned, unsigned>>;

struct Side {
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
  // The register of the second grouping of an instruction.
  std::map<unsigned, unsigned> Grouped;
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
      Add(A{"read", MI[1], It->second}, Reassoc);
    return Result;
  }

  // A counterexample is sound only if the program has every form that the
  // flags permit. The Lean theorem is about the forms of the program, so it
  // cannot find a missing one. Each expression is open by default. It is closed
  // only in the shapes below. LangRef, "Rewrite-based flags": "When multiple
  // instructions are involved in an expression, it is necessary that all of
  // the instructions have the necessary rewrite-based flag present on them".
  //
  // 1. One instruction whose value does not depend, on any path, on another
  //    instruction with a common flag.
  // 2. contract: G_FADD or G_FSUB with one operand from a G_FMUL.
  // 3. arcp: G_FMUL with one operand from a G_FDIV of the constant 1.
  //
  // In each shape a constant operand opens the expression, except a factor of
  // the product in shape 2 and the constant 1 of a reciprocal.
  //
  // The program has one choice for each instruction. A compiler can copy an
  // instruction and rewrite one copy, so a second use opens the expression.
  // This also holds if the second use is a use of a value that depends on it.
  //
  // `b / 1` and `1 * (1 / b)` are not in the program, because they are `b` and
  // `1 / b`. That is true only if the input mode and the output mode are equal:
  // * Both are ieee: no value changes.
  // * Both flush to the same zero: each operation that reads `b` or `1 / b`
  //   makes the same change to a subnormal value.
  // * Only the output flushes: `b / 1` can be zero for a subnormal `b`.
  // * Only the input flushes, or the zeros are different: `1 * (1 / b)` can be
  //   a zero that `1 / b` cannot be.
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
      for (const auto &Arg : arr(MI[4]))
        if (auto J = At(Arg, I)) {
          Reach[I].insert(Reach[*J].begin(), Reach[*J].end());
          if (flags(*J))
            Reach[I].insert(*J);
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
      auto Mode = [&](bool Input) {
        return Env ? flushMode(*Env, integer(MI[1]), Input)
                   : StringRef(".ieee");
      };
      const char *Copies = "permits a different rewrite for each use";
      if (Licence & Afn)
        return Alone(Afn, "permits an approximation that has no model");
      SmallVector<unsigned> Others;
      for (unsigned J : Reach[I])
        if (Licence & flags(J))
          Others.push_back(J);
      if (!Others.empty()) {
        unsigned J = Others.front(), Common = Licence & flags(J);
        auto Open = [&](const Twine &Why) {
          Set("the flag " + flagNames(Common, " and the flag ") + " of " +
              Names.at(J) + " and " + Names.at(I) + " " + Why);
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
        bool Fused = (Op.Base == "G_FADD" || Op.Base == "G_FSUB") &&
                     Inner.Base == "G_FMUL" && (Common & Contract);
        auto Divisor = At(arr(arr(Insts[J])[4]).back(), J);
        bool Quotient = Op.Base == "G_FMUL" && Inner.Base == "G_FDIV" &&
                        Common == Arcp && isInverse(J) && !OtherConstant &&
                        !(Divisor && FromConstant[*Divisor]);
        if (!Pair || !(Fused || Quotient))
          return Open("permits a rewrite that has no model");
        // The second form has nsz only if both instructions have it.
        if (Op.NSZ != Inner.NSZ)
          return Open("permits a rewrite with a part of the nsz flags");
        // The other operand of the sum can be the value of a second product.
        if (Fused && OtherConstant)
          return Alone(Contract, "permits a fusion with a constant product");
        // The fused difference has a negation, and the zero of a negated
        // subnormal value has the sign of the value or is positive.
        if (Fused && Op.Base == "G_FSUB" && Mode(true) == ".positiveZero")
          return Alone(Contract, "permits another negation in this denormal "
                                 "mode");
        if (UsedTwice.count(I))
          return Alone(Common, Copies);
        continue;
      }
      // A constant can be the value of an expression that a compiler folded:
      // `a * b` for contract, and `1 / b` or `b / c` for arcp. The program does
      // not have that expression.
      if ((Licence & Contract) && isSum(Op.Base) &&
          llvm::any_of(Args, Constant))
        return Alone(Contract, "permits a fusion with a constant product");
      if (!(Licence & Arcp))
        continue;
      if (Op.Base == "G_FMUL" && llvm::any_of(Args, Constant))
        return Alone(Arcp,
                     "permits a division by the reciprocal of a constant");
      if (Op.Base != "G_FDIV")
        continue;
      if (Constant(Args[1]))
        return Alone(Arcp, "permits other reciprocals of a constant");
      if (Constant(Args[0]) && !isInverse(I))
        return Alone(Arcp, "permits other quotients with the value of the "
                           "constant");
      // The product of the second form has no nsz. For `1 / b` it is
      // `1 * (1 / b)`, and nsz can change the sign of its operand.
      if (Op.NSZ)
        return Alone(Arcp, "together with nsz permits a rewrite that has no "
                           "model");
      if (Mode(true) != Mode(false))
        return Alone(Arcp, "permits a rewrite that has no model in this "
                           "denormal mode");
      if (UsedTwice.count(I) && !isInverse(I))
        return Alone(Arcp, Copies);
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
        if (*arr(Row)[3].getAsBoolean())
          UsedTwice.insert(I);
      }
    if (const auto *Rows = P.getArray("grouped"))
      for (const auto &Row : *Rows)
        Grouped[integer(arr(Row)[0])] = integer(arr(Row)[1]);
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
        S.Choices.push_back({Pick, Other.Flag, To, {I, Other.Number}});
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
  std::string Fixes, Links;
  unsigned Used = 0;
  std::set<unsigned> Marks;
  // The choices for which the old side takes the second expression.
  std::set<unsigned> Taken;
  // The new register that each old register has as its value.
  std::map<unsigned, unsigned> Value;
};

Match match(const Side &Old, const Target &New, const A &Outputs,
            bool PreferRewrite, const std::set<unsigned> &Ordinary = {}) {
  Match Result;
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
    if (!OldDefs.count(Reg) && !New.Def.count(Reg))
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
    if (!Same(MI) && !Fold(MI))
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
    bool NSZ = false;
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
      if (J && joins(*J, MI)) {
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
      Tree = A{Op.str(), std::move(Tree), L->Arg};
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
      for (const auto &Arg : arr(arr(Step)[4]))
        if (auto J = definition(Arg, I);
            J && Flags.count(*J) && joins(I, arr(Insts[*J])))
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
        Found[I] = Grouping{std::move(*Tree), C.Flags, C.NSZ};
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
          A New{MI[0], MI[1], Next, withFlags(Op, false, false, G.NSZ),
                std::move(Args)};
          if (MI.size() > 5)
            New.push_back(MI[5]);
          Licences.push_back(A{Code.size(), G.Flags, Op, false});
          Code.push_back(std::move(New));
          return A{"read", MI[1], Next++};
        };
        V Root = Emit(G.Tree);
        Grouped.push_back(A{Code.size(), arr(Root)[2]});
      }
      if (auto It = Names.find(I); It != Names.end())
        Licences.push_back(
            A{Code.size(), It->second[1], It->second[2], It->second[3]});
      Code.push_back(Step);
    }
    Result["insts"] = std::move(Code);
    Result["licences"] = std::move(Licences);
    Result["grouped"] = std::move(Grouped);
    return Result;
  }
};
} // namespace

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
    Regrouping R(obj(Programs[0]));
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
    Target New(Code, Outputs);
    for (const auto &Step : Code) {
      const auto &MI = arr(Step);
      if (MI[3] == "mark" && New.Live.count(integer(MI[2])) &&
          !M.Marks.count(integer(MI[2]))) {
        P.Uncovered = "no equal instruction of the old side is known to have "
                      "each rewrite flag of the new " +
                      MI[6].getAsString()->str() + ": " +
                      flagNames(integer(MI[7]));
        break;
      }
    }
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

std::string licenceProblem(const O &Binding) {
  return isLicensed(Binding) ? makePlan(Binding).Unsupported : std::string();
}

A licenceFlags(const O &Binding) {
  A Names;
  if (!isLicensed(Binding))
    return Names;
  auto P = makePlan(Binding);
  if (!P.Equal)
    return Names;
  for (unsigned Flag : {Contract, Reassoc, Arcp})
    if (siteFlags(P.Extended) & Flag)
      Names.push_back(flagNames(Flag));
  return Names;
}

std::string licenceReason(const O &Binding) {
  auto P = makePlan(Binding);
  std::string Reason;
  if (!P.Old.Open.empty())
    Reason = "no proof, and no counterexample because " + P.Old.Open;
  if (!P.Uncovered.empty())
    Reason += (Reason.empty() ? "" : "; ") + P.Uncovered;
  return Reason;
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

// GMIR/Permit.lean checks that the program extends the function \p Original
// with permitted rewrites. \p Acts gets the list that describes the program.
static void emitExtends(raw_ostream &OS, StringRef Theorem, StringRef Acts,
                        StringRef Original, StringRef Name, const Side &S,
                        StringRef Outputs) {
  std::map<unsigned, unsigned> Sites;
  for (const auto &C : S.Choices)
    Sites[C.Result] = C.Flag;
  OS << "def " << Acts << " : List GMIR.Permit.Act := [";
  interleaveComma(S.Code, OS, [&](const V &Step) {
    unsigned Reg = integer(arr(Step)[2]);
    if (auto It = Sites.find(Reg); It != Sites.end())
      OS << ".site " << licenceList(It->second)
         << (isAdded(Reg) ? " false" : " true");
    else
      OS << (isAdded(Reg) ? ".new" : ".keep");
  });
  OS << "]\ntheorem " << Theorem << " : GMIR.Permit.Extends ["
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
    OS << "]\n";
  }
  OS << "theorem programVerified : beforeP.RefutedOn afterP "
     << (Defined ? "(GMIR.EntryContract.Holds inputs)" : "(fun _ => True)")
     << " :=\n  refutedOn_of_variants (z:=regs) (fuel:=1) (coins:=coins)\n    "
        "(db':=by decide +kernel) "
     << (Defined ? "(GMIR.EntryContract.of_entryRegs inputs (by decide "
                   "+kernel))"
                 : "trivial")
     << " beforeChoices (fixesOf afterChoices (coins.headD [])) rfl (by decide "
        "+kernel)\n";
  OS << R"(#eval IO.println ("WITNESS " ++ (GMIR.witnessJson (regs,
  ((beforeP.at .none).traceEnd [[]] (entryRegs regs), (afterP.at .none).traceEnd coins (entryRegs regs)))).compress)
#eval IO.println ("CHOICES " ++ (Lean.toJson (coins.map fun row => row.map (toString ·))).compress)
)";
  return true;
}
} // namespace mir
