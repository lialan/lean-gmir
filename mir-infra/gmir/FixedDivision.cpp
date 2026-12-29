//===- FixedDivision.cpp - Fixed-point division lowerings -----------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "Driver.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/FormatVariadic.h"

namespace mir {
static V literal(const APInt &Bits) {
  return A{"lit", Bits.getBitWidth(), hexBits(Bits)};
}

static V literal(unsigned Width, uint64_t Value) {
  return literal(APInt(Width, Value));
}

// Match the complete lowering on the interned DAG. A missing subexpression
// returns null, which cannot be an operand or return value in this grammar.
std::string fixedDivisionTerm(const O &Dag) {
  const auto &Nodes = array(Dag, "nodes");
  const auto &Inputs = array(Dag, "inputs");
  const auto &Roots = array(Dag, "outputs");
  auto Find = [&](StringRef Op, unsigned W, A Args) -> V {
    V Key = A{Op, A{W}, std::move(Args)};
    for (auto [I, Node] : llvm::enumerate(Nodes))
      if (Node == Key)
        return A{"n", I, 0};
    return nullptr;
  };
  auto Node = [&](const V &Ref) -> const A & {
    if (arr(Ref)[0] != "n" || arr(Ref)[2] != 0)
      unsupportedRewrite("expected a single fixed-point result");
    const auto &N = arr(Nodes[integer(arr(Ref)[1])]);
    if (arr(N[1]).size() != 1)
      unsupportedRewrite("multi-result fixed-point operand");
    return N;
  };
  if (Roots.size() != 1)
    unsupportedRewrite("expected a single fixed-point quotient");
  const auto &Source = Node(arr(Roots[0])[0]);
  const auto &Target = arr(Roots[0])[1];
  auto Op = *Source[0].getAsString();
  if (!isFixedDivision(Op))
    unsupportedRewrite("expected a fixed-point source division");
  bool Signed = Op.starts_with("G_S"), Sat = Op.ends_with("SAT");
  unsigned W = integer(arr(Source[1])[0]);
  const auto &Args = arr(Source[2]);
  const auto &LHS = Args[0], &RHS = Args[1];
  unsigned Scale = APInt(32, *arr(Args[2])[2].getAsString(), 16).getZExtValue();
  V X = A{"in", 0, W}, Y = A{"in", 1, W};
  V AVal = LHS, BVal = RHS, Result = Target;
  unsigned Wide = W;
  std::string Range, Lowering, Suffix, Clamp;
  auto NoRange = [&]() {
    unsupportedRewrite(
        ("unspecified-result: no proof that each quotient of " + Op + " fits")
            .str());
  };

  // A range lemma for both rounding directions excludes overflows even
  // when only one of the two neighbours would fit. Zero divisors stay UB.
  if (Inputs == A{W} && LHS == X && Signed && !Sat && W > 1 && Scale &&
      arr(RHS)[0] == "lit" && arr(RHS)[1] == W) {
    APInt Divisor(W, *arr(RHS)[2].getAsString(), 16);
    if (Divisor.isZero() || Divisor.countr_zero() < Scale)
      unsupportedRewrite("inexact fixed-point divisor reduction");
    auto Reduced = Divisor.ashr(Scale);
    if (Reduced.isAllOnes())
      NoRange();
    auto Constants =
        formatv("{0} {1} (by decide)", toString(Divisor, 10, false),
                toString(Reduced, 10, false))
            .str();
    Range = formatv("signedConstantBoth {0} {1} {2}", W, Scale, Constants);
    BVal = literal(Reduced);
    Lowering = formatv("signedConstant {0} {1}", W, Scale);
    Suffix = Constants;
  } else {
    if (Inputs != A{W, W} || RHS != Y)
      unsupportedRewrite("unexpected fixed-point operands");
    if (LHS != X) {
      const auto &Left = Node(LHS);
      auto Code = *Left[0].getAsString();
      const auto &Operands = arr(Left[2]);
      unsigned Narrow;
      if (Code == "G_AND" && Operands.size() == 2 && Operands[0] == X &&
          arr(Operands[1])[0] == "lit" && arr(Operands[1])[1] == W &&
          LHS == Find("G_AND", W, A{X, Operands[1]})) {
        APInt Mask(W, *arr(Operands[1])[2].getAsString(), 16);
        if (!Sat && Mask.getActiveBits() + Scale + Signed > W)
          NoRange();
        if (!Sat)
          Range = formatv("maskedBoth {0} {1} {2} {3} (by decide)", W, Scale,
                          Signed, toString(Mask, 10, false));
      } else if (Signed && !Sat && Scale &&
                 Code.consume_front("G_SEXT_INREG:") &&
                 !Code.getAsInteger(10, Narrow) && Narrow > 1 &&
                 LHS == Find(*Left[0].getAsString(), W, A{X})) {
        if (Narrow + Scale >= W)
          NoRange();
        Range = formatv("signedExtendBoth {0} {1} {2} (by decide)", W, Narrow,
                        Scale);
        AVal = Find("G_SHL", W, A{LHS, literal(W, Scale)});
        if (AVal == nullptr)
          AVal = Find("G_SHL", W, A{LHS, literal(64, Scale)});
        Lowering = formatv("signedExtend {0} {1} {2}", W, Narrow, Scale);
        Suffix = "(by decide)";
      } else {
        unsupportedRewrite("unexpected fixed-point dividend");
      }
    } else if (!Sat) {
      if (Signed || Scale)
        NoRange();
      Range = formatv("unsignedZeroBoth {0}", W);
    }
    if (Lowering.empty()) {
      const auto &Last = Node(Target);
      StringRef Trunc = !Sat     ? "G_TRUNC"
                        : Signed ? "G_TRUNC_SSAT_S"
                                 : "G_TRUNC_USAT_U";
      bool Clamped = Sat && Last[0] == "G_TRUNC";
      if ((Last[0] == Trunc || Clamped) && arr(Last[2]).size() == 1 &&
          arr(Last[1])[0] == W) {
        Result = arr(Last[2])[0];
        Wide = integer(arr(Node(Result)[1])[0]);
        if (Wide <= W || W + Scale + Signed > Wide)
          unsupportedRewrite("insufficient fixed-point division width");
        if (Clamped) {
          // Match both the comparison and the selected bound. The Lean
          // lemmas check the actual bit patterns at the widened width.
          auto Strip = [&](StringRef Predicate, const APInt &Bound) {
            const auto &Select = Node(Result);
            if (Select[0] != "G_SELECT" || arr(Select[1])[0] != Wide ||
                arr(Select[2]).size() != 3)
              unsupportedRewrite("expected fixed-point clamp");
            const auto &Operands = arr(Select[2]);
            V K = literal(Bound);
            if (Operands[2] != K ||
                (Operands[0] != Find(Predicate, 1, A{Operands[1], K}) &&
                 Operands[0] != Find(Predicate, 32, A{Operands[1], K})))
              unsupportedRewrite("invalid fixed-point clamp");
            Result = Operands[1];
            return toString(Bound, 10, false);
          };
          if (Signed) {
            auto Low =
                Strip("G_ICMP:sgt", APInt::getSignedMinValue(W).sext(Wide));
            auto High =
                Strip("G_ICMP:slt", APInt::getSignedMaxValue(W).zext(Wide));
            Clamp = formatv("signedClamp {0} {1} {2} {3} (by decide)", W, Wide,
                            Low, High);
          } else {
            auto High = Strip("G_ICMP:ult", APInt::getLowBitsSet(Wide, W));
            Clamp =
                formatv("unsignedClamp {0} {1} {2} (by decide)", W, Wide, High);
          }
        }
        StringRef Extend = Signed ? "G_SEXT" : "G_ZEXT";
        AVal = Find(Extend, Wide, A{LHS});
        BVal = Find(Extend, Wide, A{RHS});
        if (Scale)
          AVal = Find("G_SHL", Wide, A{AVal, literal(Wide, Scale)});
        Lowering = formatv("lowerWide {0} {1} {2} {3} {4}", W, Wide, Scale,
                           Signed, Sat);
        Suffix = "(by decide)";
      } else if (!Scale && !Signed) {
        Lowering = formatv("unsignedZero {0} (by decide) {1}", W, Sat);
      } else if (!Scale && !Sat && W > 1) {
        Lowering = formatv("signedZero {0} (by decide)", W);
      } else {
        unsupportedRewrite("expected fixed-point truncation");
      }
    }
  }
  auto Finish = [&](bool Expanded, bool Dividend) {
    auto Term = "FixedDivision." + Lowering;
    if (Signed || Wide != W)
      Term += formatv(" {0} {1}", Expanded, Dividend).str();
    if (!Suffix.empty())
      Term += " " + Suffix;
    if (!Clamp.empty())
      Term = "And.intro (FixedDivision." + Clamp + ") (" + Term + ")";
    if (!Range.empty())
      Term = "And.intro (FixedDivision." + Range + ") (" + Term + ")";
    return Term;
  };
  auto Q = Find(Signed ? "G_SDIV" : "G_UDIV", Wide, A{AVal, BVal});
  if (!Signed && Result == Q)
    return Finish(false, false);
  if (!Signed || Q == nullptr)
    unsupportedRewrite("expected fixed-point quotient");

  auto Zero = literal(Wide, 0);
  auto Dec = Find("G_SUB", Wide, A{Q, literal(Wide, 1)});
  for (bool Expanded : {false, true}) {
    auto Rem =
        Expanded ? Find("G_SUB", Wide, A{AVal, Find("G_MUL", Wide, A{Q, BVal})})
                 : Find("G_SREM", Wide, A{AVal, BVal});
    for (unsigned CW : {1u, 32u}) {
      auto NZ = Find("G_ICMP:ne", CW, A{Rem, Zero});
      auto Negative = [&](const V &Value) {
        return Find("G_ICMP:slt", CW, A{Value, Zero});
      };
      auto Match = [&](const V &Sign) {
        auto Adjust = Find("G_AND", CW, A{NZ, Sign});
        return Result == Find("G_SELECT", Wide, A{Adjust, Dec, Q});
      };
      if (Match(Negative(Find("G_XOR", Wide, A{Rem, BVal}))))
        return Finish(Expanded, false);
      if (Match(Find("G_XOR", CW, A{Negative(AVal), Negative(BVal)})))
        return Finish(Expanded, true);
      if (arr(BVal)[0] == "lit" &&
          APInt(Wide, *arr(BVal)[2].getAsString(), 16).isStrictlyPositive() &&
          Match(Find("G_XOR", CW, A{Negative(AVal), literal(CW, 0)})))
        return Finish(Expanded, true);
    }
  }
  unsupportedRewrite("unrecognized signed floor correction");
}
} // namespace mir
