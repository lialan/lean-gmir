//===- RewriteVector.cpp - Lower vector rewrite operands ------------------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//
#include "RewriteVector.h"
#include "Tracking.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/CodeGen/MachineInstr.h"

namespace mir {
// Keep lane groups until the return boundary. An unmerge has several
// distinct definitions, while a build has several lanes of one definition.
A lowerVector(const O &MI, IntegerShape Result, const A &Widths,
              const A &Groups, ArrayRef<StringRef> Types, A &Nodes,
              unsigned MaxWidth) {
  StringRef Op = *MI.getString("opcode");
  auto Code = scalarOp(MI);
  auto Lanes = [&](unsigned I) -> const A & { return arr(Groups[I]); };
  unsigned Count = Result.Count, W = Result.Width;
  bool Plain = Widths.size() == 1 && !num(MI, "flags");
  A Values;
  // A flag without a model can make the result poison. Do not drop it.
  if (num(MI, "flags") &&
      (Code.empty() ||
       (Op == "G_OR" && (num(MI, "flags") & MachineInstr::FmNoNans))))
    unsupportedRewrite(("unsupported standalone flags on " + Op).str());
  if (Op == "G_BITCAST") {
    requireModel(Plain && Groups.size() == 1, "unsupported vector bitcast");
    auto Input = rewriteShape(Types[0], MaxWidth);
    requireModel(Input.Count * Input.Width == Count * W,
                 "bitcast size mismatch");
    if (Input.Width % W && W % Input.Width)
      unsupportedRewrite("unsupported bitcast shape");
    Values = regroupLanes(Nodes, Lanes(0), Input.Width, W);
  } else if (Op == "G_EXTRACT_SUBVECTOR" || Op == "G_INSERT_SUBVECTOR") {
    bool Insert = Op == "G_INSERT_SUBVECTOR";
    const auto &Operands = array(MI, "operands");
    requireModel(Plain && Count > 1 && Groups.size() == (Insert ? 2u : 1u) &&
                     Operands.size() == Groups.size() + 2 &&
                     llvm::all_of(Types,
                                  [&](StringRef Type) {
                                    return rewriteShape(Type, MaxWidth).Width ==
                                           W;
                                  }),
                 "unsupported subvector operands");
    const auto &Offset = obj(Operands.back());
    unsigned Start;
    unsigned Size = Insert ? Lanes(1).size() : Count;
    unsigned Total = Lanes(0).size();
    requireModel(Offset.getString("imm") && !num(Offset, "targetFlags") &&
                     !Offset.getString("imm")->getAsInteger(10, Start) &&
                     Size > 1 && Size <= Total && Start <= Total - Size &&
                     Start % Size == 0 && (!Insert || Count == Total),
                 "unsupported subvector range");
    if (Insert) {
      Values = A(Lanes(0));
      llvm::copy(Lanes(1), Values.begin() + Start);
    } else {
      Values = A(ArrayRef<V>(Lanes(0)).slice(Start, Size));
    }
  } else if (Op == "G_SHUFFLE_VECTOR") {
    const auto &Operands = array(MI, "operands");
    requireModel(Plain && Count > 1 && Groups.size() == 2 &&
                     Operands.size() == 4 && Types[0] == Types[1] &&
                     Lanes(0).size() > 1 &&
                     rewriteShape(Types[0], MaxWidth).Width == W,
                 "unsupported shuffle");
    const auto &Mask = array(obj(Operands.back()), "shuffleMask");
    requireModel(Mask.size() == Count, "shuffle length");
    unsigned N = Lanes(0).size();
    for (const auto &Lane : Mask) {
      auto K = Lane.getAsInteger();
      requireModel(K && *K >= -1 && *K < 2 * N, "unsupported shuffle lane");
      if (*K == -1)
        Values.push_back(appendScalar(
            Nodes, "require", Widths,
            A{A{"lit", 1, "0"}, A{"lit", W, hexBits(APInt(W, 0))}}));
      else
        Values.push_back(Lanes(*K / N)[*K % N]);
    }
  } else if (Op == "G_BUILD_VECTOR" || Op == "G_BUILD_VECTOR_TRUNC" ||
             Op == "G_CONCAT_VECTORS" || Op == "G_SPLAT_VECTOR") {
    bool Splat = Op == "G_SPLAT_VECTOR", Concat = Op == "G_CONCAT_VECTORS";
    requireModel(Plain && Count > 1 &&
                     (Splat ? Groups.size() == 1 : Groups.size() >= 2),
                 "unsupported vector build");
    for (auto [I, Type] : llvm::enumerate(Types)) {
      auto Src = rewriteShape(Type, MaxWidth);
      requireModel(Concat == (Src.Count > 1) && Type == Types.front() &&
                       (Splat                          ? Src.Width >= W
                        : Op == "G_BUILD_VECTOR_TRUNC" ? Src.Width > W
                                                       : Src.Width == W),
                   "unsupported vector element");
      for (const auto &Value : Lanes(I))
        Values.push_back(
            Src.Width == W ? Value
                           : appendScalar(Nodes, "G_TRUNC", Widths, A{Value}));
    }
    if (Splat)
      while (Values.size() < Count)
        Values.push_back(V(Values.front()));
  } else if (Op == "G_EXTRACT_VECTOR_ELT" || Op == "G_INSERT_VECTOR_ELT") {
    bool Insert = Op == "G_INSERT_VECTOR_ELT";
    requireModel(
        Plain && Groups.size() == (Insert ? 3u : 2u) && Lanes(0).size() > 1 &&
            rewriteShape(Types[0], MaxWidth).Width == W &&
            Lanes(Groups.size() - 1).size() == 1 &&
            (Insert ? Count == Lanes(0).size() && Lanes(1).size() == 1 &&
                          rewriteShape(Types[1], MaxWidth).Width == W
                    : Count == 1),
        "unsupported indexed element");
    const auto &Index = arr(Groups.back())[0];
    unsigned IW = rewriteWidth(Types.back()), N = Lanes(0).size();
    if (arr(Index)[0] == "lit") {
      auto K = APInt(IW, *arr(Index)[2].getAsString(), 16).getLimitedValue();
      if (K >= N)
        unsupportedRewrite("out-of-range vector index");
      if (!Insert)
        return A{Lanes(0)[K]};
      Values = A(Lanes(0));
      Values[K] = Lanes(1)[0];
      return Values;
    }
    // A poison or out-of-range index poisons the entire result.
    auto Test = [&](StringRef Pred, unsigned K) {
      return appendScalar(Nodes, Pred, A{1},
                          A{Index, A{"lit", IW, hexBits(APInt(IW, K))}});
    };
    auto Valid = Test("G_ICMP:ult", N);
    auto Check = [&](V Value) {
      return appendScalar(Nodes, "require", Widths, A{Valid, Value});
    };
    if (Insert) {
      for (unsigned K = 0; K < N; ++K)
        Values.push_back(Check(
            appendScalar(Nodes, "G_SELECT", Widths,
                         A{Test("G_ICMP:eq", K), Lanes(1)[0], Lanes(0)[K]})));
    } else {
      V Value = Lanes(0)[N - 1];
      for (unsigned K = N - 1; K--;)
        Value = appendScalar(Nodes, "G_SELECT", Widths,
                             A{Test("G_ICMP:eq", K), Lanes(0)[K], Value});
      Values.push_back(Check(Value));
    }
  } else if (Op.consume_front("G_VECREDUCE_")) {
    if (!Plain || Count != 1 || Groups.size() != 1 || Lanes(0).size() < 2 ||
        integerShape(Types[0]).Width != W ||
        !llvm::is_contained(
            {"ADD", "MUL", "AND", "OR", "XOR", "SMIN", "SMAX", "UMIN", "UMAX"},
            Op))
      unsupportedRewrite("unsupported vector reduction");
    V Acc = Lanes(0)[0];
    for (const auto &Value : llvm::drop_begin(Lanes(0)))
      Acc = appendScalar(Nodes, ("G_" + Op).str(), Widths, A{Acc, Value});
    Values.push_back(std::move(Acc));
  } else {
    requireModel(
        Count > 1 && !Code.empty() && !Groups.empty() &&
            (Widths.size() == 1 || (Widths.size() == 2 && isOverflowPair(Op))),
        "unsupported vector operation " + Op);
    bool Copy = Op == "COPY" || Op == "G_CONSTANT_FOLD_BARRIER";
    if (Copy) {
      requireModel(Plain && Groups.size() == 1 &&
                       rewriteShape(Types[0], MaxWidth).Width == W,
                   "unsupported vector copy");
    } else {
      requireModel(Op.starts_with("G_") && Op != "G_UBFX" && Op != "G_SBFX",
                   "unsupported vector opcode");
      if ((Op.starts_with("G_F") && Op != "G_FSHL" && Op != "G_FSHR") ||
          Op == "G_AMDGPU_FMED3" || Op == "G_ANYEXT" || Op == "G_INTRINSIC" ||
          Op == "G_MERGE_VALUES" || Op == "G_UNMERGE_VALUES")
        unsupportedRewrite("unsupported vector operation");
    }
    for (unsigned K = 0; K < Count; ++K) {
      A Args;
      for (auto [I, Group] : llvm::enumerate(Groups)) {
        bool Broadcast = Op == "G_SELECT" && !I && arr(Group).size() == 1;
        requireModel(Broadcast || arr(Group).size() == Count,
                     "vector lane count");
        Args.push_back(arr(Group)[Broadcast ? 0 : K]);
      }
      if (isDivision(Op)) {
        // Canonicalization may discard an unused lane. It must not hide a
        // trapping divisor, even if the result is never extracted.
        const auto &Divisor = arr(Args[1]);
        if (Divisor[0] != "lit")
          unsupportedRewrite("unsupported divisor");
        APInt Bits(W, *Divisor[2].getAsString(), 16);
        if (Bits.isZero() || (Op.starts_with("G_S") && Bits.isAllOnes()))
          unsupportedRewrite("unsupported divisor");
      }
      Values.push_back(Copy ? Args[0]
                            : appendScalar(Nodes, Code, Widths, Args));
    }
  }
  requireModel(Values.size() == Count, "vector result length");
  return Values;
}
} // namespace mir
