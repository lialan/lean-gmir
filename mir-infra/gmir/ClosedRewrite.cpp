//===- ClosedRewrite.cpp - Quantified standalone rewrites -----------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "Driver.h"
#include "Projection.h"
#include "llvm/ADT/APInt.h"
#include "llvm/Support/FormatVariadic.h"

namespace mir {
// Check the whole canonical graph, including the use of the same input
// in both halves of each duplicated word. The count fill is universal.
// Only the source result fill can be chosen after observing the target.
static std::string rotateTerm(const O &Dag) {
  bool Widen = Dag.getString("model") == "widenRotate";
  auto Literal = [](unsigned Width, unsigned N) {
    return A{"lit", Width, hexBits(APInt(Width, N))};
  };
  for (unsigned W : {8u, 16u}) {
    for (bool Left : {false, true}) {
      A Nodes;
      auto Op = [&](StringRef Code, unsigned Width, A Args) {
        return appendScalar(Nodes, Code, A{Width}, Args);
      };
      V X = A{"in", 0, 32}, Count = A{"in", 1, 32};
      auto Value = Op("G_TRUNC", W, A{X});
      auto Amount = Op("G_TRUNC", W, A{Count});
      auto Source = Op(Left ? "G_ROTL" : "G_ROTR", W, A{Value, Amount});
      if (Widen)
        Source = Op("G_ANYEXT", 32, A{Source});
      auto Word = X;
      for (unsigned K = W; K <= 16; K *= 2) {
        auto Low = Op("G_AND", 32, A{Word, Literal(32, (1u << K) - 1)});
        auto High = Op("G_SHL", 32, A{Word, Literal(64, K)});
        Word = Op("G_OR", 32, A{Low, High});
      }
      if (Left)
        Count = Op("G_SUB", 32, A{Literal(32, 0), Count});
      auto Wide = Op("G_ANYEXT", 64, A{Count});
      auto Target = Op("G_ROTR", 32, A{Word, Wide});
      if (!Widen)
        Target = Op("G_TRUNC", W, A{Target});
      auto Expected = Canonical{Nodes}.dag(A{32, 32}, A{V(A{Source, Target})});
      (*Expected.getAsObject())["model"] =
          Widen ? "widenRotate" : "truncateRotate";
      if (Expected == V(O(Dag)))
        return formatv("{0} {1} (by decide) {2}", str(Dag, "model"), W, Left);
    }
  }
  unsupportedRewrite("observable G_ANYEXT");
}

// Reconstruct both sides of HalfPack in little-endian lane order. The
// source ANYEXT takes zero high bits. The target pad remains arbitrary.
static std::string halfPackTerm(const O &Dag) {
  bool Three = Dag.getString("model") == "packThree";
  unsigned Count = Three ? 3 : 5;
  A Nodes, Widths, Halves, Lanes;
  auto Op = [&](StringRef Code, unsigned Width, A Args) {
    return appendScalar(Nodes, Code, A{Width}, Args);
  };
  for (unsigned I = 0; I < Count; ++I) {
    V Lane = A{"in", I, 32};
    Widths.push_back(32);
    Halves.push_back(Op("G_TRUNC", 16, A{Lane}));
    Lanes.push_back(Op("G_AND", 32, A{Lane, A{"lit", 32, "0000ffff"}}));
  }
  auto Packed = Op("G_MERGE_VALUES", 16 * Count, std::move(Halves));
  auto Source = Op("G_ANYEXT", 16 * (Count + 1), A{Packed});
  while (Lanes.size() % 4)
    Lanes.push_back(A{"lit", 32, "00000000"});
  A Words;
  for (unsigned I = 0; I < Lanes.size(); I += 2) {
    auto High = Op("G_SHL", 32, A{Lanes[I + 1], A{"lit", 32, "00000010"}});
    Words.push_back(Op("G_OR", 32, A{Lanes[I], High}));
  }
  auto Target = Op("G_MERGE_VALUES", 64, A{Words[0], Words[1]});
  if (!Three) {
    auto High = Op("G_MERGE_VALUES", 64, A{Words[2], Words[3]});
    auto Pad = Op("G_IMPLICIT_DEF", 64, {});
    auto Wide = Op("G_MERGE_VALUES", 192, A{Target, High, Pad});
    Target = Op("G_TRUNC", 96, A{Wide});
  }
  auto Expected = Canonical{Nodes}.dag(Widths, A{V(A{Source, Target})});
  (*Expected.getAsObject())["model"] = str(Dag, "model");
  if (Expected != V(O(Dag)))
    unsupportedRewrite("unsupported halfword packing");
  return Three ? "HalfPack.three" : "HalfPack.five";
}

// Keep the integer normalization, rounding and final conversion in one
// obligation. The high word determines the normalization distance, while
// every discarded nonzero low word contributes a sticky bit.
static std::string integerBFloatTerm(const O &Dag) {
  bool Wide = Dag.getString("model") == "roundToOdd64";
  unsigned W = Wide ? 64 : 32;
  for (bool Signed : {false, true}) {
    A Nodes;
    auto Lit = [](unsigned N) { return A{"lit", 32, hexBits(APInt(32, N))}; };
    auto Op = [&](StringRef Code, A Args, unsigned Width = 32) {
      return appendScalar(Nodes, Code, A{Width}, Args);
    };
    StringRef Convert = Signed ? "G_SITOFP" : "G_UITOFP";
    V X = A{"in", 0, W};
    auto Source = Op((Convert + ":bf16").str(), A{X}, 16);
    V Word = X, Shift(nullptr);
    if (Wide) {
      auto Split = [&](V Value) {
        auto Lo = appendScalar(Nodes, "G_UNMERGE_VALUES", A{32, 32}, A{Value});
        V Hi = Lo;
        (*Hi.getAsArray())[2] = 1;
        return std::make_pair(Lo, Hi);
      };
      auto [Lo, Hi] = Split(X);
      if (Signed) {
        auto Bits = Op("G_XOR", A{Lo, Hi});
        auto Sign = Op("G_ASHR", A{Bits, Lit(31)});
        auto Cap = Op("G_ADD", A{Lit(32), Sign});
        auto Count = Op("G_INTRINSIC:amdgcn-amd-amdhsa:gfx1100:ieee-preserve:"
                        "llvm.amdgcn.sffbh",
                        A{Hi});
        Shift = Op("G_UMIN", A{Op("G_SUB", A{Count, Lit(1)}), Cap});
      } else
        Shift = Op("G_CTLZ", A{Hi});
      auto [Low, High] = Split(Op("G_SHL", A{X, Shift}, 64));
      Word = Op("G_OR", A{High, Op("G_UMIN", A{Lit(1), Low})});
    }
    auto Byte = Op("G_AND", A{Word, Lit(255)});
    auto Sticky = Op("G_ADD", A{Byte, Lit(255)});
    auto Bits = Op("G_OR", A{Word, Sticky});
    auto Odd = Op("G_AND", A{Bits, Lit(0xffffff00)});
    auto Biased = Signed ? Op("G_ADD", A{Word, Lit(1 << 24)}) : Word;
    V Limit = Lit((1 << (Signed ? 25 : 24)) - 1);
    auto Round = Op("G_ICMP:ugt", A{Biased, Limit}, 1);
    auto Selected = Op("G_SELECT", A{Round, Odd, Word});
    auto Value = Op(Convert, A{Selected});
    if (Wide)
      Value = Op("G_FLDEXP", A{Value, Op("G_SUB", A{Lit(32), Shift})});
    auto Target = Op("G_FPTRUNC:bf16", A{Value}, 16);
    auto Expected = Canonical{Nodes}.dag(A{W}, A{V(A{Source, Target})});
    (*Expected.getAsObject())["model"] = str(Dag, "model");
    if (Expected == V(O(Dag)))
      return formatv("BFloat.roundToOdd{0} {1}", W, Signed);
  }
  unsupportedRewrite("invalid integer to bfloat rounding");
}

// The generic theorem assumes a quiet NaN payload. Only the AArch64
// arithmetic model discharges that premise for all rounding modes.
static std::string binaryBFloatTerm(const O &Dag) {
  bool Arm = Dag.getString("model") == "aarch64Binary";
  for (StringRef Code : {"G_FADD", "G_FSUB", "G_FMUL", "G_FDIV"}) {
    A Nodes;
    auto Op = [&](StringRef Name, A Args, unsigned Width = 32) {
      return appendScalar(Nodes, Name, A{Width}, Args);
    };
    auto X = Op("G_FPEXT:bf16", A{V(A{"in", 0, 16})});
    auto Y = Op("G_FPEXT:bf16", A{V(A{"in", 1, 16})});
    auto Z = Op(Code, A{X, Y});
    auto Source = Op("G_FPTRUNC:bf16", A{Z}, 16);
    V Shift = A{"lit", 32, "00000010"};
    auto Hi = Op("G_LSHR", A{Z, Shift});
    auto Bit = Op("G_AND", A{Hi, A{"lit", 32, "00000001"}});
    auto Bias = Op("G_ADD", A{Z, A{"lit", 32, "00007fff"}});
    auto Sum = Op("G_ADD", A{Bias, Bit});
    auto Target = Op("G_TRUNC", A{Op("G_LSHR", A{Sum, Shift})}, 16);
    auto Expected = Canonical{Nodes}.dag(A{16, 16}, A{V(A{Source, Target})});
    (*Expected.getAsObject())["model"] = str(Dag, "model");
    if (!Arm)
      (*Expected.getAsObject())["guard"] = A{"quietpayload", 0, 1};
    if (Expected == V(O(Dag))) {
      if (Arm)
        return ("AArch64.roundBinary \"" + Code.drop_front(2) + "\"").str();
      return "BFloat.arithmeticBits";
    }
  }
  unsupportedRewrite("invalid bfloat binary rounding or payload premise");
}

// Uniformity is an explicit premise over active lanes. The theorem is
// quantified over the wave width, active mask and selected active lane.
static std::string uniformLaneTerm(const O &Dag) {
  A Nodes;
  V X = A{"in", 0, 32};
  auto First = appendScalar(
      Nodes, "G_INTRINSIC_CONVERGENT:llvm.amdgcn.readfirstlane", A{32}, A{X});
  auto Any = appendScalar(Nodes, "G_AMDGPU_READANYLANE", A{32}, A{X});
  auto Expected = Canonical{Nodes}.dag(A{32}, A{V(A{First, Any})});
  (*Expected.getAsObject())["model"] = "readFirstUniform";
  (*Expected.getAsObject())["guard"] = A{"uniform", 0};
  if (Expected != V(O(Dag)))
    unsupportedRewrite("expected uniform active lanes and matching reads");
  return "Legalizer.readFirstUniform";
}

// The converted bytes are arbitrary. Both sides must use the same
// conversion, including the preserved word and the destination selector.
static std::string packedMaskTerm(const O &Dag) {
  for (StringRef Format : {"fp8", "bf8"}) {
    for (unsigned Select : {0u, 1u, ~0u}) {
      for (bool Ones : {false, true}) {
        bool High = Select != 0;
        A Nodes;
        auto Lit = [](unsigned N) {
          return V(A{"lit", 32, hexBits(APInt(32, N))});
        };
        V X = A{"in", 0, 32}, Y = A{"in", 1, 32}, Z = A{"in", 2, 32};
        auto Code = ("G_INTRINSIC:amdgcn-amd-amdhsa:gfx1100:ieee-preserve:llvm."
                     "amdgcn.cvt.pk." +
                     Format + ".f32")
                        .str();
        auto Packed = appendScalar(Nodes, Code, A{32},
                                   A{X, Y, Lit(Ones ? ~0u : 0u), Lit(Select)});
        StringRef Outer = Ones ? "G_OR" : "G_AND";
        unsigned Mask = High ? 0xffff : 0xffff0000;
        auto Changed = appendScalar(Nodes, Ones ? "G_AND" : "G_OR", A{32},
                                    A{Z, Lit(Ones ? ~Mask : Mask)});
        auto Source = appendScalar(Nodes, Outer, A{32}, A{Changed, Packed});
        auto Target = appendScalar(Nodes, Outer, A{32}, A{Z, Packed});
        auto Expected =
            Canonical{Nodes}.dag(A{32, 32, 32}, A{V(A{Source, Target})});
        (*Expected.getAsObject())["model"] = "packedMask";
        if (Expected == V(O(Dag)))
          return formatv("AMDGPU.packedMask {0} {1}", High, Ones);
      }
    }
  }
  unsupportedRewrite("inconsistent packed conversion or word mask");
}

// Match the entire typed insert. A mask insert observes only the low bit
// of the arbitrary extension. A slide inserts the two words in little-endian
// order and never reads a temporary tail on the slide-up path.
static std::string insertTerm(const O &Dag) {
  const auto &Inputs = array(Dag, "inputs");
  const auto &Nodes = array(Dag, "nodes");
  unsigned Factor = num(Dag, "factor");
  if (Nodes.empty() || arr(Nodes.front()).size() != 3 ||
      arr(arr(Nodes.front())[2]).size() != 3 ||
      (Inputs.size() != 2 && Inputs.size() != 3) || Inputs[0] != Inputs[1])
    unsupportedRewrite("expected vector, element and index");
  unsigned Width = integer(Inputs[0]);
  const auto &Index = arr(arr(Nodes.front())[2])[2];
  bool Variable = Inputs.size() == 3;
  if (arr(Index).size() != 3 ||
      (Variable ? Index != A{"in", 2, Inputs[2]} : arr(Index)[0] != "lit"))
    unsupportedRewrite("expected an integer insert index");
  unsigned XLEN = integer(Variable ? Inputs[2] : arr(Index)[1]);
  if (XLEN != 32 && XLEN != 64)
    unsupportedRewrite("expected a 32-bit or 64-bit insert index");
  A Raw;
  auto Op = [&](StringRef Code, unsigned N, unsigned W, A Args) {
    auto Name = Code.str();
    if (N)
      Name += ":nxv" + std::to_string(N);
    return appendScalar(Raw, Name, A{W}, Args);
  };
  auto Lit = [](unsigned W, unsigned Value) {
    return V(A{"lit", W, hexBits(APInt(W, Value))});
  };
  V Vec = A{"in", 0, Width}, Element = A{"in", 1, Width};
  auto Source =
      Op("G_INSERT_VECTOR_ELT", Factor, Width, A{Vec, Element, Index});
  auto Matches = [&](V Target) {
    auto Expected = Canonical{Raw}.dag(Inputs, A{V(A{Source, Target})});
    (*Expected.getAsObject())["model"] = "scalableInsert";
    (*Expected.getAsObject())["factor"] = Factor;
    return Expected == V(O(Dag));
  };
  if (Matches(Source))
    return "@Legalizer.insertSelf";
  if (Width == 1) {
    auto Wide = Op("G_ZEXT", Factor, 8, A{Vec});
    auto Byte = Op("G_ANYEXT", 0, 8, A{Element});
    auto Insert = Op("G_INSERT_VECTOR_ELT", Factor, 8, A{Wide, Byte, Index});
    auto Ones = Op("G_SPLAT_VECTOR", Factor, 8, A{Lit(8, 1)});
    auto Low = Op("G_AND", Factor, 8, A{Insert, Ones});
    auto Zero = Op("G_SPLAT_VECTOR", Factor, 8, A{Lit(8, 0)});
    if (Matches(Op("G_ICMP:ne", Factor, 1, A{Low, Zero})))
      return "@Legalizer.insertMask";
  }
  if (Width != 64 || XLEN != 32)
    unsupportedRewrite("invalid scalable insert lowering");

  unsigned Words = 2 * Factor;
  auto Lo = appendScalar(Raw, "G_UNMERGE_VALUES", A{32, 32}, A{Element});
  V Hi = Lo;
  (*Hi.getAsArray())[2] = 1;
  auto Bits = Op("G_BITCAST", Words, 32, A{Vec});
  auto Two = Lit(32, 2);
  bool Zero = Index == Lit(32, 0);
  for (bool Active : {false, true}) {
    auto Mask = [&](unsigned N, V Length) {
      return Active ? Op("G_VMSET_VL", N, 1, A{Length})
                    : Op("G_SPLAT_VECTOR", N, 1, A{Lit(1, 1)});
    };
    auto Both = Mask(Words, Two);
    auto Tail = Op("G_IMPLICIT_DEF", Words, 32, {});
    auto Down = [&](V Input, V Word) {
      return Op("G_VSLIDE1DOWN_VL", Words, 32,
                A{Active && !Zero ? Tail : Input, Input, Word, Both, Two});
    };
    auto Tmp = Op("G_BITCAST", Factor, 64, A{Down(Down(Bits, Lo), Hi)});
    if (Zero && Matches(Tmp))
      return "Legalizer.slideZero";
    auto VL = Op("G_ADD", 0, 32, A{Index, Lit(32, 1)});
    if (Active && !Variable) {
      APInt Idx(32, *arr(Index)[2].getAsString(), 16);
      VL = Lit(32, (Idx + 1).getZExtValue());
    }
    auto Up = Op("G_VSLIDEUP_VL", Factor, 64,
                 A{Vec, Tmp, Index, Mask(Factor, VL), VL});
    if (Matches(Up))
      return "@Legalizer.slideRV32";
  }
  unsupportedRewrite("invalid RV32 insert lowering");
}

std::string closedRewriteTerm(const O &Dag) {
  if (Dag.getString("model") == "scalableInsert")
    return insertTerm(Dag);
  if (Dag.getString("model") == "readFirstUniform")
    return uniformLaneTerm(Dag);
  if (Dag.getString("model") == "packedMask")
    return packedMaskTerm(Dag);
  if (Dag.getString("model") == "roundToOdd32" ||
      Dag.getString("model") == "roundToOdd64")
    return integerBFloatTerm(Dag);
  if (Dag.getString("model") == "aarch64Binary" ||
      Dag.getString("model") == "quietPayload")
    return binaryBFloatTerm(Dag);
  if (Dag.getString("model") == "packThree" ||
      Dag.getString("model") == "packFive")
    return halfPackTerm(Dag);
  if (Dag.getString("model") == "neonTransfer")
    return transferTerm(Dag);
  if (Dag.get("fixedDivision"))
    return fixedDivisionTerm(Dag);
  if (Dag.get("mir"))
    return policyTerm(Dag);
  return rotateTerm(Dag);
}
} // namespace mir
