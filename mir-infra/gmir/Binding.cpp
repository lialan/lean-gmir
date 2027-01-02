#include "AccessRows.h"
#include "FloatFlow.h"
#include "Licence.h"
#include "Preserved.h"
#include "Projection.h"
#include "ScalarEffects.h"
#include "ScalarProjection.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/CodeGen/MachineOperand.h"
#include "llvm/IR/DataLayout.h"
#include "llvm/IR/InstrTypes.h"
#include "llvm/IR/IntrinsicsAMDGPU.h"
#include "llvm/Support/MathExtras.h"
#include "llvm/TargetParser/Triple.h"
#include <array>
#include <optional>
#include <set>
namespace mir {
// LLT is printed by LLVM in the capture. Preserve the view in both the
// entry and exit contract so a vector can never alias an independent scalar.
IntegerShape integerShape(StringRef Type, unsigned MaxWidth) {
  IntegerShape Shape;
  if (Type.consume_front("<")) {
    auto [Lanes, Element] = Type.split(" x ");
    if (!Element.consume_back(">") || Lanes.getAsInteger(10, Shape.Count) ||
        Shape.Count < 2 || Shape.Count > 64)
      return {};
    Type = Element;
  }
  // Floating sign operations and bitcasts use the raw lane bits. No
  // assumption about the exponent or significand format is required.
  if (Type == "bf16" || Type == "f16")
    return {Shape.Count, 16};
  if (Type == "f32" || Type == "f64")
    return {Shape.Count, Type == "f32" ? 32u : 64u};
  if (!(Type.consume_front("s") || Type.consume_front("i")) ||
      Type.getAsInteger(10, Shape.Width) || Shape.Width > MaxWidth)
    return {};
  return Shape;
}
std::string IntegerShape::location(StringRef Reg, unsigned Lane) const {
  if (Count == 1)
    return Reg.str();
  return Reg.str() + "[" + std::to_string(Lane) + ":" + std::to_string(Count) +
         "xi" + std::to_string(Width) + "]";
}

// Both callers supply lanes in little-endian order. A poison lane affects
// only the result lanes whose bits overlap it.
A regroupLanes(A &Nodes, const A &Source, unsigned InputWidth,
               unsigned OutputWidth) {
  if (InputWidth == OutputWidth)
    return Source;
  A Lanes;
  if (InputWidth < OutputWidth) {
    unsigned Parts = OutputWidth / InputWidth;
    for (unsigned K = 0; K < Source.size(); K += Parts) {
      A Args;
      for (unsigned J = 0; J < Parts; ++J)
        Args.push_back(Source[K + J]);
      Lanes.push_back(
          appendScalar(Nodes, "G_MERGE_VALUES", A{OutputWidth}, Args));
    }
  } else {
    unsigned Parts = InputWidth / OutputWidth;
    for (const auto &Lane : Source) {
      A Widths;
      for (unsigned J = 0; J < Parts; ++J) {
        Widths.push_back(OutputWidth);
        Lanes.push_back(A{"n", Nodes.size(), J});
      }
      Nodes.push_back(A{"G_UNMERGE_VALUES", std::move(Widths), A{Lane}});
    }
  }
  return Lanes;
}

unsigned pointerWidth(StringRef Type, StringRef Layout) {
  unsigned AS;
  if (!Type.consume_front("p") || Type.getAsInteger(10, AS))
    return 0;
  auto DL = DataLayout::parse(Layout);
  if (!DL) {
    consumeError(DL.takeError());
    return 0;
  }
  return DL->isNonIntegralAddressSpace(AS) ? 0 : DL->getPointerSizeInBits(AS);
}

static std::string normalizeMIR(StringRef Text) {
  std::string Result;
  while (!Text.empty()) {
    auto [Line, Rest] = Text.split('\n');
    if (!Line.starts_with("legalized:")) {
      Result += Line.str();
      Result += '\n';
    }
    Text = Rest;
  }
  return Result;
}

// Facts establish the operand identities. Also require byte identity of the
// surrounding serialized MIR, including state outside the snapshot schema.
static bool sameBranchContext(StringRef Old, StringRef New, StringRef Predicate,
                              StringRef Inverse, unsigned Taken,
                              unsigned Other) {
  auto Change = [&](StringRef From, StringRef To) {
    while (!Old.empty() && !New.empty()) {
      auto [L, Left] = Old.split('\n');
      auto [R, Right] = New.split('\n');
      Old = Left;
      New = Right;
      if (L == R)
        continue;
      return L.contains(From) && R.contains(To) &&
             L.rsplit(From) == R.rsplit(To);
    }
    return false;
  };
  auto A = "%bb." + std::to_string(Taken);
  auto B = "%bb." + std::to_string(Other);
  return Change(("intpred(" + Predicate + ")").str(),
                ("intpred(" + Inverse + ")").str()) &&
         Change(A, B) && Change(B, A) && Old == New;
}

static unsigned scalarWidth(const Graph &G, const V &Reg, bool Def) {
  const auto &Op = obj(Reg);
  if (!Op.get("vreg") || flag(Op, "def") != Def ||
      flag(Op, "readsReg") == Def || flag(Op, "undef") ||
      flag(Op, "implicit") || flag(Op, "internal") ||
      flag(Op, "earlyClobber") || flag(Op, "debug") || num(Op, "sub") ||
      Op.get("tiedTo"))
    return 0;
  const auto &Attrs = arr(G.RegisterAttrs.at(num(Op, "vreg")));
  auto Type = Attrs[0].getAsString().value_or("");
  return (Type.starts_with("i") || Type.starts_with("s")) &&
                 Attrs[1] == nullptr && Attrs[2] == nullptr
             ? integerShape(Type, 128).Width
             : 0;
}

// A private comparison and its two explicit jumps form a single dispatch.
// The rest of the program can observe the destination of every lane, but
// cannot read the inverted bit. In particular, do not equate convergent
// operations on opposite sides of a branch.
static std::optional<O> bindBranch(const Pair &P, const Graph &Old,
                                   const Graph &New) {
  if (!flag(Old.facts, "ssa") || Old.nodes.size() != New.nodes.size() ||
      field(obj(P.old), "module") != field(obj(P.now), "module"))
    return {};
  unsigned I = 0;
  while (I < Old.nodes.size() && Old.mi(I) == New.mi(I))
    ++I;
  if (I + 2 >= Old.nodes.size() || Old.nodes[I].op != "G_ICMP" ||
      Old.nodes[I + 1].op != "G_BRCOND" || Old.nodes[I + 2].op != "G_BR")
    return {};
  unsigned Block = Old.nodes[I].bb;
  if (I + 3 < Old.nodes.size() && Old.nodes[I + 3].bb == Block)
    return {};
  for (unsigned J = I; J <= I + 2; ++J) {
    const auto &MI = Old.mi(J);
    if (Old.nodes[J].bb != Block || num(MI, "flags") || num(MI, "mmoCount") ||
        flag(MI, "bundlePred") || flag(MI, "bundleSucc"))
      return {};
  }
  const auto &Cmp = array(Old.mi(I), "operands");
  const auto &Cond = array(Old.mi(I + 1), "operands");
  const auto &Jump = array(Old.mi(I + 2), "operands");
  if (Cmp.size() != 4 || Cond.size() != 2 || Jump.size() != 1 ||
      !obj(Cmp[1]).getString("integerPredicate") ||
      num(obj(Cmp[1]), "targetFlags") || !obj(Cond[1]).getInteger("block") ||
      !obj(Jump[0]).getInteger("block") || num(obj(Cond[1]), "targetFlags") ||
      num(obj(Jump[0]), "targetFlags"))
    return {};
  auto Width = [&](const V &Reg, bool Def = false) {
    return scalarWidth(Old, Reg, Def);
  };
  unsigned Bits = Width(Cmp[2]);
  if (!Bits || Bits != Width(Cmp[3]) || Width(Cmp[0], true) != 1 ||
      Width(Cond[0]) != 1 ||
      field(obj(Cmp[0]), "vreg") != field(obj(Cond[0]), "vreg"))
    return {};
  for (const auto &Reg : array(Old.facts, "vregs"))
    if (field(obj(Reg), "vreg") == field(obj(Cmp[0]), "vreg") &&
        array(obj(Reg), "usesNoDbg").size() != 1)
      return {};

  unsigned Taken = num(obj(Cond[1]), "block"),
           Other = num(obj(Jump[0]), "block");
  const auto &Blocks = array(Old.facts, "blocks");
  auto BB = llvm::find_if(
      Blocks, [&](const V &B) { return num(obj(B), "bb") == Block; });
  if (BB == Blocks.end() || flag(obj(*BB), "eh"))
    return {};
  const auto &Succ = array(obj(*BB), "succ");
  if (Taken == Other || Succ.size() != 2 || !is_contained(Succ, V(Taken)) ||
      !is_contained(Succ, V(Other)))
    return {};
  auto Pred = static_cast<CmpInst::Predicate>(num(obj(Cmp[1]), "predicate"));
  if (!CmpInst::isIntPredicate(Pred))
    return {};
  auto Inverse = CmpInst::getInversePredicate(Pred);
  auto Name = CmpInst::getPredicateName(Pred);
  auto Flip = CmpInst::getPredicateName(Inverse);
  O Expected = Old.facts;
  auto Operand = [&](unsigned J, unsigned K) -> O & {
    auto &MI = *(*Expected.getArray("mi"))[J].getAsObject();
    return *(*MI.getArray("operands"))[K].getAsObject();
  };
  Operand(I, 1)["predicate"] = unsigned(Inverse);
  Operand(I, 1)["integerPredicate"] = Flip;
  Operand(I + 1, 1)["block"] = Other;
  Operand(I + 2, 0)["block"] = Taken;
  if (Expected != New.facts ||
      !sameBranchContext(str(obj(P.old), "mir"), str(obj(P.now), "mir"), Name,
                         Flip, Taken, Other))
    return {};
  return O{{"kind", "Branch"},
           {"mi", I},
           {"block", Block},
           {"width", Bits},
           {"old", A{Name, Taken, Other}},
           {"new", A{Flip, Other, Taken}},
           {"context", sha(bytes(P.old))}};
}

// When stack effects block composition, check the scalar value at a
// matched consumer of a newly inserted freeze. The input may be poison.
// The observation ends at the index or byte offset. Object bounds are
// checked separately and do not establish memory equivalence.
static std::optional<O> bindFrozenValue(const Pair &P, const O &Analysis) {
  Graph Old(P.old), New(P.now);
  Context Matched;
  for (const auto &Match : array(Analysis, "context"))
    Matched.emplace(integer(arr(Match)[0]), integer(arr(Match)[1]));
  // A changed bound can move the consumer out of the common context.
  // Pair its results at a shared use without assuming the two bounds agree.
  Context Candidates = Matched;
  for (const auto &Port : array(Analysis, "ports"))
    if (obj(Port).getArray("consumers"))
      Candidates.emplace(integer(array(obj(Port), "old")[0]),
                         integer(array(obj(Port), "new")[0]));
  for (auto [I, J] : Candidates) {
    const auto &L = Old.nodes[I], &R = New.nodes[J];
    if ((L.op != "G_AND" && L.op != "G_UMIN") || R.op != L.op ||
        L.inputs.size() != 2 || R.inputs.size() != 2 ||
        Old.nodes[L.inputs[0].def].op == "G_FREEZE")
      continue;
    unsigned F = R.inputs[0].def;
    const auto &Freeze = New.nodes[F];
    if (Freeze.op != "G_FREEZE" || Freeze.inputs.size() != 1 ||
        !Matched.count(L.inputs[0].def) ||
        Matched.at(L.inputs[0].def) != Freeze.inputs[0].def ||
        Freeze.inputs[0].slot != L.inputs[0].slot)
      continue;
    unsigned W = scalarWidth(New, array(New.mi(F), "operands")[0], true);
    if (W != 32 && W != 64)
      continue;
    auto Valid = [&](const Graph &G, unsigned K, unsigned Count) {
      const auto &MI = G.mi(K);
      const auto &Ops = array(MI, "operands");
      if (G.nodes[K].event || num(MI, "flags") || flag(MI, "bundlePred") ||
          flag(MI, "bundleSucc") || flag(MI, "debug") || num(MI, "mmoCount") ||
          Ops.size() != Count)
        return false;
      for (unsigned N = 0; N < Count; ++N) {
        if (N == 1 && G.nodes[K].op == "G_CONSTANT") {
          auto Bits = obj(Ops[N]).getString("bits");
          if (!Bits || Bits->size() > W / 4 || num(obj(Ops[N]), "width") != W ||
              num(obj(Ops[N]), "targetFlags"))
            return false;
        } else if (scalarWidth(G, Ops[N], N == 0) != W) {
          return false;
        }
      }
      return true;
    };
    unsigned AIdx = L.inputs[1].def, BIdx = R.inputs[1].def;
    if (Old.nodes[AIdx].op != "G_CONSTANT" ||
        New.nodes[BIdx].op != "G_CONSTANT" || !Valid(Old, I, 3) ||
        !Valid(New, J, 3) || !Valid(New, F, 2) || !Valid(Old, AIdx, 2) ||
        !Valid(New, BIdx, 2))
      continue;
    auto Constant = [](const Graph &G, unsigned K) {
      return str(obj(array(G.mi(K), "operands")[1]), "bits");
    };
    struct Offset {
      unsigned Mul, Scale;
      O Bounds;
    };
    // Trace the address operand, not a nearby multiplication. The unsigned
    // bound holds for both a bit mask and an unsigned minimum. Require the
    // entire access to fit even at that bound, without wrapping the offset.
    auto FindOffset = [&](const Graph &G, unsigned Index,
                          unsigned Limit) -> std::optional<Offset> {
      for (unsigned K = 0; K < G.nodes.size(); ++K) {
        const auto &Access = G.nodes[K];
        if (Access.op != "G_LOAD" && Access.op != "G_STORE")
          continue;
        const auto &Memory = array(G.mi(K), "memory");
        if (Memory.size() != 1 || Access.inputs.empty() ||
            Access.inputs.back().operand != 1)
          continue;
        const auto &Ptr = G.nodes[Access.inputs.back().def];
        if (Ptr.op != "G_PTR_ADD" || Ptr.inputs.size() != 2)
          continue;
        unsigned Base = Ptr.inputs[0].def, Mul = Ptr.inputs[1].def;
        const auto &Product = G.nodes[Mul];
        if (G.nodes[Base].op != "G_FRAME_INDEX" ||
            array(G.mi(Base), "operands").size() != 2 ||
            Product.op != "G_MUL" || Product.inputs.size() != 2 ||
            Product.inputs[0].def != Index || !Valid(G, Mul, 3))
          continue;
        unsigned Scale = Product.inputs[1].def;
        if (G.nodes[Scale].op != "G_CONSTANT" || !Valid(G, Scale, 2))
          continue;
        auto Size =
            obj(array(G.mi(Base), "operands")[1]).getInteger("frameBytes");
        const auto &Mem = obj(Memory.front());
        uint64_t Bytes, Stride, Max;
        if (!Size || *Size <= 0 || !flag(Mem, "precise") ||
            flag(Mem, "scalable") ||
            StringRef(str(Mem, "bytes")).getAsInteger(10, Bytes) || !Bytes ||
            Bytes > uint64_t(*Size) ||
            StringRef(Constant(G, Scale)).getAsInteger(16, Stride) || !Stride ||
            StringRef(Constant(G, Limit)).getAsInteger(16, Max) ||
            Max > (uint64_t(*Size) - Bytes) / Stride ||
            Max > ((uint64_t(1) << (W - 1)) - 1) / Stride)
          continue;
        return Offset{Mul, Scale,
                      O{{"operation", Access.op},
                        {"frameBytes", *Size},
                        {"accessBytes", Bytes},
                        {"maxOffset", Max * Stride}}};
      }
      return {};
    };
    auto Before = FindOffset(Old, I, AIdx);
    auto AfterOffset = FindOffset(New, J, BIdx);
    bool Scaled = Before && AfterOffset;
    A Nodes, Roots, Streams;
    constexpr unsigned Input = 1 << 20;
    for (bool After : {false, true}) {
      const auto &G = After ? New : Old;
      A Code;
      if (After)
        Code.push_back(A{F, W, 0, "G_FREEZE", A{V(A{"read", W, Input})}});
      V Root = A{"in", 0, W};
      auto Apply = [&](unsigned K, unsigned C, unsigned Src, unsigned Dst) {
        auto Bits = Constant(G, C);
        auto Op = G.nodes[K].op;
        Code.push_back(A{C, W, 1, "G_CONSTANT", A{V(A{"lit", W, Bits})}});
        Code.push_back(
            A{K, W, Dst, Op, A{V(A{"read", W, Src}), V(A{"read", W, 1})}});
        Root = appendScalar(
            Nodes, Op, A{W},
            A{Root,
              V(A{"lit", W, std::string(W / 4 - Bits.size(), '0') + Bits})});
      };
      Apply(After ? J : I, After ? BIdx : AIdx, After ? 0u : Input,
            Scaled ? 2u : Input);
      if (Scaled) {
        const auto &Off = After ? *AfterOffset : *Before;
        Apply(Off.Mul, Off.Scale, 2, Input);
      }
      Streams.push_back(O{{"insts", std::move(Code)},
                          {"location", Input},
                          {"width", W},
                          {"terminal", "value"}});
      Roots.push_back(std::move(Root));
    }
    A Observations{L.op, W};
    if (Scaled)
      Observations = A{"G_MUL", W, std::move(Before->Bounds),
                       std::move(AfterOffset->Bounds)};
    return O{{"kind", "ValueSlice"},
             {"fixChoices", "freeze"},
             {"entry", A{L.inputs[0].def, Freeze.inputs[0].def}},
             {"returns", Scaled ? A{Before->Mul, AfterOffset->Mul} : A{I, J}},
             {"observations", std::move(Observations)},
             {"widths", A{W}},
             {"effects", std::move(Streams)},
             {"dag", Canonical{Nodes}.dag(A{W}, A{V(std::move(Roots))})}};
  }
  return {};
}

// The operations that a program with floating-point choices can have.
static bool isFloatOperation(const O &Facts, const Node &N, bool ReadFP,
                             bool Selection, bool AArch64) {
  if (AArch64 && (N.op == "RET_ReallyLR" || N.op == InterfaceExit))
    return true;
  if (AArch64 && !fpExtreme(N.op).empty())
    return !StringRef(N.op).ends_with("_IEEE");
  if (Selection && (isFPSelection(N.op) || isIntegerMedian(N.op)))
    return true;
  if (!fpExtreme(N.op).empty())
    return Facts.getObject("amdgpu") && flag(object(Facts, "amdgpu"), "ieee");
  if (ReadFP && N.op == "G_LOAD")
    return true;
  return isDivision(N.op) || N.op == "COPY" || N.op == "G_FCONSTANT" ||
         N.op == "G_CONSTANT" || N.op == "G_BITCAST" || N.op == "G_TRUNC" ||
         N.op == "G_ZEXT" || N.op == "G_ANYEXT" || N.op == "G_XOR" ||
         N.op == "G_AND" || N.op == "G_FMA" || N.op == "G_FMAD" ||
         N.op == DivFmas || N.op == "G_FNEG" || N.op == "G_FABS" ||
         N.op == "G_FPEXT" || N.op == "G_FPTRUNC" ||
         N.op == "G_FCANONICALIZE" || N.op == "G_FSQRT" ||
         !fpRounding(N.op).empty() || isIntToFP(N.op) ||
         !fpArithmetic(N.op).empty() || isFPToInt(N.op) || N.op == "G_SELECT" ||
         N.op == "G_SEXT" || N.op == "G_SEXT_INREG" || N.op == "G_LSHR" ||
         N.op == "G_SHL" || N.op == "G_OR" || N.op == "G_ADD" ||
         N.op == "G_SUB" || N.op == "G_SMIN" || N.op == "G_SMAX" ||
         N.op == "G_MERGE_VALUES" || N.op == "G_UNMERGE_VALUES" ||
         N.op == "G_BUILD_VECTOR" || N.op == "G_BUILD_VECTOR_TRUNC" ||
         N.op == "G_CONCAT_VECTORS" || N.op == "S_ENDPGM" ||
         N.op == "SI_RETURN" || N.op == "SI_RETURN_TO_EPILOG" ||
         N.op == "G_EXTRACT_VECTOR_ELT" || N.op == "G_IS_FPCLASS" ||
         N.op == "G_FCMP" || N.op == "G_ICMP" || N.op == "S_NOP" ||
         N.op == "G_IMPLICIT_DEF" || N.op == "IMPLICIT_DEF" ||
         N.op == "G_FREEZE" || isOpaqueFunction(N.op) || isOpaqueEvent(N.op) ||
         convertedByte(N.op);
}

// The other operations of a lowered integer conversion or division. Each
// integer operation has the same term as in a function without floating-point
// operations.
static bool isConversionStep(const Graph &G, const Node &N) {
  if (N.op != "G_FLDEXP")
    return N.op == "G_UMIN" || N.op == "G_MUL" || N.op == "G_UMULH" ||
           N.op == "G_ASHR" || N.op == "G_FSHL" || N.op == "G_FSHR" ||
           N.op == "G_ROTL" || N.op == "G_ROTR" || N.op == "G_UADDO" ||
           N.op == "G_USUBO" || N.op == "G_UADDE" || N.op == "G_USUBE" ||
           isScan(N.op) || isReciprocal(N.op) || isWideMad(N.op) ||
           (N.op == "G_INTRINSIC" &&
            scalarOp(G.mi(&N - G.nodes.data())) == SignScan);
  // The term keeps the payload of a NaN, and LLVM permits other payloads. The
  // result of an integer conversion is not a NaN.
  return !num(G.mi(&N - G.nodes.data()), "flags") &&
         llvm::any_of(N.inputs, [&](const Read &R) {
           return R.operand == 1 && isIntToFP(G.nodes[R.def].op);
         });
}

// The part has the form of a function with a virtual interface, so it gets the
// checks and the lowering of such a function.
std::string lowerFloatPart(const V &Side, O &Program,
                           std::map<std::string, unsigned> &Ports,
                           std::optional<unsigned> &At) {
  Graph G(Side);
  for (auto [I, N] : llvm::enumerate(G.nodes)) {
    // A division can trap, and Lean does not move a trap (singleDefs).
    // Lowering::classify checks the mode that a minimum or maximum needs.
    if (N.op == "G_PTR_ADD" || N.op == "G_MUL" || N.op == "G_ASHR" ||
        N.op == "G_INTTOPTR" || N.op == "G_PTRTOINT" ||
        !fpExtreme(N.op).empty() || isIntegerFlowOperation(N.op))
      continue;
    if (isDivision(N.op) || !isFloatOperation(G.facts, N, /*ReadFP=*/false,
                                              /*Selection=*/false,
                                              /*AArch64=*/true)) {
      At = I;
      return "unsupported " + N.op;
    }
  }
  Scalar S;
  S.FPProgram = true;
  S.ReturnOp = InterfaceExit;
  S.choice = S.FixChoices = llvm::any_of(G.nodes, [](const Node &N) {
    return N.op == "G_IMPLICIT_DEF" || N.op == "G_FREEZE" || N.op == "G_ANYEXT";
  });
  A Results;
  std::string Names;
  if (!S.project(G, /*old=*/true, Results, Names)) {
    At = S.CurrentMI;
    return S.error;
  }
  Program = O(obj(program(G, S.ports, Names, false, false, /*FP=*/true)));
  Ports = std::move(S.ports);
  return {};
}

// Follow the final register write through an extension and any bitcasts.
// Legalization can remove both bitcasts around an i16 sign mask.
static const Node *extendedResult(const Graph &G, const Node &Last) {
  if (Last.op != "COPY" || !Last.defs.empty())
    return nullptr;
  const Node *N = &Last;
  do {
    if (N->inputs.size() != 1 ||
        N->inputs[0].def >= unsigned(N - G.nodes.data()))
      return nullptr;
    const auto *Input = &G.nodes[N->inputs[0].def];
    if (N == &Last && Input->op != "G_ANYEXT")
      return nullptr;
    N = Input;
  } while (N->op == "G_ANYEXT" || N->op == "G_BITCAST");
  return N;
}

// \p Flow is true if the function has a form that bindFloatFlow can have.
static V bindModel(const Pair &P, const O &Analysis, O &Location,
                   StringRef Profile, bool ComposeRegions, bool &Flow,
                   bool PairSites = false) {
  auto &a = obj(P.old), &b = obj(P.now);
  auto &f = object(a, "facts"), &h = object(b, "facts");
  const auto *Interface = f.getObject("interface");
  auto gap = [](StringRef why) -> V {
    return O{{"kind", "UNSUPPORTED"}, {"reason", why.str()}};
  };
  for (auto k : {"cpu", "features", "layout", "triple", "ssa"})
    if (field(f, k) != field(h, k))
      return gap("target or SSA transition");
  auto Selected = [](const O &Facts) {
    return StringRef(str(Facts, "properties")).contains(", Selected");
  };
  bool FromMachine = Selected(f), ToMachine = Selected(h);
  StringRef Expected =
      ToMachine ? (FromMachine ? "machine" : "gmir-to-machine") : "gmir-v1";
  if ((FromMachine && !ToMachine) || (Profile != "auto" && Profile != Expected))
    return gap("incompatible semantic profile for machine stages");
  O l = f, r = h;
  l.erase("properties");
  r.erase("properties");
  auto HasPhi = [](const V &MI) { return flag(obj(MI), "phi"); };
  bool NoPhis = llvm::none_of(array(f, "mi"), HasPhi) &&
                llvm::none_of(array(h, "mi"), HasPhi);
  auto PropertiesOf = [&](const O &Facts) {
    auto Properties = str(Facts, "properties");
    auto Legalized = Properties.find(", Legalized");
    if (Legalized != std::string::npos)
      Properties.erase(Legalized, StringRef(", Legalized").size());
    // Legalizer clears NoPHIs even when it inserts no PHI. Check the
    // actual instructions before disregarding that bookkeeping change.
    auto NoPHIs = Properties.find(", NoPHIs");
    if (NoPHIs != std::string::npos && NoPhis)
      Properties.erase(NoPHIs, StringRef(", NoPHIs").size());
    return Properties;
  };
  // A NoPHIs transition is compatible with the model above, but still
  // changes the captured MIR. Keep its function proof obligation.
  if (!Interface && !ToMachine && l == r &&
      PropertiesOf(f) == PropertiesOf(h) &&
      normalizeMIR(str(a, "mir")) == normalizeMIR(str(b, "mir")) &&
      field(a, "module") == field(b, "module"))
    return O{{"kind", "NO_GMIR_CHANGE"}};
  auto Target = str(f, "triple"), CPU = str(f, "cpu");
  // LLVM reads the names amdgcn and amdgpu*, also without a vendor and an
  // operating system. No profile assumes an operating system: the capture has
  // each fact that depends on it (AMDGPUFacts.h).
  bool IsAMDGCN = Triple(Target).isAMDGCN();
  bool gpu = IsAMDGCN && StringRef(CPU).starts_with("gfx");
  bool wave32 = gpu && CPU == "gfx1250" &&
                StringRef(str(f, "features")).contains("+wavefrontsize32");
  auto Arch = StringRef(Target).split('-').first;
  unsigned XLen = Arch == "riscv64" ? 64 : Arch == "riscv32" ? 32 : 0;
  bool AArch64 = Arch.starts_with("aarch64") || Arch == "arm64";
  bool BankSelection =
      gpu && !ToMachine &&
      StringRef(str(f, "properties")).contains(", Legalized") &&
      StringRef(str(h, "properties")).contains(", Legalized") &&
      PropertiesOf(h) == PropertiesOf(f) + ", RegBankSelected" &&
      array(f, "blocks").size() == 1 && array(h, "blocks").size() == 1;
  if (IsAMDGCN && !gpu)
    return gap("the CPU \"" + CPU + "\" of the target triple " + Target +
               " is not a gfx processor");
  if (!gpu && (!XLen || ToMachine) && !AArch64)
    return gap("no semantic profile for the target triple " + Target +
               (XLen ? " after instruction selection" : ""));
  // "RegBankSelected" says which pass ran. On AArch64 it does not change the
  // meaning of an instruction, and project() checks each bank. The claim has
  // all instructions of both sides, so it also has the changes of the pass.
  bool AArch64Banks = AArch64 && !ToMachine &&
                      StringRef(str(f, "properties")).contains(", Legalized") &&
                      StringRef(str(h, "properties")).contains(", Legalized") &&
                      PropertiesOf(h) == PropertiesOf(f) + ", RegBankSelected";
  if (!ToMachine && !BankSelection && !AArch64Banks &&
      PropertiesOf(f) != PropertiesOf(h))
    return gap("the two sides have different machine function properties");
  if (!ToMachine && flag(f, "ssa") && f.getObject("frame") &&
      h.getObject("frame") && num(object(f, "frame"), "objects") &&
      num(object(h, "frame"), "objects") &&
      !StringRef(str(f, "properties")).contains("FailedISel") &&
      !StringRef(str(h, "properties")).contains("FailedISel"))
    if (auto Slice = bindFrozenValue(P, Analysis))
      return std::move(*Slice);
  for (auto *facts : {&f, &h}) {
    auto *frame = facts->getObject("frame");
    if (!frame || num(*frame, "objects") || str(*frame, "stackSize") != "0" ||
        StringRef(str(*facts, "properties")).contains("FailedISel"))
      return gap("missing or nonempty frame");
    for (auto role : {"variable", "calls", "tail", "opaqueSP", "stackMap",
                      "patchPoint", "frameAddress", "returnAddress", "winCFI"})
      if (flag(*frame, role))
        return gap("unsupported frame state");
  }
  if (ToMachine && !FromMachine && (Arch == "aarch64" || Arch == "arm64")) {
    if (auto Selection = bindRegisterBytes(f, h, false))
      return std::move(*Selection);
    if (auto Conditions = bindConditions(f, h)) {
      if (flag(*Conditions, "comparesFP"))
        for (auto *Side : {&a, &b})
          if (fpEnvironment(*Side, str(P.identity, "fn")) != V("ieee-preserve"))
            return gap("unsupported scalar condition environment");
      return std::move(*Conditions);
    }
    return gap("unsupported AArch64 selection or physical register boundary");
  }
  if (ToMachine)
    return bindSelected(f, h, !FromMachine, Location);
  if (Arch == "aarch64" || Arch == "arm64")
    if (auto Store = bindInterleave(f, h, false))
      return std::move(*Store);
  Graph old(P.old), now(P.now);
  auto Locate = [&](const Graph &G, unsigned I) {
    Location["side"] = &G == &old ? "old" : "new";
    Location["mi"] = I;
    Location["block"] = "bb." + std::to_string(G.nodes[I].bb);
    Location["opcode"] = G.nodes[I].op;
    Location["instruction"] = O(G.mi(I));
  };
  if (AArch64) {
    auto IsCompare = [](const Node &N) {
      return N.op == "G_FCMP" || neonFPredicate(N.op);
    };
    StringRef Environment = "ieee-preserve";
    if (Interface)
      Environment = InterfaceEnvironment;
    if (Interface || llvm::any_of(old.nodes, IsCompare) ||
        llvm::any_of(now.nodes, IsCompare))
      for (const auto *Side : {&a, &b})
        if (fpEnvironment(*Side, str(P.identity, "fn")) != V(Environment))
          return gap("unsupported floating-point environment");
  }
  if (gpu && !Interface &&
      (needsFloatFlow(old) || needsFloatFlow(now) ||
       (isIntegerFlow(old) && isIntegerFlow(now))))
    Flow = llvm::all_of(ArrayRef<const O *>{&a, &b}, [&](const O *Side) {
      return fpEnvironment(*Side, str(P.identity, "fn")) == V("ieee-preserve");
    });
  if (wave32 && array(f, "blocks").size() > 1) {
    bool FP = false;
    for (const auto *G : {&old, &now})
      for (const auto &N : G->nodes)
        FP |= N.op == "G_FPEXT" || N.op == "G_FPTRUNC" || N.op == "G_FCMP";
    if (FP)
      for (const auto *Side : {&a, &b}) {
        const auto &Facts = object(*Side, "facts");
        if (!preservesIEEE(Facts, 16) || !preservesIEEE(Facts, 32) ||
            fpEnvironment(*Side, str(P.identity, "fn")) != V("ieee-preserve"))
          return gap("unsupported floating-point environment");
      }
    auto Binding = controlBinding(old, now, Analysis, FP);
    if (auto *Control = Binding.getAsObject()) {
      if (!FP)
        (*Control)["regions"] = controlRegions(old, now, Analysis);
      return Binding;
    }
  }
  if (array(f, "blocks").size() > 1) {
    if (array(Analysis, "gaps").empty())
      if (auto Branch = bindBranch(P, old, now))
        return std::move(*Branch);
    if (wave32)
      return gap("unsupported control or effect");
  }
  Scalar s;
  ScalarEffects Effects{gpu, AArch64, wave32, BankSelection, XLen};
  if (auto Result = Effects.select(s, old, now, P))
    return std::move(*Result);
  const auto &OldLast = old.nodes[Effects.OldEnd - 1];
  const auto &NewLast = now.nodes[Effects.NewEnd - 1];
  if (s.Wave && Effects.AnyExt) {
    auto Extensions = [](const Graph &G) {
      return llvm::count_if(G.nodes,
                            [](const Node &N) { return N.op == "G_ANYEXT"; });
    };
    // Keep the common-tail cut for matching single-site choices. When
    // only the target extends, plan every target site against the
    // deterministic source.
    unsigned Before = Extensions(old), After = Extensions(now);
    // Bank legalization may replace an extension with a merge whose
    // high word is an independent target pick. Quantify that word too.
    auto HasSite = [](const Graph &G, StringRef Opcode) {
      return llvm::any_of(G.nodes,
                          [&](const Node &N) { return N.op == Opcode; });
    };
    bool TargetPick = Before && HasSite(now, "G_IMPLICIT_DEF") &&
                      !HasSite(old, "G_IMPLICIT_DEF") &&
                      !HasSite(old, "G_FREEZE") && !HasSite(now, "G_FREEZE");
    s.FixChoices = s.PairedChoices =
        TargetPick ||
        (Effects.WaveExtensions && After && (Before != 1 || After != 1));
  }
  bool CanPairSites = false;
  if (s.choice && !s.Wave) {
    auto IsSite = [](const auto &N) {
      return N.op == "G_ANYEXT" || N.op == "G_IMPLICIT_DEF";
    };
    auto Src = llvm::find_if(old.nodes, IsSite);
    auto Dst = llvm::find_if(now.nodes, IsSite);
    bool Before = Src != old.nodes.end(), After = Dst != now.nodes.end();
    bool Vector = llvm::any_of(array(f, "vregs"), [](const V &Reg) {
      return obj(Reg).getString("llt").value_or("").starts_with("<");
    });
    // Keep the scalar single-site cut for matching tails. When a returned
    // extension moves across the computation, plan its low bits instead.
    bool Moved = Before && After && Src->op == "G_ANYEXT" &&
                 old.nodes.end() - Src != now.nodes.end() - Dst;
    // A widened implicit definition can supply a narrower source pick.
    // Require one target coin and check its width again after projection.
    if (!Vector && Effects.AnyExt && Before && After &&
        Src->op == "G_IMPLICIT_DEF" && Dst->op == "G_IMPLICIT_DEF" &&
        llvm::count_if(now.nodes, IsSite) == 1) {
      const auto &Args = array(now.mi(Dst - now.nodes.begin()), "operands");
      if (Args.size() == 1)
        for (const auto &Reg : array(h, "vregs"))
          if (obj(Args[0]).getInteger("vreg") == obj(Reg).getInteger("vreg"))
            s.WidePick =
                integerShape(obj(Reg).getString("llt").value_or("")).Width;
    }
    s.PairedChoices =
        (Vector || Effects.Frexp || Moved || s.WidePick || PairSites) &&
        Before && After;
    s.FixChoices = Before != After || s.PairedChoices;
    auto IsFreeze = [](const Node &N) { return N.op == "G_FREEZE"; };
    unsigned OldFreezes = llvm::count_if(old.nodes, IsFreeze);
    unsigned NewFreezes = llvm::count_if(now.nodes, IsFreeze);
    bool NewFreeze = NewFreezes != 0;
    bool Picks = Before && After && !OldFreezes && !NewFreeze;
    bool Freezes =
        OldFreezes && NewFreeze && !Before && !After && NewFreezes <= 32;
    CanPairSites =
        !PairSites && !Vector && !Effects.AnyExt && (Picks || Freezes);
    if (PairSites && Picks && llvm::count_if(old.nodes, IsSite) == 1 &&
        llvm::count_if(now.nodes, IsSite) == 1) {
      // The source takes the only choice of the target. The widths can be
      // different.
      const auto &Pick =
          obj(array(now.mi(Dst - now.nodes.begin()), "operands").front());
      const auto &Attrs = arr(now.RegisterAttrs.at(num(Pick, "vreg")));
      auto Type = Attrs[0].getAsString().value_or("");
      unsigned Width = pointerWidth(Type, str(h, "layout"));
      s.WidePick = Width ? Width : integerShape(Type, WideScalarLimit).Width;
    }
    if (OldFreezes) {
      // Use the deterministic target word for a single returned freeze.
      // Keep the common-tail cut when both sides still have a freeze.
      s.PairedChoices = false;
      s.FixChoices = OldFreezes == 1 && !NewFreeze && !Before && !After &&
                     !Vector && !Effects.Frexp;
    } else if (NewFreeze) {
      // For insertion, quantify target coins and specialize source extensions.
      s.FixChoices = s.PairedChoices = llvm::none_of(
          old.nodes, [](const Node &N) { return N.op == "G_IMPLICIT_DEF"; });
    }
    // A packed shuffle reads multiple lanes even when only one reaches
    // the result. Keep all target coins, including interleaved picks.
    s.TrackFreezes = Vector && NewFreeze && !Before &&
                     llvm::any_of(old.nodes, [](const Node &N) {
                       return N.op == "G_SHUFFLE_VECTOR";
                     });
    // Substituting the operand loses definedness when a binary operation
    // reads the same frozen value twice. Give both uses one target coin.
    if (s.FixChoices && !Vector && !Before && !After && NewFreeze &&
        llvm::any_of(now.nodes, [&](const Node &N) {
          return N.inputs.size() == 2 && N.inputs[0].def == N.inputs[1].def &&
                 N.inputs[0].def < now.nodes.size() &&
                 now.nodes[N.inputs[0].def].op == "G_FREEZE";
        }))
      s.TrackFreezes = true;
    // A strict boolean operation can read an unselected poison arm.
    // Keep the target freeze coin when planning the returned extension.
    if (s.FixChoices && Before && NewFreeze &&
        llvm::any_of(old.nodes,
                     [](const Node &N) { return N.op == "G_SELECT"; }))
      s.TrackFreezes = true;
    if (PairSites && Freezes)
      s.TrackFreezes = true;
    if (s.TrackFreezes)
      s.FixChoices = s.PairedChoices = true;
    if (OldLast.op == "S_SETPC_B64_return" ||
        NewLast.op == "S_SETPC_B64_return")
      s.FixChoices = false;
    // Propagate a signed observation back through a single source choice.
    // A nonnegative promise also observes the sign bit. The kernel must
    // still prove the complete program with the chosen extension.
    if (s.FixChoices && Before && !After && Src->op == "G_ANYEXT" &&
        llvm::count_if(old.nodes, IsSite) == 1) {
      // A plain target ZEXT still needs the zero witness even when the
      // source sign-extends the intermediate word.
      auto Target = llvm::find_if(now.nodes, [](const Node &N) {
        return N.op == "G_SEXT" || N.op == "G_ZEXT";
      });
      unsigned Index = Src - old.nodes.begin();
      for (auto [I, User] : llvm::enumerate(old.nodes)) {
        if (!llvm::any_of(User.inputs,
                          [&](const Read &R) { return R.def == Index; }))
          continue;
        auto Op = scalarOp(old.mi(I));
        if ((Op != "G_SEXT" && Op != "G_ZEXT!nneg") ||
            Target == now.nodes.end() ||
            scalarOp(now.mi(Target - now.nodes.begin())) != Op) {
          s.SignWitness = false;
          break;
        }
        s.SignWitness = true;
      }
    }
  }
  if (!s.choice && !s.memory)
    for (auto &Gap : array(Analysis, "gaps")) {
      // Keep structural gaps visible. The full program checks unused
      // assertions and discharges division traps even for dead results.
      auto *Item = Gap.getAsArray();
      if (!Item || Item->size() != 3) {
        Location["gaps"] = A(array(Analysis, "gaps"));
        return gap("incomplete coverage");
      }
      auto &G = (*Item)[0] == "old" ? old : now;
      unsigned Index = integer((*Item)[1]);
      auto &Op = G.nodes[Index].op;
      // An unused entry copy still participates in the complete program.
      // Both sides must bind the same physical inputs, even if one no
      // longer copies a live-in into a virtual register.
      const auto &Ops = array(G.mi(Index), "operands");
      bool EntryCopy = Op == "COPY" && Ops.size() == 2 &&
                       obj(Ops[0]).get("vreg") && obj(Ops[1]).get("phys");
      if (!(Op == InterfaceExit ||
            ((*Item)[2] == "unpaired-event" &&
             (isDivision(Op) || isDivRem(Op) ||
              (s.Wave && Op == "G_INTRINSIC_CONVERGENT"))) ||
            ((*Item)[2] == "unresolved" && (isAssertion(Op) || EntryCopy)) ||
            G.mi(Index).get("opaque"))) {
        Locate(G, Index);
        Location["gap"] = (*Item)[2];
        Location["gaps"] = A(array(Analysis, "gaps"));
        return gap("incomplete coverage");
      }
    }
  // Some MIR tests end in a side-effecting S_NOP with implicit uses.
  // Retain the final event and all of its inputs. No other instruction
  // may follow it or depend on unmodeled state from it.
  if (gpu && (OldLast.op == "S_NOP" || NewLast.op == "S_NOP")) {
    if ((s.memory && !Effects.ReadFP) || s.Wave || OldLast.op != "S_NOP" ||
        NewLast.op != "S_NOP" || OldLast.shape != NewLast.shape)
      return gap("different or unsupported implicit observation");
    s.NopExit = true;
  }
  // With no earlier choice the undef jump address is itself the sole
  // choice on both sides. Check the deterministic body and the arbitrary
  // target PC together, retaining the usual structural coverage checks.
  bool ReturnChoice = gpu && !s.choice && !s.memory && !s.Division && !s.Wave &&
                      !s.Workitem && !s.Group &&
                      OldLast.op == "S_SETPC_B64_return";
  if (ReturnChoice)
    s.choice = s.FixChoices = s.PairedChoices = true;
  auto HasSelection = [](const Graph &G) {
    return llvm::any_of(G.nodes,
                        [](const Node &N) { return isFPSelection(N.op); });
  };
  bool Selection = gpu && str(f, "cpu") == "gfx1250" &&
                   (HasSelection(old) || HasSelection(now));
  auto HasConversion = [](const Graph &G) {
    return llvm::any_of(G.nodes, [](const Node &N) {
      return isIntToFP(N.op) || isFPToInt(N.op);
    });
  };
  // No other model has a conversion, so this changes no answer of one.
  bool Conversion = gpu && (HasConversion(old) || HasConversion(now));
  auto FPCode = [&Effects, Selection, AArch64, Conversion](const Graph &G) {
    return llvm::all_of(G.nodes, [&](const Node &N) {
      return G.mi(&N - G.nodes.data()).get("opaque") ||
             isFloatOperation(G.facts, N, Effects.ReadFP, Selection, AArch64) ||
             (Conversion && isConversionStep(G, N));
    });
  };
  auto HasCanon = [](const Graph &G) {
    return llvm::any_of(
        G.nodes, [](const Node &N) { return N.op == "G_FCANONICALIZE"; });
  };
  auto HasFP = [](const Graph &G) {
    for (auto [I, N] : llvm::enumerate(G.nodes)) {
      if (N.op != "G_FNEG" && N.op != "G_FABS" && N.op != "G_SELECT")
        continue;
      if (rewriteFlags(G.mi(I)) ||
          StringRef(fpProgramOp(G.mi(I))).contains('!'))
        return true;
    }
    return llvm::any_of(G.nodes, [](const Node &N) {
      return N.op == "G_FPEXT" || N.op == "G_FPTRUNC" || N.op == "G_FMA" ||
             N.op == "G_FMAD" || N.op == "G_FCMP" || N.op == "G_IS_FPCLASS" ||
             N.op == "G_FSQRT" || !fpRounding(N.op).empty() ||
             isIntToFP(N.op) || isFPToInt(N.op) || convertedByte(N.op) ||
             !fpArithmetic(N.op).empty() || !fpExtreme(N.op).empty();
    });
  };
  bool HasOperation = Selection || HasFP(old) || HasFP(now);
  // A test without flags has one result, so it stays on the ordinary DAG.
  auto HasFPChoice = [&](const Graph &G) {
    return HasCanon(G) || llvm::any_of(G.nodes, [&](const Node &N) {
             unsigned I = &N - G.nodes.data();
             if (N.op == "G_FNEG" || N.op == "G_FABS" || N.op == "G_SELECT" ||
                 N.op == "G_FCMP")
               return rewriteFlags(G.mi(I)) ||
                      StringRef(fpProgramOp(G.mi(I))).contains('!');
             return N.op == "G_FPEXT" || N.op == "G_FPTRUNC" ||
                    N.op == "G_FMA" || N.op == "G_FMAD" || N.op == "G_FSQRT" ||
                    !fpRounding(N.op).empty() || isIntToFP(N.op) ||
                    convertedByte(N.op) || isFPToInt(N.op) ||
                    !fpArithmetic(N.op).empty() || !fpExtreme(N.op).empty();
           });
  };
  // Keep deterministic AArch64 comparisons on the ordinary DAG path.
  // Min/max can choose a NaN payload, so they require the full program.
  auto HasExtreme = [](const Graph &G) {
    return llvm::any_of(G.nodes,
                        [](const Node &N) { return !fpExtreme(N.op).empty(); });
  };
  // Check GMIR values before instruction selection. A bank crossing is
  // a bit-preserving COPY here. This does not assert its target legality.
  auto BankedDouble = [](const Graph &G) {
    if (!StringRef(str(G.facts, "properties")).contains("RegBankSelected") ||
        G.facts.getString("features") != "+d")
      return false;
    for (auto [I, N] : llvm::enumerate(G.nodes))
      if (N.op != "COPY" && N.op != "PseudoRET" && fpArithmetic(N.op).empty() &&
          !isDebugValue(G, I))
        return false;
    return true;
  };
  s.FPProgram = ((gpu && (HasOperation || HasCanon(old) || HasCanon(now))) ||
                 (AArch64 && (HasExtreme(old) || HasExtreme(now))) ||
                 (Interface && (HasFPChoice(old) || HasFPChoice(now)))) &&
                FPCode(old) && FPCode(now);
  if (XLen && HasOperation && BankedDouble(old) && BankedDouble(now))
    s.FPProgram = true;
  // Only the programs with floating-point sites keep each trap and each choice
  // of a side in the order of its instructions.
  if (Effects.DividedChoice && !s.FPProgram)
    return gap("mixed effects");
  if (Selection && !s.FPProgram)
    return gap("unsupported floating selection context");
  if (s.FPProgram && s.choice)
    s.FixChoices = true;
  if (Effects.ReadFP && !s.FPProgram)
    return gap("unsupported volatile continuation");
  s.gpu = gpu;
  s.XLen = XLen;
  // getFltSemanticForLLT (LowLevelTypeUtils.cpp): "Any scalar type always
  // matches IEEE format", so s16 is half. AMDGPUTargetMachine enables the
  // extended types, where a bfloat register has the type bf16. Do not use this
  // rule if a side has bf16, because a cast can then hide the format.
  auto HasBFloat = [](const O &Facts) {
    return llvm::any_of(array(Facts, "vregs"), [](const V &Reg) {
      return obj(Reg).getString("llt").value_or("").contains("bf16");
    });
  };
  s.UntypedHalf = gpu && !Interface && !HasBFloat(f) && !HasBFloat(h);
  // A bare i16 mask cannot distinguish half from bfloat. Require a typed
  // copysign on the other side at the same output, checked by left == right.
  if (s.UntypedHalf && Effects.AnyExt) {
    auto IsHalf = [](const Graph &G, const Node *N) {
      return N && N->op == "G_FCOPYSIGN" && N->defs.size() == 1 &&
             arr(G.RegisterAttrs.at(N->defs[0]))[0] == "f16";
    };
    const auto *Before = extendedResult(old, OldLast);
    const auto *After = extendedResult(now, NewLast);
    if (IsHalf(old, Before))
      s.HalfCopySignOr = After;
    else if (IsHalf(now, After))
      s.HalfCopySignOr = Before;
  }
  if (s.ThreadPointer && (s.choice || Effects.AnyExt || s.Division || s.memory))
    return gap("unsupported RISC-V thread pointer context");
  s.InsertReturn = XLen && s.choice && f.getString("features") == "+v" &&
                   llvm::any_of(old.nodes, [](const Node &N) {
                     return N.op == "G_INSERT_VECTOR_ELT";
                   });
  if (s.InsertReturn && (field(a, "module") != field(b, "module") ||
                         !StringRef(str(f, "layout")).starts_with("e-") ||
                         !str(f, "cpu").empty() ||
                         StringRef(str(a, "module")).contains("vscale_range") ||
                         old.nodes.size() > 128 || now.nodes.size() > 128))
    return gap("unsupported scalable insert context");
  if (!gpu) {
    // Only paired terminal COPYs can use the physical fallthrough boundary.
    if (OldLast.op != "COPY" || NewLast.op != "COPY")
      s.ReturnOp = Interface ? StringRef(InterfaceExit)
                   : XLen    ? "PseudoRET"
                             : "RET_ReallyLR";
  } else if (OldLast.op == "SI_RETURN_TO_EPILOG" || OldLast.op == "SI_RETURN" ||
             (s.choice && !s.Wave && OldLast.op == "S_SETPC_B64_return")) {
    s.ReturnOp = OldLast.op;
  }
  if (gpu &&
      (flag(old.mi(Effects.OldEnd - 1), "return") ||
       flag(now.mi(Effects.NewEnd - 1), "return")) &&
      OldLast.op != NewLast.op)
    return gap("different return instruction");
  // Only the claim of a deterministic function has a statement about ranges.
  s.ProvesRange = !Interface && !s.FPProgram && !s.choice && !s.memory &&
                  !s.Division && !Effects.Frexp && !s.Wave && !s.Group &&
                  !s.Workitem && !s.ThreadPointer;
  A x, y;
  std::string left, right;
  bool OldOK = s.project(old, true, x, left);
  if (!OldOK || !s.project(now, false, y, right)) {
    Location["side"] = OldOK ? "new" : "old";
    if (s.CurrentMI)
      Locate(OldOK ? now : old, *s.CurrentMI);
    return gap(s.error);
  }
  // G_FLDEXP and the parts of frexp have a model in the mode of the machine
  // function. A floating-point program has the same test below.
  auto ReadsMode = [](const Graph &G) {
    return llvm::any_of(G.nodes, [&G](const Node &N) {
      return N.op == "G_FLDEXP" && !G.mi(&N - G.nodes.data()).get("opaque");
    });
  };
  if (gpu && !Interface &&
      (Effects.Frexp || ReadsMode(old) || ReadsMode(now)) &&
      (!fpEnvironment(a, str(P.identity, "fn")) ||
       !fpEnvironment(b, str(P.identity, "fn"))))
    return gap("unsupported floating-point environment");
  if (!s.Ranged.empty() && s.Vector)
    return gap(*s.Ranged.begin() + ": the range of its operands has no claim "
                                   "in a function with vectors");
  if (!s.NumberChoices.empty() && (s.choice || s.memory || s.Division ||
                                   s.Wave || s.Vector || Effects.Frexp))
    return gap("unsupported minnum choice context");
  A PickWitnesses;
  if (!s.pickWitnesses(x, y, PickWitnesses))
    return gap(s.error);
  // The interface already fixes the type of each result.
  if (AArch64 && !Interface && !s.ReturnOp.empty() &&
      OldLast.shape != NewLast.shape)
    return gap("different return operands");
  if (AArch64 && !s.Straight && s.memory && left == "memory" &&
      !Effects.TerminalStores)
    return gap("nonterminal store without register outputs");
  if (left != right || (!s.OrderedStores && x.size() != y.size()))
    return gap("return register");
  auto AttachFrexp = [&](O &Binding) {
    Binding["frexp"] =
        Effects.SourceFrexp ? "source-specialization" : "intrinsics";
  };
  auto AttachWorkitem = [&](O &Binding) {
    auto Info = object(object(f, "amdgpu"), "workitemX");
    Info["input"] = s.ports.at(s.Preload);
    Binding["workitemX"] = std::move(Info);
  };
  auto AttachWave = [&](O &Binding) {
    Binding["wave"] =
        O{{"width", num(object(f, "amdgpu"), "waveSize")},
          {"selectors", A(s.Selectors)},
          {"unavailable", "inactive, absent or nonuniform source"}};
    Binding["regions"] = A{};
  };
  // A witness has its values in the order of the input numbers. The names of
  // the ports have another order, for example VGPR10 before VGPR1[0:2xi16].
  A inputs(std::vector<V>(s.ports.size(), nullptr));
  for (auto &[reg, id] : s.ports)
    inputs[id] = A{reg, id};
  // The choice programs state their claim on every entry. They have no
  // place for a fact, and a counterexample could break the fact.
  if (Interface && (s.FPProgram || s.choice || s.memory) &&
      field(*Interface, "guard") != V(A{"true"}))
    return gap("entry facts with a nondeterministic operation");
  // A bitcast to a scalar combines poison across lanes. Compare packed
  // sign masks under the same physical input contract as FP conversions.
  auto HasSign = [](const Graph &G) {
    return llvm::any_of(G.nodes, [](const Node &N) {
      return N.op == "G_FNEG" || N.op == "G_FABS";
    });
  };
  bool PackedSign = gpu && s.PacksLanes && !s.choice &&
                    (HasSign(old) || HasSign(now)) && FPCode(old) &&
                    FPCode(now);
  if (s.FPProgram || PackedSign) {
    // The limit is for the time of a proof and has no effect on the meaning.
    // The lowering of a division of two 64-bit lanes has more than 300
    // operations.
    unsigned Limit = Conversion ? 512 : 128;
    if (old.nodes.size() > Limit || now.nodes.size() > Limit)
      return gap("floating-point program limit");
    // The scalar projection validates the interface only. Keep every
    // floating-point site in the independently lowered choice programs.
    if (Effects.ReadFP && s.PacksLanes)
      return gap("packed inputs after volatile read");
    A Programs{program(old, s.ports, left, false, Effects.ReadFP, true),
               program(now, s.ports, right, false, Effects.ReadFP, true)};
    // The lowering of a vector on a subtarget without 16-bit instructions has
    // many copies, shifts and masks of lanes, and only few floating-point
    // operations. The lane moves add little time to a proof.
    auto IsSite = [](const V &Inst) {
      StringRef Op = *arr(Inst)[3].getAsString();
      return Op.starts_with("G_F") && Op != "G_FCONSTANT";
    };
    for (const auto &P : Programs) {
      const auto &Insts = array(obj(P), "insts");
      bool LaneMoves = gpu && llvm::count_if(Insts, IsSite) <= 24;
      if (Insts.size() > (LaneMoves ? std::max(Limit, 256u) : Limit))
        return gap("floating-point lane limit");
    }
    auto Env = fpEnvironment(a, str(P.identity, "fn"), Selection);
    if (!Env || Env != fpEnvironment(b, str(P.identity, "fn"), Selection))
      return gap("unsupported floating-point environment");
    if (Env->getAsObject()) {
      for (const auto &P : Programs)
        for (const auto &Step : array(obj(P), "insts")) {
          const auto &MI = arr(Step);
          auto Op = MI[3].getAsString()->split('!').first;
          if (MI[3].getAsString()->ends_with("!nsz"))
            return gap("requires preserved denormals for nsz");
          // The fraction of a denormal is this denormal. FPIntegral.value has
          // no choice to flush it. All other fractions and integers are normal
          // or zero.
          if (Op == "G_FMODF:fraction") {
            const auto &Modes = *Env->getAsObject();
            StringRef Kind = integer(MI[1]) == 32 ? "fp32" : "fp64FP16";
            if (Modes.getString((Kind + "Input").str()) == "ieee" &&
                Modes.getString((Kind + "Output").str()) != "ieee")
              return gap("requires preserved denormal results for G_FMODF");
          }
          if ((MI.size() > 5 && MI[5] == "bf16" && Op != "G_FPEXT" &&
               Op != "G_FPTRUNC") ||
              isIntToFP(Op) || isFPToInt(Op))
            return gap(
                "requires preserved denormals for floating-point operation");
        }
    }
    O Binding{{"kind", "Choice"},
              {"profile", Interface ? "interface-fp-choice/v1"
                          : XLen    ? "riscv-fp-choice/v1"
                          : AArch64 ? "aarch64-fp-choice/v1"
                          : HasOperation || PackedSign
                              ? "amdgpu-fp-choice/v1"
                              : "amdgpu-canonicalize/v1"},
              {"environment", std::move(*Env)},
              {"entry", std::move(inputs)},
              {"widths", std::move(s.inputs)},
              {"exit", left},
              {"effects", std::move(Programs)}};
    // The model of an approximate result has more results than the device.
    // A kept operation of the preservation tier has no model and no such opcode.
    for (const auto &Step : array(obj(array(Binding, "effects")[1]), "insts")) {
      StringRef Op = *arr(Step)[3].getAsString();
      if (isReciprocal(Op))
        Binding["approximate"] = A{Op.str()};
      else if (isDeviceReciprocal(Op))
        Binding["deviceResult"] =
            A{Op.drop_back(DeviceResult.size()).str()};
    }
    if (Effects.ReadFP) {
      Binding["kind"] = "Memory";
      Binding["profile"] = "amdgpu-fp-volatile/v1";
      Binding["memory"] = O{{"model", "volatile-fp-choice"},
                            {"address", "pick64"},
                            {"pointerSpace", 1},
                            {"transaction", array(old.mi(1), "memory")[0]}};
    }
    if (auto Problem = licenceProblem(Binding); !Problem.empty())
      return gap(Problem);
    if (Effects.ReadFP && isLicensed(Binding))
      return gap("a rewrite flag after a volatile read");
    // The lowering of a conversion puts two results of 16 bits into one
    // register. A poison operand of one of them makes the register poison.
    bool PacksHalves =
        Conversion &&
        llvm::count_if(array(obj(array(Binding, "effects")[0]), "insts"),
                       [](const V &Step) {
                         const auto &MI = arr(Step);
                         StringRef Op = *MI[3].getAsString();
                         return isIntToFP(Op.split('!').first) &&
                                integer(MI[1]) == 16 &&
                                integer(arr(arr(MI[4])[0])[1]) > 32;
                       }) > 1;
    // An interface input can be poison. Never assume a defined entry.
    // The theorems for a division with a reciprocal have defined operands.
    if ((s.PacksLanes || PacksHalves || Binding.get("approximate") ||
         Binding.get("deviceResult")) &&
        !Interface && !s.UndeclaredBits)
      Binding["entryPolicy"] = EntryPolicy;
    return Binding;
  }
  if (s.InsertReturn) {
    if (s.ReturnOp != "PseudoRET" || x.size() != 2)
      return gap("missing scalable return");
    A Roots{A{x[0], y[0]}, A{x[1], y[1]}};
    return O{{"kind", "Choice"},
             {"profile", "riscv-scalable-insert/v1"},
             {"fixChoices", "paired"},
             {"entry", std::move(inputs)},
             {"exit", left},
             {"insert", O{{"factor", s.InsertFactor},
                          {"element", s.InsertWidth},
                          {"index", XLen}}},
             {"sourceMap", std::move(s.origins)},
             {"dag", Canonical{s.nodes}.dag(s.inputs, Roots)}};
  }
  if (s.choice || s.memory) {
    // This proof form has no place for the operations.
    if (f.get("opaqueSlots") && !s.Straight)
      return gap("a choice or a memory access together with an operation "
                 "without a given meaning");
    // planRule discharges paired choices per output, including split
    // scalar selects that no longer carry a vector LLT.
    // A load of 32 bytes in parts of one byte has about 150 instructions.
    unsigned ProgramLimit = s.PairedChoices || s.Divided ? 256 : 128;
    bool WidePlan = s.OrderedStores || (AArch64 && s.choice) ||
                    (s.Vector && (s.FinalStore || s.FixChoices)) ||
                    s.PairedChoices;
    // Two 128-bit vector inputs can supply 32 independent byte lanes.
    unsigned InputLimit = s.Vector && s.FixChoices ? 32 : WidePlan ? 16 : 4;
    // Here the two sides can have different stores. The complete programs give
    // only a counterexample: an execution of both sides without undefined
    // behavior whose memory or exit registers differ. Scalar registers keep
    // the one form that has no scalar exit.
    bool Vectors = llvm::all_of(inputs, [](const V &Entry) {
      return arr(Entry)[0].getAsString()->starts_with("VGPR");
    });
    SmallVector<StringRef> Exits;
    StringRef(left).split(Exits, ',');
    Vectors &= llvm::all_of(
        Exits, [](StringRef Name) { return Name.starts_with("VGPR"); });
    if ((s.memory && !s.Reads && !s.FinalStore && !Vectors &&
         (x.size() != 1 || left != "VGPR0")) ||
        inputs.size() > InputLimit || old.nodes.size() > ProgramLimit ||
        now.nodes.size() > ProgramLimit)
      return gap("effect profile");
    A Streams{
        program(old, s.ports, left, s.Mixed, false, false, s.VolatilePrefix),
        program(now, s.ports, right, s.Mixed, false, false, s.VolatilePrefix)};
    if (ReturnChoice) {
      // The final observation in each independently lowered program is
      // the return address. Pair its source pick with the target coin.
      for (unsigned Side : {0u, 1u}) {
        auto &P = *Streams[Side].getAsObject();
        const auto &PC = arr(array(P, "observations").back());
        auto Index = (Side ? now : old).nodes.size() - 1;
        P.getArray("insts")->push_back(
            A{Index, PC[0], PC[1], "G_IMPLICIT_DEF", A{}});
      }
      V PC = A{"in", s.inputs.size(), 64};
      x.push_back(PC);
      y.push_back(PC);
      s.CoinWidths.push_back(64);
      PickWitnesses.push_back(PC);
    }
    auto Binding = effectBinding(s.choice, Streams, inputs, s.inputs, s.origins,
                                 s.nodes, left, s.FixChoices);
    // Prefer the common suffix when it exists. Otherwise, bind the full
    // programs with arbitrary target choices and checked source witnesses.
    if (!Binding.getAsObject() && CanPairSites && !s.FixChoices)
      return bindModel(P, Analysis, Location, Profile, ComposeRegions, Flow,
                       true);
    if (!Binding.getAsObject())
      return gap("unresolved effect");
    if (!Interface)
      (*Binding.getAsObject())["entryPolicy"] = EntryPolicy;
    // AMDGPU code can read the aligned block of a load, see
    // MemoryEffect.block. Other targets do not have this rule. The binding of
    // the other direction keeps the key.
    if (IsAMDGCN &&
        (hasAlignedLoad(obj(Binding), 0) || hasAlignedLoad(obj(Binding), 1)))
      (*Binding.getAsObject())["alignedBlocks"] = true;
    if (s.OrderedStores) {
      auto &B = *Binding.getAsObject();
      B["storeFormat"] = s.Straight         ? "StraightMemory/v1"
                         : left == "memory" ? "OrderedStores/v1"
                                            : "OrderedStores/v2";
      if (s.Divided) {
        B["divided"] = true;
        if (s.UndeclaredBits)
          B["undeclaredBits"] = true;
      }
      if (s.VolatilePrefix) {
        A Prefix;
        for (unsigned I = 0; I < s.VolatilePrefix; ++I)
          Prefix.push_back(O(old.mi(I)));
        B["volatilePrefix"] = std::move(Prefix);
        auto &Memory = *B.getObject("memory");
        Memory["model"] = "volatile-prefix/v1";
        Memory["prefixLength"] = s.VolatilePrefix;
      }
      B["regions"] = A{};
      return Binding;
    }
    if (Effects.Frexp) {
      if (!s.FixChoices)
        return gap("unresolved frexp choices");
      AttachFrexp(*Binding.getAsObject());
    }
    if (s.Wave) {
      AttachWave(*Binding.getAsObject());
      if (!s.FixChoices)
        return Binding;
      (*Binding.getAsObject())["fixExtensions"] = "paired";
    }
    // Different access requirements need separate memory programs, even
    // when the loaded values have the same width.
    // For a removed read, also check the continuation against the DAG.
    const auto &Programs = array(obj(Binding), "effects");
    bool SameWidth = s.Mixed && !s.RepeatedRead &&
                     arr(array(obj(Programs[0]), "loads")[0])[3] ==
                         arr(array(obj(Programs[1]), "loads")[0])[3];
    if (Binding.getAsObject()->get("separateReads") && Effects.NewLoads &&
        !SameWidth) {
      (*Binding.getAsObject())["regions"] = A{};
      return Binding;
    }
    if (s.Workitem)
      AttachWorkitem(*Binding.getAsObject());
    if (s.SignWitness && (obj(Binding).getString("fixExtensions") == "zero" ||
                          obj(Binding).getString("fixChoices") == "freeze"))
      (*Binding.getAsObject())["fixExtensions"] = "sign";
    if (s.LoadChoice && s.SignWitness)
      (*Binding.getAsObject())["loadFix"] = "sign";
    if (s.Reads || s.FinalStore || s.FixChoices) {
      A Widths(s.inputs), Roots;
      for (auto &W : s.LoadedWidths)
        Widths.push_back(W);
      for (const auto &W : s.CoinWidths)
        Widths.push_back(W);
      for (unsigned Slot = 0; Slot < x.size(); ++Slot)
        Roots.push_back(A{x[Slot], y[Slot]});
      bool ReturnedVector =
          s.Vector && obj(Binding).getString("fixExtensions") == "return";
      bool SplitPlan = s.PairedChoices || ReturnedVector;
      // Target coins are independent of the live-in lanes. Keep both
      // bounded, including when the two input vectors fill all 32 slots.
      unsigned PlanLimit = SplitPlan ? 32 + s.CoinWidths.size() : 16;
      if (s.CoinWidths.size() > 32 || Widths.size() > PlanLimit ||
          x.size() > 64)
        return gap(s.FixChoices ? "choice rule budget" : "memory rule budget");
      std::map<unsigned, V> Witnesses;
      if (!PickWitnesses.empty()) {
        for (unsigned I = 0; I < PickWitnesses.size(); ++I)
          Witnesses.emplace(s.inputs.size() + I, PickWitnesses[I]);
        (*Binding.getAsObject())["pickWitnesses"] = std::move(PickWitnesses);
      }
      if (!s.freezeWitnesses(Binding, Widths, Witnesses))
        return gap(s.error);
      Canonical Encoder{s.nodes};
      auto Dag = Encoder.dag(Widths, Roots, s.FrozenOperands, Witnesses);
      if (!Encoder.FreezeMasks.empty())
        (*Binding.getAsObject())["freezeMasks"] =
            std::move(Encoder.FreezeMasks);
      // A read-modify-write can depend on both pairs of address words
      // plus the loaded value. Keep the poison case split bounded.
      unsigned Limit = s.Reads && s.FinalStore ? 5 : 4;
      // Returned extensions use planRule, which splits poison cases per
      // output. A target-only choice still splits on every input at once.
      if (s.Vector && s.FinalStore && !s.LoadChoice)
        Limit = 16;
      if (SplitPlan)
        Limit = PlanLimit;
      // Each independent wide target extension adds a resize, a mask
      // and an OR to the projected DAG.
      unsigned NodeLimit = s.FixChoices && WidePlan ? 128 : 64;
      if (s.Wave && s.PairedChoices)
        NodeLimit += 3 * s.CoinWidths.size();
      // Keep the original bound on each output's dependency cone. Two
      // independent cones can share one program and entry relation.
      const auto &Nodes = array(obj(Dag), "nodes");
      if (s.PairedChoices && Nodes.size() > NodeLimit && Nodes.size() <= 256 &&
          x.size() <= 64 && llvm::all_of(Roots, [&](const V &Root) {
            Canonical Cone{s.nodes};
            Cone.visit(arr(Root)[0]);
            Cone.visit(arr(Root)[1]);
            return Cone.nodes.size() <= NodeLimit;
          }))
        NodeLimit = 256;
      if (Nodes.size() > NodeLimit || referencedInputs(obj(Dag)).size() > Limit)
        return gap(s.FixChoices ? "choice rule budget" : "memory rule budget");
      (*Binding.getAsObject())["dag"] = std::move(Dag);
      if (s.FinalStore || s.Mixed || s.Vector || s.FixChoices || s.LoadChoice ||
          s.OneSidedRead) {
        (*Binding.getAsObject())["regions"] = A{};
        return Binding;
      }
    }
    auto records = projectRegions(old, now, Analysis, s.origins, s.nodes, true);
    A slices;
    for (auto &v : records)
      if (obj(v).getObject("dag"))
        slices.push_back(std::move(v));
    (*Binding.getAsObject())["regions"] = std::move(slices);
    return Binding;
  }
  Canonical encoder{s.nodes};
  A roots;
  V Reverse(nullptr);
  if (s.Division) {
    roots = s.Guards.roots(s.nodes, x, y, false);
    auto Back = s.Guards.roots(s.nodes, y, x, true);
    Reverse = Canonical{s.nodes}.dag(s.inputs, Back);
  } else {
    for (unsigned i = 0; i < x.size(); i++)
      roots.push_back(A{x[i], y[i]});
  }
  auto dag = encoder.dag(s.inputs, roots);
  auto LocalRegions =
      Interface || Effects.Frexp || s.Wave || s.Group || s.Workitem ||
              s.ThreadPointer || f.get("opaqueSlots") || !s.Ranged.empty()
          ? A{}
          : projectRegions(old, now, Analysis, s.origins, s.nodes,
                           array(obj(dag), "nodes").size() <= 64);
  auto budget = [&](StringRef why) -> V {
    return O{{"kind", "UNKNOWN"},  {"reason", why.str()},
             {"entry", A(inputs)}, {"exit", left},
             {"dag", dag},         {"regions", A(LocalRegions)}};
  };
  if (s.Division && (array(obj(dag), "nodes").size() > 64 ||
                     array(obj(Reverse), "nodes").size() > 64))
    return budget("division DAG limit");
  bool Sum = roots.size() == 1 && isModularSum(array(obj(dag), "nodes"));
  // Equal projections need no poison case split. The larger program
  // decoder still checks every input and the full regionRule link.
  bool Same = llvm::all_of(array(obj(dag), "outputs"), [](const V &Pair) {
    return arr(Pair)[0] == arr(Pair)[1];
  });
  // The program decoder accepts larger vector DAGs. Each observation
  // still needs a bounded poison split and a link to the complete program.
  // Equal lanes share one value proof. The bounds of that proof apply to the
  // rule of a lane. The kernel still executes each lane of both programs.
  // The rule of a lane has no entry facts, so an interface does not use it.
  std::optional<O> Lanes;
  if (!Interface && s.Vector && !s.Division && !s.Wave && !s.Group &&
      !s.Workitem && !s.ThreadPointer && s.NumberChoices.empty() &&
      array(obj(dag), "nodes").size() <= LaneNodeLimit)
    Lanes = laneRule(obj(dag));
  const O &Local = Lanes ? object(*Lanes, "dag") : obj(dag);
  bool VectorProgram =
      s.Vector && !s.Division && array(Local, "nodes").size() <= RuleNodeLimit;
  bool Packed = VectorProgram && (Lanes || hasPackedOutputs(obj(dag)));
  if (inputs.size() > (Lanes                          ? LaneInputLimit
                       : Sum || Same || VectorProgram ? 32
                                                      : 16) ||
      roots.size() > (Lanes ? 128 : RuleOutputLimit))
    return budget("rule interface limit");
  if (array(Local, "outputs").size() > RuleOutputLimit)
    return budget("more than 64 different lane statements");
  if (!Sum && !Same && referencedInputs(obj(dag)).size() > 4 &&
      reassociationOp(obj(dag)).empty() &&
      !(VectorProgram && isConstantSelection(array(obj(dag), "nodes")))) {
    // Each output is a separate refinement goal. Bound its dependencies
    // without dropping any entry, output or cross-lane use from the rule.
    if (s.Division || (!Packed && roots.size() == 1) ||
        (!VectorProgram && array(obj(dag), "nodes").size() > 64))
      return budget("poison case split limit");
    for (const auto &Root : roots) {
      auto Pair = Canonical{s.nodes}.dag(s.inputs, A{Root});
      // The carry input of a chain of words is one more bit.
      bool Chain = llvm::any_of(array(obj(Pair), "nodes"), [](const V &Node) {
        auto Op = *arr(Node)[0].getAsString();
        return isOverflowPair(Op) && Op.ends_with("E");
      });
      if (referencedInputs(obj(Pair)).size() > (Packed ? 8u : 4u + Chain))
        return budget("poison case split limit");
    }
  }
  // Result slots can refer to unrelated nodes after a vector unmerge.
  for (auto &Side : s.origins)
    for (auto &Record : *Side.getAsArray()) {
      auto &Row = *Record.getAsArray();
      auto Remap = [&](V &Ref, unsigned Slot) {
        if (!Ref.getAsArray() || arr(Ref)[0] != "n")
          return;
        auto It = encoder.seen.find(integer(arr(Ref)[1]));
        Ref = It == encoder.seen.end()
                  ? V(A{"unobserved", Row[0], Slot})
                  : V(A{"n", arr(It->second)[1], arr(Ref)[2]});
      };
      for (unsigned J = 2; J < Row.size(); J += 2) {
        auto &Ref = Row[J];
        unsigned Slot = J / 2 - 1;
        if (Ref.getAsArray() && arr(Ref)[0] == "lanes") {
          for (auto &Lane : *(*Ref.getAsArray())[1].getAsArray())
            Remap(Lane, Slot);
        } else
          Remap(Ref, Slot);
      }
    }
  A programs{program(old, s.ports, left), program(now, s.ports, right)};
  for (auto &P : programs)
    if (array(obj(P), "insts").size() >= (1u << 20))
      return budget("program register limit");
  V slice = nullptr;
  // Prefer checked composition even for small file diffs. If the regions
  // cannot be separated, the complete DAG still needs a function theorem.
  bool Large = array(obj(dag), "nodes").size() > 64;
  auto SingleDef = [](const Graph &G) {
    return llvm::all_of(G.nodes,
                        [](const auto &N) { return N.defs.size() <= 1; });
  };
  if (!Large && ComposeRegions && LocalRegions.size() > 1 && !s.Vector &&
      !s.Wave && !s.Group && !s.Workitem && !s.Division && x.size() == 1 &&
      SingleDef(old) && SingleDef(now) &&
      !obj(programs[0]).get("observations") &&
      !obj(programs[1]).get("observations"))
    slice = splicePlan(programs, Analysis, LocalRegions);
  // Identical wave projections also fit the larger program decoder.
  // The program theorem still checks every read and output.
  bool SameWave = s.Wave && Same && array(obj(dag), "nodes").size() <= 256;
  if (Large && !VectorProgram && !SameWave) {
    if (s.Vector || s.Wave || s.Group || s.Workitem || s.ThreadPointer)
      return budget("vector or intrinsic DAG limit");
    if (!SingleDef(old) || !SingleDef(now))
      return gap("multi-result composition limit");
    slice = splicePlan(programs, Analysis, LocalRegions);
    if (!slice.getAsObject())
      return budget("large DAG without closed cuts");
    auto &plan = obj(slice);
    if (auto *local = plan.getObject("dag"))
      if (array(*local, "nodes").size() > 128)
        return budget("local DAG limit");
  }
  O Result{{"kind", "Rule"},
           {"profile",
            Interface ? "virtual-interface/v1"
            : s.Vector
                ? (gpu ? "amdgpu-fixed-vector/v1" : "aarch64-fixed-vector/v1")
            : s.ReturnOp == "SI_RETURN_TO_EPILOG" ? "amdgpu-scalar-epilog/v2"
            : XLen                                ? "riscv-scalar-ssa/v1"
            : gpu                                 ? "amdgpu-scalar/v2"
                                                  : "aarch64-scalar-ssa/v1"},
           {"direction", "new_refines_old"},
           {"entry", std::move(inputs)},
           {"exit", left},
           {"programs", std::move(programs)},
           {"slice", std::move(slice)},
           {"sourceMap", std::move(s.origins)},
           {"coverage", sha(bytes(V(O(Analysis))))},
           {"dag", std::move(dag)},
           {"regions", std::move(LocalRegions)}};
  if (s.ThreadPointer)
    Result["profile"] = "riscv-thread-pointer/v1";
  if (s.UndeclaredBits)
    Result["undeclaredBits"] = true;
  if (s.Wave) {
    Result["profile"] = "amdgpu-converged-read/v1";
    AttachWave(Result);
  }
  if (s.Workitem) {
    Result["profile"] = "amdgpu-workitem-x/v1";
    AttachWorkitem(Result);
  }
  if (s.Group) {
    Result["profile"] = "amdgpu-static-lds/v1";
    Result["ldsSize"] = num(object(f, "amdgpu"), "ldsSize");
  }
  if (!s.Ranged.empty()) {
    if (Result.getObject("slice"))
      return gap("operand ranges require the whole program");
    A Names;
    for (const auto &Name : s.Ranged)
      Names.push_back(Name);
    Result["ranged"] = std::move(Names);
  }
  if (!s.NumberChoices.empty()) {
    if (Result.getObject("slice"))
      return gap("minnum choice requires whole program");
    Result["sourceNumberChoices"] = std::move(s.NumberChoices);
  }
  if (Effects.Frexp)
    AttachFrexp(Result);
  if (s.Division)
    Result["reverseDag"] = std::move(Reverse);
  if (Interface) {
    if (Result.getObject("slice"))
      return gap("interface composition limit");
    // A fact names an input by its number. A reader of the facts can add one
    // unused input at the end.
    if (const auto *Widths = Interface->getArray("widths")) {
      const auto &Ports = array(object(Result, "dag"), "inputs");
      if (Widths->size() < Ports.size() ||
          !std::equal(Ports.begin(), Ports.end(), Widths->begin()))
        return gap("entry facts for a different input layout");
    }
    Result["interface"] = O(*Interface);
    // The names select the search that also tries a poison input.
    Result["inputs"] = A(array(*Interface, "names"));
    for (const auto *Key : {"dag", "reverseDag"})
      if (auto *Dag = Result.getObject(Key))
        (*Dag)["guard"] = field(*Interface, "guard");
  }
  return Result;
}

// Lean has no branch with more than two targets, and the snapshot does not have
// the blocks of a jump table.
static StringRef jumpTableUse(const Pair &P) {
  for (const auto *Endpoint : {&P.old, &P.now})
    for (const auto &Row : array(object(obj(*Endpoint), "facts"), "mi")) {
      auto Name = obj(Row).getString("mnemonic").value_or("");
      if (Name == "G_BRJT" || Name == "G_JUMP_TABLE")
        return Name;
    }
  return {};
}

// See objectAccesses. The binding of the other direction keeps the key.
static void recordObjects(V &Binding, const Pair &P) {
  auto &B = *Binding.getAsObject();
  if (str(B, "kind") != "Memory" || !B.getArray("effects") ||
      B.getString("entryPolicy") != EntryPolicy)
    return;
  A Groups, Holes;
  for (const V *Endpoint : {&P.old, &P.now}) {
    auto Found = objectAccesses(object(obj(*Endpoint), "facts"));
    Groups.push_back(std::move(Found.Groups));
    Holes.push_back(Found.Hole);
  }
  if (arr(Groups[0]).empty() && arr(Groups[1]).empty())
    return;
  B["objectAccesses"] = std::move(Groups);
  B["objectHoles"] = std::move(Holes);
}

static bool hasClaim(const O &Binding) {
  auto Kind = str(Binding, "kind");
  return Kind != "UNSUPPORTED" && Kind != "UNKNOWN";
}

// Does a side have two accesses through one pointer of address space 6?
static std::array<bool, 2> findShortObjects(const Pair &P) {
  std::array<bool, 2> Found = {false, false};
  for (unsigned Side : {0u, 1u})
    for (const auto &Row :
         objectAccesses(object(obj(Side ? P.now : P.old), "facts")).Groups)
      Found[Side] |= arr(Row).size() == 3;
  return Found;
}

// See shortObjects.
static void recordShortObjects(V &Binding, const Pair &P) {
  auto &B = *Binding.getAsObject();
  auto Found = findShortObjects(P);
  if (hasClaim(B) && (Found[0] || Found[1]))
    B["shortObjects"] = A{Found[0], Found[1]};
}
bool shortObjects(const O &Binding) {
  const auto *Sides = Binding.getArray("shortObjects");
  return Sides && *(*Sides)[0].getAsBoolean();
}

// The model of functions with floating-point operations and with blocks or
// memory is the last one. So it changes no answer of another model.
static V bindPrograms(const Pair &P, const O &Analysis, O &Location,
                      StringRef Profile, bool ComposeRegions) {
  bool Flow = false;
  auto Binding =
      bindModel(P, Analysis, Location, Profile, ComposeRegions, Flow);
  requireRanges(Binding);
  recordObjects(Binding, P);
  if (!Flow || str(obj(Binding), "kind") != "UNSUPPORTED")
    return recordAccesses(std::move(Binding));
  Graph Old(P.old), Now(P.now);
  bool New = false;
  std::optional<unsigned> At;
  V Result = nullptr;
  if (hasFlaggedPhi(Old) || hasFlaggedPhi(Now)) {
    std::vector<unsigned> Origin[2];
    V Sides[] = {splitPhis(Old.facts, Origin[0]),
                 splitPhis(Now.facts, Origin[1])};
    Result = recordAccesses(
        bindFloatFlow(Graph(Sides[0]), Graph(Sides[1]), New, At));
    restoreAccesses(Result, Origin);
    if (At)
      At = Origin[New][*At];
  } else {
    Result = recordAccesses(bindFloatFlow(Old, Now, New, At));
  }
  recordShortObjects(Result, P);
  Location = {};
  if (At) {
    const auto &G = New ? Now : Old;
    Location["side"] = New ? "new" : "old";
    Location["mi"] = *At;
    Location["block"] = "bb." + std::to_string(G.nodes[*At].bb);
    Location["opcode"] = G.nodes[*At].op;
    Location["instruction"] = O(G.mi(*At));
  }
  return Result;
}

// The first scalable vector type of the two programs and its instruction.
static std::string scalableUse(const Pair &P) {
  for (const auto *Endpoint : {&P.old, &P.now}) {
    const auto &Facts = object(obj(*Endpoint), "facts");
    const auto &Rows = array(Facts, "mi");
    for (const auto &Reg : array(Facts, "vregs")) {
      auto Type = obj(Reg).getString("llt").value_or("");
      auto Def = obj(Reg).getInteger("uniqueMI");
      if (Type.starts_with("<vscale") && Def && uint64_t(*Def) < Rows.size())
        return (obj(Rows[*Def]).getString("mnemonic").value_or("") +
                ": the scalable type " + Type + " has no model")
            .str();
    }
  }
  return {};
}

// \p Partial: see bindOpaque.
static V bindTiers(const Pair &P, const O &Analysis, O &Location,
                   StringRef Profile, bool ComposeRegions, bool Partial) {
  O First;
  auto Binding = bindPrograms(P, Analysis, First, Profile, ComposeRegions);
  auto Kind = [](const V &B) { return str(obj(B), "kind"); };
  std::optional<OpaquePair> Opaque;
  // The preservation claim has no place for the entry facts of an interface.
  if (Kind(Binding) == "UNSUPPORTED" &&
      !object(obj(P.old), "facts").get("interface"))
    Opaque = bindOpaque(P, Partial);
  if (!Opaque) {
    Location = std::move(First);
    if (Kind(Binding) != "UNSUPPORTED")
      return Binding;
    // The usual lowering to a loop with G_ATOMIC_CMPXCHG is here.
    for (const auto *Endpoint : {&P.old, &P.now})
      if (auto Name = atomicUse(*Endpoint); !Name.empty())
        for (const auto *Side : {&P.old, &P.now})
          if (array(object(obj(*Side), "facts"), "blocks").size() != 1) {
            (*Binding.getAsObject())["reason"] =
                (Name + ": an atomic access in a function with more than one "
                        "block")
                    .str();
            return Binding;
          }
    auto Table = jumpTableUse(P);
    auto Reason = str(obj(Binding), "reason");
    if (!Table.empty() && (Reason == "requires single-block effect-free SSA" ||
                           Reason == "unsupported control or effect" ||
                           Reason == "incomplete coverage"))
      (*Binding.getAsObject())["reason"] =
          (Table + ": the branch through a jump table has no model").str();
    if (Reason == "requires integer LLT and modeled bank" ||
        Reason == "requires single-block effect-free SSA" ||
        Reason == "unsupported or aliased AArch64 live-in")
      if (auto Scalable = scalableUse(P); !Scalable.empty())
        (*Binding.getAsObject())["reason"] = Scalable;
    return Binding;
  }
  auto Gap = [](const char *Result, StringRef Why) -> V {
    return O{{"kind", Result}, {"reason", Why.str()}};
  };
  if (!Opaque->Unsupported.empty()) {
    Location = std::move(First);
    return Gap("UNSUPPORTED", Opaque->Unsupported);
  }
  Binding = bindPrograms(Opaque->Pairing, Analysis, Location, Profile,
                         ComposeRegions);
  auto Found = Kind(Binding);
  if (Found == "UNSUPPORTED" || Found == "UNKNOWN")
    return Binding;
  auto &Result = *Binding.getAsObject();
  auto Name = *Opaque->Operations.front().getAsString();
  // The claim of this tier is about each entry state. So do not permit a
  // proof that needs defined live-in registers.
  Result.erase("entryPolicy");
  bool Special = false;
  for (const auto *Key :
       {"wave", "frexp", "sourceNumberChoices", "reverseDag", "workitemX",
        "ldsSize", "memory", "ranged"})
    Special |= Result.get(Key) != nullptr;
  if (Special ||
      !(Found == "Rule" || (Found == "Choice" && isFPChoiceProgram(Result))))
    return Gap("UNSUPPORTED", Name.str() +
                                  " together with a choice, a trap or an "
                                  "operation of the target");
  if (!Opaque->Unproved.empty())
    return Gap("UNKNOWN", Opaque->Unproved);
  Result["opaque"] = std::move(Opaque->Operations);
  return Binding;
}

// An operation with a model of limited use is in the preservation tier only if
// the two functions have no other binding. So this changes no other answer.
static V bindExpanded(const Pair &P, const O &Analysis, O &Location,
                      StringRef Profile, bool ComposeRegions) {
  auto Binding = bindTiers(P, Analysis, Location, Profile, ComposeRegions,
                           /*Partial=*/false);
  auto HasPartial = [](const V &Endpoint) {
    return llvm::any_of(array(object(obj(Endpoint), "facts"), "mi"),
                        [](const V &MI) {
                          return isPartialOperation(str(obj(MI), "mnemonic"));
                        });
  };
  if (str(obj(Binding), "kind") != "UNSUPPORTED" ||
      (!HasPartial(P.old) && !HasPartial(P.now)))
    return Binding;
  O Place;
  auto Kept = bindTiers(P, Analysis, Place, Profile, ComposeRegions,
                        /*Partial=*/true);
  if (str(obj(Kept), "kind") == "UNSUPPORTED")
    return Binding;
  Location = std::move(Place);
  return Kept;
}

// Use the instructions of the input file in the binding and the report.
static void restoreLocation(V &Binding, O &Location,
                            const ExpandedPair &Expanded, const Pair &P) {
  restoreAccesses(Binding, Expanded.Origin);
  if (auto *Gaps = Location.getArray("gaps"))
    for (auto &Gap : *Gaps)
      if (auto *Item = Gap.getAsArray(); Item && Item->size() == 3)
        (*Item)[1] =
            Expanded.Origin[(*Item)[0] == "new"].at(integer((*Item)[1]));
  auto Row = Location.getInteger("mi");
  if (!Row)
    return;
  bool New = Location.getString("side") == "new";
  unsigned I = Expanded.Origin[New].at(*Row);
  const auto &MI =
      obj(array(object(obj(New ? P.now : P.old), "facts"), "mi")[I]);
  Location["mi"] = I;
  Location["opcode"] = str(MI, "mnemonic");
  Location["instruction"] = O(MI);
}

static V bindSteps(const Pair &P, const O &Analysis, O &Location,
                   StringRef Profile, bool ComposeRegions, bool Exact) {
  auto Expanded = expandOperations(P, Analysis, Exact);
  if (!Expanded)
    return bindExpanded(P, Analysis, Location, Profile, ComposeRegions);
  auto IsUnsupported = [](const V &B) {
    return str(obj(B), "kind") == "UNSUPPORTED";
  };
  // An atomic access outside the changed region needs no model.
  if (Expanded->Atomics) {
    O Whole;
    auto Binding = bindExpanded(P, Analysis, Whole, Profile, ComposeRegions);
    if (!IsUnsupported(Binding)) {
      Location = std::move(Whole);
      return Binding;
    }
  }
  if (!Expanded->Unsupported.empty()) {
    Location = std::move(Expanded->Location);
    return O{{"kind", "UNSUPPORTED"}, {"reason", Expanded->Unsupported}};
  }
  auto Binding = bindExpanded(Expanded->Pairing, Expanded->Analysis, Location,
                              Profile, ComposeRegions);
  restoreLocation(Binding, Location, *Expanded, P);
  if (!Expanded->Unproved.empty() && !IsUnsupported(Binding))
    return O{{"kind", "UNKNOWN"}, {"reason", Expanded->Unproved}};
  auto &Result = *Binding.getAsObject();
  if (Expanded->Atomics) {
    if (auto *Sides = Result.getArray("effects")) {
      const auto *Old = obj((*Sides)[0]).get("accesses");
      const auto *New = obj((*Sides)[1]).get("accesses");
      if (!Old || !New || *Old != *New)
        return O{{"kind", "UNSUPPORTED"},
                 {"reason", "unresolved atomic access"}};
      for (unsigned Side : {0u, 1u})
        (*(*Sides)[Side].getAsObject())["accessNames"] =
            std::move(Expanded->AccessNames[Side]);
    }
    Result["atomics"] = std::move(*Expanded->Atomics);
  }
  if (!Expanded->Launch.empty() && !IsUnsupported(Binding))
    Result["launch"] = std::move(Expanded->Launch);
  if (!Expanded->FreeOrder.empty())
    Result["freeOrder"] = std::move(Expanded->FreeOrder);
  if (Expanded->OpenRanges)
    Result["openRanges"] = A{"G_MEMCPY_INLINE"};
  if (Expanded->WideCopy)
    Result["copies"] =
        "a copy moves each part of its source as one value, so a "
        "part with an undefined byte is undefined";
  return Binding;
}

// If the steps of an exact intrinsic have no binding, the preservation tier can
// still compare the two functions. This needs no value of the intrinsic. The
// second attempt is a complete one for all other operations, with the same
// expansions, limits and notes.
static V bindIntrinsics(const Pair &P, const O &Analysis, O &Location,
                        StringRef Profile, bool ComposeRegions) {
  auto Binding = bindSteps(P, Analysis, Location, Profile, ComposeRegions,
                           /*Exact=*/true);
  if (str(obj(Binding), "kind") != "UNSUPPORTED")
    return Binding;
  auto Expanded = expandOperations(P, Analysis);
  if (!Expanded || !Expanded->Intrinsics)
    return Binding;
  O Place;
  auto Kept = bindSteps(P, Analysis, Place, Profile, ComposeRegions,
                        /*Exact=*/false);
  if (str(obj(Kept), "kind") == "UNSUPPORTED")
    return Binding;
  Location = std::move(Place);
  return Kept;
}

bool isLaunch(const O &Binding, const A &Inputs) {
  const auto *Launch = Binding.getArray("launch");
  if (!Launch)
    return true;
  const auto &Entry = array(Binding, "entry");
  if (Entry.size() != Inputs.size())
    return false;
  for (const auto &Input : *Launch) {
    auto Name = str(obj(Input), "reg");
    for (auto [Port, Value] : llvm::zip_equal(Entry, Inputs)) {
      const auto *Names = Port.getAsArray();
      auto Read = Names && !Names->empty() ? (*Names)[0].getAsString()
                                           : std::optional<StringRef>();
      if (!Read)
        return false;
      SmallVector<StringRef> Parts;
      Read->split(Parts, '_');
      if (!llvm::is_contained(Parts, Name))
        continue;
      // A part of a wider register has no number here.
      auto Word = Value.getAsUINT64();
      if (Parts.size() != 1 || !Word)
        return false;
      uint64_t Rest = *Word;
      for (const auto &Field : array(obj(Input), "fields")) {
        uint64_t Mask = integer(arr(Field)[0]);
        uint64_t Number = (*Word & Mask) >> llvm::countr_zero(Mask);
        if (Number > uint64_t(integer(arr(Field)[1])))
          return false;
        Rest &= ~Mask;
      }
      if (Rest)
        return false;
    }
  }
  return true;
}

// The smallest size of an object for a counterexample: it contains both ends of
// each sum with `inbounds`, and the accesses of the old side. With `Blocks`, it
// also contains the aligned block of each old load.
static uint64_t
neededObject(const std::array<ExpandedPair::ObjectRows, 2> &Sides, unsigned Old,
             unsigned Width, bool Blocks) {
  auto Ranges = Blocks ? Sides[Old].Blocks : Sides[Old].Accesses;
  for (const auto &Side : Sides)
    Ranges.insert(Ranges.end(), Side.Ends.begin(), Side.Ends.end());
  int64_t First = INT64_MAX, Last = INT64_MIN;
  for (auto [Offset, Bytes] : Ranges) {
    int64_t Start = SignExtend64(Offset, Width), End;
    if (AddOverflow<int64_t>(Start, Bytes, End))
      End = INT64_MAX;
    First = std::min(First, Start);
    Last = std::max(Last, End);
  }
  return std::min<uint64_t>(uint64_t(Last) - uint64_t(First), INT64_MAX);
}

// Put the object of the pointer into the binding: the register of the function
// entry with the pointer, and the registers of the sums. There is no object if
// the pointer is not one register of the function entry.
static bool stateObject(O &Binding, const ExpandedPair &Expanded) {
  A InBounds, Kept;
  std::optional<unsigned> Root, Width;
  for (unsigned Side : {0u, 1u}) {
    const auto &Rows = (*Expanded.Object)[Side];
    // The model with memory and floating-point operations has parts of blocks
    // in place of one program, and no object.
    const auto *Code = obj(array(Binding, "effects")[Side]).getArray("insts");
    if (!Code)
      return false;
    const A &Insts = *Code;
    auto Find = [&](unsigned Row) -> const A * {
      const A *Found = nullptr;
      for (const auto &Inst : Insts)
        if (integer(arr(Inst)[0]) == Row) {
          if (Found)
            return nullptr;
          Found = &arr(Inst);
        }
      return Found;
    };
    const A *Define = Find(Rows.Root);
    if (!Define || (*Define)[3] != "COPY")
      return false;
    const auto &Read = arr(arr((*Define)[4])[0]);
    if (Read[0] != "read" || integer(Read[2]) < EntryBase ||
        Read[1] != (*Define)[1])
      return false;
    unsigned Input = integer(Read[2]) - EntryBase, Bits = integer(Read[1]);
    if (Root.value_or(Input) != Input || Width.value_or(Bits) != Bits)
      return false;
    Root = Input;
    Width = Bits;
    for (auto [List, Sums] :
         {std::pair(&InBounds, &Rows.InBounds), std::pair(&Kept, &Rows.Kept)}) {
      A Registers;
      for (unsigned Row : *Sums) {
        // A missing sum is an error and not a sum without a flag.
        const A *Sum = Find(Row);
        if (!Sum || ((*Sum)[3] != "G_ADD" && (*Sum)[3] != "G_ADD!u") ||
            integer((*Sum)[1]) != Bits)
          return false;
        Registers.push_back((*Sum)[2]);
      }
      List->push_back(std::move(Registers));
    }
  }
  bool Blocks = bool(Binding.get("alignedBlocks"));
  Binding["object"] =
      O{{"root", *Root},
        {"width", *Width},
        {"inbounds", std::move(InBounds)},
        {"kept", std::move(Kept)},
        {"needs", A{neededObject(*Expanded.Object, 0, *Width, Blocks),
                    neededObject(*Expanded.Object, 1, *Width, Blocks)}}};
  return true;
}

// The pointer flags change no answer of another model. Their expansion refuses
// a function with a register without a value, so splitUndefined does not change
// such a function.
static V bindFlags(const Pair &P, const O &Analysis, O &Location,
                   StringRef Profile, bool ComposeRegions) {
  auto Binding = bindIntrinsics(P, Analysis, Location, Profile, ComposeRegions);
  if (str(obj(Binding), "kind") != "UNSUPPORTED")
    return Binding;
  // The pair of the next call has no loaded pointer that is only a value.
  if (auto Values = selectPointerValues(P, Analysis)) {
    if (!Values->Unsupported.empty())
      return O{{"kind", "UNSUPPORTED"}, {"reason", Values->Unsupported}};
    Location = {};
    Binding = bindFlags(Values->Pairing, Values->Analysis, Location, Profile,
                        ComposeRegions);
    restoreLocation(Binding, Location, *Values, P);
    return Binding;
  }
  O Place;
  if (auto Divided = selectDivided(P, Analysis)) {
    auto Checked = bindExpanded(Divided->Pairing, Divided->Analysis, Place,
                                Profile, /*ComposeRegions=*/false);
    if (str(obj(Checked), "kind") == "UNSUPPORTED" ||
        (Divided->Object && !stateObject(*Checked.getAsObject(), *Divided)))
      return Binding;
    Location = std::move(Place);
    return Checked;
  }
  auto Expanded = expandPointerFlags(P, Analysis);
  if (!Expanded || !Expanded->Unsupported.empty())
    return Binding;
  auto Checked = bindExpanded(Expanded->Pairing, Expanded->Analysis, Place,
                              Profile, /*ComposeRegions=*/false);
  if (str(obj(Checked), "kind") == "UNSUPPORTED")
    return Binding;
  restoreLocation(Checked, Place, *Expanded, P);
  Location = std::move(Place);
  return Checked;
}

static V bindPointers(const Pair &P, const O &Analysis, O &Location,
                      StringRef Profile, bool ComposeRegions) {
  auto Expanded = expandShortPointers(P, Analysis);
  if (!Expanded)
    return bindFlags(P, Analysis, Location, Profile, ComposeRegions);
  auto Binding = bindFlags(Expanded->Pairing, Expanded->Analysis, Location,
                           Profile, /*ComposeRegions=*/false);
  restoreLocation(Binding, Location, *Expanded, P);
  // The claim of a memory pair has the limit of 32 bits, and the model of
  // floating-point operations has shortObjects. No other model has a check.
  auto Found = findShortObjects(Expanded->Pairing);
  const auto &B = obj(Binding);
  if ((Found[0] || Found[1]) && hasClaim(B) && !B.get("objectAccesses") &&
      !isFloatFlow(B))
    return O{{"kind", "UNSUPPORTED"},
             {"reason", "two accesses through a pointer of address space 6 in "
                        "this model"}};
  return Binding;
}

// Are the two functions equal if each virtual register has the number of its
// first operand? This test is trusted: bindGMIR uses it to select a claim for
// two equal functions (docs/supported.md).
static bool equalFunctions(const Pair &P) {
  if (field(obj(P.old), "module") != field(obj(P.now), "module"))
    return false;
  O Sides[2];
  for (unsigned Side : {0u, 1u}) {
    const auto &Facts = object(obj(Side ? P.now : P.old), "facts");
    std::map<int64_t, unsigned> Number;
    A Rows, Registers;
    std::map<int64_t, const O *> Info;
    for (const auto &Item : array(Facts, "vregs"))
      Info.emplace(num(obj(Item), "vreg"), &obj(Item));
    for (const auto &Item : array(Facts, "mi")) {
      O MI = obj(Item);
      for (auto &Arg : *MI.getArray("operands")) {
        auto &Op = *Arg.getAsObject();
        auto Reg = Op.getInteger("vreg");
        if (!Reg)
          continue;
        auto [It, Fresh] = Number.try_emplace(*Reg, Number.size());
        Op["vreg"] = It->second;
        auto Known = Info.find(*Reg);
        if (Known == Info.end())
          return false;
        if (Fresh)
          Registers.push_back(A{field(*Known->second, "llt"),
                                field(*Known->second, "bank"),
                                field(*Known->second, "class")});
      }
      Rows.push_back(std::move(MI));
    }
    Sides[Side] = Facts;
    Sides[Side]["mi"] = std::move(Rows);
    Sides[Side]["vregs"] = std::move(Registers);
    Sides[Side].erase("properties");
  }
  return Sides[0] == Sides[1];
}

// How many values a register of an AMDGPU function has for the wave.
enum class LaneValues {
  Unknown, // The register has no bank and no class.
  One,     // SGPR
  Each,    // VGPR, AGPR or VCC: each lane has a value.
  Other    // A class that is not in the table below.
};
static LaneValues laneValues(StringRef Name) {
  if (Name.empty())
    return LaneValues::Unknown;
  for (StringRef Prefix : {"SGPR", "SReg_"})
    if (Name.starts_with(Prefix))
      return LaneValues::One;
  for (StringRef Prefix : {"VGPR", "VReg_", "AGPR", "AReg_", "AV_", "VCC"})
    if (Name.starts_with(Prefix))
      return LaneValues::Each;
  return LaneValues::Other;
}

// The operations that can write a register of the bank SGPR. This list is
// closed: a new operation is refused until it has a reason here. An entry must
// have this property: if each register operand has one value for the wave, the
// result has one value for the wave. So no entry reads the number of the lane,
// the memory, an event, or a state that can be different in two lanes.
static bool hasUniformResult(StringRef Name) {
  static const std::set<StringRef> Names = {
      // A literal.
      "G_CONSTANT", "G_FCONSTANT",
      // No value is known, but the register can hold only one.
      "G_IMPLICIT_DEF", "G_FREEZE",
      // The bits of the operands in another order, length or type. An extension
      // with free bits also writes one value.
      "COPY", "G_BITCAST", "G_TRUNC", "G_ANYEXT", "G_ZEXT", "G_SEXT",
      "G_SEXT_INREG", "G_MERGE_VALUES", "G_UNMERGE_VALUES", "G_BUILD_VECTOR",
      "G_BUILD_VECTOR_TRUNC", "G_CONCAT_VECTORS", "G_INSERT_VECTOR_ELT",
      "G_EXTRACT_VECTOR_ELT", "G_INTTOPTR",
      // The value of the operand, or poison if the value does not have the
      // stated property.
      "G_ASSERT_ALIGN", "G_ASSERT_SEXT", "G_ASSERT_ZEXT",
      // One of two operands. The condition is an operand too.
      "G_SELECT",
      // Integer arithmetic.
      "G_ADD", "G_SUB", "G_MUL", "G_UMULH", "G_UADDSAT", "G_USUBSAT",
      "G_SADDSAT", "G_SSUBSAT", "G_BSWAP", "G_PTR_ADD", "G_UADDO", "G_UADDE",
      "G_USUBO", "G_USUBE", "G_AND", "G_OR", "G_XOR", "G_SHL", "G_LSHR",
      "G_ASHR", "G_ICMP", "G_SMIN", "G_SMAX", "G_UMIN", "G_UMAX", "G_CTPOP",
      "G_ABS", "G_FSHR", "G_CTLZ", "G_CTTZ", "G_CTLZ_ZERO_POISON",
      "G_CTTZ_ZERO_POISON",
      // These two change only the sign bit. They read no state of the wave and
      // raise no exception.
      "G_FNEG", "G_FABS",
      // The low byte as an f32. Each such value is exact and normal or zero, so
      // the operation does not read the rounding mode or the denormal mode.
      "G_AMDGPU_CVT_F32_UBYTE0",
      // Reads the operands and MODE. MODE has one value for a wave. A claim has
      // the denormal mode of the function, which must be equal on both sides,
      // and the default rounding mode.
      "G_FPEXT", "G_FCANONICALIZE", "G_FCMP", "G_FSQRT", "G_FCEIL", "G_FFLOOR",
      "G_INTRINSIC_TRUNC", "G_FMA", "G_FMAD", "G_FMINNUM_IEEE",
      "G_FMAXNUM_IEEE",
      // A field of the first operand. S_BFE_I32 and S_BFE_U32 also write SCC.
      "G_SBFX", "G_UBFX", "S_BFE_I32", "S_BFE_U32"};
  return Names.count(Name);
}

// A literal is equal in all lanes, also in a register without a bank. The
// legalizer makes such a register in a function that has banks. Return the
// registers that have one definition, and this definition is a literal. A
// register without a bank that has another definition, for example a COPY of a
// literal, can be different in each lane.
static std::set<int64_t> findLiterals(const O &Facts) {
  std::map<int64_t, unsigned> Definitions;
  std::set<int64_t> Literals;
  for (const auto &Row : array(Facts, "mi")) {
    const auto &MI = obj(Row);
    auto Name = str(MI, "mnemonic");
    for (const auto &Arg : array(MI, "operands")) {
      const auto &Op = obj(Arg);
      auto Reg = Op.getInteger("vreg");
      if (!Reg || !Op.get("def") || !flag(Op, "def"))
        continue;
      ++Definitions[*Reg];
      if (Name == "G_CONSTANT" || Name == "G_FCONSTANT")
        Literals.insert(*Reg);
    }
  }
  for (auto [Reg, Count] : Definitions)
    if (Count != 1)
      Literals.erase(Reg);
  return Literals;
}

// The operations that read a value of another lane. The operand can be
// different in each lane. project() makes the claim and has these conditions:
// llvm.amdgcn.readfirstlane and llvm.amdgcn.readlane need the model of the
// wave, which takes the value of the lane that the instruction selects. The
// selector of readlane must be a COPY of a physical SGPR. The two other
// operations need an operand in the set Uniform. No other intrinsic can write
// an SGPR.
static bool readsLane(StringRef Name, const A &Operands) {
  return Name == "G_AMDGPU_READANYLANE" || Name == "G_AMDGPU_COPY_SCC_VCC" ||
         (Name == "G_INTRINSIC_CONVERGENT" &&
          llvm::any_of(Operands, [](const V &Op) {
            auto ID = obj(Op).getInteger("intrinsicID");
            return ID == Intrinsic::amdgcn_readfirstlane ||
                   ID == Intrinsic::amdgcn_readlane;
          }));
}

// The number of the operand with the address of a memory operand. The list has
// each operation that a model of the memory accepts: such a model has only
// G_LOAD and G_STORE, and the expansion makes them from the other operations.
// It also has the operations of Opaque.cpp with one address operand.
// There is no result for an operation that is not in this list, for example an
// intrinsic. A claim can have it only as an event without a meaning: it is
// equal on both sides, and the claim says nothing about its address.
static std::optional<unsigned> addressOperand(StringRef Name, unsigned Access) {
  if (Name == "G_MEMCPY" || Name == "G_MEMCPY_INLINE" || Name == "G_MEMMOVE")
    return Access;
  if (Access)
    return std::nullopt;
  if (Name == "G_MEMSET" || Name == "G_MEMSET_INLINE" || Name == "G_BZERO" ||
      Name == "G_PREFETCH" || Name == "G_VASTART")
    return 0;
  if (Name == "G_LOAD" || Name == "G_SEXTLOAD" || Name == "G_ZEXTLOAD" ||
      Name == "G_STORE" || Name == "G_ATOMIC_CMPXCHG" || Name == "G_VAARG" ||
      Name == "G_AMDGPU_ATOMIC_CMPXCHG" || Name.starts_with("G_ATOMICRMW_"))
    return 1;
  if (Name == "G_ATOMIC_CMPXCHG_WITH_SUCCESS" || Name == "G_INDEXED_LOAD" ||
      Name == "G_INDEXED_SEXTLOAD" || Name == "G_INDEXED_ZEXTLOAD" ||
      Name == "G_INDEXED_STORE")
    return 2;
  return std::nullopt;
}

// The type of the address register names an address space, and the memory
// operand also names one. The type decides which memory the instruction
// accesses, and most models read the memory operand. So a claim needs equal
// address spaces. The verifier of LLVM has this rule only for the block
// operations. One real pass does not keep the two equal: the legalizer makes a
// pointer of the space 6 a pointer of the space 4. bindGMIR() gives the facts
// after expandShortPointers() if this function accepts the pair: each access
// through the cast of such a pointer then has the space 4 in the type and in
// the memory operand. Return the first instruction of an AMDGPU function that
// does not obey the rule.
static std::optional<std::pair<unsigned, std::string>>
findSpaceError(const O &Facts) {
  if (!Triple(str(Facts, "triple")).isAMDGCN())
    return std::nullopt;
  std::map<int64_t, unsigned> Spaces;
  for (const auto &Item : array(Facts, "vregs")) {
    const auto &Reg = obj(Item);
    unsigned Space;
    if (const auto *Pointer = Reg.getObject("pointer")) {
      if (!Pointer->get("lanes"))
        Spaces.emplace(num(Reg, "vreg"), num(*Pointer, "addressSpace"));
    } else if (auto Type = Reg.getString("llt").value_or("");
               Type.consume_front("p") && !Type.getAsInteger(10, Space)) {
      // A capture of an older tool has only the type.
      Spaces.emplace(num(Reg, "vreg"), Space);
    }
  }
  for (auto [I, Row] : llvm::enumerate(array(Facts, "mi"))) {
    const auto &MI = obj(Row);
    const auto &Operands = array(MI, "operands");
    auto Name = str(MI, "mnemonic");
    for (auto [K, Mem] : llvm::enumerate(array(MI, "memory"))) {
      auto Index = addressOperand(Name, K);
      if (!Index)
        continue;
      std::optional<int64_t> Reg;
      if (*Index < Operands.size())
        Reg = obj(Operands[*Index]).getInteger("vreg");
      auto Space = Reg ? Spaces.find(*Reg) : Spaces.end();
      if (Space == Spaces.end())
        return std::pair(unsigned(I),
                         "no address register of a known type for " + Name);
      if (Space->second != num(obj(Mem), "addressSpace"))
        return std::pair(
            unsigned(I),
            std::string("the memory operand and the pointer name different "
                        "address spaces"));
    }
  }
  return std::nullopt;
}

// A physical SGPR has one value for the wave, also in a function without
// register banks. findLaneError() checks the registers that have a bank. This
// function follows each value that can be different in two lanes through the
// other registers. Such a value comes from
// - a register that is not an SGPR, for example $vgpr0,
// - an access to memory, also if the address is equal in all lanes: another
//   agent can write between the accesses of two lanes,
// - an operation that can read more than its operands: an intrinsic, a target
//   instruction that is not in the list above, or an instruction for which LLVM
//   has one of the properties mayLoad, mayStore, isCall and hasSideEffects, for
//   example G_READ_REGISTER and G_GET_ROUNDING. LLVM does not give one of these
//   properties to G_ADDRSPACE_CAST, but its result can be different in each
//   lane for the same operand: see SIInstrInfo::getGenericValueUniformity. Each
//   other generic instruction calculates its result from its operands, or from
//   a state that has one value for the wave,
// - G_IMPLICIT_DEF, if the register does not have the bank SGPR: each lane can
//   have another undefined value, also after G_FREEZE. An operand with the flag
//   undef is the same. LLVM permits this flag only on a register with a class,
// - G_PHI, if a branch of the function can be different in two lanes. The
//   condition or the target of the branch decides this (isBranchOperand).
// The IR translator obeys the rule: it makes llvm.amdgcn.readfirstlane before
// it writes a return value to an SGPR. Return the first write that does not
// obey it. After a branch that can be different in two lanes, each write of an
// SGPR in another block than the first is refused.
static std::optional<std::pair<unsigned, std::string>>
findUniformWrite(const O &Facts, const std::map<int64_t, std::string> &Banks) {
  const auto &Rows = array(Facts, "mi");
  std::map<int64_t, std::string> Varying;
  std::string Branch;
  auto FromOperands = [&](unsigned I, const O &MI,
                          bool OnlyBranch = false) -> std::string {
    for (auto [K, Arg] : llvm::enumerate(array(MI, "operands"))) {
      const auto &Op = obj(Arg);
      if (!Op.get("def") || flag(Op, "def") ||
          (OnlyBranch && !isBranchOperand(MI, K)))
        continue;
      if (auto Reg = Op.getInteger("vreg")) {
        if (Op.getBoolean("undef").value_or(false) &&
            laneValues(Banks.at(*Reg)) != LaneValues::One)
          return ("an undefined operand at MI #" + Twine(I)).str();
        if (auto It = Varying.find(*Reg); It != Varying.end())
          return It->second;
      } else if (auto Name = Op.getString("phys").value_or("");
                 !Name.empty() && laneValues(Name) != LaneValues::One)
        return Name.str();
    }
    return "";
  };
  auto FromResult = [&](unsigned I, const O &MI) -> std::string {
    auto Text = str(MI, "mnemonic");
    StringRef Name = Text;
    if (readsLane(Name, array(MI, "operands")))
      return "";
    bool Generic = Name.starts_with("G_") && Name != "G_INTRINSIC" &&
                   Name != "G_INTRINSIC_CONVERGENT" &&
                   !Name.starts_with("G_AMDGPU_");
    if (num(MI, "mmoCount") || flag(MI, "load") || flag(MI, "store") ||
        flag(MI, "call") || flag(MI, "sideEffects") ||
        Name == "G_IMPLICIT_DEF" || Name == "G_ADDRSPACE_CAST" ||
        (!Generic && !hasUniformResult(Name)))
      return (Name + " at MI #" + Twine(I)).str();
    return Name == "G_PHI" && !Branch.empty() ? Branch : FromOperands(I, MI);
  };
  for (bool Changed = true; Changed;) {
    Changed = false;
    for (auto [I, Row] : llvm::enumerate(Rows)) {
      const auto &MI = obj(Row);
      if (flag(MI, "debug"))
        continue;
      if (Branch.empty()) {
        Branch = FromOperands(I, MI, /*OnlyBranch=*/true);
        Changed |= !Branch.empty();
      }
      auto Source = FromResult(I, MI);
      if (Source.empty())
        continue;
      for (const auto &Arg : array(MI, "operands")) {
        const auto &Op = obj(Arg);
        auto Reg = Op.getInteger("vreg");
        if (Reg && flag(Op, "def") &&
            laneValues(Banks.at(*Reg)) != LaneValues::One)
          Changed |= Varying.try_emplace(*Reg, Source).second;
      }
    }
  }
  for (auto [I, Row] : llvm::enumerate(Rows)) {
    const auto &MI = obj(Row);
    for (const auto &Arg : array(MI, "operands")) {
      const auto &Op = obj(Arg);
      auto Name = Op.getString("phys").value_or("");
      if (Name.empty() || !flag(Op, "def") ||
          laneValues(Name) == LaneValues::Each)
        continue;
      auto Source = FromResult(I, MI);
      bool Value = !Source.empty();
      if (!Value && num(MI, "bb") != num(obj(Rows.front()), "bb"))
        Source = Branch;
      if (!Source.empty())
        return std::pair(
            unsigned(I),
            ("the uniform register " + Name +
             (Value ? " gets a value" : " is written after a branch") +
             " that can be different in each lane: it depends on " + Source)
                .str());
    }
  }
  return std::nullopt;
}

// The claim about an AMDGPU function is about one lane. A register of the bank
// SGPR has one value for the wave. So an instruction can write such a register
// only if its operation is in the list above and each register that it reads
// also has one value for the wave: it has the bank SGPR, or it has no bank and
// its one definition is a literal. Check the instructions of the capture: the
// steps before project() can remove a register or give it another bank. The
// registers decide if the rule applies, and not a property of the function: a
// register can have a bank or a class before the bank selection. Return the
// first instruction that does not obey the rule.
//
// CommonContext is true for a claim of bindStoreContext(). The loads of this
// claim are in an equal prefix of the two functions, and the claim is about
// each value that the prefix can give. So it assumes nothing about a store of
// another lane or another thread before or after a load. The functions have
// only one store, after all loads. Two operations can write an SGPR there:
// - G_LOAD, if the address has one value for the wave and the memory is equal
//   for all lanes. This is so for the address spaces 1 (global) and 4
//   (constant). Each lane has its own memory in the address space 5 (private),
//   and a flat address (0) can be private. The type of the address register
//   and the memory operand must name the same space.
// - G_FMUL. Its result is a function of the operands and the register MODE, and
//   the wave has one register MODE. It is not in the list above, because no
//   function of another model needs it there.
static std::optional<std::pair<unsigned, std::string>>
findLaneError(const O &Facts, bool CommonContext) {
  auto Properties = str(Facts, "properties");
  StringRef Props(Properties);
  // bindSelected() has the model of selected instructions. It reads the
  // register classes, and it has only VGPRs.
  if (!Triple(str(Facts, "triple")).isAMDGCN() || Props.contains(", Selected"))
    return std::nullopt;
  // After the bank selection, each register has a bank.
  bool Complete =
      Props.contains("Legalized") && Props.contains("RegBankSelected");
  bool Banked = Complete;
  auto OtherSpace = findSpaceError(Facts);
  std::map<int64_t, std::string> Banks;
  for (const auto &Item : array(Facts, "vregs")) {
    const auto &Reg = obj(Item);
    auto Bank = Reg.getString("bank").value_or("");
    if (Bank.empty())
      Bank = Reg.getString("class").value_or("");
    Banked |= !Bank.empty();
    Banks.emplace(num(Reg, "vreg"), Bank.str());
  }
  auto Literals = findLiterals(Facts);
  for (auto [I, Row] : llvm::enumerate(array(Facts, "mi"))) {
    const auto &MI = obj(Row);
    auto Name = str(MI, "mnemonic");
    const auto &Operands = array(MI, "operands");
    bool ReadsLane = readsLane(Name, Operands);
    bool NeedsBanks = ReadsLane && Name != "G_INTRINSIC_CONVERGENT";
    if (flag(MI, "debug") || (!Banked && !NeedsBanks))
      continue;
    bool Scalar = false, Varying = false;
    for (auto [K, Arg] : llvm::enumerate(Operands)) {
      const auto &Op = obj(Arg);
      if (auto Called = Op.getString("intrinsic"))
        Name = Called->str();
      if (!Op.get("def"))
        continue;
      auto Reg = Op.getInteger("vreg");
      auto Values = laneValues(Reg ? StringRef(Banks[*Reg])
                                   : Op.getString("phys").value_or(""));
      if (Values == LaneValues::Unknown && (Complete || NeedsBanks))
        return std::pair(unsigned(I), std::string("missing register bank"));
      if (flag(Op, "def"))
        Scalar |= Values == LaneValues::One || Values == LaneValues::Other;
      // The source of a lane read can be different in each lane. The next
      // operand of llvm.amdgcn.readlane selects the lane.
      else if (!ReadsLane || K > 2)
        Varying |=
            Values != LaneValues::One &&
            !(Values == LaneValues::Unknown && Reg && Literals.count(*Reg));
    }
    if (!Scalar)
      continue;
    auto Error = [Index = unsigned(I)](const Twine &Why) {
      return std::pair(Index, Why.str());
    };
    if (num(MI, "mmoCount") || flag(MI, "load") || flag(MI, "store")) {
      bool Shared = llvm::all_of(array(MI, "memory"), [](const V &Mem) {
        auto Space = obj(Mem).getInteger("addressSpace");
        return Space == 1 || Space == 4;
      });
      if (CommonContext && Name == "G_LOAD" && !flag(MI, "store") && !Varying &&
          num(MI, "mmoCount") == 1 && array(MI, "memory").size() == 1 &&
          Shared && !OtherSpace)
        continue;
      return Error("SGPR result of a memory access");
    }
    if (Varying)
      return Error("lane-varying input to scalar bank");
    if (ReadsLane)
      continue;
    if (!hasUniformResult(Name) && !(CommonContext && Name == "G_FMUL"))
      return Error("SGPR result of an operation that is not known to be "
                   "uniform: " +
                   Name);
  }
  return findUniformWrite(Facts, Banks);
}

static bool isBound(const V &Binding) {
  auto Kind = str(obj(Binding), "kind");
  return Kind != "UNSUPPORTED" && Kind != "UNKNOWN" && Kind != "NO_GMIR_CHANGE";
}

// A proof must hold for the most behaviors of the new side and the fewest of
// the old side, and a counterexample for the opposite. If the readings of an
// undefined value differ, the binding has the program pair of the proof, and
// the pair of the counterexample in the key "refutation". "conclusions" names
// the answers that the binding can give.
static V bindReadings(const Pair &P, const O &Analysis, O &Location,
                      StringRef Profile, bool ComposeRegions) {
  UndefinedReading Readings[2];
  bool Divides = false;
  auto Bind = [&](bool EveryOld, bool EveryNew, O &Place) -> V {
    UndefinedReading Again[2];
    auto Split = splitUndefined(P, Analysis, {EveryOld, EveryNew}, Again);
    if (!EveryOld && !EveryNew)
      for (unsigned Side : {0u, 1u})
        Readings[Side] = Again[Side];
    if (!Split)
      return bindPointers(P, Analysis, Place, Profile, ComposeRegions);
    Divides = true;
    if (!Split->Unsupported.empty()) {
      Place = std::move(Split->Location);
      return O{{"kind", "UNSUPPORTED"}, {"reason", Split->Unsupported}};
    }
    auto Binding = bindFlags(Split->Pairing, Split->Analysis, Place, Profile,
                             ComposeRegions);
    restoreLocation(Binding, Place, *Split, P);
    return Binding;
  };
  auto Locate = [&](bool New, unsigned Row) {
    const auto &MI =
        obj(array(object(obj(New ? P.now : P.old), "facts"), "mi")[Row]);
    Location = O{{"side", New ? "new" : "old"},
                 {"mi", Row},
                 {"block", "bb." + std::to_string(num(MI, "bb"))},
                 {"opcode", str(MI, "mnemonic")},
                 {"instruction", O(MI)}};
  };
  auto Binding = Bind(false, false, Location);
  if (!isBound(Binding))
    return Binding;
  const auto *Memory = obj(Binding).getObject("memory");
  bool CommonContext = Memory && Memory->getString("model") == "common-context";
  for (bool New : {false, true})
    if (auto Error = findLaneError(object(obj(New ? P.now : P.old), "facts"),
                                   CommonContext)) {
      Locate(New, Error->first);
      return O{{"kind", "UNSUPPORTED"}, {"reason", Error->second}};
    }
  // One model has no address space: both functions start with the same volatile
  // load from the same unspecified address, and the claim is about each value
  // that this load can give. LLVM's tests have it with a memory operand that
  // does not name the space of the pointer.
  bool SameRead = Memory && Memory->getString("model") == "volatile-fp-choice";
  auto Differs = [](const UndefinedReading &R) { return R.Every || R.Trap; };
  // The expansion refuses a pair with another access to the space 6, and then
  // this check reads the captured functions. It also reads them if a claim can
  // be about the functions from splitUndefined(), which have no expansion.
  std::optional<ExpandedPair> Short;
  if (!Divides && !Differs(Readings[0]) && !Differs(Readings[1]))
    Short = expandShortPointers(P, Analysis);
  const Pair &Accesses = Short ? Short->Pairing : P;
  for (bool New : {false, true})
    if (auto Error =
            SameRead
                ? std::nullopt
                : findSpaceError(object(
                      obj(New ? Accesses.now : Accesses.old), "facts"))) {
      Locate(New, Short ? Short->Origin[New].at(Error->first) : Error->first);
      return O{{"kind", "UNSUPPORTED"}, {"reason", Error->second}};
    }
  // bindRegisterBytes counts the uses of each byte.
  if (const auto *Dag = obj(Binding).getObject("dag"))
    if (Dag->getString("model") == "registerBytes")
      return Binding;
  for (bool New : {false, true})
    if (auto Shared =
            sharedUndefined(object(obj(New ? P.now : P.old), "facts"))) {
      Locate(New, Shared->first);
      return O{{"kind", "UNSUPPORTED"},
               {"reason", str(object(Location, "instruction"), "mnemonic") +
                              ": " + Shared->second}};
    }
  if (!Differs(Readings[0]) && !Differs(Readings[1]))
    return Binding;
  bool New = !Differs(Readings[0]);
  auto Reason = (New ? "new " : "old ") + Readings[New].Reason;
  auto Kind = str(obj(Binding), "kind");
  if (Kind != "Choice" && Kind != "Memory") {
    Locate(New, Readings[New].Row);
    return O{{"kind", "UNSUPPORTED"}, {"reason", Readings[New].Reason}};
  }
  auto Finish = [&](V Result, StringRef Conclusions) {
    auto &B = *Result.getAsObject();
    B["undefinedUses"] = Reason;
    B["conclusions"] = Conclusions.str();
    // The programs of a proof and of a counterexample are different, so a
    // region has no claim of its own.
    B["regions"] = A{};
    return Result;
  };
  // Each reading gives two equal functions the same behaviors.
  if (equalFunctions(P))
    return Finish(std::move(Binding), "equal");
  // Undefined behavior on the new side has no proof, and on the old side no
  // counterexample.
  std::optional<V> Pairs[2];
  for (bool Refute : {false, true}) {
    if (Readings[!Refute].Trap)
      continue;
    O Place;
    auto Found = Readings[!Refute].Every
                     ? Bind(/*EveryOld=*/Refute, /*EveryNew=*/!Refute, Place)
                     : Binding;
    if (isBound(Found) && str(obj(Found), "kind") == Kind)
      Pairs[Refute] = std::move(Found);
  }
  if (Pairs[0] && Pairs[1]) {
    auto Result = Finish(std::move(*Pairs[0]), "both");
    (*Result.getAsObject())["refutation"] =
        Finish(std::move(*Pairs[1]), "refutation");
    return Result;
  }
  if (Pairs[0])
    return Finish(std::move(*Pairs[0]), "proof");
  if (Pairs[1])
    return Finish(std::move(*Pairs[1]), "refutation");
  Locate(New, Readings[New].Row);
  return O{{"kind", "UNKNOWN"}, {"reason", undefinedReason(Reason)}};
}

// No model reads some flags that can make a result poison (modeledFlags). Then
// the program of this side has fewer poison results than the function:
// - On the new side a claim says too much, so there is no claim.
// - On the old side a proof is for a stronger statement, so it stays. But the
//   old result can be poison for the inputs of a counterexample, so there is no
//   search. The key "ignoredFlag" says this.
V bindGMIR(const Pair &P, const O &Analysis, O &Location, StringRef Profile,
           bool ComposeRegions) {
  auto Binding = bindReadings(P, Analysis, Location, Profile, ComposeRegions);
  if (!isBound(Binding))
    return Binding;
  const auto &New = object(obj(P.now), "facts");
  if (auto Flag = findUnmodeledFlag(New, obj(Binding), /*New=*/true)) {
    const auto &MI = obj(array(New, "mi")[Flag->first]);
    Location = O{{"side", "new"},
                 {"mi", Flag->first},
                 {"block", "bb." + std::to_string(num(MI, "bb"))},
                 {"opcode", str(MI, "mnemonic")},
                 {"instruction", O(MI)}};
    return O{{"kind", "UNSUPPORTED"},
             {"reason", unmodeledFlagReason(Flag->second)}};
  }
  if (auto Flag = findUnmodeledFlag(object(obj(P.old), "facts"), obj(Binding),
                                    /*New=*/false)) {
    auto &B = *Binding.getAsObject();
    B["ignoredFlag"] = Flag->second;
    if (auto *Refutation = B.getObject("refutation"))
      (*Refutation)["ignoredFlag"] = Flag->second;
    // A region has its own claim, and its result can be poison too.
    if (B.get("regions"))
      B["regions"] = A{};
  }
  return Binding;
}

std::string undefinedReason(StringRef Uses) {
  return ("no proof and no counterexample that is right in each LLVM reading "
          "of an undefined value: " +
          Uses)
      .str();
}

bool selectsSource(const O &Binding) {
  return Binding.getString("frexp") == "source-specialization" ||
         Binding.get("sourceNumberChoices") || Binding.get("freeOrder") ||
         Binding.get("openRanges") || Binding.get("approximate") ||
         Binding.get("deviceResult");
}

bool needsReverseBinding(const O &Binding) {
  // The proof of a removed load needs the rewrite of the other operations. The
  // binding of an added load does not have it.
  if (Binding.get("separateReads") &&
      !obj(array(Binding, "effects")[0]).get("loads"))
    return true;
  // The programs of the two directions are different.
  if (Binding.get("undefinedUses"))
    return true;
  auto Choices = Binding.getString("fixChoices");
  return Binding.getString("fixExtensions") == "paired" ||
         Choices == "paired" || Choices == "freeze" ||
         Choices == "returned-freeze";
}

void reverseEffects(O &Binding) {
  auto &Effects = *Binding.getArray("effects");
  std::swap(Effects[0], Effects[1]);
  if (auto *Object = Binding.getObject("object"))
    for (const char *Key : {"inbounds", "kept", "needs"}) {
      auto &Sums = *Object->getArray(Key);
      std::swap(Sums[0], Sums[1]);
    }
  for (const char *Key :
       {"cuts", "objectAccesses", "objectHoles", "shortObjects"})
    if (auto *Sides = Binding.getArray(Key))
      std::swap((*Sides)[0], (*Sides)[1]);
  if (const auto *Dag = Binding.getObject("dag")) {
    A Roots;
    for (const auto &Pair : array(*Dag, "outputs"))
      Roots.push_back(A{arr(Pair)[1], arr(Pair)[0]});
    auto Swapped =
        Canonical{array(*Dag, "nodes")}.dag(array(*Dag, "inputs"), Roots);
    Binding["dag"] = std::move(Swapped);
  }
}
} // namespace mir
