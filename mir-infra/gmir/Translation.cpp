//===- Translation.cpp - Compare IR with an IRTranslator snapshot ---------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#include "IRFacts.h"
#include "TextMIR.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/AsmParser/LLLexer.h"
#include "llvm/AsmParser/Parser.h"
#include "llvm/CodeGen/MachineInstr.h"
#include "llvm/IR/GetElementPtrTypeIterator.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Verifier.h"
#include "llvm/Support/MathExtras.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Support/YAMLParser.h"

namespace mir {
namespace {
struct ABIPort {
  std::string Reg, Type, HighReg;
};

struct Translation {
  std::map<std::string, ABIPort> Inputs;
  std::map<std::string, std::string> Globals;
  ABIPort Output;
  std::string ReturnType;
  std::string Header, Reference, Actual;
  DenseMap<const Value *, std::string> Values;
  unsigned Next = 0;

  std::string emit(StringRef Ty, const Twine &Op) {
    auto Reg = "%ref" + utostr(Next++);
    Reference += (Reg + ":_(" + Ty + ") = " + Op + "\n").str();
    return Reg;
  }

  std::string operand(const Value *Val) const {
    if (auto *C = dyn_cast<ConstantInt>(Val))
      return "i" + utostr(C->getBitWidth()) + " " +
             toString(C->getValue(), 10, true);
    return Values.lookup(Val);
  }

  bool gep(const GetElementPtrInst &G, const DataLayout &DL);
  StringRef lower(const Function &F, const DataLayout &DL, const Triple &Target,
                  const A *Live = nullptr);
  StringRef bind(const O &MF);
  // The address of an element depends on the alignments of the types.
  bool isSameFor(const Function &F, const DataLayout &DL, const Triple &Target,
                 const A *Live = nullptr) const {
    Translation Other;
    return Other.lower(F, DL, Target, Live).empty() &&
           Other.Reference == Reference;
  }
};
constexpr StringLiteral TypeConflict =
    "the data layout of the file contradicts the target triple: the alignment "
    "of a type";
} // namespace

static std::string llt(Type *Ty) {
  if (auto *Vec = dyn_cast<VectorType>(Ty)) {
    auto Elt = llt(Vec->getElementType());
    if (Elt.empty())
      return {};
    auto EC = Vec->getElementCount();
    return std::string(EC.isScalable() ? "<vscale x " : "<") +
           utostr(EC.getKnownMinValue()) + " x " + Elt + ">";
  }
  if (Ty->isPointerTy() && !Ty->getPointerAddressSpace())
    return "p0";
  if (Ty->isIntegerTy(8) || Ty->isIntegerTy(16) || Ty->isIntegerTy(32) ||
      Ty->isIntegerTy(64))
    return "i" + utostr(Ty->getIntegerBitWidth());
  return {};
}

static ABIPort abiPort(Type *Ty, unsigned Index) {
  auto Name = llt(Ty);
  if (Name.empty() || Index >= 8)
    return {};
  auto Suffix = utostr(Index);
  if (!Ty->isVectorTy()) {
    if (Name == "i32" || Name == "i64" || Name == "p0")
      return {(Name == "i32" ? "$w" : "$x") + Suffix, Name};
    return {};
  }
  auto *Vec = cast<VectorType>(Ty);
  auto EC = Vec->getElementCount();
  auto *Elt = Vec->getElementType();
  if (EC.isScalable()) {
    if (EC.getKnownMinValue() != 2 ||
        !(Elt->isIntegerTy(64) || Elt->isPointerTy() || Elt->isIntegerTy(32)))
      return {};
    return {"$z" + Suffix, Elt->isIntegerTy(32) ? "<vscale x 2 x i64>" : Name};
  }
  uint64_t Bits = uint64_t(EC.getFixedValue()) *
                  (Elt->isPointerTy() ? 64 : Elt->getIntegerBitWidth());
  if (Bits == 256 && Index + 1 < 8) {
    // The ABI carries each half in a Q register, using integer lanes
    // for split pointer vectors.
    unsigned Lanes = EC.getFixedValue() / 2;
    auto Half = "<" + utostr(Lanes) + " x i" + utostr(128 / Lanes) + ">";
    return {"$q" + Suffix, Half, "$q" + utostr(Index + 1)};
  }
  if (Bits != 64 && Bits != 128)
    return {};
  return {(Bits == 64 ? "$d" : "$q") + Suffix, Name};
}

// Use the declared layout, before TargetMachine replaces it on MIR import.
// Only unflagged offsets may be reassociated modulo the p0 index width.
bool Translation::gep(const GetElementPtrInst &G, const DataLayout &DL) {
  auto Ptr = operand(G.getPointerOperand());
  // Give each named p0 object one symbolic address and one set of bounds,
  // shared by both sides. Global addresses are independent of the ABI.
  if (auto *GV = dyn_cast<GlobalVariable>(G.getPointerOperand())) {
    if (!GV->hasName() || GV->isThreadLocal() || GV->getAddressSpace())
      return false;
    auto Key = toHex(GV->getName(), /*LowerCase=*/true);
    Ptr = "%global" + Key;
    if (Globals.emplace(Key, Ptr).second)
      Header += (Header.empty() ? "inputs " : ", ") + Ptr + ":_(p0)";
  }
  if (isa<ConstantPointerNull>(G.getPointerOperand()) &&
      !G.getPointerAddressSpace())
    Ptr = emit("p0",
               "G_INTTOPTR i64 " + toString(DL.getNullPtrValue(0), 10, true));
  auto Ty = llt(G.getType());
  if (Ptr.empty() || Ty.empty())
    return false;
  bool Vector = G.getType()->isVectorTy();
  auto Wide = Vector ? Ty.substr(0, Ty.size() - 3) + "i64>" : "i64";
  auto Broadcast = [&](const std::string &X) {
    return Vector ? emit(Wide, "G_SPLAT_VECTOR " + X) : X;
  };
  if (Vector && !G.getPointerOperandType()->isVectorTy())
    Ptr = emit(Ty, "G_SPLAT_VECTOR " + Ptr);
  auto Flags = G.getNoWrapFlags();
  uint64_t Offset = 0, Scale = 0;
  const Value *Variable = nullptr;
  for (auto It = gep_type_begin(G); It != gep_type_end(G); ++It) {
    auto *Index = It.getOperand();
    if (auto *C = dyn_cast<Constant>(Index)) {
      if (Index->getType()->isVectorTy())
        C = C->getSplatValue();
      auto *Int = dyn_cast_or_null<ConstantInt>(C);
      // Ignore only literal zero steps of a flagged GEP. A zero sum
      // could conceal intermediate overflow or an out-of-bounds address.
      if (!Int || (Flags != GEPNoWrapFlags::none() && !Int->isZero()))
        return false;
      if (auto *ST = It.getStructTypeOrNull()) {
        Offset += DL.getStructLayout(ST)->getElementOffset(Int->getZExtValue());
        continue;
      }
      Index = Int;
    }
    if (It.isStruct() || It.isVector())
      return false;
    auto Stride = It.getSequentialElementStride(DL);
    if (Stride.isScalable())
      return false;
    if (auto *Int = dyn_cast<ConstantInt>(Index)) {
      Offset += Int->getValue().sextOrTrunc(64).getZExtValue() *
                Stride.getFixedValue();
      continue;
    }
    if (Variable || !Values.contains(Index))
      return false;
    Variable = Index;
    Scale = Stride.getFixedValue();
  }
  if (Flags != GEPNoWrapFlags::none() &&
      (!Variable || !Variable->getType()->getScalarType()->isIntegerTy(64)))
    return false;
  if (Offset || !Variable)
    Ptr = emit(Ty,
               "G_PTR_ADD " + Ptr + ", " + Broadcast("i64 " + utostr(Offset)));
  if (Variable) {
    auto *IndexTy = Variable->getType();
    auto X = operand(Variable);
    if (!IndexTy->getScalarType()->isIntegerTy(64))
      X = emit(IndexTy->isVectorTy() ? Wide : "i64", "G_SEXT " + X);
    if (!IndexTy->isVectorTy())
      X = Broadcast(X);
    std::string NUW = Flags.hasNoUnsignedWrap() ? "nuw " : "";
    bool Signed = Flags.hasNoUnsignedSignedWrap();
    if (Scale != 1)
      X = emit(Wide, NUW + (Signed ? "nsw " : "") + "G_MUL " + X + ", " +
                         Broadcast("i64 " + utostr(Scale)));
    Ptr = emit(Ty, NUW + (Signed ? "nusw " : "") +
                       (Flags.isInBounds() ? "inbounds " : "") + "G_PTR_ADD " +
                       Ptr + ", " + X);
  }
  Values[&G] = Ptr;
  return true;
}

StringRef Translation::lower(const Function &F, const DataLayout &DL,
                             const Triple &Target, const A *Live) {
  Output = abiPort(F.getReturnType(), 0);
  ReturnType = llt(F.getReturnType());
  if (Output.Reg.empty() ||
      (Output.HighReg.empty() && Output.Type != ReturnType) || F.size() != 1 ||
      F.isVarArg() || F.getCallingConv() != CallingConv::C ||
      !F.getAttributes().isEmpty())
    return "unsupported definition or return ABI";
  if (Live && Live->size() != F.arg_size())
    return "unexpected live-in count";
  unsigned GP = 0, Vector = 0;
  for (const auto &Arg : F.args()) {
    auto *Ty = Arg.getType();
    // AAPCS64 passes a narrow, unannotated integer in the low bits of Wn.
    // The remaining bits are independent inputs and must not be assumed zero.
    bool Narrow = Ty->isIntegerTy(8) || Ty->isIntegerTy(16);
    if (Narrow && !Target.isOSLinux() && Target.getOS() != Triple::UnknownOS)
      return "unsupported narrow argument ABI";
    auto Port = abiPort(Narrow ? Type::getInt32Ty(F.getContext()) : Ty,
                        Ty->isVectorTy() ? Vector++ : GP++);
    if (Port.Reg.empty())
      return "unsupported argument ABI";
    auto Input = [&](const std::string &Reg, const std::string &Name) {
      Header +=
          (Header.empty() ? "inputs " : ", ") + Name + ":_(" + Port.Type + ")";
      Inputs[Reg] = {Name, Port.Type};
    };
    unsigned Slot = Arg.getArgNo();
    if (Live) {
      // Text dumps number inputs in register order, independently of IR order.
      auto It = llvm::find(*Live, V(A{Port.Reg, Port.Type}));
      if (It == Live->end() || !Port.HighReg.empty())
        return "missing or mistyped ABI register";
      Slot = It - Live->begin();
    }
    auto Name = "%in" + utostr(Slot);
    Input(Port.Reg, Name);
    if (Port.HighReg.empty()) {
      Values[&Arg] =
          Port.Type == llt(Ty) ? Name : emit(llt(Ty), "G_TRUNC " + Name);
      continue;
    }
    ++Vector;
    Input(Port.HighReg, Name + "hi");
    bool Pointers = Ty->isPtrOrPtrVectorTy();
    auto Full = emit(Pointers ? "<4 x i64>" : llt(Ty),
                     "G_CONCAT_VECTORS " + Name + ", " + Name + "hi");
    Values[&Arg] = Pointers ? emit(llt(Ty), "G_BITCAST " + Full) : Full;
  }
  for (const auto &I : F.front()) {
    if (I.hasMetadataOtherThanDebugLoc())
      return "unsupported IR metadata";
    if (auto *Ret = dyn_cast<ReturnInst>(&I)) {
      auto X = operand(Ret->getReturnValue());
      if (X.empty())
        return "unsupported return value";
      Reference += "ret " + X + "\n";
      return {};
    }
    auto Ty = llt(I.getType());
    if (Ty.empty())
      return "unsupported IR type";
    if (auto *G = dyn_cast<GetElementPtrInst>(&I)) {
      if (!gep(*G, DL))
        return "unsupported GEP";
      continue;
    }
    std::string Flags;
    if (isa<SExtInst, ZExtInst, TruncInst>(I)) {
      auto X = operand(I.getOperand(0));
      if (X.empty())
        return "unsupported integer cast";
      if (auto *Trunc = dyn_cast<TruncInst>(&I)) {
        if (Trunc->hasNoUnsignedWrap())
          Flags += "nuw ";
        if (Trunc->hasNoSignedWrap())
          Flags += "nsw ";
      } else if (isa<ZExtInst>(I) && I.hasNonNeg()) {
        Flags += "nneg ";
      }
      Values[&I] = emit(Ty, Flags + "G_" +
                                StringRef(I.getOpcodeName()).upper() + " " + X);
      continue;
    }
    if (!isa<BinaryOperator>(I) || I.getOpcode() < Instruction::Add ||
        I.getOpcode() > Instruction::Xor ||
        I.getOpcode() == Instruction::UDiv ||
        I.getOpcode() == Instruction::SDiv ||
        I.getOpcode() == Instruction::URem ||
        I.getOpcode() == Instruction::SRem)
      return "unsupported IR instruction";
    auto L = operand(I.getOperand(0)), R = operand(I.getOperand(1));
    if (L.empty() || R.empty())
      return "unsupported IR operand";
    if (isa<OverflowingBinaryOperator>(I)) {
      if (I.hasNoUnsignedWrap())
        Flags += "nuw ";
      if (I.hasNoSignedWrap())
        Flags += "nsw ";
    }
    if (isa<PossiblyExactOperator>(I) && I.isExact())
      Flags += "exact ";
    if (auto *Or = dyn_cast<PossiblyDisjointInst>(&I); Or && Or->isDisjoint())
      Flags += "disjoint ";
    Values[&I] = emit(Ty, Flags + "G_" + StringRef(I.getOpcodeName()).upper() +
                              " " + L + ", " + R);
  }
  return "expected return";
}

// Consume the MachineInstr operands in order. Only the ABI reads and the
// final result writes may touch physical registers.
StringRef Translation::bind(const O &MF) {
  const auto &Machine = object(MF, "machine");
  const auto &Body = array(MF, "body");
  const auto &Regs = object(MF, "registers");
  auto Props = str(Machine, "properties");
  if (!flag(Machine, "ssa") || array(MF, "blocks").size() != 1 ||
      Body.size() < 2 || StringRef(Props).contains("Legalized") ||
      StringRef(Props).contains("Selected") ||
      StringRef(Props).contains("Failed") ||
      StringRef(Props).contains("FailsVerification"))
    return "expected an SSA IRTranslator function";
  std::map<std::string, std::string> Values;
  auto Live = Inputs;
  bool Split = !Output.HighReg.empty();
  Strings Results;
  for (auto [I, Item] : llvm::enumerate(Body)) {
    const auto &MI = obj(Item);
    auto Op = str(MI, "opcode");
    const auto &Operands = array(MI, "operands");
    unsigned Flags = num(MI, "flags");
    if (flag(MI, "bundlePred") || flag(MI, "bundleSucc") || flag(MI, "load") ||
        flag(MI, "store") || flag(MI, "sideEffects") ||
        flag(MI, "convergent") || flag(MI, "call") || num(MI, "mmoCount"))
      return "unsupported effect";
    bool Return = I + 1 == Body.size();
    for (const auto &MO : Operands) {
      const auto &Reg = obj(MO);
      if (Reg.get("register") &&
          (flag(Reg, "earlyClobber") || flag(Reg, "debug") ||
           flag(Reg, "undef") || flag(Reg, "internal") || num(Reg, "sub") ||
           Reg.get("tiedTo") || flag(Reg, "implicit") != Return))
        return "unsupported register operand";
    }
    if (Return) {
      if (Op != "RET_ReallyLR" || Flags || !Live.empty() ||
          Operands.size() != (Split ? 2u : 1u) ||
          Results.size() != Operands.size())
        return "unexpected return or argument ABI";
      for (auto [J, MO] : llvm::enumerate(Operands))
        if (obj(MO).getString("register") !=
                (J ? Output.HighReg : Output.Reg) ||
            flag(obj(MO), "def"))
          return "unexpected return register";
      if (!Split) {
        Actual += "ret " + Results.front() + "\n";
        return {};
      }
      bool Pointers = ReturnType == "<4 x p0>";
      Actual += "%joined:_(" + (Pointers ? "<4 x i64>" : ReturnType) +
                ") = G_CONCAT_VECTORS " + Results[0] + ", " + Results[1] + "\n";
      Actual +=
          Pointers
              ? "%returned:_(<4 x p0>) = G_BITCAST %joined\nret %returned\n"
              : "ret %joined\n";
      return {};
    }
    if (Op == "G_UNMERGE_VALUES" && !Flags && Operands.size() == 3 &&
        array(MI, "defs").size() == 2 && obj(Operands[2]).get("vreg")) {
      auto Src = str(obj(Operands[2]), "register");
      if (!Values.count(Src))
        return "unexpected split input";
      auto Input = Values.at(Src);
      auto Ty = str(object(Regs, Src), "type");
      if (Ty == "<4 x p0>") {
        auto Bits = "%bits" + utostr(I);
        Actual += Bits + ":_(<4 x i64>) = G_BITCAST " + Input + "\n";
        Input = Bits;
      }
      for (unsigned J = 0; J < 2; ++J) {
        const auto &MO = obj(Operands[J]);
        if (!MO.get("vreg") || !flag(MO, "def"))
          return "unexpected split definition";
        auto Def = str(MO, "register");
        auto Name = "%part" + utostr(I) + (J ? "hi" : "lo");
        if (!Values.emplace(Def, Name).second)
          return "duplicate split definition";
        Actual += (J ? ", " : "") + Name + ":_(" +
                  str(object(Regs, Def), "type") + ")";
      }
      Actual += " = G_UNMERGE_VALUES " + Input + "\n";
      continue;
    }
    if (array(MI, "defs").size() != 1 || Operands.empty() ||
        !obj(Operands[0]).getString("register") ||
        !flag(obj(Operands[0]), "def"))
      return "expected a single definition";
    auto Def = str(obj(Operands[0]), "register");
    if (I + (Split ? 3 : 2) >= Body.size()) {
      if (Def != (Results.empty() ? Output.Reg : Output.HighReg) || Flags ||
          Op != "COPY" || Operands.size() != 2 || !obj(Operands[1]).get("vreg"))
        return "unexpected physical result";
      auto Src = str(obj(Operands[1]), "register");
      if (!Values.count(Src) ||
          object(Regs, Src).getString("type") != Output.Type)
        return "mistyped return register";
      Results.push_back(Values.at(Src));
      continue;
    }
    if (!obj(Operands[0]).get("vreg") || Values.count(Def))
      return "unexpected physical write";
    auto Ty = str(object(Regs, Def), "type");
    if (Op == "COPY" && Operands.size() == 2 && obj(Operands[1]).get("phys")) {
      auto It = Live.find(str(obj(Operands[1]), "register"));
      if (Flags || It == Live.end() || It->second.Type != Ty)
        return "unexpected ABI input";
      Values[Def] = It->second.Reg;
      Live.erase(It);
      continue;
    }
    if (Op == "G_GLOBAL_VALUE") {
      if (Flags || Ty != "p0" || Operands.size() != 2)
        return "unexpected global address";
      const auto &MO = obj(Operands[1]);
      auto Key = MO.getString("globalHex");
      if (!Key || MO.getInteger("addressSpace") != 0 ||
          MO.getString("offset") != "0" || MO.getInteger("targetFlags") != 0 ||
          !Globals.count(Key->str()))
        return "unmatched global address";
      Values[Def] = Globals.at(Key->str());
      continue;
    }
    if (!llvm::is_contained(ArrayRef<StringRef>{"COPY",
                                                "G_CONSTANT",
                                                "G_BITCAST",
                                                "G_CONCAT_VECTORS",
                                                "G_TRUNC",
                                                "G_ZEXT",
                                                "G_SEXT",
                                                "G_ADD",
                                                "G_SUB",
                                                "G_MUL",
                                                "G_AND",
                                                "G_OR",
                                                "G_XOR",
                                                "G_SHL",
                                                "G_LSHR",
                                                "G_ASHR",
                                                "G_PTR_ADD",
                                                "G_SPLAT_VECTOR",
                                                "G_BUILD_VECTOR",
                                                "G_EXTRACT_VECTOR_ELT",
                                                "G_INSERT_VECTOR_ELT",
                                                "G_IMPLICIT_DEF"},
                            Op))
      return "unsupported target instruction";
    std::string Code;
    auto Take = [&](unsigned Bit, StringRef Name) {
      if (Flags & Bit) {
        Code += Name.str() + " ";
        Flags &= ~Bit;
      }
    };
    Take(MachineInstr::NoUWrap, "nuw");
    Take(MachineInstr::NoSWrap, "nsw");
    Take(MachineInstr::NoUSWrap, "nusw");
    Take(MachineInstr::InBounds, "inbounds");
    Take(MachineInstr::Disjoint, "disjoint");
    Take(MachineInstr::NonNeg, "nneg");
    Take(MachineInstr::IsExact, "exact");
    if (Flags)
      return "unsupported MIR flags";
    Code += Op;
    for (unsigned J = 1; J < Operands.size(); ++J) {
      const auto &MO = obj(Operands[J]);
      Code += J == 1 ? " " : ", ";
      if (Op == "G_CONSTANT" && MO.getInteger("kind") == 2) {
        unsigned W = num(MO, "width");
        bool Pointer = Ty == "p0" && W == 64;
        if (!W || W > 64 || Operands.size() != 2 || num(MI, "flags") ||
            (!Pointer && Ty != "i" + utostr(W)) || num(MO, "targetFlags"))
          return "unsupported integer constant";
        // Pointer constants in a MachineInstr carry their integer bit pattern.
        if (Pointer)
          Code = "G_INTTOPTR i64 ";
        else
          Code += Ty + " ";
        Code += toString(APInt(W, str(MO, "bits"), 16), 10, true);
        continue;
      }
      if (!MO.get("vreg") || !Values.count(str(MO, "register")))
        return "unexpected MIR input";
      auto Src = str(MO, "register");
      if ((Op == "G_EXTRACT_VECTOR_ELT" || Op == "G_INSERT_VECTOR_ELT") &&
          J + 1 == Operands.size() &&
          object(Regs, Src).getString("type") != "i64")
        return "unexpected AArch64 vector index";
      Code += Values.at(Src);
    }
    auto Reg = "%actual" + utostr(I);
    Values[Def] = Reg;
    Actual += Reg + ":_(" + Ty + ") = " + Code + "\n";
  }
  return "missing return";
}

// Preserve the source of each definition so an unsupported sibling does not
// prevent parsing and verifying the selected function independently.
static O indexDefinitions(LLLexer &Lex) {
  A Definitions;
  StringSet<> Names;
  for (;;) {
    auto Kind = Lex.Lex();
    if (Kind == lltok::Eof)
      return O{{"definitions", std::move(Definitions)}};
    if (Kind == lltok::Error)
      return O{{"error", "invalid IR token"}};
    if (Kind != lltok::kw_define)
      continue;
    const char *Start = Lex.getLoc().getPointer();
    std::string Name;
    unsigned Parens = 0;
    bool Plain = false;
    for (;;) {
      auto Prev = Kind;
      Kind = Lex.Lex();
      if (Kind == lltok::Error || Kind == lltok::Eof ||
          Kind == lltok::kw_define || Kind == lltok::kw_declare ||
          Lex.getLoc().getPointer() - Start >= 65536)
        return O{{"error", "incomplete IR function header"}};
      if (Name.empty()) {
        if (Kind != lltok::GlobalVar && Kind != lltok::GlobalID)
          continue;
        Name = Kind == lltok::GlobalID ? utostr(Lex.getUIntVal())
                                       : Lex.getStrVal();
        if (Name.empty() || !json::isUTF8(Name) ||
            StringRef(Name).contains('\0'))
          return O{{"error", "invalid IR function name"}};
        if (!Names.insert(Name).second)
          return O{{"error", "duplicate IR function " + Name}};
        if (Lex.Lex() != lltok::lparen)
          return O{{"error", "invalid IR function header"}};
        Parens = 1;
      } else if (Kind == lltok::lparen) {
        ++Parens;
      } else if (Kind == lltok::rparen && Parens) {
        --Parens;
      } else if (!Parens && Kind == lltok::lbrace) {
        Plain = Prev == lltok::rparen;
        break;
      } else if (!Parens &&
                 (Kind == lltok::kw_prefix || Kind == lltok::kw_prologue ||
                  Kind == lltok::exclaim)) {
        return O{{"error", "ambiguous IR function header"}};
      }
    }
    unsigned Depth = 1;
    while (Depth) {
      Kind = Lex.Lex();
      if (Kind == lltok::kw_define || Kind == lltok::Eof ||
          Kind == lltok::Error)
        return O{{"error", "incomplete IR function"}};
      Depth += Kind == lltok::lbrace;
      Depth -= Kind == lltok::rbrace;
    }
    StringRef Source(Start, Lex.getLoc().getPointer() + 1 - Start);
    Definitions.push_back(A{std::move(Name), Plain ? V(Source) : V(nullptr)});
  }
}

// Read only the initial declarations. The selected llc may accept a newer IR
// dialect in the body, and a module parse would upgrade the declared layout.
static O irTargetFields(LLLexer &Lex) {
  O Fields{{"triple", ""}, {"layout", ""}};
  for (;;) {
    auto Kind = Lex.Lex();
    if (Kind == lltok::kw_target) {
      Kind = Lex.Lex();
      if (Kind != lltok::kw_triple && Kind != lltok::kw_datalayout)
        return O{{"error", "unknown target property"}};
    } else if (Kind != lltok::kw_source_filename) {
      return Fields;
    }
    if (Lex.Lex() != lltok::equal || Lex.Lex() != lltok::StringConstant)
      return O{{"error", "invalid IR header assignment"}};
    if (Kind == lltok::kw_source_filename)
      continue;
    const auto &Value = Lex.getStrVal();
    if (!json::isUTF8(Value) || StringRef(Value).contains('\0'))
      return O{{"error", "invalid IR target string"}};
    Fields[Kind == lltok::kw_triple ? "triple" : "layout"] = Value;
  }
}

// Bind a single source definition to the physical boundary of a text dump.
// The full MIR reader instead derives this boundary from MachineInstr operands.
static O referenceIR(const O &Request) {
  LLVMContext Context;
  SMDiagnostic Error;
  auto M = parseAssemblyString(str(Request, "definition"), Error, Context);
  if (!M || M->size() != 1 || !M->global_empty() || verifyModule(*M))
    return O{{"error", "invalid IR definition"}};
  const auto &F = *M->begin();
  Triple Target(str(Request, "triple"));
  auto DL = DataLayout::parse(str(Request, "layout"));
  if (!DL) {
    consumeError(DL.takeError());
    return O{{"error", "invalid p0 data layout"}};
  }
  if (Target.getArchName() != "aarch64" || !supportsReferenceLayout(*DL))
    return O{{"error", "unsupported AArch64 reference layout"}};
  auto Computed = Target.computeDataLayout();
  if (auto Conflict = layoutConflict(str(Request, "layout"), Computed,
                                     str(Request, "triple"), {0});
      !Conflict.empty())
    return O{{"error", Conflict}};
  auto Model = DataLayout::parse(Computed);
  require(bool(Model), "invalid data layout of the target triple");
  Translation Rule;
  if (auto Reason = Rule.lower(F, *DL, Target, &array(Request, "live"));
      !Reason.empty())
    return O{{"error", Reason}};
  if (!Rule.isSameFor(F, *Model, Target, &array(Request, "live")))
    return O{{"error", TypeConflict}};
  const auto &Out = Rule.Output;
  if (!Out.HighReg.empty() ||
      str(Request, "boundary") != "RET_ReallyLR implicit " + Out.Reg ||
      array(Request, "outputs") != A{V(A{Out.Reg, Out.Type})})
    return O{{"error", "unexpected return ABI"}};
  return O{{"reference", Rule.Reference}};
}

// Discover candidates even when a separate definition or an unresolved
// attribute group prevents a complete module parse.
static bool hasVectorSelect(LLLexer &Lex) {
  constexpr lltok::Kind Pattern[] = {lltok::equal, lltok::kw_select,
                                     lltok::less, lltok::kw_vscale};
  unsigned Matched = 0;
  for (;;) {
    auto Kind = Lex.Lex();
    if (Kind == lltok::Eof || Kind == lltok::Error)
      return false;
    Matched =
        Kind == Pattern[Matched] ? Matched + 1 : unsigned(Kind == Pattern[0]);
    if (Matched == std::size(Pattern))
      return true;
  }
}

// Derive the reference from the IR operands independently of the patched
// machine instructions. A floating select only transports payload bits.
static O riscvSelect(const O &Request) {
  auto Source = Request.getString("definition");
  const A *Lines = Request.getArray("lines");
  if (!Source || !Lines || Lines->empty())
    return O{{"error", "missing select input"}};
  LLVMContext Context;
  SMDiagnostic Error;
  auto M = parseAssemblyString(*Source, Error, Context);
  if (!M || M->size() != 1 || !M->global_empty() || verifyModule(*M))
    return O{{"error", "invalid IR definition"}};
  const Function &F = *M->begin();
  auto *Vec = dyn_cast<ScalableVectorType>(F.getReturnType());
  if (!Vec || F.size() != 1 || F.front().size() != 2 || F.arg_size() != 3 ||
      F.isVarArg() || F.getCallingConv() != CallingConv::C ||
      !F.getAttributes().isEmpty() || F.getArg(1)->getType() != Vec ||
      F.getArg(2)->getType() != Vec ||
      F.getArg(0)->getType() !=
          VectorType::get(Type::getInt1Ty(Context), Vec->getElementCount()))
    return O{{"error", "expected a single scalable vector select"}};
  auto *Sel = dyn_cast<SelectInst>(&F.front().front());
  auto *Ret = dyn_cast<ReturnInst>(&F.front().back());
  auto IsData = [&](const Value *V) {
    return V == F.getArg(1) || V == F.getArg(2);
  };
  if (!Sel || !Ret || Ret->getReturnValue() != Sel ||
      Sel->getCondition() != F.getArg(0) || !IsData(Sel->getTrueValue()) ||
      !IsData(Sel->getFalseValue()) || Sel->getFastMathFlagsOrNone().any() ||
      Sel->hasMetadata() || Ret->hasMetadata())
    return O{{"error", "invalid select SSA"}};

  Type *Elt = Vec->getElementType();
  if (!Elt->isIntegerTy() && !Elt->isHalfTy() && !Elt->isFloatTy() &&
      !Elt->isDoubleTy())
    return O{{"error", "unsupported vector element"}};
  unsigned Bits = Elt->getPrimitiveSizeInBits().getFixedValue();
  uint64_t Size = uint64_t(Vec->getMinNumElements()) * Bits;
  if (Bits < 8 || Bits > 64 || Size > 512 || !isPowerOf2_64(Size))
    return O{{"error", "invalid register group"}};
  unsigned Group = std::max(1U, unsigned(Size / 64));
  std::string Suffix = Group > 1 ? "m" + utostr(Group) : "";
  std::string First = "$v8" + Suffix,
              Second = "$v" + utostr(8 + Group) + Suffix;
  std::string Prefix = "<vscale x " + utostr(Vec->getMinNumElements()) + " x ";
  std::string Ty = Prefix + "i" + utostr(Bits) + ">";
  std::string Mask = Prefix + "i1>";
  auto Reg = [](const Value *Val) {
    std::string Name;
    raw_string_ostream OS(Name);
    Val->printAsOperand(OS, false);
    return Name;
  };
  std::string Cond = Reg(F.getArg(0)), Result = Reg(Sel);
  A Reference{"bb.0:",
              Cond + ":_(" + Mask + ") = COPY $v0",
              Reg(F.getArg(1)) + ":_(" + Ty + ") = COPY " + First,
              Reg(F.getArg(2)) + ":_(" + Ty + ") = COPY " + Second,
              Result + ":_(" + Ty + ") = G_SELECT " + Cond + ", " +
                  Reg(Sel->getTrueValue()) + ", " + Reg(Sel->getFalseValue()),
              First + " = COPY " + Result + "(" + Ty + ")",
              "PseudoRET implicit " + First};
  A Target;
  std::string FloatTy = Prefix + "f" + utostr(Bits) + ">";
  for (const V &Item : *Lines) {
    auto Line = Item.getAsString();
    if (!Line || Line->contains('\n') ||
        !(Line->contains(" = G_SELECT ") || Line->contains(" = COPY ") ||
          Line->starts_with("bb.") || Line->starts_with("liveins:") ||
          Line->starts_with("PseudoRET ")))
      return O{{"error", "unexpected instruction in select lowering"}};
    std::string Text = Line->str();
    if (Bits != 8)
      for (size_t I = Text.find(FloatTy); I != std::string::npos;
           I = Text.find(FloatTy, I + Ty.size()))
        Text.replace(I, FloatTy.size(), Ty);
    Target.push_back(std::move(Text));
  }
  O Pair = projectSlices(O{{"base", std::move(Reference)},
                           {"head", std::move(Target)},
                           {"fixture", true},
                           {"original", false}});
  if (Pair.get("error"))
    return Pair;
  auto &Info = *Pair.getObject("info");
  Info.erase("unchanged");
  Info["scope"] =
      "IR select vs returned bits, assuming RISC-V vector argument registers";
  Info["arguments"] = A{"$v0", First, Second};
  return O{{"rewrite",
            str(Pair, "inputs") + str(Pair, "src") + "=>\n" + str(Pair, "dst")},
           {"info", std::move(Info)}};
}

O irInfo(StringRef Mode, StringRef Text) {
  if (Mode == "layout")
    return layoutFields(Text);
  if (Mode == "reference" || Mode == "riscv-select") {
    auto Request = json::parse(Text);
    if (!Request)
      return O{{"error", toString(Request.takeError())}};
    if (auto *Object = Request->getAsObject())
      return Mode == "reference" ? referenceIR(*Object) : riscvSelect(*Object);
    return O{{"error", "invalid IR reference request"}};
  }
  LLVMContext Context;
  SourceMgr SM;
  SMDiagnostic Error;
  SM.AddNewSourceBuffer(MemoryBuffer::getMemBuffer(Text), SMLoc());
  LLLexer Lex(Text, SM, Error, Context);
  if (Mode == "has-vector-select")
    return O{{"found", hasVectorSelect(Lex)}};
  if (Mode == "header")
    return irTargetFields(Lex);
  if (Mode == "definitions")
    return indexDefinitions(Lex);
  return O{{"error", "unknown IR mode"}};
}

bool hasIRTarget(StringRef Text) {
  LLVMContext Context;
  SMDiagnostic Error;
  auto M = parseAssemblyString(Text, Error, Context);
  return M && !M->getTargetTriple().empty();
}

static std::unique_ptr<Module> readModule(StringRef Text,
                                          LLVMContext &Context) {
  SMDiagnostic Error;
  auto M = parseAssemblyString(Text, Error, Context);
  require(bool(M), Error.getMessage());
  require(!verifyModule(*M, &errs()), "invalid IR module");
  return M;
}

O translationRules(const Options &Opt, StringRef IR, StringRef Dump,
                   std::string &Error) {
  LLVMContext Context;
  auto Source = readModule(IR, Context);
  SourceMgr SM;
  yaml::Stream Docs(Dump, SM);
  auto Doc = Docs.begin();
  require(Doc != Docs.end(), "missing MIR header");
  auto *Block = dyn_cast_or_null<yaml::BlockScalarNode>(Doc->getRoot());
  require(Block, "expected embedded LLVM IR");
  LLVMContext TargetContext;
  auto Target = readModule(Block->getValue(), TargetContext);
  const auto &DL = Target->getDataLayout();
  auto Triple = Target->getTargetTriple().str();
  if ((!Source->getTargetTriple().empty() &&
       Source->getTargetTriple() != Target->getTargetTriple()) ||
      (!Source->getDataLayoutStr().empty() &&
       Source->getDataLayoutStr() != Target->getDataLayoutStr())) {
    Error = "incompatible IR and MIR targets";
    return {};
  }
  if (Target->getTargetTriple().getArch() != Triple::aarch64 ||
      Target->getDataLayoutStr().empty() || !DL.isLittleEndian() ||
      DL.getPointerSizeInBits(0) != 64 || DL.getIndexSizeInBits(0) != 64 ||
      DL.getPointerABIAlignment(0).value() != 8 ||
      DL.isNonIntegralAddressSpace(0)) {
    Error = "expected little-endian AArch64 with integral p0";
    return {};
  }
  auto Computed = Target->getTargetTriple().computeDataLayout();
  Error = layoutConflict(Target->getDataLayoutStr(), Computed, Triple, {0});
  if (!Error.empty())
    return {};
  auto Model = DataLayout::parse(Computed);
  require(bool(Model), "invalid data layout of the target triple");
  std::map<std::string, Translation> Rules;
  O Rows;
  std::map<std::string, StringRef> Reasons;
  for (const auto &F : *Source) {
    if (F.isDeclaration())
      continue;
    auto Name = F.getName().str();
    require(!Name.empty(), "expected named IR function");
    auto Reason = Rules[Name].lower(F, DL, Target->getTargetTriple());
    if (Reason.empty() &&
        !Rules[Name].isSameFor(F, *Model, Target->getTargetTriple()))
      Reason = TypeConflict;
    Rows[Name] = O{{"status", "NO_COMPARABLE_GMIR"}};
    if (!Reason.empty())
      Reasons[Name] = Reason;
  }

  // A layout-only header gives MIRParser no Function objects. In that
  // abbreviated format let MIRParser create its usual dummy functions and
  // supply omitted entry live-ins from the independently derived signature.
  std::string Input;
  if (Target->empty() && Target->global_empty()) {
    size_t Start = Dump.size();
    std::map<size_t, std::string> Inserts;
    for (++Doc; Doc != Docs.end(); ++Doc) {
      auto *Map = dyn_cast_or_null<yaml::MappingNode>(Doc->getRoot());
      require(Map, "expected machine function");
      std::string Name;
      size_t Body = 0;
      for (auto &Entry : *Map) {
        auto *Key = dyn_cast_or_null<yaml::ScalarNode>(Entry.getKey());
        require(Key, "invalid machine function field");
        auto Pos = Key->getSourceRange().Start.getPointer() - Dump.begin();
        Start = std::min(Start, size_t(Pos));
        SmallString<32> Buffer;
        auto Field = Key->getValue(Buffer);
        auto *Val = Entry.getValue();
        if (Field == "name") {
          auto *S = dyn_cast_or_null<yaml::ScalarNode>(Val);
          require(S, "missing function name");
          Name = S->getValue(Buffer).str();
        } else if (Field == "body" &&
                   isa_and_nonnull<yaml::BlockScalarNode>(Val))
          Body = Pos;
      }
      if (!Body || !Rules.count(Name))
        continue;
      auto Rest = Dump.drop_front(Body).split('\n').second;
      auto [Label, Tail] = Rest.split('\n');
      if (!Label.trim().starts_with("bb.") || !Label.trim().ends_with(":") ||
          Tail.ltrim().starts_with("liveins:"))
        continue;
      Strings Names;
      for (const auto &[Reg, Input] : Rules.at(Name).Inputs)
        Names.push_back(Reg);
      if (!Names.empty())
        Inserts[Dump.size() - Tail.size()] =
            Label.take_while(llvm::isSpace).str() +
            "  liveins: " + join(Names, ", ") + "\n";
    }
    require(!Docs.failed(), "invalid MIR documents");
    if (Start != Dump.size()) {
      Input = "---\n";
      for (const auto &[Pos, Line] : Inserts) {
        Input += Dump.slice(Start, Pos).str() + Line;
        Start = Pos;
      }
      Input += Dump.drop_front(Start).str();
    }
  } else {
    Input = Dump.str();
  }
  if (!Input.empty()) {
    auto Path = Opt.tmp / "translation.mir";
    auto Output = Opt.tmp / "translation.jsonl";
    save(Path, Input);
    Strings Args{(Opt.bin / "mir-llc").string(),
                 "-mtriple=" + Triple,
                 "-run-pass=none",
                 "-verify-machineinstrs",
                 "-mir-value-tracking=types",
                 Path.string(),
                 "-o",
                 "/dev/null"};
    require(!execute(Args, Output), "LLVM rejected IRTranslator dump");
    auto Data = readFile(Output.native());
    StringRef Rest = Data;
    std::set<std::string> Seen;
    while (!Rest.empty()) {
      auto [Line, Tail] = Rest.split('\n');
      Rest = Tail;
      auto MF = parse(Line);
      auto Name = str(obj(MF), "name");
      require(!Name.empty() && Seen.insert(Name).second,
              "duplicate or unnamed machine function");
      if (!Rules.count(Name)) {
        Rows[Name] = O{{"status", "NO_COMPARABLE_GMIR"}};
        continue;
      }
      if (auto It = Reasons.find(Name); It != Reasons.end()) {
        Rows[Name] = O{{"status", "UNSUPPORTED"}, {"reason", It->second}};
        continue;
      }
      auto &Rule = Rules.at(Name);
      if (auto Reason = Rule.bind(obj(MF)); !Reason.empty()) {
        Rows[Name] = O{{"status", "UNSUPPORTED"}, {"reason", Reason}};
        continue;
      }
      Rows[Name] = O{{"rewrite", Rule.Header + "\n" + Rule.Reference + "=>\n" +
                                     Rule.Actual}};
    }
  }
  require(!Rows.empty(), "expected LLVM IR definitions or machine functions");
  return Rows;
}
} // namespace mir
