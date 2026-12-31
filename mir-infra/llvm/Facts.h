#pragma once
#include "AMDGPUFacts.h"
#include "Address.h"
#include "Preserved.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/CodeGen/MachineFrameInfo.h"
#include "llvm/CodeGen/MachineMemOperand.h"
#include "llvm/CodeGen/MachineRegisterInfo.h"
#include "llvm/CodeGen/PseudoSourceValue.h"
#include "llvm/CodeGen/RegisterBank.h"
#include "llvm/CodeGen/TargetInstrInfo.h"
#include "llvm/CodeGen/TargetOpcodes.h"
#include "llvm/CodeGen/TargetRegisterInfo.h"
#include "llvm/CodeGen/TargetSubtargetInfo.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/GlobalVariable.h"
#include "llvm/IR/InstrTypes.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/Intrinsics.h"
#include "llvm/IR/MemoryModelRelaxationAnnotations.h"
#include "llvm/IR/Metadata.h"
#include "llvm/IR/ModuleSlotTracker.h"
#include "llvm/Support/JSON.h"
#include "llvm/Target/TargetMachine.h"
#include <map>
namespace mircapture {
// The data layout that the input file declares. llc ignores this text and uses
// the layout of the target triple.
inline std::string FileLayout;
} // namespace mircapture
namespace {
// The attributes that MachineInstr::print writes after the operands, without
// the debug information. "other" has the kinds of which the content is not
// recorded. The result is empty for an instruction without such attributes.
// `Atomic` says that the function has an atomic access. The claim then compares
// each access to memory.
llvm::json::Object extraInfo(const llvm::MachineInstr &I, bool Atomic) {
  using namespace llvm;
  json::Object Extra;
  json::Array Other;
  if (const MDNode *MD = I.getMMRAMetadata()) {
    std::vector<std::string> Tags;
    bool Valid = true;
    auto Add = [&](const Metadata *Tag) {
      if (!Tag || !MMRAMetadata::isTagMD(Tag)) {
        Valid = false;
        return;
      }
      const auto *Pair = cast<MDTuple>(Tag);
      Tags.push_back((cast<MDString>(Pair->getOperand(0))->getString() + ":" +
                      cast<MDString>(Pair->getOperand(1))->getString())
                         .str());
      Valid &= all_of(Tags.back(), [](char C) { return isPrint(C); });
    };
    if (MMRAMetadata::isTagMD(MD))
      Add(MD);
    else
      for (const MDOperand &Op : MD->operands())
        Add(Op.get());
    if (Valid) {
      llvm::sort(Tags);
      Extra["mmra"] = json::Array(Tags);
    } else
      Other.push_back("mmra");
  }
  if (I.getPreInstrSymbol())
    Other.push_back("pre-instr-symbol");
  if (I.getPostInstrSymbol())
    Other.push_back("post-instr-symbol");
  if (I.getHeapAllocMarker())
    Other.push_back("heap-alloc-marker");
  if (I.getPCSections())
    Other.push_back("pcsections");
  if (I.getCFIType())
    Other.push_back("cfi-type");
  if (I.getDeactivationSymbol())
    Other.push_back("deactivation-symbol");
  // The object of a memory operand has a number that is local to one snapshot.
  // An effect without a model also needs its identity in the module.
  // LLVM does not mark each such opcode, for example G_MEMCPY_INLINE.
  const auto &TII = *I.getMF()->getSubtarget().getInstrInfo();
  if (isPreISelGenericOpcode(I.getOpcode()) &&
      (I.hasUnmodeledSideEffects() ||
       mir::isOpaqueEvent(TII.getName(I.getOpcode())))) {
    json::Array Names;
    for (const auto *M : I.memoperands()) {
      if (M->getAAInfo() || M->getRanges())
        Other.push_back("memory operand metadata");
      const Value *Base = M->getValue();
      if (M->getPseudoValue() || (Base && !Base->hasName()))
        Other.push_back("memory operand without a name");
      else if (Base)
        Names.push_back((isa<GlobalValue>(Base) ? "global " : "local ") +
                        toHex(Base->getName(), /*LowerCase=*/true));
    }
    if (!Names.empty())
      Extra["memoryNames"] = std::move(Names);
  }
  for (const auto *M : I.memoperands())
    if (Atomic && (M->getAAInfo() || M->getRanges()))
      Other.push_back("memory operand metadata");
  if (!Other.empty())
    Extra["other"] = std::move(Other);
  return Extra;
}

// The positions of the instructions in the LLVM IR function. A name is no
// identity, because a block or a value can have none.
using IRPositions = llvm::DenseMap<const llvm::Value *, unsigned>;

// The object that the IR value of a memory operand points into. The kind is
// "unknown" if LLVM does not find one object. "value" names the IR value itself
// if it is an argument or an instruction.
llvm::json::Object objectFacts(const llvm::Value *Base,
                               const IRPositions &Positions) {
  using namespace llvm;
  json::Value Name = nullptr;
  if (const auto *Arg = dyn_cast<Argument>(Base))
    Name = json::Array{"argument", Arg->getArgNo()};
  else if (auto It = Positions.find(Base); It != Positions.end())
    Name = json::Array{"instruction", It->second};
  const Value *Root =
      Base->getType()->isPointerTy() ? getUnderlyingObject(Base) : nullptr;
  if (const auto *Global = dyn_cast_or_null<GlobalVariable>(Root))
    return json::Object{{"kind", "global"},
                        {"value", std::move(Name)},
                        {"name", toHex(Global->getName(), /*LowerCase=*/true)},
                        {"constant", Global->isConstant()},
                        {"local", Global->hasLocalLinkage()}};
  StringRef Kind = isa_and_nonnull<Argument>(Root)     ? "argument"
                   : isa_and_nonnull<AllocaInst>(Root) ? "alloca"
                                                       : "unknown";
  return json::Object{{"kind", Kind}, {"value", std::move(Name)}};
}

llvm::json::Object machineFacts(const llvm::MachineFunction &MF) {
  using namespace llvm;
  const auto &MRI = MF.getRegInfo();
  const auto &TRI = *MF.getSubtarget().getRegisterInfo();
  const auto &TII = *MF.getSubtarget().getInstrInfo();
  std::map<const MachineInstr *, unsigned> index;
  std::map<unsigned, Register> virtuals;
  // These numbers are snapshot-local. They never imply NoAlias or
  // identity between two separately captured memory objects.
  std::map<const Value *, unsigned> bases;
  std::map<const PseudoSourceValue *, unsigned> pseudos;
  unsigned i = 0;
  for (const auto &B : MF)
    for (const auto &I : B.instrs())
      index[&I] = i++;
  bool Atomic = any_of(MF, [](const MachineBasicBlock &B) {
    return any_of(B.instrs(), [](const MachineInstr &I) {
      return any_of(I.memoperands(),
                    [](const MachineMemOperand *M) { return M->isAtomic(); });
    });
  });
  // The claim about atomic accesses compares the IR object of each access. The
  // numbers above cannot show a different object. An object without a name has
  // the number that MIR prints.
  ModuleSlotTracker Slots(MF.getFunction().getParent());
  if (Atomic)
    Slots.incorporateFunction(MF.getFunction());
  IRPositions Positions;
  DenseMap<const BasicBlock *, unsigned> IRBlocks;
  for (const BasicBlock &B : MF.getFunction()) {
    IRBlocks.try_emplace(&B, IRBlocks.size());
    for (const Instruction &I : B)
      Positions.try_emplace(&I, Positions.size());
  }
  json::Array blocks, rows, regs;
  for (const auto &B : MF) {
    json::Array succ, pred, live;
    for (auto *D : B.predecessors())
      pred.push_back(D->getNumber());
    for (const auto &V : B.liveins())
      live.push_back(
          json::Object{{"reg", TRI.getName(V.PhysReg)},
                       {"lanes", std::to_string(V.LaneMask.getAsInteger())}});
    for (auto *D : B.successors())
      succ.push_back(D->getNumber());
    // The position of the IR block that the machine block comes from.
    json::Value irBlock = nullptr;
    if (auto It = IRBlocks.find(B.getBasicBlock()); It != IRBlocks.end())
      irBlock = It->second;
    blocks.push_back(json::Object{{"bb", B.getNumber()},
                                  {"pred", std::move(pred)},
                                  {"succ", std::move(succ)},
                                  {"live", std::move(live)},
                                  {"irBlock", std::move(irBlock)},
                                  {"eh", B.isEHPad()}});
    unsigned k = 0;
    for (const auto &I : B.instrs()) {
      unsigned code = I.getOpcode(), defIndex = 0;
      json::Object mi{
          {"i", index.at(&I)},
          {"bb", B.getNumber()},
          {"pos", k++},
          {"opcode", code},
          {"mnemonic", TII.getName(code)},
          {"domain", isPreISelGenericOpcode(code)   ? "pre-isel-generic"
                     : isTargetSpecificOpcode(code) ? "target"
                                                    : "target-independent"},
          {"flags", I.getFlags()},
          {"phi", I.isPHI()},
          {"call", I.isCall()},
          {"load", I.mayLoad()},
          {"store", I.mayStore()},
          {"sideEffects", I.hasUnmodeledSideEffects()},
          {"terminator", I.isTerminator()},
          {"mmoCount", I.getNumMemOperands()}};
      mi["debug"] = I.isDebugInstr();
      mi["return"] = I.isReturn();
      mi["branch"] = I.isBranch();
      mi["barrier"] = I.isBarrier();
      mi["pseudo"] = I.isPseudo();
      mi["mayRaiseFPException"] = I.mayRaiseFPException();
      mi["convergent"] = I.isConvergent();
      mi["notDuplicable"] = I.isNotDuplicable();
      mi["wouldBeTriviallyDead"] = I.wouldBeTriviallyDead();
      mi["bundlePred"] = I.isBundledWithPred();
      mi["bundleSucc"] = I.isBundledWithSucc();
      mi["descriptorFlags"] = std::to_string(I.getDesc().getFlags());
      mi["targetBits"] = std::to_string(I.getDesc().TSFlags);
      if (auto Extra = extraInfo(I, Atomic); !Extra.empty())
        mi["extra"] = std::move(Extra);
      json::Array memory;
      for (const auto *M : I.memoperands()) {
        auto S = M->getSize();
        json::Object mem{{"flags", unsigned(M->getFlags())},
                         {"addressSpace", M->getAddrSpace()},
                         {"align", std::to_string(M->getAlign().value())},
                         {"offset", std::to_string(M->getOffset())},
                         {"sync", unsigned(M->getSyncScopeID())},
                         {"success", unsigned(M->getSuccessOrdering())},
                         {"failure", unsigned(M->getFailureOrdering())},
                         {"precise", S.isPrecise()}};
        // The number of a synchronization scope is local to one LLVMContext.
        if (M->isAtomic())
          if (auto Scope = MF.getFunction().getContext().getSyncScopeName(
                  M->getSyncScopeID()))
            mem["scope"] = Scope->str();
        // Byte size alone loses sub-byte widths and lane boundaries.
        if (auto Type = M->getMemoryType(); Type.isValid()) {
          std::string Text;
          raw_string_ostream Stream(Text);
          Type.print(Stream);
          mem["llt"] = Text;
        } else
          mem["llt"] = nullptr;
        if (S.hasValue()) {
          mem["bytes"] = std::to_string(S.getValue().getKnownMinValue());
          mem["scalable"] = S.getValue().isScalable();
        }
        if (auto *base = M->getValue()) {
          auto id = bases.emplace(base, bases.size()).first->second;
          mem["object"] = json::Object{{"kind", "ir"}, {"local", id}};
          if (Atomic) {
            std::string Text;
            raw_string_ostream Stream(Text);
            base->printAsOperand(Stream, false, Slots);
            mem["objectName"] = toHex(Text, /*LowerCase=*/true);
          }
        } else if (auto *psv = M->getPseudoValue()) {
          auto id = pseudos.emplace(psv, pseudos.size()).first->second;
          mem["object"] = json::Object{
              {"kind", "pseudo"}, {"local", id}, {"psv", psv->kind()}};
        } else
          mem["object"] = nullptr;
        memory.push_back(std::move(mem));
      }
      mi["memory"] = std::move(memory);
      if (I.mayLoadOrStore())
        mi["addressMode"] = mircapture::getAddressMode(
            I, TII, MF.getTarget().getTargetTriple());
      json::Array ops;
      for (const MachineOperand &O : I.operands()) {
        unsigned p = O.getOperandNo();
        json::Object op{{"operand", p}, {"kind", unsigned(O.getType())}};
        if (O.isReg()) {
          auto R = O.getReg();
          op["def"] = O.isDef();
          op["readsReg"] = O.readsReg();
          op["implicit"] = O.isImplicit();
          op["sub"] = O.getSubReg();
          op["undef"] = O.isUndef();
          op["internal"] = O.isInternalRead();
          op["kill"] = O.isKill();
          op["dead"] = O.isDead();
          op["debug"] = O.isDebug();
          op["earlyClobber"] = O.isEarlyClobber();
          if (O.isDef())
            op["defOrdinal"] = defIndex++;
          if (O.isTied())
            op["tiedTo"] = I.findTiedOperandIdx(p);
          if (R.isVirtual()) {
            virtuals[R.id()] = R;
            op["vreg"] = R.id();
          } else if (R.isPhysical()) {
            op["phys"] = TRI.getName(R.asMCReg());
            json::Array units;
            for (auto u : TRI.regunits(R.asMCReg()))
              units.push_back(unsigned(u));
            op["units"] = std::move(units);
          } else
            op["noreg"] = true;
        } else {
          op["targetFlags"] = O.getTargetFlags();
          if (O.isMBB())
            op["block"] = O.getMBB()->getNumber();
          else if (O.isPredicate()) {
            auto pred = static_cast<CmpInst::Predicate>(O.getPredicate());
            op["predicate"] = O.getPredicate();
            if (CmpInst::isIntPredicate(pred))
              op["integerPredicate"] = CmpInst::getPredicateName(pred);
          } else if (O.isShuffleMask()) {
            json::Array Mask;
            for (int Lane : O.getShuffleMask())
              Mask.push_back(Lane);
            op["shuffleMask"] = std::move(Mask);
          } else if (O.isIntrinsicID()) {
            op["intrinsic"] = Intrinsic::getBaseName(O.getIntrinsicID());
            op["intrinsicID"] = unsigned(O.getIntrinsicID());
          } else if (O.isImm())
            op["imm"] = std::to_string(O.getImm());
          else if (O.isCImm() || O.isFPImm()) {
            auto Bits = O.isCImm()
                            ? O.getCImm()->getValue()
                            : O.getFPImm()->getValueAPF().bitcastToAPInt();
            SmallString<32> Text;
            Bits.toString(Text, 16, false);
            op["width"] = Bits.getBitWidth();
            op["bits"] = Text.str().lower();
            if (O.isFPImm()) {
              std::string Format;
              raw_string_ostream Stream(Format);
              O.getFPImm()->getType()->print(Stream);
              op["fpFormat"] = Format;
            }
          } else if ((I.isInlineAsm() || I.isCall()) && O.isSymbol()) {
            // Templates are arbitrary bytes, including the empty string.
            op["symbolHex"] = toHex(O.getSymbolName(), /*LowerCase=*/true);
            op["offset"] = std::to_string(O.getOffset());
          } else if ((I.isInlineAsm() || I.isCall()) && O.isGlobal() &&
                     O.getGlobal()->hasName()) {
            const auto *Global = O.getGlobal();
            op["globalHex"] = toHex(Global->getName(), /*LowerCase=*/true);
            op["addressSpace"] = Global->getAddressSpace();
            op["offset"] = std::to_string(O.getOffset());
          } else if (O.isRegMask() || O.isRegLiveOut()) {
            auto *P = O.isRegMask() ? O.getRegMask() : O.getRegLiveOut();
            json::Array Words;
            op["regCount"] = TRI.getNumRegs();
            for (unsigned K = 0;
                 K < MachineOperand::getRegMaskSize(TRI.getNumRegs()); ++K)
              Words.push_back(int64_t(P[K]));
            op[O.isRegMask() ? "preserved" : "liveOut"] = std::move(Words);
          } else if (O.isFI()) {
            int Index = O.getIndex();
            op["frameIndex"] = Index;
            const auto &Frame = MF.getFrameInfo();
            if (Index >= 0 && Index < Frame.getObjectIndexEnd() &&
                !Frame.isDeadObjectIndex(Index) &&
                !Frame.isVariableSizedObjectIndex(Index) &&
                Frame.getStackID(Index) == 0)
              op["frameBytes"] = Frame.getObjectSize(Index);
          } else {
            op["detail"] = "see-mir";
          }
        }
        ops.push_back(std::move(op));
      }
      mi["operands"] = std::move(ops);
      rows.push_back(std::move(mi));
    }
  }
  auto site = [&](const MachineOperand &O) {
    return json::Array{index.at(O.getParent()), O.getOperandNo()};
  };
  for (const auto &kv : virtuals) {
    Register R = kv.second;
    json::Object v{{"vreg", R.id()}};
    const auto *RC = MRI.getRegClassOrNull(R);
    const auto *RB = MRI.getRegBankOrNull(R);
    if (RC)
      v["class"] = TRI.getRegClassName(RC);
    else
      v["class"] = nullptr;
    if (RB)
      v["bank"] = RB->getName();
    else
      v["bank"] = nullptr;
    auto T = MRI.getType(R);
    if (T.isValid()) {
      std::string S;
      raw_string_ostream OS(S);
      T.print(OS);
      v["llt"] = S;
      if (T.isPointer() || (T.isFixedVector() && T.isPointerVector())) {
        unsigned AS = T.getAddressSpace();
        const auto &DL = MF.getDataLayout();
        json::Object Pointer{{"addressSpace", AS},
                             {"width", T.getScalarSizeInBits()},
                             {"layoutWidth", DL.getPointerSizeInBits(AS)},
                             {"indexWidth", DL.getIndexSizeInBits(AS)},
                             {"integral", !DL.isNonIntegralAddressSpace(AS)}};
        if (T.isVector())
          Pointer["lanes"] = T.getNumElements();
        v["pointer"] = std::move(Pointer);
      }
    } else
      v["llt"] = nullptr;
    json::Array defs, uses;
    for (const auto &O : MRI.def_operands(R))
      defs.push_back(site(O));
    for (const auto &O : MRI.use_nodbg_operands(R))
      uses.push_back(site(O));
    if (auto *D = MRI.getUniqueVRegDef(R))
      v["uniqueMI"] = index.at(D);
    else
      v["uniqueMI"] = nullptr;
    v["defs"] = std::move(defs);
    v["usesNoDbg"] = std::move(uses);
    regs.push_back(std::move(v));
  }
  // The number of an object is its position.
  json::Array Objects;
  for (unsigned Count = bases.size(); Count; --Count)
    Objects.push_back(nullptr);
  for (const auto &[Base, Number] : bases)
    Objects[Number] = objectFacts(Base, Positions);
  std::string Props;
  raw_string_ostream OS(Props);
  MF.getProperties().print(OS);
  auto &frame = MF.getFrameInfo();
  json::Object state{{"objects", frame.getNumObjects()},
                     {"stackSize", std::to_string(frame.getStackSize())},
                     {"variable", frame.hasVarSizedObjects()},
                     {"calls", frame.hasCalls()},
                     {"tail", frame.hasTailCall()},
                     {"opaqueSP", frame.hasOpaqueSPAdjustment()},
                     {"stackMap", frame.hasStackMap()},
                     {"patchPoint", frame.hasPatchPoint()},
                     {"frameAddress", frame.isFrameAddressTaken()},
                     {"returnAddress", frame.isReturnAddressTaken()},
                     {"winCFI", MF.hasWinCFI()}};
  return json::Object{{"format", "MachineSnapshot/v21"},
                      {"callFrameSetup", TII.getCallFrameSetupOpcode()},
                      {"callFrameDestroy", TII.getCallFrameDestroyOpcode()},
                      {"amdgpu", mircapture::amdgpuFacts(MF)},
                      {"frame", std::move(state)},
                      {"properties", Props},
                      {"cpu", MF.getSubtarget().getCPU()},
                      {"features", MF.getSubtarget().getFeatureString()},
                      {"layout", MF.getDataLayout().getStringRepresentation()},
                      {"fileLayout", mircapture::FileLayout},
                      {"triple", MF.getTarget().getTargetTriple().str()},
                      {"ssa", MRI.isSSA()},
                      {"blocks", std::move(blocks)},
                      {"mi", std::move(rows)},
                      {"memoryObjects", std::move(Objects)},
                      {"vregs", std::move(regs)}};
}
} // namespace
