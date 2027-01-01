//===- Tracking.h - GISelValueTracking with MIR source IDs ----*- C++ -*-===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_TRACKING_H
#define LLVM_TRACKING_H

#include "Facts.h"
#include "MILexer.h"
#include "SourceBlocks.h"
#include "llvm/ADT/StringMap.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/CodeGen/GlobalISel/GISelValueTracking.h"
#include "llvm/CodeGen/MIRParser/MIParser.h"
#include "llvm/CodeGen/MIRYamlMapping.h"
#include "llvm/CodeGen/MachineBranchProbabilityInfo.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/GlobalVariable.h"
#include "llvm/IR/Metadata.h"
#include "llvm/IR/ModuleSlotTracker.h"
#include "llvm/MC/MCInstrInfo.h"
#include "llvm/MC/MCRegisterInfo.h"
#include "llvm/MC/TargetRegistry.h"
#include "llvm/Support/CommandLine.h"
#include "llvm/Support/KnownBits.h"
#include "llvm/Support/KnownFPClass.h"
#include "llvm/Support/MathExtras.h"
#include "llvm/Support/YAMLParser.h"

namespace mircapture {
using namespace llvm;

static cl::opt<std::string> Tracking("mir-value-tracking", cl::Hidden);

// Targetless YAML has no type or opcode interpretation until a target is
// selected. For indexing only, intersect register and opcode sets of the pinned
// backends. Let MIRParser check the entire file under the unique match.
static cl::opt<bool> InferIndexTarget("mir-infer-index-target", cl::Hidden);
static cl::opt<bool> IndexDump("mir-index-dump", cl::Hidden);
// Only tell if a target of this build has an opcode with this name.
static cl::opt<std::string> FindOpcode("mir-find-opcode", cl::Hidden);
static bool InferredTarget;
static bool GenericDump;
static std::optional<DataLayout> DeclaredLayout;

[[noreturn]] static void findOpcode(StringRef Name) {
  bool Found = false;
  for (const Target &T : TargetRegistry::targets()) {
    std::unique_ptr<MCInstrInfo> MII(T.createMCInstrInfo());
    for (unsigned I = 0, E = MII ? MII->getNumOpcodes() : 0; I < E; ++I)
      Found |= MII->getName(I) == Name;
  }
  outs() << (Found ? "known\n" : "unknown\n");
  outs().flush();
  std::_Exit(0);
}

static StringRef inferIndexTarget(StringRef Text, StringRef Layout) {
  if (!FindOpcode.empty())
    findOpcode(FindOpcode);
  if (!Layout.empty()) {
    auto Parsed = DataLayout::parse(Layout);
    if (!Parsed)
      report_fatal_error(Twine(toString(Parsed.takeError())), false);
    DeclaredLayout = std::move(*Parsed);
  }
  StringSet<> Registers;
  StringMap<unsigned> CopyWidths;
  StringMap<unsigned> Opcodes;
  SourceMgr Sources;
  yaml::Stream Stream(Text, Sources);
  for (auto &Doc : Stream) {
    auto *Mapping = dyn_cast_or_null<yaml::MappingNode>(Doc.getRoot());
    if (!Mapping)
      continue;
    for (auto &Entry : *Mapping) {
      auto *Key = dyn_cast_or_null<yaml::ScalarNode>(Entry.getKey());
      SmallString<32> Storage;
      if (!Key || Key->getValue(Storage) != "body")
        continue;
      auto *Body = dyn_cast_or_null<yaml::BlockScalarNode>(Entry.getValue());
      if (!Body)
        continue;
      StringRef Rest = Body->getValue();
      MIToken Token;
      SmallVector<StringRef> Line;
      while (!Rest.empty()) {
        Rest = lexMIToken(Rest, Token, [](const char *, const Twine &Message) {
          report_fatal_error(Message, false);
        });
        // The number of a tied inline assembly operand is not a register.
        bool Tied = Token.is(MIToken::NamedRegister) &&
                    StringRef(Body->getValue().data(),
                              Token.range().data() - Body->getValue().data())
                        .ends_with("tiedto:");
        if (Token.is(MIToken::NamedRegister) && !Tied &&
            Token.stringValue() != "noreg")
          Registers.insert(Token.stringValue().upper());
        // A dump omits the triple. For a plain scalar COPY the destination
        // constrains the physical register class (e.g. W0 on MIPS vs AArch64).
        if (IndexDump && Token.is(MIToken::NamedRegister) && Line.size() >= 5 &&
            Line.back() == "COPY") {
          auto Tail = ArrayRef(Line).take_back(5);
          auto Ty = Tail[1];
          unsigned Width;
          if (Tail[0] == "(" && Tail[2] == ")" && Tail[3] == "=" &&
              (Ty.consume_front("i") || Ty.consume_front("s") ||
               Ty.consume_front("f")) &&
              !Ty.getAsInteger(10, Width) && Width) {
            auto [It, Added] =
                CopyWidths.try_emplace(Token.stringValue().upper(), Width);
            if (!Added && It->second != Width)
              report_fatal_error(
                  "conflicting register widths, supply --mtriple", false);
          }
        }
        if (Token.isNewlineOrEOF())
          Line.clear();
        else if (IndexDump)
          Line.push_back(Token.range());
        if (Token.is(MIToken::Identifier))
          Opcodes.try_emplace(Token.range(), 0);
      }
    }
  }
  if (Stream.failed())
    report_fatal_error("invalid MIR YAML", false);
  constexpr StringLiteral Targets[] = {"aarch64", "amdgcn",  "arm",
                                       "mips",    "riscv64", "x86_64"};
  unsigned Candidates = 0;
  for (auto [Index, Arch] : llvm::enumerate(Targets)) {
    Triple TT(Arch);
    std::string Error;
    const auto *Target = TargetRegistry::lookupTarget(TT, Error);
    if (!Target)
      report_fatal_error(Twine(Error), false);
    std::unique_ptr<MCRegisterInfo> MRI(Target->createMCRegInfo(TT));
    unsigned Found = 0;
    for (unsigned I = 1, E = MRI->getNumRegs(); I < E; ++I) {
      StringRef Name = MRI->getName(I);
      if (!Registers.contains(Name))
        continue;
      unsigned Width = CopyWidths.lookup(Name);
      if (!Width || llvm::any_of(MRI->regclasses(), [&](const auto &RC) {
            return RC.contains(I) &&
                   (!RC.getSizeInBits() || RC.getSizeInBits() == Width);
          }))
        ++Found;
    }
    if (Found == Registers.size())
      Candidates |= 1u << Index;
    std::unique_ptr<MCInstrInfo> MII(Target->createMCInstrInfo());
    for (unsigned I = 0, E = MII->getNumOpcodes(); I < E; ++I)
      if (auto It = Opcodes.find(MII->getName(I)); It != Opcodes.end())
        It->second |= 1u << Index;
  }
  // A bare identifier can also be a class or a bank. Only constrain the
  // candidates for spellings known to at least one instruction table.
  for (const auto &Entry : Opcodes)
    if (Entry.second)
      Candidates &= Entry.second;
  if (!Candidates)
    report_fatal_error("unknown MIR target, supply --mtriple", false);
  // LLVM requires a TargetMachine even for a target-independent constant.
  // Use a typed LLT parser and check the restricted operand set below. Its
  // layout, register file and machine properties are not source facts.
  if (IndexDump && Registers.empty() &&
      Candidates == (1u << std::size(Targets)) - 1) {
    GenericDump = true;
    return "aarch64";
  }
  if (!isPowerOf2_32(Candidates))
    report_fatal_error("ambiguous MIR target, supply --mtriple", false);
  InferredTarget = true;
  return Targets[llvm::countr_zero(Candidates)];
}

static void addGuards(json::Object &Facts, const MachineInstr &MI, LLT Ty,
                      StringRef Name) {
  unsigned Width = Ty.getScalarSizeInBits();
  switch (MI.getOpcode()) {
  case TargetOpcode::G_ASSERT_ALIGN:
  case TargetOpcode::G_ASSERT_ZEXT:
  case TargetOpcode::G_ASSERT_SEXT: {
    int64_t N = MI.getOperand(2).getImm();
    if (N <= 0)
      report_fatal_error("invalid assertion size", false);
    if (MI.getOpcode() == TargetOpcode::G_ASSERT_ALIGN) {
      if (!isPowerOf2_64(N) || Log2_64(N) > Width)
        report_fatal_error("invalid alignment", false);
      Facts["assertion"] = ("align(" + Name + ", " + Twine(N) + ")").str();
    } else if (N >= Width) {
      report_fatal_error("invalid extension size", false);
    } else if (MI.getOpcode() == TargetOpcode::G_ASSERT_SEXT) {
      Facts["assertion"] =
          ("signbits(" + Name + ", " + Twine(Width + 1 - N) + ")").str();
    } else {
      Facts["assertion"] = ("urange(" + Name + ", 0, " +
                            toString(APInt::getAllOnes(N), 10, false) + ")")
                               .str();
    }
    return;
  }
  case TargetOpcode::G_LOAD:
    break;
  default:
    return;
  }
  if (!MI.hasOneMemOperand() || MI.getNumDefs() != 1)
    return;
  const auto *Mem = *MI.memoperands_begin();
  const auto *Ranges = Mem->getRanges();
  if (!Ranges || Ty != Mem->getMemoryType())
    return;
  if (!Ranges->getNumOperands() || Ranges->getNumOperands() % 2)
    report_fatal_error("invalid range length", false);
  json::Array Pairs;
  for (unsigned I = 0; I < Ranges->getNumOperands(); I += 2) {
    json::Array Pair;
    for (unsigned J : {I, I + 1}) {
      auto *Bound = mdconst::dyn_extract<ConstantInt>(Ranges->getOperand(J));
      if (!Bound || Bound->getBitWidth() != Width)
        report_fatal_error("range width mismatch", false);
      const auto &Bits = Bound->getValue();
      if (Bits.getActiveBits() <= 64)
        Pair.push_back(Bits.getZExtValue());
      else
        Pair.push_back(toString(Bits, 10, false));
    }
    Pairs.push_back(std::move(Pair));
  }
  Facts["range"] =
      json::Object{{"width", Width}, {"halfOpen", std::move(Pairs)}};
}

// Preserve source IDs even if LLVM coalesces pool entries or renumbers frame
// indices. The YAML objects are available only during MIR initialization.
static void addHeader(json::Object &Result,
                      const yaml::MachineFunction &Header) {
  json::Object Frames, Constants, Tables;
  auto Frame = [&](StringRef Prefix, const auto &Object, bool Variable) {
    json::Object Entry{{"id", Object.ID.Value},
                       {"offset", Object.Offset},
                       {"size", Object.Size}};
    if (Variable)
      Entry["size"] = nullptr;
    if (Object.Alignment)
      Entry["align"] = Object.Alignment->value();
    Frames[(Prefix + Twine(Object.ID.Value)).str()] = std::move(Entry);
  };
  for (const auto &Object : Header.FixedStackObjects)
    Frame("%fixed-stack.", Object, false);
  for (const auto &Object : Header.StackObjects)
    Frame("%stack.", Object,
          Object.Type == yaml::MachineStackObject::VariableSized);
  for (const auto &Constant : Header.Constants) {
    json::Object Entry{{"value", Constant.Value.Value}};
    if (Constant.Alignment)
      Entry["align"] = Constant.Alignment->value();
    Constants["%const." + std::to_string(Constant.ID.Value)] = std::move(Entry);
  }
  for (const auto &Table : Header.JumpTableInfo.Entries) {
    json::Array Blocks;
    for (const auto &Block : Table.Blocks)
      Blocks.push_back(Block.Value);
    Tables["%jump-table." + std::to_string(Table.ID.Value)] = std::move(Blocks);
  }
  if (!Frames.empty())
    Result["frameObjects"] = std::move(Frames);
  if (!Constants.empty())
    Result["constantPool"] = std::move(Constants);
  if (!Tables.empty())
    Result["jumpTables"] = std::move(Tables);

  auto Spelling = [](const yaml::StringValue &Field) {
    auto Range = Field.SourceRange;
    return std::string(Range.Start.getPointer(), Range.End.getPointer());
  };
  json::Array LiveIns;
  for (const auto &Live : Header.LiveIns) {
    json::Object Entry{{"reg", Spelling(Live.Register)}};
    if (Live.VirtualRegister.SourceRange.isValid())
      Entry["virtual-reg"] = Spelling(Live.VirtualRegister);
    LiveIns.push_back(std::move(Entry));
  }
  if (!LiveIns.empty())
    Result["properties"] = json::Object{{"liveins", std::move(LiveIns)}};
}

// GISelValueTracking stops the process if a query reaches one of these
// operations with a scalable vector. A query can reach each operation of a
// function through its operands, so find them before the first query.
static const MachineInstr *findUntracked(const MachineFunction &MF) {
  const auto &MRI = MF.getRegInfo();
  for (const auto &Block : MF)
    for (const auto &MI : Block.instrs()) {
      switch (MI.getOpcode()) {
      case TargetOpcode::G_UNMERGE_VALUES:
        break;
      // Only the search for a floating-point constant looks through a cast.
      case TargetOpcode::G_TRUNC:
      case TargetOpcode::G_SEXT:
      case TargetOpcode::G_ZEXT:
        if (Tracking != "all")
          continue;
        break;
      default:
        continue;
      }
      if (MRI.getType(MI.getOperand(MI.getNumOperands() - 1).getReg())
              .isScalableVector())
        return &MI;
    }
  return nullptr;
}

static void printTracking(PerFunctionMIParsingState &PFS,
                          const SourceBlocks &Source,
                          const yaml::MachineFunction &Header) {
  if (Tracking.empty())
    return;
  if (Tracking != "all" && Tracking != "integer" && Tracking != "types" &&
      Tracking != "index")
    report_fatal_error("invalid MIR tracking mode", false);

  auto &MF = PFS.MF;
  const auto &MRI = MF.getRegInfo();
  if (!MRI.isSSA())
    report_fatal_error("value tracking requires SSA", false);

  // The parser may renumber even dense registers and blocks. Recover the
  // spelling while both parser slot maps are still alive.
  DenseMap<Register, std::string> Names;
  for (const auto &[Slot, Info] : PFS.VRegInfos)
    Names[Info->VReg] = "%" + std::to_string(Slot.id());
  for (const auto &Entry : PFS.VRegInfosNamed)
    Names[Entry.second->VReg] = ("%" + Entry.first()).str();
  DenseMap<const MachineBasicBlock *, std::string> Labels;
  for (const auto &[Slot, Block] : PFS.MBBSlots)
    Labels[Block] = "%bb." + std::to_string(Slot);

  std::string Symbol;
  raw_string_ostream OS(Symbol);
  MF.getFunction().printAsOperand(OS, /*PrintType=*/false);
  StringRef Name = MF.getName();
  if (Name.empty() || Name.starts_with("\"") || llvm::all_of(Name, isDigit))
    Name = StringRef(Symbol).drop_front();
  if (Tracking == "all" || Tracking == "integer")
    if (const auto *MI = findUntracked(MF)) {
      std::string Reason;
      raw_string_ostream(Reason)
          << "LLVM cannot track the value of "
          << Names.at(MI->getOperand(0).getReg()) << " through "
          << MF.getSubtarget().getInstrInfo()->getName(MI->getOpcode())
          << " with the scalable type "
          << MRI.getType(MI->getOperand(MI->getNumOperands() - 1).getReg());
      outs() << json::Value(json::Object{{"name", Name},
                                         {"symbol", Symbol},
                                         {"status", "UNSUPPORTED"},
                                         {"reason", std::move(Reason)}})
             << '\n';
      return;
    }

  DenseMap<int, std::string> FrameNames;
  for (auto [Slot, FI] : PFS.FixedStackObjectSlots)
    FrameNames[FI] = "%fixed-stack." + std::to_string(Slot);
  for (auto [Slot, FI] : PFS.StackObjectSlots)
    FrameNames[FI] = "%stack." + std::to_string(Slot);

  // Use the same query depth and explicit definitions as the new PM printers.
  unsigned Depth =
      MF.getTarget().getOptLevel() == CodeGenOptLevel::None ? 2 : 6;
  GISelValueTracking VTA(MF, Depth);
  json::Object Registers;
  json::Array Blocks;
  auto Machine = machineFacts(MF);
  auto &Body = *Machine.getArray("mi");
  unsigned Index = 0;
  MachineBranchProbabilityInfo Probabilities;
  ModuleSlotTracker Slots(MF.getFunction().getParent());
  Slots.incorporateFunction(MF.getFunction());
  const auto &TRI = *MF.getSubtarget().getRegisterInfo();
  auto PhysName = [&](Register R) {
    return "$" + StringRef(TRI.getName(R)).lower();
  };
  for (const auto &Block : MF) {
    json::Array Preds, Succs, Targets;
    json::Object Numerators;
    for (const auto *Pred : Block.predecessors())
      Preds.push_back(Labels.at(Pred));
    for (const auto &[I, Succ] : llvm::enumerate(Block.successors())) {
      const auto &Label = Labels.at(Succ);
      Succs.push_back(Label);
      Numerators[Label] =
          Probabilities.getEdgeProbability(&Block, I).getNumerator();
    }
    json::Object Info{{"name", Labels.at(&Block).substr(1)},
                      {"start", Index},
                      {"alignment", Block.getAlignment().value()},
                      {"maxBytesForAlignment", Block.getMaxBytesForAlignment()},
                      {"predecessors", std::move(Preds)},
                      {"successors", std::move(Succs)},
                      {"probabilityNumerators", std::move(Numerators)},
                      {"successorSource", "llc"}};
    if (auto It = Source.Weights.find(&Block); It != Source.Weights.end()) {
      Info["successorSource"] = "printed";
      json::Object Weights;
      for (const auto &[Succ, Weight] : It->second)
        Weights[Labels.at(Succ)] = Weight;
      if (!Weights.empty())
        Info["weights"] = std::move(Weights);
    }
    if (auto It = Source.IDs.find(&Block); It != Source.IDs.end()) {
      const auto &ID = It->second;
      Info["bbId"] =
          json::Object{{"baseId", ID.BaseID}, {"cloneId", ID.CloneID}};
    }
    if (const auto *BB = Block.getBasicBlock()) {
      std::string Ref;
      raw_string_ostream Stream(Ref);
      BB->printAsOperand(Stream, /*PrintType=*/false, Slots);
      Info["irBlock"] = ("%ir-block." + StringRef(Ref).drop_front()).str();
    }
    json::Object Masks;
    for (const auto &Live : Block.liveins())
      if (!Live.LaneMask.all())
        Masks[PhysName(Live.PhysReg)] = Live.LaneMask.getAsInteger();
    if (!Masks.empty())
      Info["liveInMasks"] = std::move(Masks);
    if (auto Weight = Block.getIrrLoopHeaderWeight())
      Info["loopHeaderWeight"] = *Weight;
    for (const auto &MI : Block.instrs()) {
      if (GenericDump &&
          (isTargetSpecificOpcode(MI.getOpcode()) || MI.mayLoadOrStore() ||
           !llvm::all_of(MI.operands(), [&](const MachineOperand &MO) {
             if (!MO.isReg())
               return MO.isImm() || MO.isCImm() || MO.isFPImm() || MO.isMBB();
             auto R = MO.getReg();
             return R.isVirtual() && !MO.getSubReg() &&
                    !MRI.getRegClassOrNull(R) && !MRI.getRegBankOrNull(R) &&
                    MRI.getType(R).isValid() &&
                    !MRI.getType(R).isPointerOrPointerVector();
           })))
        report_fatal_error("ambiguous MIR target, supply --mtriple", false);
      auto &Row = *Body[Index].getAsObject();
      Row["opcodeID"] = MI.getOpcode();
      Row["opcode"] = Row.getString("mnemonic")->str();
      Row["block"] = Labels.at(&Block).substr(1);
      json::Array Defs, Uses, BlockOperands, Incoming, FrameIndices;
      auto &Operands = *Row.getArray("operands");
      for (const auto &MO : MI.operands()) {
        unsigned Pos = MO.getOperandNo();
        auto &Operand = *Operands[Pos].getAsObject();
        if (MO.isGlobal()) {
          auto *GV = dyn_cast<GlobalVariable>(MO.getGlobal());
          if (GV && GV->hasName() && !GV->isThreadLocal()) {
            Operand["globalHex"] = toHex(GV->getName(), /*LowerCase=*/true);
            Operand["addressSpace"] = GV->getAddressSpace();
            Operand["offset"] = std::to_string(MO.getOffset());
          }
        }
        if (MO.isFI())
          FrameIndices.push_back(FrameNames.at(MO.getIndex()));
        if (MO.isMBB()) {
          const auto &Label = Labels.at(MO.getMBB());
          Operand["blockRef"] = Label;
          BlockOperands.push_back(Label);
          if (MI.isBranch())
            Targets.push_back(Label);
          // PHI pairs follow operand order, which may differ from the
          // block's predecessor list even when the CFG is unchanged.
          if (MI.isPHI()) {
            auto Value = Operands[Pos - 1].getAsObject()->getString("register");
            if (!Value)
              report_fatal_error("missing PHI incoming register", false);
            Incoming.push_back(
                json::Object{{"block", Label}, {"value", *Value}});
          }
          continue;
        }
        if (!MO.isReg() || !MO.getReg())
          continue;
        Register R = MO.getReg();
        std::string Name;
        if (R.isVirtual()) {
          auto It = Names.find(R);
          if (It == Names.end())
            report_fatal_error("register has no MIR source slot", false);
          Name = It->second;
        } else {
          Name = PhysName(R);
        }
        Operand["register"] = Name;
        (MO.isDef() ? Defs : Uses).push_back(Name);
        auto &Entry = Registers.try_emplace(Name, json::Object{}).first->second;
        auto &Sites = Entry.getAsObject()
                          ->try_emplace(MO.isDef() ? "definitions" : "uses",
                                        json::Array{})
                          .first->second;
        // A register may supply several distinct operands of one MI.
        Sites.getAsArray()->push_back(Index);
      }
      if (!FrameIndices.empty())
        Row["frameIndices"] = std::move(FrameIndices);
      if (!BlockOperands.empty())
        Row["blockOperands"] = std::move(BlockOperands);
      if (!Incoming.empty())
        Row["incoming"] = std::move(Incoming);
      Row["defs"] = std::move(Defs);
      Row["uses"] = std::move(Uses);
      auto &Memory = *Row.getArray("memory");
      for (const auto &[I, MMO] : llvm::enumerate(MI.memoperands())) {
        auto &Access = *Memory[I].getAsObject();
        if (auto Type = Access.getString("llt"))
          Access["type"] = Type->str();
        else
          Access["type"] = "unknown-size";
        // Inferring the instruction set does not determine a pointer ABI.
        auto Ty = MMO->getMemoryType();
        if (InferredTarget && Ty.isPointerOrPointerVector()) {
          if (!DeclaredLayout) {
            Access.erase("bytes");
            Access.erase("align");
            continue;
          }
          if (DeclaredLayout->getPointerSizeInBits(Ty.getAddressSpace()) !=
              Ty.getScalarSizeInBits())
            report_fatal_error("pointer layout differs from inferred target",
                               false);
        }
        Access["effectiveAlign"] = MMO->getAlign().value();
        Access["align"] = MMO->getAlign().value();
        auto Size = MMO->getSize();
        if (Size.isPrecise())
          Access[Size.isScalable() ? "minSizeBytes" : "sizeBytes"] =
              Size.getValue().getKnownMinValue();
      }
      ++Index;
      // The printer visits the bundle header only.
      if (MI.isBundledWithPred())
        continue;
      for (const auto &MO : MI.defs()) {
        if (!MO.isReg() || !MO.getReg().isVirtual())
          continue;
        Register R = MO.getReg();
        LLT Ty = MRI.getType(R);
        if (!Ty.isValid())
          continue;
        if (MRI.getUniqueVRegDef(R) != &MI ||
            Registers.getObject(Names.at(R))->get("type"))
          report_fatal_error("ambiguous value tracking definition", false);
        std::string Type, Bits;
        raw_string_ostream TypeOS(Type);
        Ty.print(TypeOS);
        auto &Facts = *Registers.getObject(Names.at(R));
        Facts["type"] = Type;
        // Rewrite import needs only types. MachineVerifier does not check
        // intrinsic arity, so do not query value tracking before decoding.
        if (Tracking == "types")
          continue;
        std::string Operand;
        raw_string_ostream(Operand) << MO;
        Facts["printedOperand"] = std::move(Operand);
        addGuards(Facts, MI, Ty, Names.at(R));
        if (MRI.getVRegName(R).empty()) {
          std::string Printed = "%" + std::to_string(R.virtRegIndex());
          if (Printed != Names.at(R))
            Facts["printedRegister"] = std::move(Printed);
        }
        // A saved report supplies conditional facts. Index only the
        // original MIR definitions, widths and printer spellings here.
        if (Tracking == "index") {
          Facts["scalarWidth"] = Ty.getScalarSizeInBits();
          continue;
        }
        raw_string_ostream(Bits) << VTA.getKnownBits(R);
        Facts["KnownBits"] = Bits;
        Facts["SignBits"] = std::to_string(VTA.computeNumSignBits(R));
        Facts["IsKnownNeverZero"] = VTA.isKnownNeverZero(R) ? "1" : "0";
        if (Tracking == "all") {
          auto FP = VTA.computeKnownFPClass(R);
          std::string Classes;
          raw_string_ostream(Classes) << FP.getKnownFPClasses();
          Facts["FPClasses"] = std::move(Classes);
          auto Sign = FP.getSignBit();
          Facts["SignBitKnown"] = Sign ? (*Sign ? "1" : "0") : "?";
        }
      }
    }
    if (!Targets.empty())
      Info["branchTargets"] = std::move(Targets);
    Blocks.push_back(std::move(Info));
  }
  json::Object Result{
      {"name", Name},
      {"symbol", Symbol},
      {"registers", std::move(Registers)},
      {"blocks", std::move(Blocks)},
      {"body", std::move(Body)},
      {"target",
       json::Object{
           {"datalayout", MF.getDataLayout().getStringRepresentation()},
           {"triple", MF.getTarget().getTargetTriple().str()}}}};
  addHeader(Result, Header);
  if (GenericDump) {
    Result["target"] = json::Object{{"parserOnly", "aarch64"}};
    outs() << json::Value(std::move(Result)) << '\n';
    return;
  }
  if (InferredTarget)
    (*Result.getObject("target"))["inferredFromBody"] = true;
  Machine.erase("mi");
  Result["machine"] = std::move(Machine);
  outs() << json::Value(std::move(Result)) << '\n';
}
} // namespace mircapture
#endif
