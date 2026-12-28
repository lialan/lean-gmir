//===- Tracking.h - GISelValueTracking with MIR source IDs ----*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_TRACKING_H
#define LLVM_TRACKING_H

#include "Facts.h"
#include "SourceBlocks.h"
#include "llvm/CodeGen/GlobalISel/GISelValueTracking.h"
#include "llvm/CodeGen/MIRParser/MIParser.h"
#include "llvm/CodeGen/MachineBranchProbabilityInfo.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/Metadata.h"
#include "llvm/IR/ModuleSlotTracker.h"
#include "llvm/Support/CommandLine.h"
#include "llvm/Support/KnownBits.h"
#include "llvm/Support/KnownFPClass.h"

namespace mircapture {
using namespace llvm;

static cl::opt<std::string> Tracking("mir-value-tracking", cl::Hidden);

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

static void printTracking(PerFunctionMIParsingState &PFS,
                          const SourceBlocks &Source) {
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
      auto &Row = *Body[Index].getAsObject();
      Row["opcodeID"] = MI.getOpcode();
      Row["opcode"] = Row.getString("mnemonic")->str();
      Row["block"] = Labels.at(&Block).substr(1);
      json::Array Defs, Uses, BlockOperands, Incoming;
      auto &Operands = *Row.getArray("operands");
      for (const auto &MO : MI.operands()) {
        unsigned Pos = MO.getOperandNo();
        auto &Operand = *Operands[Pos].getAsObject();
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
      if (!BlockOperands.empty())
        Row["blockOperands"] = std::move(BlockOperands);
      if (!Incoming.empty())
        Row["incoming"] = std::move(Incoming);
      Row["defs"] = std::move(Defs);
      Row["uses"] = std::move(Uses);
      auto &Memory = *Row.getArray("memory");
      for (const auto &[I, MMO] : llvm::enumerate(MI.memoperands())) {
        auto &Access = *Memory[I].getAsObject();
        Access["effectiveAlign"] = MMO->getAlign().value();
        Access["align"] = MMO->getAlign().value();
        auto Size = MMO->getSize();
        if (Size.isPrecise() && !Size.isScalable())
          Access["sizeBytes"] = Size.getValue().getFixedValue();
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
  std::string Symbol;
  raw_string_ostream OS(Symbol);
  MF.getFunction().printAsOperand(OS, /*PrintType=*/false);
  StringRef Name = MF.getName();
  if (Name.empty() || Name.starts_with("\"") || llvm::all_of(Name, isDigit))
    Name = StringRef(Symbol).drop_front();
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
  Machine.erase("mi");
  Result["machine"] = std::move(Machine);
  outs() << json::Value(std::move(Result)) << '\n';
}
} // namespace mircapture
#endif
