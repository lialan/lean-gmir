//===- Address.h - Selected machine memory operands ------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_ADDRESS_H
#define LLVM_ADDRESS_H

#include "AArch64InstrInfo.h"
#include "llvm/CodeGen/TargetInstrInfo.h"
#include "llvm/Support/JSON.h"
#include "llvm/TargetParser/Triple.h"

namespace mircapture {
// AArch64's TII displacement query excludes register offsets. Keep the
// extension and scaling bits as separate operands for the consumer.
inline unsigned getIndexedWidth(unsigned Opcode) {
  using namespace llvm;
  switch (Opcode) {
  case AArch64::LDRWroW:
  case AArch64::LDRWroX:
  case AArch64::STRWroW:
  case AArch64::STRWroX:
  case AArch64::LDRSroW:
  case AArch64::LDRSroX:
  case AArch64::STRSroW:
  case AArch64::STRSroX:
    return 4;
  case AArch64::LDRXroW:
  case AArch64::LDRXroX:
  case AArch64::STRXroW:
  case AArch64::STRXroX:
  case AArch64::LDRDroW:
  case AArch64::LDRDroX:
  case AArch64::STRDroW:
  case AArch64::STRDroX:
    return 8;
  default:
    return 0;
  }
}

inline llvm::json::Value getAddressMode(const llvm::MachineInstr &MI,
                                        const llvm::TargetInstrInfo &TII,
                                        const llvm::Triple &Target) {
  using namespace llvm;
  unsigned Count = MI.getNumOperands();
  if (!isTargetSpecificOpcode(MI.getOpcode()) || MI.isPseudo() ||
      MI.isBundled() || MI.mayLoad() == MI.mayStore() ||
      Count != MI.getDesc().getNumOperands() ||
      Count != MI.getNumExplicitOperands())
    return nullptr;
  unsigned Base = 1, Value = 0;
  if (Target.isAArch64()) {
    if (Count < 2 || !MI.getOperand(Base).isReg() ||
        !MI.getOperand(Value).isReg())
      return nullptr;
    if (unsigned Bytes = getIndexedWidth(MI.getOpcode())) {
      if (Count != 5 || !MI.getOperand(2).isReg() ||
          !MI.getOperand(3).isImm() || !MI.getOperand(4).isImm() ||
          uint64_t(MI.getOperand(3).getImm()) > 1 ||
          uint64_t(MI.getOperand(4).getImm()) > 1)
        return nullptr;
      return json::Object{{"base", Base},
                          {"value", Value},
                          {"bytes", Bytes},
                          {"index", 2},
                          {"sign", MI.getOperand(3).getImm() != 0},
                          {"scale", MI.getOperand(4).getImm() != 0}};
    }
    if (Count != 3 || !MI.getOperand(2).isImm())
      return nullptr;
    TypeSize Scale = TypeSize::getFixed(0), Width = TypeSize::getFixed(0);
    int64_t Min, Max;
    int64_t Imm = MI.getOperand(2).getImm();
    if (!AArch64InstrInfo::getMemOpInfo(MI.getOpcode(), Scale, Width, Min,
                                        Max) ||
        Scale.isScalable() || Width.isScalable() || Imm < Min || Imm > Max ||
        !Scale.getFixedValue() || !Width.getFixedValue())
      return nullptr;
    return json::Object{
        {"base", Base},
        {"value", Value},
        {"bytes", Width.getFixedValue()},
        {"unit", Scale.getFixedValue()},
        {"offset", std::to_string(Imm * int64_t(Scale.getFixedValue()))}};
  }
  if (!Target.isX86())
    return nullptr;
  // X86 TII obtains the width from the MMO. Only accept one memory
  // tuple with no index register or segment override.
  if (Count != 6 || MI.getNumMemOperands() != 1)
    return nullptr;
  if (MI.mayStore()) {
    Base = 0;
    Value = 5;
  }
  if (!MI.getOperand(Value).isReg() || !MI.getOperand(Base).isReg())
    return nullptr;
  for (unsigned K = Base; K < Base + 5; ++K)
    if (MI.getDesc().operands()[K].OperandType != MCOI::OPERAND_MEMORY)
      return nullptr;
  for (unsigned K : {Base + 2, Base + 4})
    if (!MI.getOperand(K).isReg() || MI.getOperand(K).getReg())
      return nullptr;
  if (!MI.getOperand(Base + 1).isImm() || !MI.getOperand(Base + 3).isImm())
    return nullptr;
  SmallVector<const MachineOperand *, 1> Bases;
  int64_t Offset;
  bool Scalable;
  auto Width = LocationSize::beforeOrAfterPointer();
  if (!TII.getMemOperandsWithOffsetWidth(MI, Bases, Offset, Scalable, Width) ||
      Scalable || Bases.size() != 1 || Bases.front() != &MI.getOperand(Base) ||
      !Width.hasValue() || !Width.isPrecise() ||
      Width.getValue().isScalable() || !Width.getValue().getFixedValue())
    return nullptr;
  return json::Object{{"base", Base},
                      {"value", Value},
                      {"bytes", Width.getValue().getFixedValue()},
                      {"unit", 1},
                      {"offset", std::to_string(Offset)}};
}
} // namespace mircapture

#endif
