//===- RegisterBytes.cpp - Check AArch64 register transfers ---------------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#include "Binding.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/CodeGen/MachineInstr.h"
#include "llvm/IR/IntrinsicsAArch64.h"

#include "AArch64GenRegisterInfoEnums.inc"

namespace mir {
// Positive indices name input bytes, zero is a literal, and negative
// indices identify independent choices. COPY preserves choice identity.
using Bytes = SmallVector<int, 16>;

static unsigned lowBytes(unsigned Sub) {
  switch (Sub) {
  case AArch64::bsub:
    return 1;
  case AArch64::hsub:
    return 2;
  case AArch64::ssub:
    return 4;
  case AArch64::dsub:
    return 8;
  default:
    return 0;
  }
}

static std::string physical(unsigned Size, bool GP, unsigned Index) {
  if (GP && Size != 4 && Size != 8)
    return {};
  return (Size == 1   ? "B"
          : Size == 2 ? "H"
          : Size == 4 ? (GP ? "W" : "S")
          : Size == 8 ? (GP ? "X" : "D")
                      : "Q") +
         utostr(Index);
}

static unsigned firstFPRWidth(StringRef Name) {
  for (unsigned Size : {1u, 2u, 4u, 8u, 16u})
    if (Name == physical(Size, false, 0))
      return Size * 8;
  return 0;
}

namespace {
// A bank-transfer claim compares the low result only. The
// instruction and operand order must match before applying the shared
// arithmetic theorem. FACGE and FACGT quantify over the common operation
// with a fixed FP environment.
struct Transfer {
  unsigned ID;
  StringLiteral Opcode;
  unsigned Width, Arity;
  StringLiteral Term;
  bool Accumulate = false, FP = false;
};

constexpr Transfer Transfers[] = {
    {Intrinsic::aarch64_neon_sqadd, "SQADDv1i32", 32, 2,
     "AArch64.neonCopies 32 true false"},
    {Intrinsic::aarch64_neon_uqadd, "UQADDv1i32", 32, 2,
     "AArch64.neonCopies 32 false false"},
    {Intrinsic::aarch64_neon_sqsub, "SQSUBv1i32", 32, 2,
     "AArch64.neonCopies 32 true true"},
    {Intrinsic::aarch64_neon_uqsub, "UQSUBv1i32", 32, 2,
     "AArch64.neonCopies 32 false true"},
    {Intrinsic::aarch64_neon_sqadd, "SQADDv1i64", 64, 2,
     "AArch64.neonCopies 64 true false"},
    {Intrinsic::aarch64_neon_uqadd, "UQADDv1i64", 64, 2,
     "AArch64.neonCopies 64 false false"},
    {Intrinsic::aarch64_neon_sqsub, "SQSUBv1i64", 64, 2,
     "AArch64.neonCopies 64 true true"},
    {Intrinsic::aarch64_neon_uqsub, "UQSUBv1i64", 64, 2,
     "AArch64.neonCopies 64 false true"},
    {Intrinsic::aarch64_neon_sqneg, "SQNEGv1i32", 32, 1,
     "Selection.bankTransfer 32 32 1 (fun x => sat 32 true (-(x 0).toInt))"},
    {Intrinsic::aarch64_neon_sqabs, "SQABSv1i32", 32, 1,
     "Selection.bankTransfer 32 32 1 (fun x => sat 32 true (Int.natAbs (x "
     "0).toInt))"},
    {Intrinsic::aarch64_neon_sqdmulh, "SQDMULHv1i32", 32, 2,
     "Selection.bankTransfer 32 32 2 (fun x => Selection.mulHigh false false 0 "
     "(x 0) (x 1))"},
    {Intrinsic::aarch64_neon_sqrdmulh, "SQRDMULHv1i32", 32, 2,
     "Selection.bankTransfer 32 32 2 (fun x => Selection.mulHigh false true 0 "
     "(x 0) (x 1))"},
    {Intrinsic::aarch64_neon_sqrdmlah, "SQRDMLAHv1i32", 32, 3,
     "Selection.bankTransfer 32 32 3 (fun x => Selection.mulHigh false true (x "
     "0) (x 1) (x 2))",
     true},
    {Intrinsic::aarch64_neon_sqrdmlsh, "SQRDMLSHv1i32", 32, 3,
     "Selection.bankTransfer 32 32 3 (fun x => Selection.mulHigh true true (x "
     "0) (x 1) (x 2))",
     true},
    {Intrinsic::aarch64_neon_suqadd, "SUQADDv1i32", 32, 2,
     "Selection.bankTransfer 32 32 2 (fun x => sat 32 true ((x 0).toInt + (x "
     "1).toNat))",
     true},
    {Intrinsic::aarch64_neon_usqadd, "USQADDv1i32", 32, 2,
     "Selection.bankTransfer 32 32 2 (fun x => sat 32 false ((x 0).toNat + (x "
     "1).toInt))",
     true},
    {Intrinsic::aarch64_neon_sshl, "SSHLv1i64", 64, 2,
     "Selection.bankTransfer 64 64 2 (fun x => Selection.variableShift true "
     "false false (x 0) (x 1))"},
    {Intrinsic::aarch64_neon_ushl, "USHLv1i64", 64, 2,
     "Selection.bankTransfer 64 64 2 (fun x => Selection.variableShift false "
     "false false (x 0) (x 1))"},
    {Intrinsic::aarch64_neon_srshl, "SRSHLv1i64", 64, 2,
     "Selection.bankTransfer 64 64 2 (fun x => Selection.variableShift true "
     "false true (x 0) (x 1))"},
    {Intrinsic::aarch64_neon_urshl, "URSHLv1i64", 64, 2,
     "Selection.bankTransfer 64 64 2 (fun x => Selection.variableShift false "
     "false true (x 0) (x 1))"},
    {Intrinsic::aarch64_neon_sqshl, "SQSHLv1i32", 32, 2,
     "Selection.bankTransfer 32 32 2 (fun x => Selection.variableShift true "
     "true false (x 0) (x 1))"},
    {Intrinsic::aarch64_neon_uqshl, "UQSHLv1i32", 32, 2,
     "Selection.bankTransfer 32 32 2 (fun x => Selection.variableShift false "
     "true false (x 0) (x 1))"},
    {Intrinsic::aarch64_neon_sqrshl, "SQRSHLv1i32", 32, 2,
     "Selection.bankTransfer 32 32 2 (fun x => Selection.variableShift true "
     "true true (x 0) (x 1))"},
    {Intrinsic::aarch64_neon_uqrshl, "UQRSHLv1i32", 32, 2,
     "Selection.bankTransfer 32 32 2 (fun x => Selection.variableShift false "
     "true true (x 0) (x 1))"},
    {Intrinsic::aarch64_neon_facge, "FACGE32", 32, 2,
     "Selection.bankTransfer 32 32 2", false, true},
    {Intrinsic::aarch64_neon_facgt, "FACGT64", 64, 2,
     "Selection.bankTransfer 64 64 2", false, true},
    {Intrinsic::aarch64_neon_facge, "FACGE64", 64, 2,
     "Selection.bankTransfer 64 64 2", false, true},
    {Intrinsic::aarch64_neon_facgt, "FACGT32", 32, 2,
     "Selection.bankTransfer 32 32 2", false, true},
};

struct Block {
  std::map<unsigned, unsigned> Sizes, Lanes;
  std::map<unsigned, StringRef> Types;
  const Transfer *Operation = nullptr;
  bool CrossBankReturn = false;
  // Input byte IDs start at one. Reserve a disjoint range for the result
  // of the single NEON instruction, so a bypassing COPY cannot match it.
  static constexpr int ResultBase = 16 * 16 + 1;
  std::set<unsigned> GPR;
  std::map<unsigned, Bytes> Values;
  A Inputs, Writes, Returns, Result, Outputs;
  int NextInput = 1, NextChoice = -1;
  unsigned WiderReturnBits = 0;
  // The bytes of IMPLICIT_DEF, the ones that an instruction took from each
  // register, and the first register from which it took one again.
  std::set<int> Undefined;
  std::set<std::pair<unsigned, int>> Taken;
  std::string Shared;

  // TargetOpcodes.def: each use of a register of IMPLICIT_DEF "may observe a
  // different value". One choice for each byte is correct only for one use.
  void take(ArrayRef<unsigned> Sources, ArrayRef<int> Bytes) {
    std::set<int> Here;
    for (int B : Bytes) {
      if (!Undefined.count(B))
        continue;
      bool Again = !Here.insert(B).second;
      for (unsigned Reg : Sources) {
        auto It = Values.find(Reg);
        if (It == Values.end() || !llvm::is_contained(It->second, B))
          continue;
        if ((!Taken.insert({Reg, B}).second || Again) && Shared.empty())
          Shared = "%" + utostr(Reg & 0x7fffffff);
        Again = true;
      }
    }
  }

  bool registers(const O &Facts, bool Machine) {
    for (const auto &Item : array(Facts, "vregs")) {
      const auto &R = obj(Item);
      unsigned ID = num(R, "vreg"), Size;
      auto Class = R.getString("class"), Bank = R.getString("bank");
      auto Type = R.getString("llt");
      if (Machine) {
        if (!Class || Bank || Type)
          return false;
        StringRef RC = *Class;
        if (RC == "GPR32all" || RC == "GPR32" || RC == "GPR64all" ||
            RC == "GPR64") {
          GPR.insert(ID);
          Size = RC.starts_with("GPR32") ? 4 : 8;
        } else {
          unsigned Bits;
          if (!RC.consume_front("FPR") || RC.getAsInteger(10, Bits) || Bits % 8)
            return false;
          Size = Bits / 8;
        }
      } else {
        if (Class || !Type || (Bank != "GPR" && Bank != "FPR"))
          return false;
        Types.emplace(ID, *Type);
        auto Shape = integerShape(*Type);
        if (!Shape.Width || Shape.Width % 8)
          return false;
        Size = Shape.Width / 8 * Shape.Count;
        Lanes[ID] = Shape.Count;
        if (Bank == "GPR")
          GPR.insert(ID);
      }
      if ((Size != 1 && Size != 2 && Size != 4 && Size != 8 && Size != 16) ||
          !Sizes.emplace(ID, Size).second)
        return false;
    }
    return true;
  }

  bool decode(const O &Facts, bool Machine, bool Slice, bool AllowTransfer) {
    auto Props = str(Facts, "properties");
    const auto &Code = array(Facts, "mi");
    if (!flag(Facts, "ssa") || array(Facts, "blocks").size() != 1 ||
        Code.empty() || Code.size() > 128 || !registers(Facts, Machine) ||
        !StringRef(Props).contains("Legalized, RegBankSelected") ||
        StringRef(Props).contains(", Selected") != Machine ||
        StringRef(Props).contains("FailsVerification"))
      return false;
    const auto &BB = obj(array(Facts, "blocks")[0]);
    if (flag(BB, "eh") || !array(BB, "pred").empty() ||
        !array(BB, "succ").empty())
      return false;
    std::set<std::string> Live;
    for (const auto &Item : array(BB, "live"))
      if (str(obj(Item), "lanes") != "18446744073709551615" ||
          !Live.insert(str(obj(Item), "reg")).second)
        return false;
    // A standalone fragment observes all terminal SSA definitions in
    // program order. A function must instead have a checked return.
    SmallVector<unsigned> Definitions;
    DenseSet<unsigned> Used;
    for (auto [I, Item] : llvm::enumerate(Code)) {
      const auto &MI = obj(Item);
      const auto &Ops = array(MI, "operands");
      auto Op = str(MI, "mnemonic");
      bool Ret = !Slice && I + 1 == Code.size();
      auto Reg = [&](unsigned J) -> unsigned {
        return obj(Ops[J]).getInteger("vreg").value_or(0);
      };
      const Transfer *T = nullptr;
      if (AllowTransfer && !Ret && !Operation && !Ops.empty()) {
        for (const auto &Candidate : Transfers) {
          if (Machine
                  ? Op == Candidate.Opcode
                  : Op == "G_INTRINSIC" && Ops.size() >= 2 &&
                        obj(Ops[1]).getInteger("intrinsicID") == Candidate.ID &&
                        Reg(0) && Sizes.count(Reg(0)) &&
                        Sizes.at(Reg(0)) * 8 == Candidate.Width) {
            T = &Candidate;
            break;
          }
        }
      }
      bool FPCR = Machine && T && T->FP;
      if (num(MI, "flags") !=
              (FPCR ? unsigned(MachineInstr::NoFPExcept) : 0u) ||
          flag(MI, "bundlePred") || flag(MI, "bundleSucc") ||
          !array(MI, "memory").empty() || Ops.empty())
        return false;
      bool Tied = (T && Machine && T->Accumulate) || Op == "INSERT_SUBREG" ||
                  Op == "BFMWri" || StringRef(Op).starts_with("INSvi");
      unsigned Defs = Ret ? 0 : Op == "G_UNMERGE_VALUES" ? Ops.size() - 1 : 1;
      auto Imm = [&](unsigned J) {
        unsigned Value;
        auto Text = obj(Ops[J]).getString("imm");
        return Text && !Text->getAsInteger(10, Value) ? Value : ~0u;
      };
      for (auto [J, Operand] : llvm::enumerate(Ops)) {
        const auto &Arg = obj(Operand);
        if (T && !Machine && J == 1) {
          if (num(Arg, "kind") != MachineOperand::MO_IntrinsicID ||
              num(Arg, "targetFlags"))
            return false;
          continue;
        }
        bool Control = FPCR && J + 1 == Ops.size();
        if (Control && Arg.getString("phys") != "FPCR")
          return false;
        if (num(Arg, "kind") == MachineOperand::MO_Immediate) {
          if (num(Arg, "targetFlags") || Ret || J < Defs)
            return false;
          continue;
        }
        if (num(Arg, "kind") != MachineOperand::MO_Register ||
            flag(Arg, "def") != (J < Defs) ||
            flag(Arg, "readsReg") == (J < Defs) ||
            flag(Arg, "implicit") != (Ret || Control) || flag(Arg, "undef") ||
            flag(Arg, "internal") || flag(Arg, "earlyClobber") ||
            flag(Arg, "debug") ||
            (num(Arg, "sub") && !(Machine && Op == "COPY" && J == 1)) ||
            Arg.getInteger("tiedTo").value_or(-1) !=
                (Tied && J < 2 ? 1 - int(J) : -1))
          return false;
        if (Reg(J)) {
          if (!Sizes.count(Reg(J)) || Values.count(Reg(J)) != (J >= Defs))
            return false;
          if (Slice) {
            if (J < Defs)
              Definitions.push_back(Reg(J));
            else
              Used.insert(Reg(J));
          }
        } else if (!Arg.getString("phys") ||
                   (!Ret && !Control && Op != "COPY")) {
          return false;
        }
      }
      if (Ret) {
        if (Op != "RET_ReallyLR" || !Live.empty() || Inputs.empty() ||
            Ops.size() > Writes.size())
          return false;
        for (auto [J, Operand] : llvm::enumerate(Ops)) {
          auto Name = obj(Operand).getString("phys");
          if (!Name)
            return false;
          if (*Name != Writes[J]) {
            // A wider live-in can also be returned after a narrow write.
            // Both sides must execute the same physical COPY sequence.
            // Leave the effect on the other bits to the common suffix.
            if (Ops.size() != 1 || Operation || *Name != Inputs.front())
              return false;
            unsigned Written = firstFPRWidth(*Writes.front().getAsString());
            WiderReturnBits = firstFPRWidth(*Name);
            if (!Written || Written >= WiderReturnBits)
              return false;
          }
          Returns.push_back(Name->str());
        }
        return true;
      }
      unsigned Dst = Reg(0);
      if (Op == "COPY" && Ops.size() == 2 && !Dst) {
        unsigned Src = Reg(1);
        if (Slice || !Src || num(obj(Ops[1]), "sub") || Writes.size() >= 16)
          return false;
        auto Name = obj(Ops[0]).getString("phys");
        if (Name != physical(Sizes[Src], GPR.count(Src), Writes.size())) {
          // GlobalISel can copy the FPR result straight to the integer
          // return register on both sides, without an intermediate GPR.
          if (!Operation || GPR.count(Src) ||
              Name != physical(Sizes[Src], true, Writes.size()))
            return false;
          CrossBankReturn = true;
        }
        take(Src, Values.at(Src));
        Writes.push_back(field(obj(Ops[0]), "phys"));
        for (int B : Values.at(Src))
          Result.push_back(B);
        continue;
      }
      if (!Dst || !Writes.empty())
        return false;
      unsigned N = Sizes[Dst];
      Bytes V;
      if (T) {
        unsigned Start = Machine ? 1 : 2;
        if (N * 8 != T->Width || Inputs.size() != T->Arity ||
            Ops.size() != Start + T->Arity + FPCR ||
            (Machine ? GPR.count(Dst) != 0
                     : Types.at(Dst) != "i" + utostr(T->Width)))
          return false;
        for (unsigned J = 0; J < T->Arity; ++J) {
          unsigned Src = Reg(Start + J);
          if (!Src || Sizes.at(Src) != N || (T->FP && GPR.count(Src)) ||
              (Machine
                   ? GPR.count(Src) != 0
                   : Types.at(Src) != (T->FP ? "f" : "i") + utostr(T->Width)))
            return false;
          for (unsigned K = 0; K < N; ++K)
            if (Values.at(Src)[K] != int(1 + J * N + K))
              return false;
        }
        Operation = T;
        for (unsigned J = 0; J < N; ++J)
          V.push_back(ResultBase + J);
      } else if (Op == "COPY" && Ops.size() == 2 && !Reg(1)) {
        auto Name = physical(N, GPR.count(Dst), Inputs.size());
        if (I != Inputs.size() || I >= 16 || num(obj(Ops[1]), "sub") ||
            obj(Ops[1]).getString("phys") != Name ||
            (!Live.erase(Name) &&
             (GPR.count(Dst) || !Live.erase("Q" + utostr(I)))))
          return false;
        Inputs.push_back(Name);
        for (unsigned J = 0; J < N; ++J)
          V.push_back(NextInput++);
      } else if (Op == "G_UNMERGE_VALUES" && !Machine) {
        if (Defs < 2 || !Reg(Defs) || Sizes[Reg(Defs)] != N * Defs)
          return false;
        ArrayRef<int> Source = Values.at(Reg(Defs));
        for (unsigned J = 0; J < Defs; ++J) {
          if (Sizes[Reg(J)] != N ||
              !Values.emplace(Reg(J), Bytes(Source.slice(J * N, N))).second)
            return false;
        }
        continue;
      } else {
        auto Read = [&](unsigned J) -> ArrayRef<int> {
          return Reg(J) ? ArrayRef<int>(Values.at(Reg(J))) : ArrayRef<int>();
        };
        if (Op == "COPY" && Ops.size() == 2 && Reg(1)) {
          unsigned Sub = num(obj(Ops[1]), "sub");
          if (Sub ? lowBytes(Sub) != N || GPR.count(Reg(1)) ||
                        N >= Read(1).size()
                  : N != Read(1).size())
            return false;
          V = Bytes(Read(1).take_front(N));
        } else if (!Machine) {
          if ((Op == "G_TRUNC" || Op == "G_ANYEXT") &&
              (Ops.size() != 2 || !Reg(1) || Lanes.at(Reg(1)) != Lanes.at(Dst)))
            return false;
          if (!generic(Op, Ops.size(), Dst, Read, V))
            return false;
        } else if (!selected(Op, Ops.size(), N, GPR.count(Dst), Read, Imm, V)) {
          return false;
        }
      }
      SmallVector<unsigned> Sources;
      for (unsigned J = Defs; J < Ops.size(); ++J)
        if (Reg(J))
          Sources.push_back(Reg(J));
      take(Sources, V);
      if (V.size() != N || !Values.emplace(Dst, std::move(V)).second)
        return false;
    }
    if (!Slice || !Live.empty() || Inputs.size() != 1)
      return false;
    for (unsigned ID : Definitions) {
      if (Used.count(ID))
        continue;
      if (GPR.count(ID))
        return false;
      Outputs.push_back(Sizes.at(ID));
      for (int B : Values.at(ID))
        Result.push_back(B);
    }
    return Outputs.size() >= 2;
  }

  bool generic(StringRef Op, unsigned Count, unsigned Dst,
               function_ref<ArrayRef<int>(unsigned)> Read, Bytes &V) {
    if (Op == "G_BUILD_VECTOR" || Op == "G_MERGE_VALUES") {
      if (Count < 3)
        return false;
      for (unsigned J = 1; J < Count; ++J) {
        if (Read(J).empty() || Read(J).size() != Read(1).size())
          return false;
        V.append(Read(J).begin(), Read(J).end());
      }
      return true;
    }
    if (Count != 2 || Read(1).empty())
      return false;
    if (Op == "G_BITCAST") {
      V = Bytes(Read(1));
      return true;
    }
    // Extension and truncation preserve lane boundaries even when the
    // vector occupies a single physical register.
    unsigned N = Sizes.at(Dst), NumLanes = Lanes.at(Dst);
    ArrayRef<int> Src = Read(1);
    if (Src.size() % NumLanes || !((Op == "G_TRUNC" && N < Src.size()) ||
                                   (Op == "G_ANYEXT" && N > Src.size())))
      return false;
    unsigned In = Src.size() / NumLanes, Out = N / NumLanes;
    for (unsigned I = 0; I < NumLanes; ++I) {
      auto Lane = Src.slice(I * In, std::min(In, Out));
      V.append(Lane.begin(), Lane.end());
      for (unsigned J = In; J < Out; ++J)
        V.push_back(NextChoice--);
    }
    return true;
  }

  bool selected(StringRef Op, unsigned Count, unsigned N, bool GP,
                function_ref<ArrayRef<int>(unsigned)> Read,
                function_ref<unsigned(unsigned)> Imm, Bytes &V) {
    if (Op == "IMPLICIT_DEF" && Count == 1 && N == 16) {
      for (unsigned J = 0; J < N; ++J) {
        Undefined.insert(NextChoice);
        V.push_back(NextChoice--);
      }
      return true;
    }
    if (Op == "INSERT_SUBREG" && Count == 4 && N == 16 && Read(1).size() == N &&
        !Read(2).empty() && lowBytes(Imm(3)) == Read(2).size()) {
      V = Bytes(Read(1));
      llvm::copy(Read(2), V.begin());
      return true;
    }
    // BFM with immr=16 and imms=15 inserts the low half at bit 16.
    if (Op == "BFMWri" && Count == 5 && N == 4 && Read(1).size() == 4 &&
        Read(2).size() == 4 && Imm(3) == 16 && Imm(4) == 15) {
      V = Bytes(Read(1).take_front(2));
      V.append(Read(2).begin(), Read(2).begin() + 2);
      return true;
    }
    for (unsigned Size : {1u, 2u, 4u, 8u}) {
      auto Bits = utostr(8 * Size);
      if (Count == 3 && Op == (GP ? "UMOVvi" : "DUPi") + Bits &&
          N == (GP ? std::max(Size, 4u) : Size) && Read(1).size() == 16 &&
          Imm(2) < 16 / Size) {
        V = Bytes(Read(1).slice(Size * Imm(2), Size));
        V.resize(N, 0);
        return true;
      }
      if (Count == 5 && Op == "INSvi" + Bits + "lane" && N == 16 &&
          Read(1).size() == N && Read(3).size() == N && Imm(2) < 16 / Size &&
          Imm(4) < 16 / Size) {
        V = Bytes(Read(1));
        llvm::copy(Read(3).slice(Size * Imm(4), Size),
                   V.begin() + Size * Imm(2));
        return true;
      }
    }
    return false;
  }
};
} // namespace

std::optional<O> bindRegisterBytes(const O &Old, const O &New, bool Reverse,
                                   bool Standalone) {
  Block L, R;
  const auto &Code = array(Old, "mi");
  bool Slice = Standalone && Code.size() == 2 &&
               str(obj(Code[0]), "mnemonic") == "COPY" &&
               str(obj(Code[1]), "mnemonic") == "G_UNMERGE_VALUES";
  if (!StringRef(str(Old, "layout")).starts_with("e-") ||
      !L.decode(Old, false, Slice, !Slice) ||
      !R.decode(New, true, Slice, L.Operation != nullptr) ||
      L.Operation != R.Operation || L.CrossBankReturn != R.CrossBankReturn ||
      L.Inputs != R.Inputs || L.Outputs != R.Outputs || L.Writes != R.Writes ||
      L.Returns != R.Returns || L.Result.size() != R.Result.size())
    return std::nullopt;
  for (const Block *Side : {&L, &R})
    if (!Side->Shared.empty())
      return O{{"kind", "UNSUPPORTED"},
               {"reason", "IMPLICIT_DEF: " + Side->Shared +
                              " has undefined bytes, and they have more than "
                              "one use"}};
  if (const Transfer *T = L.Operation) {
    // The bank theorem permits copies around exactly one operation.
    for (const O *Side : {&Old, &New})
      for (const auto &Item : array(*Side, "mi")) {
        auto Op = str(obj(Item), "mnemonic");
        if (Op != "COPY" && Op != "RET_ReallyLR" &&
            Op != (Side == &Old ? StringRef("G_INTRINSIC")
                                : StringRef(T->Opcode)))
          return std::nullopt;
      }
    if (L.Writes.size() != 1 || L.Returns != L.Writes || L.Result != R.Result ||
        L.Result.size() != T->Width / 8)
      return std::nullopt;
    for (auto [I, Byte] : llvm::enumerate(L.Result))
      if (*Byte.getAsInteger() != int(Block::ResultBase + I))
        return std::nullopt;
    return O{{"kind", "ValueSlice"},
             {"entry", std::move(L.Inputs)},
             {"returns", std::move(L.Returns)},
             {"observations", O{{"lowBits", T->Width},
                                {"statusFlags", false},
                                {"sharedFPCR", T->FP}}},
             {"dag", O{{"model", "neonTransfer"},
                       {"opcode", T->Opcode},
                       {"intrinsicID", T->ID},
                       {"width", T->Width},
                       {"arity", T->Arity}}}};
  }
  if (Reverse)
    std::swap(L.Result, R.Result);
  O Dag{{"model", "registerBytes"},
        {"source", std::move(L.Result)},
        {"target", std::move(R.Result)}};
  if (L.WiderReturnBits)
    Dag["widerReturnBits"] = L.WiderReturnBits;
  // Each source choice has to match every occurrence. Two distinct
  // target bytes can be separated with one nonzero input or choice.
  const auto &Source = array(Dag, "source"), &Target = array(Dag, "target");
  // LLVM can give each use of the high bits of a G_ANYEXT another value. So a
  // choice of the old side in two places is not a counterexample. A choice of
  // the new side in two places needs two equal choices of the old side, and
  // each one of these has one use.
  std::map<int, unsigned> First;
  bool Repeated = false;
  for (auto [I, Item] : llvm::enumerate(Source)) {
    int S = *Item.getAsInteger(), T = *Target[I].getAsInteger();
    int Other = S;
    unsigned J = I;
    if (S < 0) {
      J = First.emplace(S, I).first->second;
      Other = *Target[J].getAsInteger();
    }
    if (Other != T && I != J) {
      Repeated = true;
    } else if (Other != T) {
      int One = T ? T : Other;
      Dag["witness"] = A{O{{"inputByte", One > 0 ? V(One - 1) : V(nullptr)},
                           {"targetChoice", One < 0 ? V(-One) : V(nullptr)},
                           {"default", 0},
                           {"value", 1}},
                         O{{"first", J},
                           {"second", I},
                           {"expected", unsigned(One == Other)},
                           {"actual", unsigned(One == T)}}};
      break;
    }
  }
  if (Slice)
    return O{{"kind", "ValueSlice"},
             {"entry", std::move(L.Inputs)},
             {"returns", A{}},
             {"observations", O{{"terminalFPRBytes", std::move(L.Outputs)},
                                {"byteOrder", "little-endian"}}},
             {"dag", std::move(Dag)}};
  bool Open = Repeated && !Dag.get("witness");
  O Binding{{"kind", "Selected"},
            {"selected", "gmir-to-machine-v1"},
            {"target", str(Old, "triple")},
            {"features", str(Old, "features")},
            {"entry", std::move(L.Inputs)},
            {"returns", std::move(L.Returns)},
            {"observations", O{{"physicalWrites", std::move(L.Writes)},
                               {"byteOrder", "little-endian"}}},
            {"assumptions", A{"defined physical live-ins", "normal return"}},
            {"dag", std::move(Dag)}};
  if (Open) {
    Binding["undefinedUses"] = "old G_ANYEXT: the result has high bits without "
                               "a value, and they have more than one use";
    Binding["conclusions"] = "proof";
  }
  return Binding;
}

std::string transferTerm(const O &Dag) {
  for (const auto &T : Transfers)
    if (Dag.getString("opcode") == T.Opcode &&
        num(Dag, "intrinsicID") == T.ID && num(Dag, "width") == T.Width &&
        num(Dag, "arity") == T.Arity)
      return T.Term.str();
  require(false, "invalid NEON transfer");
  return {};
}

static void emitByte(raw_ostream &OS, int N) {
  if (N < 0)
    OS << ".choice " << -N;
  else if (N > 0)
    OS << ".input " << N - 1;
  else
    OS << ".zero";
}

void emitRegisterBytes(raw_ostream &OS, const O &Dag) {
  const auto &Source = array(Dag, "source"), &Target = array(Dag, "target");
  const auto *Witness = Dag.getArray("witness");
  OS << "theorem verified : " << (Witness ? "¬" : "")
     << "Selection.byteRefines";
  auto Width = Dag.getInteger("widerReturnBits");
  if (Width)
    OS << "WithReturn " << *Width;
  for (auto *List : {&Source, &Target}) {
    OS << " [";
    interleaveComma(*List, OS,
                    [&](const V &Item) { emitByte(OS, *Item.getAsInteger()); });
    OS << "]";
  }
  OS << " := by\n";
  if (!Witness) {
    if (Width)
      OS << "  apply Selection.throughReturn\n";
    OS << "  refine Selection.substituteBytes _ _ (fun i => ";
    std::set<int> Seen;
    for (auto [I, Item] : llvm::enumerate(Source)) {
      int S = *Item.getAsInteger();
      if (S < 0 && Seen.insert(S).second) {
        OS << "if i = " << -S << " then ";
        emitByte(OS, *Target[I].getAsInteger());
        OS << " else ";
      }
    }
    OS << ".zero) ?_\n  intro input target\n  rfl\n";
    return;
  }
  const auto &Values = obj((*Witness)[0]), &Conflict = obj((*Witness)[1]);
  OS << "  intro h\n  obtain ⟨_, eq⟩ := h";
  for (const auto *Key : {"inputByte", "targetChoice"}) {
    if (auto Index = Values.getInteger(Key))
      OS << " (fun i => if i = " << *Index << " then 1 else 0)";
    else
      OS << " (fun _ => 0)";
  }
  unsigned I = num(Conflict, "first"), J = num(Conflict, "second");
  if (Width)
    OS << "\n  replace eq := eq.1";
  OS << "\n  have h1 := congrArg (fun xs => xs[" << I << "]?) eq\n";
  if (I != J)
    OS << "  have h2 := congrArg (fun xs => xs[" << J
       << "]?) eq\n"
          "  replace h1 := h1.symm.trans h2\n";
  OS << "  change some (" << num(Conflict, "expected") << " : BitVec 8) = some "
     << num(Conflict, "actual")
     << " at h1\n"
        "  exact (by decide : some ("
     << num(Conflict, "expected") << " : BitVec 8) ≠ some "
     << num(Conflict, "actual") << ") h1\n";
}
} // namespace mir
