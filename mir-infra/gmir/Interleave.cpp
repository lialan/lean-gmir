//===- Interleave.cpp - AArch64 structure stores --------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "Driver.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/CodeGen/MachineMemOperand.h"
#include "llvm/IR/IntrinsicsAArch64.h"
#include "llvm/Support/FormatVariadic.h"

namespace mir {
namespace {
// Intermediate undef lanes are padding. Never turn a use of a shared
// undefined value into multiple independent choices.
constexpr int Padding = -2;
constexpr int Choice = -1;
using Lanes = SmallVector<int>;

struct Store {
  unsigned Count, N, Width;
  std::string Element;
  A Parts, Mask;

  std::string type(unsigned Size) const {
    return formatv("<{0} x {1}>", Size, Element);
  }

  bool decode(const O &Facts, bool Target) {
    const auto &Blocks = array(Facts, "blocks");
    const auto &Code = array(Facts, "mi");
    if (!flag(Facts, "ssa") || Blocks.size() != 1 ||
        StringRef(str(Facts, "properties")).contains("FailsVerification") ||
        Code.size() < Count + 3 || Code.size() > 64)
      return false;
    const auto &BB = obj(Blocks[0]);
    if (flag(BB, "eh") || !array(BB, "pred").empty() ||
        !array(BB, "succ").empty())
      return false;
    std::set<std::string> Live;
    for (const auto &Reg : array(BB, "live"))
      if (str(obj(Reg), "lanes") != "18446744073709551615" ||
          !Live.insert(str(obj(Reg), "reg")).second)
        return false;
    std::map<unsigned, std::string> Types;
    for (const auto &Reg : array(Facts, "vregs")) {
      const auto &R = obj(Reg);
      if (R.getString("bank") || R.getString("class") || !R.getString("llt"))
        return false;
      auto Type = str(R, "llt");
      if (Type == "p0" || StringRef(Type).ends_with(" x p0>")) {
        const auto *Ptr = R.getObject("pointer");
        if (!Ptr || !flag(*Ptr, "integral") || num(*Ptr, "addressSpace") ||
            num(*Ptr, "width") != 64 || num(*Ptr, "layoutWidth") != 64 ||
            num(*Ptr, "indexWidth") != 64)
          return false;
      }
      Types.emplace(num(R, "vreg"), std::move(Type));
    }
    std::map<unsigned, Lanes> Values;
    unsigned Pointer = 0;
    for (auto [I, Inst] : llvm::enumerate(Code)) {
      const auto &MI = obj(Inst);
      const auto &Ops = array(MI, "operands");
      auto Op = str(MI, "mnemonic");
      if (num(MI, "flags") || flag(MI, "bundlePred") ||
          flag(MI, "bundleSucc") ||
          (I + 2 != Code.size() && !array(MI, "memory").empty()))
        return false;
      for (const auto &Operand : Ops) {
        const auto &Arg = obj(Operand);
        if (Arg.get("def")) {
          if (flag(Arg, "undef") || flag(Arg, "implicit") || num(Arg, "sub") ||
              flag(Arg, "internal") || flag(Arg, "earlyClobber") ||
              flag(Arg, "debug") || Arg.get("tiedTo") ||
              flag(Arg, "def") !=
                  (I + 2 < Code.size() && num(Arg, "operand") == 0))
            return false;
        } else if (num(Arg, "targetFlags"))
          return false;
      }
      if (I + 1 == Code.size())
        return Op == "RET_ReallyLR" && Ops.empty() && Live.empty();
      auto Reg = [&](unsigned J) -> unsigned {
        return obj(Ops[J]).getInteger("vreg").value_or(0);
      };
      if (I <= Count) {
        auto Phys = I ? (Width * N == 64 ? "D" : "Q") + utostr(I - 1) : "X0";
        if (Op != "COPY" || Ops.size() != 2 || !Reg(0) ||
            Types[Reg(0)] != (I ? type(N) : "p0") ||
            obj(Ops[1]).getString("phys") != Phys || !Live.erase(Phys))
          return false;
        if (!I) {
          Pointer = Reg(0);
          continue;
        }
        auto &V = Values[Reg(0)];
        for (unsigned J = 0; J < N; ++J)
          V.push_back((I - 1) * N + J);
        continue;
      }
      if (Target) {
        if (I + 2 != Code.size() || Ops.size() != Count + 2 ||
            Reg(Count + 1) != Pointer)
          return false;
        std::set<unsigned> Seen;
        for (unsigned J = 1; J <= Count; ++J) {
          auto It = Values.find(Reg(J));
          if (It == Values.end() || !Seen.insert(Reg(J)).second)
            return false;
          Parts.push_back(It->second.front() / N);
        }
        continue;
      }
      if (I + 2 == Code.size()) {
        if (Op != "G_STORE" || Ops.size() != 2 || Reg(1) != Pointer ||
            !Values.count(Reg(0)) || Values.at(Reg(0)).size() != Count * N)
          return false;
        for (int Lane : Values.at(Reg(0))) {
          if (Lane == Padding)
            return false;
          Mask.push_back(Lane == Choice ? V(nullptr) : V(Lane));
        }
        continue;
      }
      if (Ops.empty() || !Reg(0) || Reg(0) == Pointer || Values.count(Reg(0)))
        return false;
      Lanes Result;
      if (Op == "G_IMPLICIT_DEF" && Ops.size() == 1) {
        Result.assign(N, Padding);
      } else if ((Op == "G_CONCAT_VECTORS" && Ops.size() == 3) ||
                 (Op == "G_SHUFFLE_VECTOR" && Ops.size() == 4)) {
        auto A = Values.find(Reg(1)), B = Values.find(Reg(2));
        if (A == Values.end() || B == Values.end() ||
            A->second.size() != B->second.size())
          return false;
        Lanes Input = A->second;
        Input.append(B->second);
        if (Ops.size() == 3) {
          Result = std::move(Input);
        } else {
          const auto *Indices = obj(Ops[3]).getArray("shuffleMask");
          if (!Indices)
            return false;
          for (const auto &Index : *Indices) {
            auto K = Index.getAsInteger().value_or(-2);
            if (K == -1)
              Result.push_back(I + 3 == Code.size() ? Choice : Padding);
            else if (K >= 0 && unsigned(K) < Input.size())
              Result.push_back(Input[K]);
            else
              return false;
          }
        }
      } else {
        return false;
      }
      if (Result.size() > 64 || Types[Reg(0)] != type(Result.size()))
        return false;
      Values.emplace(Reg(0), std::move(Result));
    }
    return false;
  }
};
} // namespace

std::optional<O> bindInterleave(const O &Old, const O &New, bool Standalone) {
  const auto &L = array(Old, "mi"), &R = array(New, "mi");
  if (L.size() < 2 || R.size() < 5 ||
      !StringRef(str(Old, "layout")).starts_with("e-") ||
      StringRef(str(Old, "features")).contains("-neon"))
    return std::nullopt;
  const auto &Intrinsic = obj(R[R.size() - 2]);
  const auto &Args = array(Intrinsic, "operands");
  if (str(Intrinsic, "mnemonic") != "G_INTRINSIC_W_SIDE_EFFECTS" ||
      Args.empty())
    return std::nullopt;
  auto ID = obj(Args[0]).getInteger("intrinsicID");
  unsigned Count = ID == Intrinsic::aarch64_neon_st2   ? 2
                   : ID == Intrinsic::aarch64_neon_st3 ? 3
                   : ID == Intrinsic::aarch64_neon_st4 ? 4
                                                       : 0;
  const auto &Mem = array(obj(L[L.size() - 2]), "memory");
  const auto &Other = array(Intrinsic, "memory");
  if (!Count || Mem.size() != 1 ||
      (Mem != Other && !(Standalone && Other.empty())))
    return std::nullopt;
  const auto &MMO = obj(Mem[0]);
  auto Type = MMO.getString("llt").value_or("");
  // Pointer lanes are copied as bits. Check their integral representation
  // and full width from the LLVM data layout on both sides in decode().
  auto Shape = Type.ends_with(" x p0>")
                   ? integerShape((Type.drop_back(3) + "i64>").str())
                   : integerShape(Type);
  unsigned Align;
  const auto &Object = field(MMO, "object");
  if ((Object != nullptr &&
       (!Object.getAsObject() || obj(Object).getString("kind") != "ir")) ||
      StringRef(str(MMO, "align")).getAsInteger(10, Align) || Align < 4 ||
      Align > 4096)
    return std::nullopt;
  if (Shape.Count % Count || Shape.Count <= Count ||
      (Shape.Width != 8 && Shape.Width != 16 && Shape.Width != 32 &&
       Shape.Width != 64) ||
      num(MMO, "flags") != MachineMemOperand::MOStore ||
      !flag(MMO, "precise") || num(MMO, "addressSpace") ||
      num(MMO, "success") || num(MMO, "failure") || str(MMO, "offset") != "0" ||
      flag(MMO, "scalable") ||
      str(MMO, "bytes") != utostr(Shape.Width * Shape.Count / 8))
    return std::nullopt;
  unsigned N = Shape.Count / Count;
  Store S{Count, N, Shape.Width, Type.split(" x ").second.drop_back().str(),
          {},    {}};
  if ((N * S.Width != 64 && N * S.Width != 128) || !S.decode(Old, false) ||
      !S.decode(New, true))
    return std::nullopt;
  O Dag{{"model", "storeInterleave"},  {"lanes", N},
        {"bytes", S.Width / 8},        {"mask", std::move(S.Mask)},
        {"parts", std::move(S.Parts)}, {"reverse", false}};
  return O{
      {"kind", "Memory"},
      {"dag", std::move(Dag)},
      {"memory", O{{"model", "aarch64-neon-interleave"},
                   {"access", O(MMO)},
                   {"pointer", "X0"},
                   {"inputs", N * S.Width == 64 ? "D" : "Q"},
                   {"observation", "all bytes after one valid non-wrapping "
                                   "little-endian store and return"}}}};
}

std::optional<unsigned> storeMismatch(const O &Dag) {
  const auto &Parts = array(Dag, "parts");
  for (auto [I, Lane] : llvm::enumerate(array(Dag, "mask"))) {
    unsigned Expected =
        integer(Parts[I % Parts.size()]) * num(Dag, "lanes") + I / Parts.size();
    if (Lane == nullptr ? flag(Dag, "reverse") : integer(Lane) != Expected)
      return I;
  }
  return std::nullopt;
}

A storeWitness(const O &Dag) {
  unsigned I = *storeMismatch(Dag);
  const auto &Input = array(Dag, "mask")[I];
  A Values;
  for (unsigned J = 0; J < array(Dag, "mask").size(); ++J)
    Values.push_back(unsigned(Input == J));
  return A{O{{"X0", 4096},
             {"lanes", std::move(Values)},
             {"initialByte", 0},
             {"shuffleChoice", Input == nullptr ? V(1) : V("arbitrary")}},
           O{{"address", 4096 + I * num(Dag, "bytes")},
             {"shuffle", 1},
             {"intrinsic", 0}}};
}

void emitInterleave(raw_ostream &OS, const O &Dag) {
  bool Reverse = flag(Dag, "reverse");
  auto Bad = storeMismatch(Dag);
  OS << "theorem verified : " << (Bad ? "¬" : "") << "AArch64.storeRefines "
     << num(Dag, "bytes") << " " << num(Dag, "lanes") << " "
     << field(Dag, "parts") << " [";
  interleaveComma(array(Dag, "mask"), OS, [&](const V &Lane) {
    if (Lane == nullptr)
      OS << "none";
    else
      OS << "some " << integer(Lane);
  });
  OS << "] " << field(Dag, "reverse") << " := by\n";
  if (!Bad) {
    if (Reverse)
      OS << "  intro mem ptr input\n  exact fun _ => rfl\n";
    else
      OS << "  exact AArch64.storeInterleave _ _ _ _ (by intro input; rfl)\n";
    return;
  }
  // The chosen byte must differ for every admissible source choice.
  const auto &Input = array(Dag, "mask")[*Bad];
  OS << "  intro h\n  have he := h (fun _ => 0) 4096 ";
  if (Input == nullptr)
    OS << "(fun _ => 0)\n";
  else
    OS << "(fun i => if i = " << Input << " then 1 else 0)\n";
  if (Reverse)
    OS << "  simp only [ite_true] at he\n  have eq := he (fun _ => 1)\n";
  else
    OS << "  simp only [Bool.false_eq_true, ite_false] at he\n"
          "  obtain ⟨_, eq⟩ := he\n";
  OS << "  have hbyte := congrFun eq " << 4096 + *Bad * num(Dag, "bytes")
     << "\n  change (1 : BitVec 8) = 0 at hbyte\n"
        "  exact (by decide : (1 : BitVec 8) ≠ 0) hbyte\n";
}
} // namespace mir
