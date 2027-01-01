//===- UndefinedUses.h - Bit dependencies for expansion ---------*- C++ -*-===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#ifndef GMIR_UNDEFINEDUSES_H
#define GMIR_UNDEFINEDUSES_H

#include "Graph.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/StringExtras.h"

namespace mir {
// The parts of a register that an instruction can move apart.
struct LaneShape {
  // The text of the lane count, for example "vscale x 4". Empty for a scalar.
  std::string Lanes;
  // Zero for a scalable vector or an unknown type, and for an unknown width.
  unsigned Count = 0, Width = 0;

  // An unknown type: a physical register, and a register that has only a class
  // or a bank, as in a selected function. All its parts depend on an undefined
  // value together.
  LaneShape() = default;
  LaneShape(StringRef Type, unsigned PointerWidth) {
    if (Type.empty())
      return;
    Count = 1;
    if (Type.consume_front("<") && Type.consume_back(">")) {
      auto [Before, Element] = Type.rsplit(" x ");
      Lanes = Before.str();
      if (Before.getAsInteger(10, Count) || Count > 64)
        Count = 0;
      Type = Element;
    }
    if (Type.starts_with("p"))
      Width = PointerWidth;
    else if (Type.drop_until(isDigit).getAsInteger(10, Width))
      Width = 0;
  }
  // The analysis knows the position of each bit. If not, the register is one
  // part.
  bool known() const { return Count && Width; }
  unsigned size() const { return known() ? Count * Width : 1; }
  APInt none() const { return APInt(size(), 0); }
  APInt all() const { return APInt::getAllOnes(size()); }
};

struct UndefinedUses {
  struct Row {
    std::string Op;
    unsigned Block = 0;
    // One list of values for each operand. A physical register has several.
    std::vector<std::vector<std::string>> Defs, Uses;
    // The block at whose end a G_PHI reads each operand.
    std::vector<unsigned> From;
    bool Phi = false, Undefined = false, Reads = false, Writes = false;
    // The position of each member of `Uses` in the operands.
    std::vector<unsigned> At;
    unsigned Flags = 0;
    std::vector<int64_t> Mask;
    // The value of a G_CONSTANT.
    std::optional<APInt> Constant;
    // The number of a G_SEXT_INREG.
    std::optional<unsigned> Immediate;
    // The LLVM number of an intrinsic.
    unsigned Intrinsic = 0;
    // Only these low bits of each lane of the first result have a value:
    // G_ANYEXT, and a G_LOAD or G_INDEXED_LOAD of a smaller type
    // (GenericOpcode, G_LOAD: "the high bits are undefined"). The second result
    // of a G_INDEXED_LOAD is the address.
    std::optional<unsigned> Low;
    // A G_STORE writes only these low bits of its value.
    std::optional<unsigned> Stored;

    void setConstants(const A &Args) {
      for (const auto &Arg : Args) {
        if (const auto *Lanes = obj(Arg).getArray("shuffleMask"))
          for (const auto &Lane : *Lanes)
            Mask.push_back(Lane.getAsInteger().value_or(-1));
        APInt Value;
        if (auto Bits = obj(Arg).getString("bits");
            Bits && Op == "G_CONSTANT" && !Bits->getAsInteger(16, Value))
          Constant = Value;
        unsigned Number;
        if (auto Imm = obj(Arg).getString("imm");
            Imm && Op == "G_SEXT_INREG" && !Imm->getAsInteger(10, Number))
          Immediate = Number;
        if (auto ID = obj(Arg).getInteger("intrinsicID"))
          Intrinsic = *ID;
      }
    }
  };
  std::vector<Row> Rows;
  // The virtual registers with a type.
  std::map<std::string, LaneShape> Shapes;
  std::map<unsigned, std::vector<unsigned>> Next;
  // The values of physical registers that another block can read.
  std::set<std::string> Escapes;
  // The registers with a use that has the flag `undef`.
  std::set<std::string> Flagged;
  // The registers for which the model has a value for each use.
  std::set<std::string> Separate;

  // The blocks that an execution can enter after `Block`. The walk does not
  // continue after a block of `Stop`.
  std::set<unsigned> after(unsigned Block,
                           const std::set<unsigned> &Stop = {}) const;

  // The bits of each register that depend on an undefined value, or that an
  // instruction reads. Bit 0 is the low bit of lane 0.
  using BitSets = std::map<std::string, APInt>;
  // The registers with a constant value.
  BitSets Constants;

  static std::string name(unsigned Reg) {
    return "%" + utostr(Reg & 0x7fffffff);
  }

  LaneShape shape(const std::vector<std::string> &Values) const {
    auto It = Shapes.find(Values.front());
    return It == Shapes.end() ? LaneShape() : It->second;
  }
  APInt bits(const BitSets &Sets,
             const std::vector<std::string> &Values) const {
    auto Result = shape(Values).none();
    for (const auto &Value : Values)
      if (auto It = Sets.find(Value); It != Sets.end())
        Result |= It->second;
    return Result;
  }
  void findConstants();
  const APInt *constant(const Row &R, unsigned Use) const;
  std::optional<unsigned> position(const Row &R, unsigned Use) const;
  // The operands of the instruction are the parts of its result, in order.
  bool joins(const Row &R) const;
  // Each bit of the result is the same bit of each operand.
  bool keepsBits(const Row &R) const;
  // Each bit of the result is the same bit of the first operand, in one active
  // lane of the wave.
  bool readsLane(const Row &R, const BitSets &Sets) const;
  // A masked slide. Each lane of the vector operands and the scalar go to at
  // most one lane of the result.
  bool slides(const Row &R, const BitSets &Sets) const;
  // The register operands have the lanes of the result.
  bool sameLanes(const Row &R) const;
  static APInt lane(const APInt &Bits, unsigned Width, unsigned K) {
    return Bits.extractBits(Width, K * Width);
  }
  // The amount of a shift, if it is a constant in the range.
  std::optional<unsigned> shiftAmount(const Row &R, unsigned K) const;

  // G_AMDGPU_MAD_U64_U32 with the types of its definition.
  bool isScalarMad(const Row &R) const;

  // The bits of result `D` that depend on an undefined value. All bits, if the
  // opcode does not say more.
  APInt dependentBits(const Row &R, unsigned D, const BitSets &Sets) const;
  APInt dependentLane(const Row &R, unsigned K, unsigned Width,
                      ArrayRef<APInt> In) const;
  // The bits of a lane that a constant operand of G_AND or G_OR does not set.
  APInt freeBits(const Row &R, unsigned K, unsigned Width) const;

  // The bits of operand `U` that can change the effect of the instruction, if
  // the bits `Out` of the results have a reader. All bits, if the opcode does
  // not say more.
  APInt readBits(const Row &R, unsigned U, ArrayRef<APInt> Out) const;
  APInt readLane(const Row &R, unsigned U, unsigned K, unsigned From,
                 const APInt &Out) const;
  // The bits of each register that a use reads.
  BitSets findRead() const;

  // Each lane of the result depends only on the same lane of the operands.
  static bool isLaneWise(StringRef Op);

  // An instruction that moves parts and gives each one to at most one place.
  static bool movesOnce(StringRef Op);

  // Why one use of the result can still give another answer than the models.
  // The operands depend on an undefined value.
  StringRef oneUseDiffers(const Row &R, const BitSets &Sets) const;

  // The instructions for which one use of the result is not enough.
  std::map<unsigned, StringRef> copies(const BitSets &Sets) const;

  // The first instruction of `copies`.
  std::optional<std::pair<unsigned, std::string>>
  findCopy(const std::vector<bool> &Depends,
           const std::set<std::string> &Read) const;

  // The row and the reason of the first value that the models cannot give.
  // With `Physical`, only the values of physical registers count.
  std::optional<std::pair<unsigned, std::string>>
  find(bool Physical = false) const;
};

UndefinedUses readUses(const O &Facts, bool Generic);
} // namespace mir

#endif
