//===- ScalarProjection.h - Lower a pair of scalar programs -----*- C++ -*-===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#ifndef GMIR_SCALARPROJECTION_H
#define GMIR_SCALARPROJECTION_H

#include "Binding.h"
#include <array>
#include <optional>

namespace mir {
bool preservesIEEE(const O &Facts, unsigned Width);

// Whole-function binding. No hypothesis about a matched instruction is
// introduced into the proof. Both sides are lowered from scratch.
struct Scalar {
  unsigned XLen = 0;
  bool InsertReturn = false;
  unsigned InsertFactor = 0, InsertWidth = 0;
  bool gpu = false, choice = false, memory = false;
  bool FixChoices = false, PairedChoices = false;
  bool NopExit = false;
  A CoinWidths, PickWidths, NumberChoices;
  std::set<unsigned> IndexPicks;
  bool TrackFreezes = false;
  A SourceFreezes;
  std::map<unsigned, V> FrozenOperands;
  unsigned WidePick = 0;
  bool OrderedStores = false;
  // Each access stays at its place in the independent programs. The DAG only
  // checks the interface.
  bool Straight = false;
  // One access and its parts, see selectDivided.
  bool Divided = false;
  unsigned VolatilePrefix = 0;
  bool Reads = false, FinalStore = false, OneSidedRead = false;
  bool Mixed = false;
  bool LoadChoice = false, SignWitness = false, RepeatedRead = false;
  bool Wave = false, Group = false, Workitem = false;
  bool ThreadPointer = false;
  std::string Preload;
  A Selectors;
  A LoadedWidths;
  StringRef ReturnOp;
  // A tuple is one atomic value only when no other view of any of
  // its lanes is read. The code never equates partial and whole aliases.
  static std::set<std::string> units(StringRef name) {
    name.consume_back("_LO16");
    SmallVector<StringRef, 4> parts;
    name.split(parts, '_');
    if (parts.empty() || parts.size() > 32)
      return {};
    auto file = parts.front().take_front(4);
    if (file != "SGPR" && file != "VGPR")
      return {};
    unsigned next = 0;
    std::set<std::string> result;
    for (auto part : parts) {
      StringRef index = part;
      unsigned n;
      if (!index.consume_front(file) || index.getAsInteger(10, n) || n >= 256 ||
          index != std::to_string(n) || (!result.empty() && n != next))
        return {};
      result.insert(part.str());
      next = n + 1;
    }
    return result;
  }
  static bool pairReg(StringRef name) {
    return name.starts_with("VGPR") && units(name).size() == 2;
  }
  bool doubleRegister(StringRef Reg) const {
    return XLen && FPProgram && Reg.consume_front("F1") &&
           Reg.consume_back("_D") && Reg.size() == 1 && Reg[0] >= '0' &&
           Reg[0] <= '7';
  }
  unsigned regWidth(StringRef Reg) const {
    if (doubleRegister(Reg))
      return 64;
    if (XLen)
      return XLen;
    if (!gpu)
      return aarch64Width(Reg);
    if (Reg.ends_with("_LO16"))
      return 16;
    auto IDs = units(Reg);
    return IDs.empty() ? (Reg.starts_with("X") ? 64 : 32) : 32 * IDs.size();
  }
  A inputs, nodes, origins;
  bool Division = false, Vector = false, FPProgram = false;
  bool PacksLanes = false;
  // A read has bits that the list of live-ins does not declare. The entry
  // contract does not cover them.
  bool UndeclaredBits = false;
  // The claim can say that each operation has operands in its range
  // (GMIR/InRange.lean). Ranged has the names of these operations.
  bool ProvesRange = false;
  std::set<std::string> Ranged;
  DivisionGuards Guards;
  std::map<std::string, unsigned> ports;
  std::map<std::string, std::array<std::optional<unsigned>, 2>> EntryReads;
  std::map<std::string, IntegerShape> EntryViews;
  std::string error;
  std::optional<unsigned> CurrentMI;
  bool fail(StringRef reason) {
    error = reason.str();
    return false;
  }
  bool project(const Graph &g, bool old, A &results, std::string &ret);
};
} // namespace mir

#endif
