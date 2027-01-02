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
  // One access and its parts, or one store with other lanes. See
  // selectDivided.
  bool Divided = false;
  // Each G_IMPLICIT_DEF is a choice of the divided programs.
  bool DividedPicks = false;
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
  static std::string alias(StringRef Reg) {
    bool GPR = Reg.starts_with("W") || Reg.starts_with("X");
    return ((GPR ? "X" : "Q") + Reg.drop_front()).str();
  }
  bool doubleRegister(StringRef Reg) const {
    return XLen && FPProgram && Reg.consume_front("F1") &&
           Reg.consume_back("_D") && Reg.size() == 1 && Reg[0] >= '0' &&
           Reg[0] <= '7';
  }
  unsigned regWidth(StringRef Reg) const;
  bool readLiveIns(const Graph &g, bool old, const O &block,
                   const O *Interface, std::set<std::string> &live);
  A inputs, nodes, origins;
  bool Division = false, Vector = false, FPProgram = false;
  // A floating-point operation on s16 has the format IEEE half.
  bool UntypedHalf = false;
  const Node *HalfCopySignOr = nullptr;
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
  bool projectChoice(bool old, bool Pick, StringRef Op, const A &Operands,
                     unsigned W, unsigned Count, unsigned Def,
                     const std::map<unsigned, unsigned> &Widths,
                     std::map<unsigned, V> &Values);
  bool pickWitnesses(const A &Old, const A &New, A &PickWitnesses);
  bool freezeWitnesses(V &Binding, const A &Widths,
                       std::map<unsigned, V> &Witnesses);
  bool project(const Graph &g, bool old, A &results, std::string &ret);
};
} // namespace mir

#endif
