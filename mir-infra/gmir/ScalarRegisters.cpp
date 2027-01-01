//===- ScalarRegisters.cpp - Resolve physical registers and live-in views -===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//
#include "ScalarProjection.h"
#include "FloatFlow.h"
#include "llvm/ADT/STLExtras.h"

namespace mir {
unsigned aarch64Width(StringRef Reg) {
  unsigned Index;
  if (Reg.size() < 2 || Reg.drop_front().getAsInteger(10, Index) ||
      Index >= 32 || Reg.drop_front() != std::to_string(Index))
    return 0;
  if ((Reg[0] == 'W' || Reg[0] == 'X') && Index >= 8)
    return 0;
  switch (Reg[0]) {
  case 'B':
    return 8;
  case 'H':
    return 16;
  case 'S':
  case 'W':
    return 32;
  case 'D':
  case 'X':
    return 64;
  case 'Q':
    return 128;
  default:
    return 0;
  }
}

// A tuple is one atomic value only when no other view of any of
// its lanes is read. The code never equates partial and whole aliases.
std::set<std::string> registerUnits(StringRef name) {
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

unsigned Scalar::regWidth(StringRef Reg) const {
  if (doubleRegister(Reg))
    return 64;
  if (XLen)
    return XLen;
  if (!gpu)
    return aarch64Width(Reg);
  if (Reg.ends_with("_LO16"))
    return 16;
  auto IDs = registerUnits(Reg);
  return IDs.empty() ? (Reg.starts_with("X") ? 64 : 32) : 32 * IDs.size();
}

bool Scalar::readLiveIns(const Graph &g, bool old, const O &block,
                         const O *Interface, std::set<std::string> &live) {
  std::set<std::string> lanes;
  for (auto &v : array(block, "live")) {
    auto &l = obj(v);
    auto reg = str(l, "reg");
    // A repeated full live-in names exactly the same physical register.
    if (gpu && str(l, "lanes") == "18446744073709551615" && live.count(reg))
      continue;
    if (str(l, "lanes") != "18446744073709551615" || !live.insert(reg).second)
      return fail("live-in lanes");
    if (gpu) {
      auto ids = registerUnits(reg);
      if (ids.empty() || StringRef(reg).ends_with("_LO16"))
        return fail("unsupported GPU input");
      for (auto &p : ids)
        if (!lanes.insert(p).second)
          return fail("overlapping GPU live-ins");
    } else if (XLen) {
      if (FPProgram) {
        if (!doubleRegister(reg))
          return fail("unsupported RISC-V FP live-in");
        continue;
      }
      if (ThreadPointer && reg == "X4")
        continue;
      if (reg.size() != 3 || !StringRef(reg).starts_with("X1") ||
          reg[2] < '0' || reg[2] > '7')
        return fail("unsupported RISC-V live-in");
    } else {
      // W and X alias each other. B, H, S, D and Q are views of a
      // separate register file, even when the register number matches.
      if (!aarch64Width(reg) || !lanes.insert(alias(reg)).second)
        return fail("unsupported or aliased AArch64 live-in");
    }
  }
  // The RISC-V ABI reserves X4 for the thread pointer. Treat it as an
  // arbitrary XLEN-bit input shared by both sides, even without a live-in.
  if (ThreadPointer)
    live.insert("X4");
  if (Interface) {
    // Every declared input exists on both sides, also without a reader.
    for (unsigned I = 0; I < array(*Interface, "inputs").size(); ++I)
      live.insert(str(obj(array(g.mi(I), "operands")[1]), "phys"));
  } else if (!gpu && !XLen) {
    // A tracked W live-in can accompany an X read. Quantify the entire
    // read, leaving the upper bits unconstrained. Untracked lists can
    // also omit inputs. Never split overlapping views into two ports.
    bool Tracked = StringRef(str(g.facts, "properties")).contains("TracksLiveness");
    auto Declared = std::move(live);
    live.clear();
    lanes.clear();
    for (const auto &[Name, Sites] : EntryReads) {
      CurrentMI = Sites[old];
      if (!aarch64Width(Name) || !lanes.insert(alias(Name)).second)
        return fail("unsupported or aliased AArch64 input");
      if ((Tracked || !Declared.empty()) && !Declared.count(Name)) {
        // A declared super-register supplies its low subregister. The
        // entry still has a single view, shared by both sides.
        bool Covered = false;
        for (const auto &Reg : Declared)
          Covered |= alias(Reg) == alias(Name) &&
                     aarch64Width(Reg) > aarch64Width(Name);
        if (Tracked && !Covered &&
            (Name[0] != 'X' || !Declared.count("W" + Name.substr(1))))
          return fail("unbound input");
        UndeclaredBits |= !Covered;
      }
      live.insert(Name);
    }
    for (const auto &Name : Declared)
      if (!lanes.count(alias(Name)))
        live.insert(Name);
    CurrentMI.reset();
  }
  if (gpu) {
    // LLVM may print a tuple as one live-in or its consecutive units.
    // Preserve the actual COPY read, and reject any inconsistent view.
    std::map<std::string, std::string> views;
    live.clear();
    // Keep a tuple intact on both sides even when the last read is
    // removed on one side. A missing access may also eliminate its
    // address live-in. Keep that input unconstrained in both programs,
    // and still require all units on every side that actually reads it.
    for (const auto &[Name, Sites] : EntryReads) {
      CurrentMI = Sites[old];
      auto pieces = registerUnits(Name);
      if (pieces.empty())
        return fail("unmodeled GPU register");
      bool Absent = OneSidedRead && !Sites[old] &&
                    llvm::none_of(pieces, [&](const auto &Part) {
                      return lanes.count(Part);
                    });
      for (auto &part : pieces) {
        if (!Absent && !lanes.count(part))
          return fail("unbound GPU register");
        auto [it, ok] = views.emplace(part, Name);
        if (!ok && it->second != Name)
          return fail("overlapping GPU views");
      }
      live.insert(Name);
    }
    CurrentMI.reset();
    for (auto &part : lanes)
      if (!views.count(part))
        live.insert(part);
  }
  return true;
}
} // namespace mir
