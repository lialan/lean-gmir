//===- AccessRows.cpp - Map memory accesses to source rows ----------------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//
#include "AccessRows.h"
#include "llvm/ADT/STLExtras.h"

namespace mir {
// Give each program the list "accessRows": the numbers of the instructions
// whose accesses it has. IRFacts.cpp compares them with the accesses of the
// function, so an access that a program does not have cannot count.
V recordAccesses(V Binding) {
  auto *Sides = Binding.getAsObject()->getArray("effects");
  if (!Sides)
    return Binding;
  for (auto &Side : *Sides) {
    auto *Program = Side.getAsObject();
    if (!Program)
      continue;
    std::set<uint64_t> Rows;
    if (const auto *Insts = Program->getArray("insts"))
      for (const auto &Inst : *Insts)
        if (arr(Inst)[3] == "G_LOAD" || arr(Inst)[3] == "G_STORE")
          Rows.insert(integer(arr(Inst)[0]));
    if (const auto *Loads = Program->getArray("loads"))
      for (const auto &Load : *Loads)
        Rows.insert(integer(arr(Load)[0]));
    if (const auto *Blocks = Program->getArray("blocks"))
      for (const auto &Block : *Blocks)
        if (const auto *Steps = obj(Block).getArray("steps"))
          for (const auto &Step : *Steps)
            if (obj(Step).get("access"))
              Rows.insert(num(obj(Step), "mi"));
    if (!Rows.empty())
      (*Program)["accessRows"] = A(Rows);
  }
  return Binding;
}

// An expansion gives the instructions other numbers. Origin has the numbers of
// the input for the old and the new side.
void restoreAccesses(V &Binding, const std::vector<unsigned> (&Origin)[2]) {
  auto *Sides = Binding.getAsObject()->getArray("effects");
  if (!Sides)
    return;
  require(Sides->size() == 2, "programs of the two sides");
  for (auto [Side, Item] : llvm::enumerate(*Sides))
    if (auto *Program = Item.getAsObject())
      if (const auto *Old = Program->getArray("accessRows")) {
        std::set<uint64_t> Rows;
        for (const auto &Row : *Old)
          Rows.insert(Origin[Side].at(integer(Row)));
        (*Program)["accessRows"] = A(Rows);
      }
}
} // namespace mir
