#pragma once
#include "llvm/ADT/StringRef.h"
#include <set>
// The operations without a bit-exact meaning in LLVM that are ordered effects.
// The snapshot records each attribute of these operations, and the binding
// compares the attributes. So both read this list.
namespace mir {
inline bool isOpaqueEvent(llvm::StringRef Op) {
  static const std::set<llvm::StringRef> Names = {
      "G_READ_REGISTER", "G_WRITE_REGISTER", "G_READCYCLECOUNTER",
      "G_READSTEADYCOUNTER", "G_VASTART", "G_VAARG", "G_DYN_STACKALLOC",
      "G_STACKSAVE", "G_STACKRESTORE", "G_PREFETCH",
      // Its equal ranges have two rules (Expand.cpp).
      "G_MEMCPY_INLINE", "G_FENCE",
      // LangRef "llvm.trap", "llvm.ubsantrap" and "llvm.debugtrap". The first
      // two do not return and are not undefined behavior. The claim also
      // compares the code after them, which is more than LLVM needs.
      "G_TRAP", "G_UBSANTRAP", "G_DEBUGTRAP",
      "G_INTRINSIC_CONVERGENT_W_SIDE_EFFECTS", "G_GET_FPENV", "G_SET_FPENV",
      "G_RESET_FPENV", "G_GET_FPMODE", "G_SET_FPMODE", "G_RESET_FPMODE",
      "G_GET_ROUNDING", "G_SET_ROUNDING"};
  return Names.count(Op);
}
} // namespace mir
