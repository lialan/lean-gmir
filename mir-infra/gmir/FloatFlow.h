#pragma once
#include "Control.h"
namespace mir {
// Functions with floating-point operations and with more than one block, a load
// or a store. The two sides have the same blocks. Between two accesses each
// side has one part without an effect.
inline constexpr StringLiteral FloatFlowModel = "floating-point-flow";
// The values that more than one part, an edge or an access uses. The number is
// above each register of a part and below the physical registers.
inline constexpr unsigned FirstShared = 1u << 18, SharedSide = 1u << 17;
inline bool isFloatFlow(const O &Binding) {
  const auto *Memory = Binding.getObject("memory");
  return Memory && Memory->getString("model") == FloatFlowModel;
}
// True if a G_PHI has a flag for floating-point values.
bool hasFlaggedPhi(const Graph &G);
// True for a function that needs this model.
bool needsFloatFlow(const Graph &G);
// \p New and \p At give the side and the instruction of a missing feature.
V bindFloatFlow(const Graph &Old, const Graph &Now, bool &New,
                std::optional<unsigned> &At);
// Binding.cpp. Lower one part. \p Ports gives the number of each input lane.
std::string lowerFloatPart(const V &Side, O &Program,
                           std::map<std::string, unsigned> &Ports,
                           std::optional<unsigned> &At);
// The registers with 32 bits that a register name has. Empty for a register of
// another kind.
std::set<std::string> registerUnits(StringRef Name);
// Licence.cpp. The claim, or false if there is none.
bool emitFloatFlow(raw_ostream &OS, const O &Binding, bool Negative);
} // namespace mir
