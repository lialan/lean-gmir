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
// IntegerFlow.cpp. True for a function with only integer operations and with
// more than one block, without a cycle and without an access.
bool isIntegerFlow(const Graph &G);
// An integer operation that a part of such a function can have.
bool isIntegerFlowOperation(StringRef Op);
// One local rule for each block, and the pairs of registers at the start of
// each block. There is no value if the blocks have no such proposal.
struct FlowRegion {
  A Needs, Inputs, Outputs, After;
  O Rule;
};
// The program and the jump of a block on the two sides.
struct FlowCode {
  const O *Program[2], *Jump[2];
};
std::optional<std::vector<FlowRegion>>
planFlowRegions(ArrayRef<FlowCode> Blocks);
// The proof of beforeP.Refines contract afterP from these rules.
void emitFlowRegions(raw_ostream &OS, ArrayRef<FlowCode> Blocks,
                     const std::vector<FlowRegion> &Regions);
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
