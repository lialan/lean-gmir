#pragma once
#include "Graph.h"
namespace mir {
V bindGMIR(const Pair &p, const O &analysis);
std::string leanSource(const O &binding, bool refute);
} // namespace mir
