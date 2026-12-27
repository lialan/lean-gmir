#pragma once
#include "Binding.h"
namespace mir {
V controlBinding(const Graph &, const Graph &, const O &);
std::string controlSource(const O &);
void emitInstruction(raw_ostream &, const A &);
void emitValid(raw_ostream &, const O &);
} // namespace mir
