#pragma once
#include "Binding.h"
namespace mir {
V effectBinding(bool, A &, const A &, const A &, const A &, const A &,
                StringRef, bool);
std::string effectSource(const O &, bool);
V controlBinding(const Graph &, const Graph &, const O &);
std::string sequenceSource(const O &);
std::string controlSource(const O &);
void emitContext(raw_ostream &, StringRef, StringRef, const A &, unsigned,
                 unsigned);
void emitReturn(raw_ostream &, const O &);
void emitProgram(raw_ostream &, StringRef, const O &);
std::string programRefutation(const O &, bool Cycles);
void emitInstruction(raw_ostream &, const A &);
unsigned emitExpansions(raw_ostream &, const O &, const A &);
void emitRewrite(raw_ostream &, const O &);
void emitValid(raw_ostream &, const O &);
} // namespace mir
