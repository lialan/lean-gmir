#pragma once
#include "Graph.h"
namespace mir {
std::string scalarOp(const Graph &, unsigned);
V appendScalar(A &, StringRef, const A &, const A &);
V program(const Graph &, const std::map<std::string, unsigned> &, StringRef);
V splicePlan(A &, const O &, const A &);
void refuteTuple(raw_ostream &, const O &);
void linkProgram(raw_ostream &, const A &, const A &, bool, const O *);
V bindGMIR(const Pair &p, const O &analysis);
std::string leanSource(const O &binding, bool refute);
} // namespace mir
