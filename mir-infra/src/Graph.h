#pragma once
#include "Infra.h"
namespace mir {
using Ids = std::vector<unsigned>;
struct Read {
  unsigned operand, def, slot;
  std::string location;
};
struct Node {
  unsigned bb = 0, pos = 0;
  std::string op, shape;
  std::vector<Read> inputs;
  Ids defs;
  std::vector<std::string> results;
  bool event = false, constant = false, phi = false, uncertain = false;
};
struct Graph {
  const O &facts;
  std::vector<Node> nodes;
  A gaps, naturalLoops;
  std::map<unsigned, V> RegisterAttrs;
  O cfg;
  explicit Graph(const V &side);
  V flow() const;
  const O &mi(unsigned i) const { return obj(array(facts, "mi")[i]); }
};
using Context = std::map<unsigned, unsigned>;
Context observationPairs(const Graph &G, const Graph &H);
struct Port {
  Read old, now;
  unsigned user, mate;
};
struct Plan {
  Context pairs;
  std::vector<Port> ports;
  A joints;
};
unsigned searchWork(const Graph &, const Graph &);
Plan demands(const Graph &g, const Graph &h, Context pairs, const A &joints);
V summarize(const Graph &g, const Graph &h, const Plan &p, unsigned budget,
            bool audit);
} // namespace mir
