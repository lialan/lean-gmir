#include "Projection.h"
namespace mir {
namespace {
// The inputs of one output pair in the order of their first use.
std::vector<unsigned> readOrder(const A &Nodes, const A &Pair) {
  std::vector<unsigned> Order;
  std::set<unsigned> Inputs, Seen;
  std::vector<const V *> Stack{&Pair[1], &Pair[0]};
  while (!Stack.empty()) {
    const auto &Ref = arr(*Stack.back());
    Stack.pop_back();
    if (Ref[0] == "in" && Inputs.insert(integer(Ref[1])).second)
      Order.push_back(integer(Ref[1]));
    if (Ref[0] != "n" || !Seen.insert(integer(Ref[1])).second)
      continue;
    const auto &Args = arr(arr(Nodes[integer(Ref[1])])[2]);
    for (unsigned K = Args.size(); K--;)
      Stack.push_back(&Args[K]);
  }
  return Order;
}
} // namespace

std::optional<unsigned> constantLane(const Graph &G, unsigned I,
                                     unsigned Count) {
  // The index is the last operand.
  unsigned Def = G.nodes[I].inputs.back().def;
  if (Def >= G.nodes.size() || G.nodes[Def].op != "G_CONSTANT")
    return {};
  auto Bits = obj(array(G.mi(Def), "operands")[1]).getString("bits");
  uint64_t Lane;
  if (!Bits || Bits->getAsInteger(16, Lane) || Lane >= Count)
    return {};
  return Lane;
}

// Outputs that differ only in their input numbers are one statement about a
// lane. This search is a proposal. Lean compares each output of the complete
// programs with the lane rule (Rule.widen), so an operation that mixes lanes
// cannot pass as a lane-wise operation.
std::optional<O> laneRule(const O &Dag) {
  const auto &Nodes = array(Dag, "nodes");
  const auto &Inputs = array(Dag, "inputs");
  const auto &Outputs = array(Dag, "outputs");
  if (array(Dag, "guard")[0] != "true")
    return {};
  // All statements share the slots. A slot has one width.
  std::map<std::pair<unsigned, unsigned>, unsigned> Slots;
  std::map<std::string, unsigned> Statements;
  A Widths, Raw, Roots, Lanes;
  for (const auto &Output : Outputs) {
    const auto &Pair = arr(Output);
    std::map<unsigned, V> Names;
    std::map<unsigned, unsigned> Used;
    std::vector<unsigned> Reads;
    for (unsigned I : readOrder(Nodes, Pair)) {
      unsigned W = integer(Inputs[I]);
      auto [Slot, Fresh] = Slots.try_emplace({W, Used[W]++}, Widths.size());
      if (Fresh)
        Widths.push_back(W);
      Names.emplace(I, A{"in", Slot->second, W});
      // A slot without a read has a number that no input has.
      if (Reads.size() <= Slot->second)
        Reads.resize(Slot->second + 1, Inputs.size());
      Reads[Slot->second] = I;
    }
    Canonical Lane{Nodes};
    A Root{Lane.visit(Pair[0], Names), Lane.visit(Pair[1], Names)};
    auto Key = bytes(V(A{A(Root), A(Lane.nodes)}));
    auto [Index, Fresh] = Statements.emplace(Key, Roots.size());
    if (Fresh) {
      unsigned Base = Raw.size();
      auto Shift = [&](V &Ref) {
        if (arr(Ref)[0] == "n")
          Ref = A{"n", Base + integer(arr(Ref)[1]), arr(Ref)[2]};
      };
      for (auto &Node : Lane.nodes) {
        for (auto &Arg : *(*Node.getAsArray())[2].getAsArray())
          Shift(Arg);
        Raw.push_back(std::move(Node));
      }
      for (auto &Ref : Root)
        Shift(Ref);
      Roots.push_back(std::move(Root));
    }
    A IDs;
    for (unsigned I : Reads)
      IDs.push_back(I);
    Lanes.push_back(A{Index->second, std::move(IDs)});
  }
  // Without equal lanes the lift has no use, except for constant positions.
  // They give one small statement per lane instead of one large rule.
  if (Roots.size() == Outputs.size() && !isConstantSelection(Raw))
    return {};
  // New input numbers can copy a part that lanes share. Then the complete rule
  // can be smaller than the rule of a lane, and it needs no lift.
  V Rule = Canonical{Raw}.dag(Widths, Roots);
  if (array(obj(Rule), "nodes").size() > RuleNodeLimit)
    return {};
  return O{{"dag", std::move(Rule)}, {"lanes", std::move(Lanes)}};
}

// The rule of all lanes has the name that the program proof expects. It is
// built from the rule of a lane and the inputs of each output, so the decoder
// limits apply to one lane. Lean evaluates a counterexample on the complete
// rule. The lift is not necessary for it.
void emitLanes(raw_ostream &S, const O &Rule, const O &Whole, bool Refute) {
  S << "end Lane\ndef lanes : List (Nat × List Nat) := [\n";
  bool First = true;
  for (const auto &Entry : array(Rule, "lanes")) {
    S << (First ? "(" : ",\n(") << arr(Entry)[0] << "," << arr(Entry)[1] << ")";
    First = false;
  }
  S << "]\ndef rewrite : Rule := Lane.rewrite.widen "
    << V(A(array(Whole, "inputs"))) << " lanes\n";
  if (!Refute) {
    S << "theorem verified : rewrite.Valid := Lane.verified.lanes rfl lanes "
         "rfl\n";
    return;
  }
  S << R"(def witness : Assignment :=
  Lane.witness.onLane (Lane.rewrite.badLane Lane.witness lanes)
def failingSlot := (rewrite.observations witness).findIdx fun (x,y) => x.isSome && x != y
theorem verified : ¬rewrite.Valid :=
  witness.refute rewrite failingSlot (by decide +kernel) (by decide +kernel) (by decide +kernel)
def laneInputs := rewrite.inputs.zipIdx.map fun (w,i) => bitsOf (witness.env.read w i)
#eval IO.println ("WITNESS " ++ (GMIR.witnessJson (laneInputs, rewrite.observations witness)).compress)
)";
}
} // namespace mir
