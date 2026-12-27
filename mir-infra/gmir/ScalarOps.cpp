#include "Binding.h"
#include "llvm/CodeGen/MachineInstr.h"
namespace mir {
// Only use predicates and flag combinations with an explicit Lean encoding.
// Keep flags on the program instruction. The expression graph below gives
// them an equivalent representation in GMIR's existing Rule grammar.
std::string scalarOp(const Graph &g, unsigned i) {
  auto op = g.nodes[i].op;
  auto &mi = g.mi(i);
  unsigned flags = num(mi, "flags");
  if (op == "G_ICMP") {
    auto &a = array(mi, "operands");
    if (a.size() != 4 || !obj(a[1]).getString("integerPredicate") ||
        (flags & ~unsigned(MachineInstr::SameSign)))
      return {};
    auto pred = str(obj(a[1]), "integerPredicate");
    static const std::set<std::string> predicates{
        "eq", "ne", "slt", "sgt", "sle", "sge", "ult", "ugt", "ule", "uge"};
    if (!predicates.count(pred))
      return {};
    return op + ":" + pred + (flags ? "!same" : "");
  }
  if (!flags)
    return op;
  if ((op != "G_ADD" && op != "G_SUB" && op != "G_MUL") ||
      flags &
          ~(unsigned(MachineInstr::NoUWrap) | unsigned(MachineInstr::NoSWrap)))
    return {};
  return op + "!" + (flags & MachineInstr::NoUWrap ? "u" : "") +
         (flags & MachineInstr::NoSWrap ? "s" : "");
}
V appendScalar(A &nodes, StringRef tagged, const A &widths, const A &args) {
  auto [op, flags] = tagged.split('!');
  auto push = [&](StringRef code, A ws, A values, unsigned slot = 0) -> V {
    auto i = nodes.size();
    nodes.push_back(A{code.str(), std::move(ws), std::move(values)});
    return A{"n", i, slot};
  };
  auto value = push(op, A(widths), A(args));
  if (flags.empty())
    return value;
  if (flags == "same") {
    auto &ref = arr(args[0]);
    auto w =
        ref[0] == "lit" ? integer(ref[1])
        : ref[0] == "in"
            ? integer(ref[2])
            : integer(arr(arr(nodes[integer(ref[1])])[1])[integer(ref[2])]);
    auto bits = push("G_XOR", A{w}, A(args));
    auto cond = push("G_ICMP:sge", A{1},
                     A{bits, A{"lit", w, std::string((w + 3) / 4, '0')}});
    return push("require", A(widths), A{cond, value});
  }
  for (char kind : flags) {
    auto name =
        std::string(kind == 'u' ? "G_U" : "G_S") + op.drop_front(2).str() + "O";
    auto overflow = push(name, A{widths[0], 1}, A(args), 1);
    auto cond = push("G_ICMP:eq", A{1}, A{overflow, A{"lit", 1, "0"}});
    value = push("require", A(widths), A{cond, value});
  }
  return value;
}
} // namespace mir
