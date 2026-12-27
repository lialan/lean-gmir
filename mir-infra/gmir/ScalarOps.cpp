#include "Binding.h"
#include "llvm/ADT/APInt.h"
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
  if (op == "G_SEXT_INREG" || isAssertion(op)) {
    auto &a = array(mi, "operands");
    if (a.size() != 3 || flags || !obj(a[2]).getString("imm"))
      return {};
    uint64_t w;
    if (obj(a[2]).getString("imm")->getAsInteger(10, w) || !w ||
        (op == "G_ASSERT_ALIGN" ? !isPowerOf2_64(w) || w > INT64_MAX : w > 128))
      return {};
    return op + ":" + std::to_string(w);
  }
  if (flags == MachineInstr::FmNoNans &&
      (op == "G_FABS" || op == "G_FNEG" || op == "G_FCOPYSIGN"))
    return op + "!nnan";
  // Legalization propagates fast-math flags onto integer bit operations.
  // An integer OR has no floating arguments or result. Keep disjoint.
  if (op == "G_OR")
    flags &= ~unsigned(MachineInstr::FmNoNans);
  if (!flags)
    return op;
  if (op == "G_OR")
    return flags == MachineInstr::Disjoint ? op + "!disjoint" : "";
  if (op == "G_LSHR" || op == "G_ASHR" || op == "G_SDIV" || op == "G_UDIV")
    return flags == MachineInstr::IsExact ? op + "!e" : "";

  if ((op != "G_ADD" && op != "G_SUB" && op != "G_MUL" && op != "G_SHL") ||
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
  // This is AMDGPUGMIR.median for all argument orders, including poison.
  if (op == "G_AMDGPU_SMED3" || op == "G_AMDGPU_UMED3") {
    bool Signed = op == "G_AMDGPU_SMED3";
    StringRef Min = Signed ? "G_SMIN" : "G_UMIN";
    StringRef Max = Signed ? "G_SMAX" : "G_UMAX";
    auto Low = push(Min, A(widths), A{args[0], args[1]});
    auto High = push(Max, A(widths), A{args[0], args[1]});
    auto Middle = push(Min, A(widths), A{High, args[2]});
    return push(Max, A(widths), A{Low, Middle});
  }
  // An invalid promise poisons only the result. It cannot constrain the
  // source register or the execution of other instructions.
  auto [Name, Imm] = op.split(':');
  if (isAssertion(Name)) {
    V Back(nullptr);
    if (Name == "G_ASSERT_SEXT")
      Back = push("G_SEXT_INREG:" + Imm.str(), A(widths), A(args));
    else {
      unsigned W = integer(widths[0]);
      uint64_t K;
      require(!Imm.getAsInteger(10, K), "invalid assertion immediate");
      APInt Mask =
          Name == "G_ASSERT_ZEXT" ? APInt::getLowBitsSet(W, K) : -APInt(W, K);
      SmallString<32> Bits;
      Mask.toStringUnsigned(Bits, 16);
      V Lit =
          A{"lit", W,
            std::string((W + 3) / 4 - Bits.size(), '0') + Bits.str().lower()};
      Back = push("G_AND", A(widths), A{args[0], std::move(Lit)});
    }
    auto Valid = push("G_ICMP:eq", A{1}, A{args[0], std::move(Back)});
    return push("require", A(widths), A{std::move(Valid), args[0]});
  }
  auto value = push(op, A(widths), A(args));
  if (flags.empty())
    return value;
  if (op == "G_SHL" || op == "G_LSHR" || op == "G_ASHR") {
    auto checked = value;
    for (char kind : flags) {
      auto inverse = kind == 'e' ? "G_SHL" : kind == 's' ? "G_ASHR" : "G_LSHR";
      auto back = push(inverse, A(widths), A{value, args[1]});
      auto cond = push("G_ICMP:eq", A{1}, A{back, args[0]});
      checked = push("require", A(widths), A{cond, checked});
    }
    return checked;
  }
  if (isDivision(op)) {
    auto Rem = push(op == "G_SDIV" ? "G_SREM" : "G_UREM", A(widths), A(args));
    auto Zero =
        A{"lit", widths[0], std::string((integer(widths[0]) + 3) / 4, '0')};
    auto Exact = push("G_ICMP:eq", A{1}, A{Rem, std::move(Zero)});
    return push("require", A(widths), A{Exact, value});
  }
  if (flags == "nnan") {
    // Sign operations preserve the magnitude operand's NaN status.
    // Mask 1020 includes every class except signaling and quiet NaNs.
    for (const auto &Arg : args) {
      auto Valid = push("G_IS_FPCLASS:1020", A{1}, A{Arg});
      value = push("require", A(widths), A{Valid, value});
    }
    return value;
  }
  if (flags == "disjoint") {
    auto Common = push("G_AND", A(widths), A(args));
    auto Zero =
        A{"lit", widths[0], std::string((integer(widths[0]) + 3) / 4, '0')};
    auto Valid = push("G_ICMP:eq", A{1}, A{Common, std::move(Zero)});
    return push("require", A(widths), A{Valid, value});
  }
  if (flags == "same") {
    auto &ref = arr(args[0]);
    auto w =
        ref[0] == "lit" ? integer(ref[1])
        : ref[0] == "in" || ref[0] == "pick"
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
