"""Nondeterministic values (C01): the Lean model.

`Lean` checks tests/RegionChoice.lean in the kernel. test_joins.py uses `Reference`.
"""
from pathlib import Path
import re
import unittest

import region_fixtures as fx
import region_graph

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def graph(lines, side="old"):
    return region_graph.graph_of(fx.module({"f": lines}), "f", side).doc


class Reference:
    """Execute MIR text. It uses no reader, graph, projection or semantics of the pipeline.

    The rules come from GenericOpcode.md, MachineOperand.h, TargetOpcodes.def and
    UndefinedBehavior.md at the model pin: an unspecified value is any defined value, taken when
    its definition executes. IMPLICIT_DEF gives a register the mark NOTHING, COPY and G_PHI move
    the mark, and each other instruction that reads it takes a new value. Each execution takes its
    choices from a list. The search extends the list, so it finds each path.
    """
    NOTHING = "nothing"
    BINARY = dict(G_XOR=lambda a, b, w: a ^ b, G_AND=lambda a, b, w: a & b, G_SUB=lambda a, b, w: a - b,
                  G_ADD=lambda a, b, w: a + b, G_UDIV=lambda a, b, w: a // b,
                  G_SHL=lambda a, b, w: a << b if b < w else None, G_ICMP=lambda a, b, w: a == b)
    # The two results of one instruction. The carry says that the exact value is outside 0 to 2^w - 1.
    PAIRS = dict(G_UADDO=lambda a, b, w: (a + b, a + b >= 1 << w), G_USUBO=lambda a, b, w: (a - b, a < b),
                 G_UDIVREM=lambda a, b, w: divmod(a, b))

    def __init__(self, lines):
        self.blocks, name = {}, None
        for s in lines:
            if s.startswith("bb."):
                name = s.rstrip(":")
                self.blocks[name] = []
            elif not s.startswith("successors"):
                self.blocks[name].append(s)
        self.width = {name: int(w) for s in lines for name, w in re.findall(r"(%\w+):\w+\(i(\d+)\)", s.partition(" = ")[0])}
        self.width |= {m[1]: int(m[2]) for s in lines if (m := re.match(r"(\$\w+) = COPY %\w+\(i(\d+)\)", s))}

    def path(self, entry, choices):
        """One execution. Return the result, or the number of values of the next choice."""
        regs, here, came, taken = {}, "bb.0", None, iter(choices)

        def choose(count):
            k = next(taken, None)
            if k is None:
                raise Open(count)
            return k

        def raw(x):
            return self.NOTHING if x.startswith("undef") else regs[x] if x in regs else entry[x][1]

        def used(names):
            """The operands of one instruction. All operands with one register that has no value read one value.

            An undef use is the same as a use of a register without a value.
            """
            got = {x: raw(x) for x in dict.fromkeys(names)}
            new = {x: choose(1 << self.width[x]) for x in dict.fromkeys(
                x.split()[-1] for x, v in got.items() if v == self.NOTHING)}
            return {x: new[x.split()[-1]] if v == self.NOTHING else v for x, v in got.items()}
        for _ in range(100):
            jump, phis = None, {}
            for s in self.blocks[here]:
                left, _, code = s.rpartition(" = ")
                names = re.findall(r"undef %\w+|%bb\.\d+|%\w+|\$\w+", code)
                if not code.startswith("G_PHI"):
                    regs.update(phis)
                    phis = {}
                if code.startswith("S_ENDPGM"):
                    seen = used(names)
                    return "returns", tuple(seen[x] for x in names)
                if code.startswith("G_BRCOND"):
                    condition, = used(names[:1]).values()
                    if condition is None:
                        return ("undefined",)
                    if condition:
                        jump = names[1]
                        break
                    continue
                if code.startswith("G_BR "):
                    jump = names[0]
                    break
                target = left.split(":")[0]
                w = self.width[target]
                if (op := code.split()[0]) in self.PAIRS:
                    seen = used(names)
                    a, b = (seen[x] for x in names)
                    if op == "G_UDIVREM" and b in (None, 0):
                        return ("undefined",)
                    for result, value in zip(re.findall(r"(%\w+):", left),
                                             (None, None) if None in (a, b) else self.PAIRS[op](a, b, w), strict=True):
                        regs[result] = value if value is None else int(value) % (1 << self.width[result])
                    continue
                if code.startswith("G_PHI"):
                    phis[target] = raw(names[names.index("%" + came) - 1])
                    continue
                op, nuw = code.split()[0], False
                if op == "nuw":
                    op, nuw = code.split()[1], True
                if op in ("COPY", "IMPLICIT_DEF"):
                    regs[target] = raw(names[0]) if names else self.NOTHING
                    continue
                seen = used(names)
                values = [seen[x] for x in names]
                if op == "G_IMPLICIT_DEF":
                    value = choose(1 << w)
                elif op == "G_CONSTANT":
                    value = {"true": 1, "false": 0}.get(code.split()[-1])
                    value = int(code.split()[-1]) if value is None else value
                elif op == "G_FREEZE":
                    value, = values
                    value = choose(1 << w) if value is None else value
                elif op == "G_UDIV" and values[1] in (None, 0):
                    return ("undefined",)
                elif None in values:
                    value = None
                elif op == "G_SEXT_INREG":
                    v = int(code.split(", ")[1])
                    value = values[0] % (1 << v)
                    value -= value >> (v - 1) << v
                elif op == "G_ANYEXT":
                    v = self.width[names[0]]
                    value = values[0] + (choose(1 << (w - v)) << v)
                elif op in ("G_ZEXT", "G_TRUNC"):
                    value = values[0]
                elif op == "G_SEXT":
                    v = self.width[names[0]]
                    value = values[0] - (values[0] >> (v - 1) << v)
                else:
                    value = self.BINARY[op](*values, w)
                    if nuw and value >> w:
                        value = None
                regs[target] = value if value is None else int(value) % (1 << w)
            came, here = here, jump[1:]
        raise AssertionError("the reference needs a terminating program")

    def results(self, entry):
        found, todo = set(), [[]]
        while todo:
            choices = todo.pop()
            try:
                found.add(self.path(entry, choices))
            except Open as exc:
                todo += [[*choices, k] for k in range(exc.count)]
        return found


class Open(Exception):
    def __init__(self, count):
        super().__init__(count)
        self.count = count


def reference_allows(source, target):
    return source[0] == "undefined" or source[0] == target[0] and all(
        a in (None, b) for a, b in zip(source[1], target[1], strict=True))


class Lean(unittest.TestCase):
    """These tests run `lake env lean`, so they need the built library."""

    def test_theorems(self):
        output = fx.lean("tests/RegionChoice.lean")
        self.assertNotIn("sorry", output)
        audits = re.findall(r"'([\w.']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output)
        self.assertGreaterEqual(len(audits), 20)
        for name, axioms in audits:
            self.assertLessEqual({a.strip() for a in axioms.split(",") if a.strip()}, AXIOMS, name)


if __name__ == "__main__":
    unittest.main()
