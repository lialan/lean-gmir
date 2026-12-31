"""Nondeterministic values (C01): import, execution, sharing and the Lean model.

`Execution` uses Python only. `Lean` runs the kernel: it checks tests/RegionChoice.lean and compares the Lean programs with
the Python ones.
"""
import json
from pathlib import Path
import re
import tempfile
import unittest

import region_fixtures as fx
from complete_domain import complete
import choice_cases
import region_choice
import region_cycle
import region_graph
import region_program
from region_choice import ChoiceProgram, refines
from explicit_semantics import behaviors, execute, paths
from region_core.exec import POISON
from region_program import location

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CASES = choice_cases.build()


def graph(lines, side="old"):
    return region_graph.graph_of(fx.module({"f": lines}), "f", side).doc


def program(lines):
    return ChoiceProgram(graph(lines))


def input_widths(lines):
    return {m[2]: int(m[1]) for s in lines if (m := re.search(r"\(i(\d+)\) = COPY (\$\w+)", s))}


def entries(lines):
    """The entire finite input domain of a semantic test. None represents poison."""
    inputs = sorted(input_widths(lines).items())
    for values in complete(tuple(w for _, w in inputs), poison=True):
        yield {name: (w, v) for (name, w), v in zip(inputs, values)}


def registers(entry):
    return {(w, location(name)): v for name, (w, v) in entry.items() if v is not None}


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


def plain(results):
    """The behaviors of the executor in the form of the reference."""
    return {r if r[0] != "returns" else ("returns", tuple(None if v == POISON else v for *_, v in r[2])) for r in results}


def shared_entries(source, target):
    """Every entry state of the inputs of both sides."""
    yield from entries([*source, *target])


def evidence(source, target):
    """Derive the shared entry and joint observation from the two symbolic transfers."""
    inputs = input_widths([*source, *target])
    found = region_cycle.refute_choices(program(source), program(target), inputs.items())
    if found:
        given, ends = found
        return {n: (w, given.get(n)) for n, w in inputs.items()}, ends["old"]["fuel"], ends["new"]["coins"]
    return None


def entry_text(entry):
    values = ", ".join(f"({w}, {location(n)}, {v})" for n, (w, v) in entry.items() if v is not None)
    return f"(entryRegs [{values}])"


class Execution(unittest.TestCase):
    def test_every_behavior_matches_the_reference(self):
        for name, (*sides, _) in CASES.items():
            for lines in sides:
                p, r = program(lines), Reference(lines)
                for entry in entries(lines):
                    with self.subTest(name=name, entry=entry):
                        self.assertEqual(plain(behaviors(p, registers(entry))), r.results(entry))

    def test_legal_inputs(self):
        """F26-025: the cases with inputs of 32 bits. The high bits have no effect."""
        checked = 0
        for name, (*sides, _) in CASES.items():
            for lines in sides:
                wide = choice_cases.legal(lines)
                if wide is None:
                    self.assertIn("place", name)
                    continue
                self.assertEqual([s for s in wide if re.search(r" = COPY \$", s) and "(i32) = " not in s], [])
                self.assertEqual(sum("G_TRUNC" in s for s in wide) - sum("G_TRUNC" in s for s in lines),
                                 sum(" = COPY $" in s for s in lines))
                p, r = program(wide), Reference(lines)
                for entry in entries(lines):
                    inputs = {n: (32, v if v is None else v | ((1 << 32) - (1 << w))) for n, (w, v) in entry.items()}
                    with self.subTest(name=name, entry=inputs):
                        self.assertEqual(plain(behaviors(p, registers(inputs))), r.results(entry))
                        checked += 1
        self.assertGreater(checked, 500)
        # A physical register as an output, at its own width.
        lines = choice_cases.block("%u:vgpr_32(i32) = IMPLICIT_DEF\n$vgpr2 = COPY %u(i32)", ("$vgpr2", 32), entry=())
        self.assertEqual([i[:2] for i in program(lines).blocks[0][0] if region_choice.is_site(i)], [("use", 32)])

    def test_acceptance_cases(self):
        for name, (source, target, expected) in CASES.items():
            rows = list(shared_entries(source, target))
            a, b = program(source), program(target)
            x, y = Reference(source), Reference(target)
            with self.subTest(name=name):
                self.assertEqual(all(refines(behaviors(a, registers(e)), behaviors(b, registers(e))) for e in rows),
                                 expected)
                self.assertEqual(all(any(reference_allows(s, t) for s in x.results(e)) for e in rows
                                     for t in y.results(e)), expected)

    def test_refutation_search(self):
        """There is evidence for each wrong pair and for no correct pair."""
        for name, (source, target, expected) in CASES.items():
            with self.subTest(name=name):
                self.assertEqual(evidence(source, target) is None, expected)
                p = program(source)
                for entry in entries(source):
                    ends = {end for _, end in paths(p, registers(entry))}
                    self.assertEqual(ends, behaviors(p, registers(entry)))

    def test_one_execution_is_one_of_the_behaviors(self):
        for name, (source, target, _) in CASES.items():
            for lines in (source, target):
                p = program(lines)
                for entry in entries(lines):
                    everything = behaviors(p, registers(entry))
                    for coins, end in paths(p, registers(entry)):
                        self.assertEqual(execute(p, coins, registers(entry)), end, name)
                        self.assertIn(end, everything, name)


class Lean(unittest.TestCase):
    """These tests run `lake env lean`, so they need the built library."""

    def test_theorems(self):
        output = fx.lean("tests/RegionChoice.lean")
        self.assertNotIn("sorry", output)
        audits = re.findall(r"'([\w.']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output)
        self.assertGreaterEqual(len(audits), 20)
        for name, axioms in audits:
            self.assertLessEqual({a.strip() for a in axioms.split(",") if a.strip()}, AXIOMS, name)

    def test_refutations(self):
        """The kernel proves `¬ old.Refines new` for each wrong pair, and rejects weaker evidence."""
        text, names = ["import GMIR.Choice", "open GMIR Lean"], []
        for name, (source, target, expected) in CASES.items():
            if expected:
                continue
            entry, fuel, coins = evidence(source, target)
            text += [f"def {name}_old : ChoiceProgram := {program(source).lean()}",
                     f"def {name}_new : ChoiceProgram := {program(target).lean()}",
                     f"theorem {name} : ¬ {name}_old.Refines {name}_new :=",
                     f"  ChoiceProgram.not_refines_of_refutes (z := {entry_text(entry)}) (fuel := {fuel})",
                     f"    (coins := {coins}) (by decide +kernel)",
                     f"#print axioms {name}",
                     # Too little fuel leaves source executions open. The old side refutes nothing about itself.
                     f"#guard !{name}_old.refutes {name}_new {entry_text(entry)} {fuel - 1} {coins}",
                     f"#guard !{name}_old.refutes {name}_old {entry_text(entry)} {fuel} {coins}"]
            names.append(name)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Refutations.lean"
            path.write_text("\n".join(text) + "\n")
            output = fx.lean(path)
        audits = dict(re.findall(r"'(\w+)' depends on axioms: \[([^\]]*)\]", output))
        self.assertEqual(sorted(audits), sorted(names))
        for name, axioms in audits.items():
            self.assertLessEqual({a.strip() for a in axioms.split(",")}, AXIOMS, name)

    def test_the_numbers_and_the_block_order_of_a_composition(self):
        """A composition numbers and orders the new side in another way. `relabel` and `rename` give the claim."""
        text = ["import GMIR.ChoiceMove", "open GMIR Lean"]
        for k, lines in enumerate(x for *sides, _ in CASES.values() for x in sides):
            doc = graph(lines)
            p, count = ChoiceProgram(doc), len(doc["blocks"])
            given = [n for n in p.names if "!" not in n]
            order = [0, *reversed(range(1, count))]
            aligned = ChoiceProgram(doc, dict(zip(given, reversed(range(1, 2 * len(given), 2)))), order)
            self.assertEqual(aligned.names.keys(), p.names.keys())
            entry = registers({n: (w, 1) for n, w in input_widths(lines).items()})
            self.assertEqual(behaviors(aligned, entry), behaviors(p, entry))
            pairs = [(aligned.names[n], p.names[n]) for n in p.names]
            size = max([1, *(x for y in pairs for x in y)]) + 1
            there = region_program.table(pairs, size)
            text += [f"def p{k} : ChoiceProgram := {p.lean()}", f"def q{k} : ChoiceProgram := {aligned.lean()}",
                     f"def m{k} := (q{k}.relabel {[order.index(b) for b in range(count)]} {order}).rename "
                     f"(tableMap {size} {there})",
                     f"#guard m{k}.json.compress == p{k}.json.compress",
                     f"example : renamingOK {size} {there} = true := by decide +kernel"]
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Moves.lean"
            path.write_text("\n".join(text) + "\n")
            self.assertEqual(fx.lean(path), "")

    def test_programs_and_executions_agree(self):
        """Lean prints each program and the default choice execution of every entry. Python computes both again."""
        text, want = ["import GMIR.Choice", "open GMIR Lean"], []
        for k, lines in enumerate(x for *sides, _ in CASES.values() for x in sides):
            p = program(lines)
            text.append(f"def p{k} : ChoiceProgram := {p.lean()}")
            text.append(f"#eval IO.println p{k}.json.compress")
            want.append(p.echo())
            for entry in entries(lines):
                # Empty rows exercise the default coin of ChoiceProgram.follow.
                coins = [[] for _ in p.blocks] + [[] for _, t in p.blocks if t[0] == "brcond"]
                text.append(f"#eval IO.println (p{k}.traceEnd {coins} {entry_text(entry)}).compress")
                end = execute(p, coins, registers(entry))
                want.append(list(end) if end[0] != "returns" else
                            ["returns", end[1], [None if v == POISON else v for *_, v in end[2]]])
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Choices.lean"
            path.write_text("\n".join(text) + "\n")
            got = [json.loads(s) for s in fx.lean(path).splitlines()]
        self.assertEqual(got, json.loads(json.dumps(want)))


if __name__ == "__main__":
    unittest.main()
