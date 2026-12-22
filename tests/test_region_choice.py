"""Nondeterministic values (C01): import, execution, sharing and the Lean model.

`Import` and `Execution` use Python only. `Lean` runs the kernel: it checks
tests/RegionChoice.lean and compares the Lean programs with the Python ones.
"""
import itertools
import json
import os
from pathlib import Path
import random
import re
import subprocess
import tempfile
import unittest

import region_fixtures as fx
import choice_cases
import region_choice
import region_graph
import region_program
from region_choice import ChoiceProgram, Exhausted, Unsupported, behaviors, execute, refines, sharing
from mir import Invalid
from region_core.canon import RegionError
from region_core.exec import POISON
from region_program import location

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CASES = choice_cases.build()


def graph(lines, side="old"):
    return region_graph.graph_of(fx.module({"f": lines}), "f", side).doc


def program(lines):
    return ChoiceProgram(graph(lines))


def entries(lines):
    """Every entry state of the physical inputs. None is poison."""
    inputs = sorted({(m[2], int(m[1])) for s in lines if (m := re.search(r"\(i(\d+)\) = COPY (\$\w+)", s))})
    for values in itertools.product(*([None, *range(1 << w)] for _, w in inputs)):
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
    inputs = {n: w for lines in (source, target) for e in entries(lines) for n, (w, _) in e.items()}
    for values in itertools.product(*([None, *range(1 << w)] for w in inputs.values())):
        yield {n: (w, v) for (n, w), v in zip(inputs.items(), values)}


def evidence(source, target):
    """(entry, fuel, coins) of the first entry state that refutes the pair, or None."""
    a, b = program(source), program(target)
    for entry in shared_entries(source, target):
        found = region_choice.refutation(a, b, registers(entry))
        if found:
            return entry, *found
    return None


def entry_text(entry):
    values = ", ".join(f"({w}, {location(n)}, {v})" for n, (w, v) in entry.items() if v is not None)
    return f"(entryRegs [{values}])"


class Import(unittest.TestCase):
    def sites(self, code, *outputs, **options):
        lines = choice_cases.block(code, *(outputs or [("%r", 32)]), **options)
        return [i for i in program(lines).blocks[0][0] if region_choice.is_site(i)]

    def test_the_required_forms_at_real_widths(self):
        entry = ("%x:_(i32) = COPY $vgpr0", "%s:sgpr(i16) = COPY $sgpr0_lo16")
        for code, kinds in (
                ("%r:_(i32) = G_IMPLICIT_DEF", [("pick", 32)]), ("%r:sgpr(i32) = IMPLICIT_DEF", [("pick", 32)]),
                ("%r:vgpr(i32) = G_FREEZE %x", [("freeze", 32)]), ("%r:_(i32) = G_FREEZE %x(i32)", [("freeze", 32)]),
                ("%r:_(i32) = G_ANYEXT %s(i16)", [("anyext", 16, 32)]),
                ("%u:sreg_32(i32) = IMPLICIT_DEF\n%r:_(i32) = G_ADD %x, undef %u", [("pick", 32)]),
                ("%u:sreg_32(i32) = IMPLICIT_DEF\n%r:_(i32) = nuw nsw G_ADD %x, undef %u", [("pick", 32)]),
                ("%r:_(i32) = G_SEXT_INREG undef %r2:sreg_32(i32), 8", [("pick", 32)]),
                ("%r:_(i32) = G_FREEZE undef %r2:sreg_32(i32)", [("pick", 32), ("freeze", 32)])):
            with self.subTest(code=code):
                got = self.sites(code, entry=entry)
                self.assertEqual([s[:len(k)] for s, k in zip(got, kinds, strict=True)], kinds)

    def test_copies_of_undefined_values_follow_the_pinned_pass(self):
        """ProcessImplicitDefs.cpp changes a COPY or a PHI only if each operand is undef."""
        use = choice_cases.EACH_USE
        copied = choice_cases.block(use + "%a:_(i2) = COPY %u(i2)\n%r:_(i2) = G_FREEZE %a", ("%r", 2))
        both_arms = choice_cases.fx.number(
            choice_cases.MERGE.format(undefined=use).replace("%x(i2), %bb.2", "%u(i2), %bb.2").splitlines())
        for lines in (copied, both_arms):
            program(lines).require_supported()
        # The first PHI has a value on one path. The second PHI reads itself.
        carried = "%p:_(i2) = G_PHI %u(i2), %bb.0, %p(i2), %bb.1\n%f:_(i2) = G_FREEZE %p\n"
        for lines in (choice_cases.merge(use), choice_cases.loop(use, carried)):
            with self.assertRaisesRegex(Unsupported, "^implicit-def-copy: "):
                program(lines).require_supported()

    def test_implicit_def_has_a_site_at_each_use(self):
        head = "%u:sreg_32(i32) = IMPLICIT_DEF\n"
        entry = ("%x:_(i32) = COPY $vgpr0",)
        twice = "%a:_(i32) = G_FREEZE %u\n%r:_(i32) = G_ADD %u, %u"
        self.assertEqual([s[0] for s in self.sites(head + twice, entry=entry)], ["pick", "freeze", "pick"])
        self.assertEqual([s[0] for s in self.sites(head + "%r:_(i32) = COPY %u(i32)", entry=entry)], ["pick"])
        self.assertEqual(self.sites(head + "%r:_(i32) = COPY %x(i32)", entry=entry), [])
        # COPY and PHI are not uses. A flag records the arm that the execution took.
        p = program(choice_cases.merge(choice_cases.EACH_USE))
        self.assertEqual([[i[0] for i in insts if region_choice.is_site(i)] for insts, _ in p.blocks],
                         [[], [], [], ["use", "use"]])
        (value, flag), (other, clear) = p.blocks[1][1][2], p.blocks[2][1][2]
        self.assertEqual((value[:2], flag[:2]), (other[:2], clear[:2]))
        self.assertEqual((flag[2], clear[2]), (("lit", 1, "1"), ("lit", 1, "0")))

    def test_undef_operands_keep_position_type_and_identity(self):
        head = "%u:sreg_32(i32) = IMPLICIT_DEF\n%q:sreg_32(i32) = IMPLICIT_DEF\n"
        entry = ("%x:_(i32) = COPY $vgpr0",)
        for operands, extra in (("undef %u, %x", "undef:0:i32:0"), ("%x, undef %u", "undef:1:i32:1"),
                                ("undef %u, undef %u", "undef:0:i32:0 undef:1:i32:0"),
                                ("%u, undef %u", "undef:1:i32:0"), ("undef %u, %u", "undef:0:i32:1"),
                                ("undef %u, undef %q", "undef:0:i32:0 undef:1:i32:1")):
            lines = choice_cases.block(head + "%r:_(i32) = G_SUB " + operands, ("%r", 32), entry=entry)
            doc = graph(lines)
            self.assertIn("G_SUB " + extra, [i["opKey"] for i in doc["instrs"]])
            inst = ChoiceProgram(doc).blocks[0][0][-1]
            args = [a[1] for a in inst[2][3]]
            self.assertEqual(args[0] == args[1], not {"%x", "%q"} & set(re.findall(r"%\w+", operands)))
            if "%x" in operands:
                self.assertEqual(args[operands.split(", ").index("%x")], 0)

    def test_undef_operands_of_control(self):
        """F26-023: a PHI, a branch and a return read an undef use as a use of an IMPLICIT_DEF register."""
        text = """bb.0:
successors: %bb.1, %bb.2
%x:_(i32) = COPY $vgpr0
%u:sreg_32(i32) = IMPLICIT_DEF
%c:sreg_32(i1) = IMPLICIT_DEF
%k:_(i1) = G_CONSTANT i1 true
G_BRCOND {condition}(i1), %bb.2
G_BR %bb.1
bb.1:
successors: %bb.2
G_BR %bb.2
bb.2:
%p:_(i32) = G_PHI {arm}, %bb.0, %x(i32), %bb.1
S_ENDPGM 0, implicit {output}"""

        def read(**change):
            lines = fx.number(text.format(**dict(dict(condition="%k", arm="%x(i32)", output="%p(i32)"), **change)).splitlines())
            doc = graph(lines)
            self.assertEqual(doc, graph(lines))
            return doc, [[i[0] for i in insts if region_choice.is_site(i)] for insts, _ in ChoiceProgram(doc).blocks]
        for change, sites in ((dict(condition="undef %c"), [["pick"], [], []]),
                              (dict(arm="undef %u(i32)"), [[], [], ["use"]]),
                              (dict(arm="undef %u:sreg_32(i32)"), [[], [], ["use"]]),
                              (dict(output="undef %u(i32)"), [[], [], ["pick"]]),
                              (dict(output="undef %u(i32), implicit %p(i32), implicit undef %u(i32)"), [[], [], ["pick"]])):
            with self.subTest(**change):
                doc, found = read(**change)
                self.assertEqual(found, sites)
                self.assertEqual(found, read(**{k: v.replace("undef ", "") for k, v in change.items()})[1])
                self.assertEqual(sharing(doc), [(sharing(doc)[0][0], "a branch condition")] if "condition" in change else [])
                # Production still gives no program for a value without a rule.
                with self.assertRaisesRegex(Unsupported, "nondeterministic-value|unmodeled-effect"):
                    region_program.Program(doc)
        for change in (dict(output="undef $vgpr5"), dict(output="%u(i32), implicit undef %u(i32)"),
                       dict(arm="undef %u(i16)")):
            with self.subTest(**change), self.assertRaises((Unsupported, region_graph.Unsupported, Invalid)):
                read(**change)

    def test_undef_use_of_a_register_with_a_value_on_some_paths(self):
        """The ordinary use has the value of its path, so one value for both uses is not certain."""
        lines = [s.replace("G_SUB %4, %2", "G_SUB %4, undef %4") for s in choice_cases.merge(choice_cases.EACH_USE)]
        self.assertIn("undef", " ".join(lines))
        with self.assertRaisesRegex(Unsupported, "without a value on some paths"):
            program(lines)

    def test_a_program_without_sites_is_the_old_projection(self):
        compared = 0
        for name, sides in fx.pairs().items():
            for lines in sides:
                try:
                    want = region_program.Program(graph(lines)).blocks
                except Unsupported:
                    with self.assertRaises(Unsupported, msg=name):
                        program(lines)
                    continue
                self.assertEqual(program(lines).blocks, want, name)
                compared += 1
        self.assertGreater(compared, 30)
        for source, target, _ in CASES.values():
            for lines in (source, target):
                doc = graph(lines)
                if any(i["effects"] and i["effects"]["unknowns"] for i in doc["instrs"]):
                    # The production projection still gives no program and no verdict.
                    with self.assertRaisesRegex(Unsupported, "nondeterministic-value|unmodeled-effect"):
                        region_program.Program(doc)
                else:
                    self.assertEqual(ChoiceProgram(doc).blocks, region_program.Program(doc).blocks)

    def test_other_gaps_stay_gaps(self):
        entry = ("%x:_(i32) = COPY $vgpr0", "%y:_(i16) = COPY $vgpr1_lo16")
        for code in ("%r:_(i32) = G_FREEZE %y", "%r:_(i32) = G_ANYEXT %x(i32)", "%r:sgpr_32 = IMPLICIT_DEF",
                     "%q:_(<2 x i16>) = G_IMPLICIT_DEF\n%r:_(i32) = G_PTRTOINT %q(<2 x i16>)",
                     "%q:_(<2 x f16>) = G_IMPLICIT_DEF\n%r:_(i32) = COPY %x(i32)",
                     "%r:_(i32) = G_FADD undef %x, %x", "%r:_(i32) = G_FREEZE %x, implicit $exec",
                     "%r:_(i32) = exact G_ADD %x, undef %x", "%r:_(i32) = G_ADD %x, undef $vgpr5"):
            with self.subTest(code=code), self.assertRaises((Unsupported, region_graph.Unsupported)):
                program(choice_cases.block(code, ("%r", 32), entry=entry))
        # A scalar floating-point register holds the bits of its width (M02, docs/phase26/bit-composition.md), so
        # its undefined value is a choice of these bits.
        program(choice_cases.block("%q:_(f32) = G_IMPLICIT_DEF\n%r:_(i32) = COPY %x(i32)", ("%r", 32), entry=entry))
        for code in ("%r:_(i32) = G_SEXT_INREG undef %x, 32", "%r:_(i32) = G_SEXT_INREG undef %x, undef %x",
                     "%r:_(i32) = G_ZEXT undef %x"):
            with self.subTest(code=code), self.assertRaises(Invalid):
                program(choice_cases.block(code, ("%r", 32), entry=entry))

    def test_a_plan_names_each_result_slot(self):
        # The keys of a plan come from the certificate. An empty slot is not slot 0.
        def planned(key, count):
            expr = ["op", key, 8, [["in", k, 8] for k in range(count)]]
            step = dict(plans=[dict(expr=expr, mask=0)], coins=[], ins=[], oldConst=[], newConst=[], outs=[])
            return region_choice.lean_planned_step("0_0", step, [("pick", 8, 3)], [], "case")[0]
        operations = [op for op in region_choice.families.OPERATIONS.values() if op.outs]
        self.assertEqual(len(operations), 13)
        for op in operations:
            slots = len(op.lean) if type(op.lean) is tuple else region_choice.PARTS
            texts = [planned(f"{op.name}#{slot}", op.operands)[0] for slot in range(slots)]
            self.assertEqual(len(set(texts)), slots)
            for slot in ("", "#", "#00", "#01", "#+0", "#-1", "# 0", "#0 ", "#0#", "##0", "#0#0", "#x", f"#{slots}"):
                with self.subTest(key=op.name + slot), self.assertRaises(RegionError):
                    planned(op.name + slot, op.operands)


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
        checked, rng = 0, random.Random(25)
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
                    inputs = {n: (32, v if v is None else v | rng.randrange(1 << 32) >> w << w) for n, (w, v) in entry.items()}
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
                    ends = {end for _, end in region_choice.paths(p, registers(entry))}
                    self.assertEqual(ends, behaviors(p, registers(entry)))

    def test_output_by_output_matching_is_not_enough(self):
        """C16: each output alone has the same set of values, and the pair does not refine."""
        source, target, _ = CASES["c16_joint"]
        s, t = (behaviors(program(x), {}) for x in (source, target))
        for k in (0, 1):
            self.assertEqual({r[2][k] for r in s}, {r[2][k] for r in t})
        self.assertFalse(refines(s, t))

    def test_a_loop_makes_a_new_choice_each_time(self):
        source, target, _ = CASES["c06_hoisted"]
        self.assertEqual({v for r in plain(behaviors(program(source), {})) for v in r[1]}, {0, 1, 2, 3})
        self.assertEqual({v for r in plain(behaviors(program(target), {})) for v in r[1]}, {0})

    def test_implicit_def_gives_each_use_a_value(self):
        text = "%u:sreg_32(i1) = {}\n%a:_(i1) = G_FREEZE %u\n%b:_(i1) = G_FREEZE %u\n%r:_(i1) = G_XOR %a, %b"
        for op, values in (("IMPLICIT_DEF", {0, 1}), ("G_IMPLICIT_DEF", {0})):
            found = plain(behaviors(program(choice_cases.block(text.format(op), ("%r", 1))), {}))
            self.assertEqual({v for r in found for v in r[1]}, values, op)

    def test_a_loop_without_instructions_reaches_the_limit(self):
        spin = program(fx.number(["bb.0:", "successors: %bb.1", "G_BR %bb.1", "bb.1:", "successors: %bb.1",
                                  "G_BR %bb.1"]))
        self.assertEqual(behaviors(spin, {}), {("diverges",)})
        with self.assertRaises(Exhausted):
            list(region_choice.paths(spin, {}, limit=100))

    def test_divergence_and_undefined_behavior(self):
        spin = fx.number("""bb.0:
successors: %bb.1
%u:_(i1) = G_IMPLICIT_DEF
G_BR %bb.1
bb.1:
successors: %bb.2, %bb.1
%c:_(i1) = G_FREEZE %u
G_BRCOND %c(i1), %bb.2
G_BR %bb.1
bb.2:
S_ENDPGM 0""".splitlines())
        self.assertEqual(behaviors(program(spin), {}), {("returns", "S_ENDPGM:0", ()), ("diverges",)})
        divide = choice_cases.block("%u:vgpr_32(i2) = IMPLICIT_DEF\n%r:_(i2) = G_UDIV %x, undef %u", ("%x", 2))
        found = behaviors(program(divide), {(2, location("$vgpr0")): 1})
        self.assertIn(("undefined",), found)
        self.assertEqual(len(found), 2)
        with self.assertRaises(Exhausted):
            behaviors(program(choice_cases.block("%r:_(i32) = G_IMPLICIT_DEF", ("%r", 32))), {}, limit=1000)

    def test_one_execution_is_one_of_the_behaviors(self):
        rng = random.Random(3)
        for name, (source, target, _) in CASES.items():
            for lines in (source, target):
                p = program(lines)
                for entry in entries(lines):
                    everything = behaviors(p, registers(entry))
                    for _ in range(5):
                        coins = [[rng.randrange(8) for _ in range(12)] for _ in range(6)]
                        self.assertIn(execute(p, coins, registers(entry)), everything, name)


class Sharing(unittest.TestCase):
    """The two readings of G_IMPLICIT_DEF: one value for each definition, or one for each use."""

    def test_ambiguous_pairs_get_no_verdict(self):
        """Only the listed pairs depend on the reading. The program object rejects them before a verdict."""
        found = set()
        for name, (source, target, _) in CASES.items():
            for lines in (source, target):
                p = program(lines)
                if p.ambiguous:
                    found.add(name)
                    with self.assertRaisesRegex(Unsupported, "ambiguous-undefined-value"):
                        p.require_unambiguous()
                else:
                    p.require_unambiguous()
        self.assertEqual(sorted(found), sorted(choice_cases.AMBIGUOUS))

    def test_ambiguous_definitions(self):
        r = ("%r", 2)
        u = "%u:_(i2) = G_IMPLICIT_DEF\n"
        for code, outputs, reason in (
                (u + "%r:_(i2) = G_XOR %u, %x", [r], None),
                (u + "%f:_(i2) = G_FREEZE %u\n%r:_(i2) = G_XOR %f, %f", [r], None),
                (u + "%r:_(i2) = G_XOR %u, %u", [r], "several uses"),
                (u + "%a:_(i2) = COPY %u(i2)\n%r:_(i2) = G_XOR %a, %a", [r], "several uses"),
                (u + "%r:_(i2) = G_AND %u, %x", [r, ("%u", 2)], "several uses"),
                ("%a:_(i2) = G_XOR %x, undef %x\n%r:_(i2) = G_XOR %a, %a", [r], "several uses"),
                # The two results of one instruction are two uses of its undefined operand.
                (u + "%r:_(i2), %c:_(i1) = G_UADDO %u, %x", [r], None),
                (u + "%s:_(i2), %c:_(i1) = G_UADDO %u, %x", [("%c", 1)], None),
                (u + "%r:_(i2), %c:_(i1) = G_UADDO %u, %x", [r, ("%c", 1)], "several uses"),
                (u + "%s:_(i2), %c:_(i1) = G_UADDO %u, %x\n%r:_(i2) = G_ZEXT %c(i1)", [r, ("%c", 1)], "several uses"),
                ("%r:_(i2), %q:_(i2) = G_UDIVREM undef %x, %x", [r, ("%q", 2)], "several uses"),
                (u, [("%u", 2)], None)):
            with self.subTest(code=code):
                found = sharing(graph(choice_cases.block(code, *outputs)))
                self.assertEqual([why for _, why in found], [reason] if reason else [])

    def test_implicit_def_is_not_ambiguous(self):
        u, r = choice_cases.EACH_USE, ("%r", 2)
        for code, outputs, reason in (
                (u + "%r:_(i2) = G_XOR %u, %u", [r], None),
                (u + "%a:_(i2) = COPY %u(i2)", [("%a", 2), ("%u", 2)], None),
                (u + "%a:_(i2) = G_FREEZE %u\n%r:_(i2) = G_XOR %a, %a", [r], None),
                # The result of an operation is one value in the model.
                (u + "%a:_(i2) = G_XOR %x, %u\n%r:_(i2) = G_XOR %a, %a", [r], "several uses")):
            with self.subTest(code=code):
                found = sharing(graph(choice_cases.block(code, *outputs)))
                self.assertEqual([why for _, why in found], [reason] if reason else [])
        lines = [s.replace("G_CONSTANT i1 true", "IMPLICIT_DEF") for s in choice_cases.branch("true", True)]
        self.assertEqual([w for _, w in sharing(graph(lines))], ["a branch condition"])

    def test_control_flow(self):
        define = "%f:_(i2) = G_IMPLICIT_DEF\n"
        self.assertEqual([w for _, w in sharing(graph(choice_cases.loop(before=define)))],
                         ["a use that a loop repeats"])
        self.assertEqual([w for _, w in sharing(graph(choice_cases.loop(inside=define)))], ["several uses"])
        self.assertEqual(sharing(graph(choice_cases.loop(inside=choice_cases.FREEZE))), [])
        lines = [s.replace("G_CONSTANT i1 true", "G_IMPLICIT_DEF") for s in choice_cases.branch("true", True)]
        self.assertEqual([w for _, w in sharing(graph(lines))], ["a branch condition"])

    def test_a_use_that_runs_once_for_each_definition(self):
        """F26-024: only a loop that has the use and not the definition repeats the use."""
        text = """bb.0:
successors: %bb.1
%x:_(i2) = COPY $vgpr0
%c:_(i1) = COPY $vgpr1
{entry}G_BR %bb.1
bb.1:
successors: %bb.2
{before}G_BR %bb.2
bb.2:
successors: %bb.3
{head}G_BR %bb.3
bb.3:
successors: %bb.4, %bb.2
{latch}G_BRCOND %c(i1), %bb.4
G_BR %bb.2
bb.4:
{after}S_ENDPGM 0, implicit %r(i2)"""
        define, use = "%u:_(i2) = G_IMPLICIT_DEF\n", "%r:_(i2) = G_XOR %u, %x\n"
        for at, to, repeated in (("entry", "before", False), ("entry", "after", False), ("before", "after", False),
                                 ("head", "latch", False), ("head", "after", False), ("latch", "after", False),
                                 ("entry", "head", True), ("entry", "latch", True), ("before", "latch", True)):
            with self.subTest(define=at, use=to):
                parts = dict(dict.fromkeys(("entry", "before", "head", "latch", "after"), ""), **{at: define, to: use})
                found = sharing(graph(fx.number(text.format(**parts).splitlines())))
                self.assertEqual([w for _, w in found], ["a use that a loop repeats"] if repeated else [])


class Lean(unittest.TestCase):
    """These tests run `lake env lean`, so they need the built library."""

    def lean(self, path):
        run = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True, text=True,
                             env=dict(os.environ, LEAN_NUM_THREADS=os.environ.get("LEAN_NUM_THREADS", "4")))
        if run.returncode:
            self.fail(f"lean exited with {run.returncode}\n{run.stdout[:6000]}\n{run.stderr[:2000]}")
        return run.stdout

    def test_theorems(self):
        output = self.lean("tests/RegionChoice.lean")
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
            output = self.lean(path)
        audits = dict(re.findall(r"'(\w+)' depends on axioms: \[([^\]]*)\]", output))
        self.assertEqual(sorted(audits), sorted(names))
        for name, axioms in audits.items():
            self.assertLessEqual({a.strip() for a in axioms.split(",")}, AXIOMS, name)

    def test_the_numbers_and_the_block_order_of_a_composition(self):
        """A composition numbers and orders the new side in another way. `relabel` and `rename` give the claim."""
        rng, text = random.Random(9), ["import GMIR.ChoiceMove", "open GMIR Lean"]
        for k, lines in enumerate(x for *sides, _ in CASES.values() for x in sides):
            doc = graph(lines)
            p, count = ChoiceProgram(doc), len(doc["blocks"])
            given = [n for n in p.names if "!" not in n]
            order = [0, *rng.sample(range(1, count), count - 1)]
            aligned = ChoiceProgram(doc, dict(zip(given, rng.sample(range(2 * len(given)), len(given)))), order)
            self.assertEqual(aligned.names.keys(), p.names.keys())
            entry = registers({n: (w, 1) for n, (w, _) in next(entries(lines), {}).items()})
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
            self.assertEqual(self.lean(path), "")

    def test_programs_and_executions_agree(self):
        """Lean prints each program and the end of sampled executions. Python computes both again."""
        rng, text, want = random.Random(5), ["import GMIR.Choice", "open GMIR Lean"], []
        for k, lines in enumerate(x for *sides, _ in CASES.values() for x in sides):
            p = program(lines)
            text.append(f"def p{k} : ChoiceProgram := {p.lean()}")
            text.append(f"#eval IO.println p{k}.json.compress")
            want.append(p.echo())
            rows = list(entries(lines))
            for entry in rng.sample(rows, min(3, len(rows))):
                coins = [[rng.randrange(8) for _ in range(12)] for _ in range(6)]
                text.append(f"#eval IO.println (p{k}.traceEnd {coins} {entry_text(entry)}).compress")
                end = execute(p, coins, registers(entry))
                want.append(list(end) if end[0] != "returns" else
                            ["returns", end[1], [None if v == POISON else v for *_, v in end[2]]])
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Choices.lean"
            path.write_text("\n".join(text) + "\n")
            got = [json.loads(s) for s in self.lean(path).splitlines()]
        self.assertEqual(got, json.loads(json.dumps(want)))


if __name__ == "__main__":
    unittest.main()
