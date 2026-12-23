"""One MIR instruction selects one value for each register without a value (Phase 2.7, stage B; docs/phase26/choices.md).

`Reader` examines the two programs of each pair, and the rule of `region_graph.derived`. `Reference` interprets the MIR text and uses
nothing of the pipeline. `Production` runs the pairs of shared_choice_cases.py through `gmir diff` and strict replay. `Forgery` makes
the evidence of the earlier model, in which each graph instruction selected its own value, and strict replay must reject it.
"""
import itertools
import json
from pathlib import Path
import re
import subprocess
import sys
import unittest

import region_fixtures as fx
import bulk_cases
import legal_pairs
import memory_cases
import region_graph
import region_memory
import region_program
import region_replay
import shared_choice_cases
import test_flags
from shared_choice_cases import OPEN, PROVED, REFUSED, REFUTED
from test_choice_production import run_texts
from test_flags import AXIOMS, environment, replay
from test_scalar_domains import reference

VALUES = (0, 1, 2, 3, 5, 31, 32, 0x7fff, 0x8000, 0xffff, 0x3f800000, 0x7fc00000, 0x7fffffff, 0x80000000, 0xffffffff)
# The pairs that the earlier model refuted wrongly. Its proof of the others was correct, or it had none.
WRONG = ("select_false_arm_same", "select_true_arm_same", "uadde_carry_same")
EARLIER = """
import runpy, sys
sys.path.insert(0, {integration!r})
sys.argv = [{cli!r}, *sys.argv[1:]]
import region_graph, region_choice
uses = region_choice.ChoiceProgram.uses
def earlier(self, owner, reads):
    self.selected.clear()
    return uses(self, owner, reads)
region_choice.ChoiceProgram.uses = earlier
runpy.run_path({cli!r}, run_name="__main__")
"""


class NoMeaning(Exception):
    """The pin gives the operation no single meaning for these operands."""


def size(ty):
    return int(re.fullmatch(r"(?:<2 x )?(?:i|f|bf)(\d+)>?", ty)[1])


def compare(ty, predicate, a, b):
    """An ordered comparison of one value with itself or with another one. A NaN gives 0."""
    width, mantissa = {"f32": (32, 23), "f16": (16, 10), "bf16": (16, 7)}[ty]
    top = (1 << width - 1) - 1

    def number(x):
        """A key with the order of the numbers. Both zeros have the key 0."""
        return -(x & top) if x >> width - 1 else x & top
    limit = (1 << width - 1 - mantissa) - 1 << mantissa      # The bits of infinity.
    if (a & top) > limit or (b & top) > limit:
        return 0
    return int(number(a) < number(b) if predicate == "olt" else number(a) == number(b))


def apply(code, outs, sizes, args, types):
    """The results of one instruction. A vector is a tuple of its lanes, and None is poison."""
    op = re.match(r"(?:[a-z]+ )*([A-Z_0-9]+)", code)[1]
    if op in ("COPY", "G_FREEZE"):
        assert None not in args
        return args
    if op == "G_BUILD_VECTOR":
        return [tuple(args)]
    if op == "G_INSERT_VECTOR_ELT":
        vector, value, index = args
        return [tuple(value if k == index else x for k, x in enumerate(vector)) if index < len(vector) else (None,) * len(vector)]
    if any(type(a) is tuple for a in args):
        return [tuple(apply(code, outs, sizes, list(row), types)[0] for row in zip(*args, strict=True))]
    if op == "G_CONSTANT":
        return [int(code.split()[-1]) % (1 << outs[0])]
    if op == "G_FCMP":
        return [compare(types[0], re.search(r"floatpred\((\w+)\)", code)[1], *args)]
    if op in ("G_SELECT", "G_UADDE", "G_USUBE"):
        k = 0 if op == "G_SELECT" else 2
        if args[k] > 1:
            raise NoMeaning(code)
        if op == "G_SELECT":
            return [args[1] if args[0] else args[2]]
        exact = args[0] + args[1] + args[2] if op == "G_UADDE" else args[0] - args[1] - args[2]
        return [exact % (1 << outs[0]), int(not 0 <= exact < 1 << outs[0])]
    if op in ("G_UBFX", "G_SBFX") and args[1] + args[2] > sizes[0]:
        raise NoMeaning(code)
    key = op
    if op == "G_ICMP":
        key += ":" + re.search(r"intpred\((\w+)\)", code)[1]
    elif "MULFIX" in op:
        # A saturating operation has an edge in its key (`fixed_point`). The product has no fraction, or the direction is down.
        scale = int(code.rpartition(", ")[2])
        w, signed = sizes[0], op[2] == "S"
        a, b = (test_flags.signed(x, w) if signed else x for x in args)
        low, high = (-(1 << w - 1), (1 << w - 1) - 1) if signed else (0, (1 << w) - 1)
        return [min(max(a * b >> scale, low), high) % (1 << w)]
    return list(reference(key, sizes, outs, args))


def run(lines, choose):
    """The output of a body. `choose(line, operand)` gives the value of a register without a value for this operand."""
    regs, types, lacking = {}, {}, {}
    for at, line in enumerate(lines):
        target, _, code = line.partition(" = ")
        if not code or line.startswith(("bb.", "S_ENDPGM")):
            continue
        defs = re.findall(r"(%\w+):\w+\((<2 x i32>|\w+)\)", target)
        if code == "IMPLICIT_DEF":
            lacking[defs[0][0]] = types[defs[0][0]] = defs[0][1]
            continue
        names, args = re.findall(r"%\w+", code), []
        for k, n in enumerate(names):
            if n in lacking:
                value = choose(at, k) % (1 << size(lacking[n]))
                args.append((value, value) if lacking[n].startswith("<") else value)
            else:
                args.append(regs[n])
        if target.startswith("$"):
            return args[0]
        kinds = [types[n] for n in names]
        found = apply(code, [size(t) for _, t in defs], [size(t) for t in kinds], args, kinds)
        for (n, ty), value in zip(defs, found, strict=True):
            regs[n], types[n] = value, ty
    raise AssertionError("no output")


def results(lines, shared=True):
    """The results of a body for the values of VALUES. All reads of one instruction have one value, or each read has its own one."""
    reads = {(at, k) for at, line in enumerate(lines) for k, n in enumerate(re.findall(r"%\w+", line.partition(" = ")[2]))
             if any(x.startswith(n + ":") and x.endswith(" = IMPLICIT_DEF") for x in lines)}
    keys = sorted({at if shared else (at, k) for at, k in reads})
    found = set()
    for row in itertools.product(VALUES, repeat=len(keys)):
        given = dict(zip(keys, row))
        try:
            found.add(run(lines, lambda at, k: given[at if shared else (at, k)]))
        except NoMeaning:
            pass
    return found


class Reference(unittest.TestCase):
    def test_the_expected_answers(self):
        """The new side of a correct pair has results of the old side only. With two values for one register it has another one, so
        the pair tests the relation."""
        for name, (source, target, want) in shared_choice_cases.build().items():
            if want == REFUSED:
                continue
            with self.subTest(name):
                old, new = results(source), results(target)
                self.assertTrue(old and new)
                self.assertEqual(new <= old, want != REFUTED)
                self.assertEqual(name.rpartition("_")[2], "differs" if want == REFUTED else "same")
                if want != REFUTED:
                    self.assertFalse(results(target, shared=False) <= old)


class Reader(unittest.TestCase):
    @staticmethod
    def graph(lines):
        return region_replay.project(legal_pairs.text({"f": lines}), "f", "new")[2].doc

    def test_one_choice_for_one_instruction(self):
        """The program has one site for the register, and more than one of the instructions behind it reads this site."""
        cases = shared_choice_cases.build()
        for name, readers in (("select_false_arm_same", 2), ("select_arm_differs", 2), ("uadde_carry_same", 3), ("usube_carry_differs", 3),
                              ("icmp_wide_same", 1), ("usubo_same", 2), ("merge_same", 1), ("fcmp_wide_same", 1)):
            graph = self.graph(cases[name][1])
            (insts, _), = region_program.programs(dict(old=graph, new=graph))["new"].blocks
            with self.subTest(name):
                site, = [i for i in insts if i[0] == "pick"]
                using = [i for i in insts if i[0] != "pick" and re.search(rf"\('in', {site[2]}, \d+\)", str(i))]
                self.assertEqual(len(using), readers)

    def test_a_branch_reads_the_register_one_time(self):
        """G_BRCOND has one register operand, so no second read can differ from it."""
        lines = fx.number(["bb.0:", "successors: %bb.1, %bb.2", "%u:vgpr_32(i32) = IMPLICIT_DEF", "G_BRCOND %u(i32), %bb.1", "G_BR %bb.2",
                           "bb.1:", "S_ENDPGM 0", "bb.2:", "S_ENDPGM 1"])
        graph = self.graph(lines)
        self.assertEqual(sum(r.get("def") == "bb.0/0#0" for i in graph["instrs"] for r in i["reads"]), 1)
        self.assertFalse(any(e["condition"] and e["condition"]["read"].get("def") == "bb.0/0#0" for e in graph["edges"]))

    def test_a_copy_or_a_fill_of_such_a_register_is_refused(self):
        """One G_MEMCPY becomes up to ten instructions, and five of them read a pointer. No rule of the memory programs has a register
        without a value, so each form has a gap. The same form with a defined register has none."""
        pointer = "%g:vreg_64(p1) = IMPLICIT_DEF\n%u:_(p1) = COPY %g(p1)\n", "%u:_(p1) = COPY %q(p1)\n"
        integer = "%g:vreg_64(i64) = IMPLICIT_DEF\n%u:_(p1) = G_INTTOPTR %g(i64)\n", "%g:_(i64) = G_PTRTOINT %q(p1)\n%u:_(p1) = G_INTTOPTR %g(i64)\n"
        byte = "%u:vgpr_16(i8) = IMPLICIT_DEF\n", "%u = trunc i8 %x\n"
        for (lacking, defined), codes in (
                (pointer, ("copy 4 %u, %u", "copy 4 %u, %p", "copy 4 %p, %u", "inline 4 %u, %p", "move 4 %u, %u")),
                (integer, ("copy 4 %u, %u", "move 4 %p, %u")), (byte, ("fill 4 %u, %p", "fill 1 %u, %p", "set 4 %u, %p"))):
            for code in codes:
                for text, check in ((lacking, self.assertIn), (defined, self.assertNotIn)):
                    module = legal_pairs.declare(memory_cases.module({"f": bulk_cases.lines(text + code, "%x")}))
                    doc = region_replay.project(module, "f", "new")[2].doc
                    with self.subTest(text + code):
                        check("ambiguous-undefined-value", str(region_memory.gap(doc, doc, ())))

    def test_a_lost_use_has_a_gap(self):
        cases = shared_choice_cases.build()
        for name in ("inttoptr_refused", "local_to_flat_integer_refused"):
            with self.subTest(name):
                self.assertIn("ambiguous-undefined-value", str([i["effects"] for i in self.graph(cases[name][1])["instrs"]]))
        # The same instructions with a defined operand have no gap.
        lines = [x.replace("%0:vgpr_32(i32) = IMPLICIT_DEF", "%0:_(i32) = COPY $vgpr0") for x in cases["inttoptr_refused"][1]]
        self.assertFalse([i for i in self.graph(lines)["instrs"] if i["effects"]])

    def test_a_use_that_the_hook_project_loses_has_a_gap(self):
        """region_float.py writes a scalar G_BITCAST as a COPY after the hooks `lower`. Two instructions read its one value."""
        for name, source, casts in (("to_float", "i32", ["%b:_(f32) = G_BITCAST %u(i32)", "%s:_(i32) = G_BITCAST %b(f32)"]),
                                    ("from_float", "f32", ["%s:_(i32) = G_BITCAST %u(f32)"])):
            for start, check in ((f"%u:vgpr_32({source}) = IMPLICIT_DEF", self.assertIn), (f"%u:_({source}) = COPY $vgpr0", self.assertNotIn)):
                lines = fx.number(["bb.0:", start, *casts, "%k:_(i32) = G_CONSTANT i32 1", "%m:_(i32) = G_ADD %s, %k",
                                   "%r:_(i32) = G_SUB %m, %s", "$vgpr0 = COPY %r(i32)", "S_ENDPGM 0, implicit $vgpr0"])
                with self.subTest(name, start=start):
                    check("ambiguous-undefined-value", str([i["effects"] for i in self.graph(lines)["instrs"]]))

    def test_each_instruction_belongs_to_one_mir_instruction(self):
        """A family that breaks the rule of the names gets no graph."""
        graph = self.graph(shared_choice_cases.build()["select_arm_differs"][1])
        keys = {i["id"].partition(":")[0]: "G_X" for i in graph["instrs"]}
        self.assertIs(region_graph.derived(graph, keys), graph)
        block, = graph["blocks"]
        parts = [n for n in block["instrs"] if ":" in n]
        self.assertTrue(parts)
        apart = [*(n for n in block["instrs"] if n not in parts), *parts]
        for wrong, table in ((dict(graph, blocks=[dict(block, instrs=apart)]), keys), (dict(graph, blocks=[dict(block, id="bb.7")]), keys),
                             (graph, {k: v for k, v in keys.items() if k != parts[0].partition(":")[0]})):
            with self.assertRaises(region_graph.Unsupported):
                region_graph.derived(wrong, table)


@fx.real_library_check
class Production(legal_pairs.Verified, test_flags.Pairs, unittest.TestCase):
    CASES = shared_choice_cases
    SHARDS = 4

    def test_verdicts_and_strict_replay(self):
        self.assertEqual(set(self.rows), set(self.cases))
        for name, (_, _, want) in self.cases.items():
            with self.subTest(name):
                row, again = self.rows[name], self.replays[name]
                function = row.get("function") or {}
                self.assertEqual((again["status"], again["claim"]["status"]), ("ACCEPTED", row["status"]))
                if want in (OPEN, REFUSED):
                    self.assertNotIn(row["status"], (PROVED, REFUTED))
                    self.assertNotIn(function.get("status"), (PROVED, REFUTED))
                    self.assertFalse(again.get("function"))
                else:
                    self.assertEqual((row["status"], row["scope"]), (want, "Function"), row)
                    self.assertEqual((function["status"], again["function"]["status"]), (want, want))
                    self.assertEqual(function["axioms"], AXIOMS)

    def test_the_verdicts_agree_with_langref(self):
        """A refutation has a target result that no source has. Batch B calls this test with its own rows."""
        for name in self.rows:
            source, target, want = self.cases[name]
            if want == REFUTED:
                with self.subTest(name):
                    self.assertFalse(self.rows[name]["function"]["inputs"])
                    self.assertFalse(results(target) <= results(source))


@fx.real_library_check
class Forgery(unittest.TestCase):
    """The earlier model gave each graph instruction its own value. Its counterexamples pass the kernel, about another program."""

    @classmethod
    def setUpClass(cls):
        cls.enterClassContext(test_flags.slot())
        cls.root = Path(cls.enterClassContext(test_flags.tempfile.TemporaryDirectory()))
        cls.cases = {n: x for n, x in shared_choice_cases.build().items() if n in WRONG}
        cls.texts = [legal_pairs.text({n: x[k] for n, x in cls.cases.items()}) for k in (0, 1)]

    def test_the_counterexample_of_the_earlier_model_is_rejected(self):
        driver = self.root / "earlier.py"
        driver.write_text(EARLIER.format(integration=str(fx.ROOT / "integration"), cli=str(fx.ROOT / "integration/cli.py")))
        for name, (source, target, _) in self.cases.items():
            with self.subTest(name):
                here = self.root / name
                here.mkdir()
                for which, side in (("before", source), ("after", target)):
                    (here / f"{which}.mir").write_text(legal_pairs.text({name: side}))
                made = subprocess.run([sys.executable, "-E", "-s", "-S", str(driver), "diff", str(here / "before.mir"), str(here / "after.mir"),
                                       "--forward", "--output", str(here / "out")], capture_output=True, text=True, cwd=fx.ROOT, env=environment({}))
                self.assertEqual(made.returncode, 0, made.stderr)
                row = json.loads((here / "out/report.json").read_text())["functions"][name]
                self.assertEqual((row["status"], row["function"]["status"]), (REFUTED, REFUTED), row)
                code, _, said = replay(here / "out")
                self.assertNotEqual(code, 0)
                self.assertIn("REPLAY_REJECTED", said)
                # The checker is the same. Lean gets the program with one shared value and rejects the counterexample.
                self.assertNotIn("checkerDeps", said)
                self.assertRegex(said, r"\berror: ")

    def test_the_present_model_has_no_verdict(self):
        rows, _ = run_texts(self.root / "now", self.texts)
        self.assertEqual({n for n, r in rows.items() if r["status"] in (PROVED, REFUTED)}, set())
        self.assertEqual(set(rows), set(WRONG))


if __name__ == "__main__":
    unittest.main()
