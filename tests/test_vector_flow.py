"""Vectors in the complete pipeline: acceptance cases 27C17 to 27C20.

`run` interprets MIR text with blocks, vectors and unspecified values from the rules of LangRef. It uses nothing of the
pipeline. `Expectations` compares it with the expectations of vector_flow_cases.py. `Scalar` checks that a lane has the
rule of the scalar operation. `Production` runs the pairs through `gmir diff` and strict replay. `Passes` runs the AMDGPU
legalizer and the pre-legalizer combiner on tests/codegen/vectors.mir with `gmir pass`. It needs `llc`: set GMIR_LLC or
put it on PATH.
"""
from concurrent.futures import ThreadPoolExecutor
import fnmatch
import hashlib
import itertools
import json
import os
from pathlib import Path
import random
import re
import shutil
import tempfile
import unittest
from unittest import mock

import region_fixtures as fx
import region_graph
import region_semantics
import region_vector_ops
import test_vector
import test_vector_ops
import vector_cases
import vector_flow_cases
import vector_ops_cases
from flag_cases import PROVED, REFUTED
from test_region_report import environment, replay
from test_regions import gmir
from test_vector import entry_types, flat, function_of, graph, lanes_of
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

LLC = os.environ.get("GMIR_LLC") or shutil.which("llc")
INPUT = fx.ROOT / "tests/codegen/vectors.mir"
TRAP = test_vector_ops.TRAP


def run(lines, inputs, coins=()):
    """Execute one function. `coins` has the unspecified values, in the order of their use."""
    blocks, here, coins = {}, "bb.0", iter(coins)
    for s in (x.strip() for x in lines):
        if re.fullmatch(r"bb\.\d+:", s):
            here = s[:-1]
        elif s and not s.startswith(("successors", "liveins")):
            blocks.setdefault(here, []).append(s)
    regs, types, came, here = dict(inputs), {}, None, "bb.0"
    for _ in range(100):
        jump, phis = None, {}
        for s in blocks[here]:
            if "G_PHI" not in s:  # All PHIs of a block read the values from before it.
                regs.update(phis)
                phis = {}
            if s.startswith(("S_ENDPGM", "SI_RETURN")):
                # The position is the name of an output: the two sides can number a virtual register differently.
                return dict(enumerate(regs[x] for x in re.findall(r"implicit ([$%]\w+)", s)))
            if s.startswith("G_BR"):
                if s.startswith("G_BRCOND"):
                    condition = regs[re.search(r"%\d+", s)[0]]
                    if condition is None:
                        return TRAP
                    if not condition:
                        continue
                jump = re.search(r"%(bb\.\d+)", s)[1]
                break
            left, _, code = s.partition(" = ")
            names = re.findall(r"%\d+|\$\w+", code)
            *flags, op = re.match(r"(?:[a-z]+ )*(?:G_[A-Z_]+|COPY)", code)[0].split()
            if left[0] == "$":
                regs[left] = regs[names[0]]
                continue
            places, to = zip(*re.findall(r"(%\d+):\w+\(([^)]*)\)", left))
            types.update(zip(places, to))
            n, w = lanes_of(to[0])
            if op == "G_PHI":
                phis[places[0]] = regs[next(v for v, b in re.findall(r"(%\d+)(?:\([^)]*\))?, %(bb\.\d+)", code) if b == came)]
                continue
            args = [regs[x] for x in names]
            if op == "COPY":
                found = args
            elif op == "G_CONSTANT":
                found = [int(code.split()[-1]) % (1 << w)]
            elif op == "G_FREEZE":
                rows = [next(coins) if x is None else x for x in flat(args[0])]
                found = [rows if n else rows[0]]
            elif "_VECTOR" in op:
                numbers = [int(x) for x in re.findall(r", (-?\d+)(?=,|$)", code)]
                found = [test_vector.vector_op(op, to[0], args, numbers, test_vector.split_mask(code))]
            else:
                key = op + ":" + re.search(r"intpred\((\w+)\)", code)[1] if op == "G_ICMP" else op
                found = test_vector_ops.operation(key, flags, to, args, [types[x] for x in names])
            if TRAP in found:
                return TRAP
            regs.update(zip(places, found, strict=True))
        came, here = here, jump
    raise AssertionError("the reference needs a terminating program")


def behaviors(lines, inputs):
    """The results for all unspecified values. A function of vector_flow_cases.py has two of them at most, with 2 bits."""
    if not any("G_FREEZE" in s for s in lines):
        return [run(lines, inputs)]
    return [run(lines, inputs, coins) for coins in itertools.product(range(4), repeat=2)]


def allowed(source, target, inputs):
    """Each result of the target is a result that the source allows, for all lanes together."""
    sources = behaviors(source, inputs)
    return all(any(test_vector.allowed(s, t) for s in sources) for t in behaviors(target, inputs))


def points(types, count=300):
    rng = random.Random(17)

    def number(w):
        if rng.random() < .1:
            return None
        return rng.choice((0, 1, 3, 4, 5, 63, 64, 255, 256, 65536, (1 << w) - 1)) % (1 << w) if rng.random() < .5 else rng.getrandbits(w)
    for _ in range(count):
        yield {name: number(w) if n is None else [number(w) for _ in range(n)]
               for name, (n, w) in ((name, lanes_of(t)) for name, t in types.items())}


class Expectations(unittest.TestCase):
    def test_each_expectation_agrees_with_langref(self):
        for name, (source, target, expected) in vector_flow_cases.build().items():
            bad = [p for p in points(entry_types(source, target)) if not allowed(source, target, p)]
            with self.subTest(name):
                self.assertEqual(bool(bad), expected == REFUTED, bad[:2])

    def test_a_split_choice_is_right_for_each_lane_alone(self):
        """27C17: the mutant breaks only the correlation of the lanes. The input is poison, so the choice is free."""
        source, target, _ = vector_flow_cases.build()["choice_split"]
        given = {r: None if lanes_of(t)[0] is None else [None] * lanes_of(t)[0] for r, t in entry_types(source, target).items()}
        for bound in (0, 9):  # Each arm.
            old, new = ([[*r.values()][0] for r in behaviors(x, given | {"$vgpr2": bound})] for x in (source, target))
            for k in (0, 1):
                self.assertEqual({r[k] for r in old}, {r[k] for r in new})
            self.assertGreater({tuple(r) for r in new}, {tuple(r) for r in old})


class Scalar(unittest.TestCase):
    """27C20: a lane has the scalar rule, so there is no second rule to change."""

    def test_each_lane_instruction_is_the_scalar_instruction(self):
        seen = set()
        for types, code, to in test_vector_ops.lane_forms():
            if lanes_of(to)[0] != 3 or any(lanes_of(t)[0] is None for t in types):
                continue
            wide, narrow = (self.instructions([self.element(t, k) for t in types], code, self.element(to, k)) for k in (True, False))
            with self.subTest(code=code, types=types):
                self.assertEqual(len(narrow), 1)
                self.assertEqual(wide, narrow * 3)
            seen.add(re.search(r"G_[A-Z_]+", code)[0])
        self.assertGreater(len(seen), 40)

    @staticmethod
    def element(ty, keep):
        return ty if keep else f"i{lanes_of(ty)[1]}"

    @staticmethod
    def instructions(types, code, to):
        """The key, the flags and the types of each instruction of the operation. The opcode is the only owner of the meaning."""
        return [(i["opKey"], i["flags"], i["defs"], [r["type"] for r in i["reads"]], i["effects"])
                for i in graph(function_of(types, code, to))["instrs"] if i["defs"] and i["opKey"] != "COPY"]

    def test_a_scalar_change_reaches_the_vector(self):
        """Change the scalar rule of G_SMIN in the executor. The lanes of a vector follow."""
        code = function_of(["<2 x i8>", "<2 x i8>"], "G_SMIN %o0, %o1", "<2 x i8>")
        original = region_semantics.binary

        def results():
            region_semantics.function.cache_clear()
            keys = [(i["opKey"], tuple(i["flags"]), tuple(r["type"] for r in i["reads"]), tuple(i["defs"]))
                    for i in graph(code)["instrs"] if i["opKey"] == "G_SMIN"]
            return [region_semantics.function(*k)(0x80, 1) for k in keys]

        def changed(name, w, flags):
            return original("G_UMIN" if name == "G_SMIN" else name, w, flags)
        self.addCleanup(region_semantics.function.cache_clear)
        self.assertEqual(results(), [(0x80,)] * 2)
        with mock.patch.object(region_semantics, "binary", changed):
            self.assertEqual(results(), [(1,)] * 2)

    def test_no_rule_has_a_vector_type(self):
        """The operations of the function model are scalar. Only the importer knows a vector."""
        names = set(region_graph.opcode_table()["operations"])
        self.assertFalse({n for n in names if "VECTOR" in n or "VECREDUCE" in n})
        self.assertLessEqual({"G_ADD", "G_SELECT", "G_LSHR"}, names & region_vector_ops.LANEWISE)


class Index(unittest.TestCase):
    def test_each_acceptance_case_has_its_pairs(self):
        """The table of vector-flow.md: each name is a pair with this expectation, or a test."""
        cases = {n: c[2] for m in (vector_cases, vector_ops_cases, vector_flow_cases) for n, c in m.build().items()}
        tests = {n for m in (test_vector, test_vector_ops) for c in vars(m).values() if isinstance(c, type) for n in dir(c)}
        tests |= {n for c in (Production, Passes, Scalar) for n in dir(c)}
        text = (fx.ROOT / "docs/phase27/vector-flow.md").read_text()
        rows = re.findall(r"^\| (27C\d\d) \| (.*?) \| (.*?) \| .*\|$", text, re.M)
        self.assertEqual([r[0] for r in rows], [f"27C{k:02}" for k in range(1, 21)])
        for case, *cells in rows:
            for expected, cell in zip((PROVED, REFUTED), cells):
                names = re.findall("`([^`]+)`", cell)
                self.assertTrue(names, case)
                for name in names:
                    with self.subTest(case=case, name=name):
                        if name.startswith("test_"):
                            self.assertIn(name, tests)
                        else:
                            self.assertTrue([n for n, x in cases.items() if fnmatch.fnmatchcase(n, name) and x == expected])


def outside():
    """27C19: two equal functions for each form without a meaning here. A claim would need a silent change of the type."""
    v, half, scalable = "<4 x i32>", "<2 x i32>", "<vscale x 4 x i32>"
    rows = dict(
        short_mask=([v, v], "G_SHUFFLE_VECTOR %o0, %o1, shufflemask(0, 1, 9, 3)", v),
        lane_count=([v, half], "G_ADD %o0, %o1", v), element_width=([v, v], "G_ADD %o0, %o1", "<4 x i16>"),
        scalar_result=([v, v], "G_ADD %o0, %o1", "i128"), predicate_shape=([v, v], "G_ICMP intpred(eq), %o0, %o1", "<2 x i1>"),
        subvector_index=([v], "G_EXTRACT_SUBVECTOR %o0, 1", half), scalable=([scalable] * 2, "G_ADD %o0, %o1", scalable),
        scalable_splat=(["i32"], "G_SPLAT_VECTOR %o0", scalable), wrong_flag=([v, v], "exact G_ADD %o0, %o1", v),
        flag_of_logic=([v, v], "nuw G_AND %o0, %o1", v), float_lanes=([v, v], "G_FADD %o0, %o1", v),
        step=([v], "G_STEP_VECTOR i32 1", v), compress=([v, "<4 x i1>"], "G_VECTOR_COMPRESS %o0, %o1, %o0", v),
        load=(["p1"], "G_LOAD %o0(p1) :: (load (<4 x s32>), addrspace 1)", v), pointers=(["<2 x p1>"], "G_PTRTOINT %o0", "<2 x i64>"))
    out = {}
    for name, (types, code, to) in rows.items():
        lines = function_of(types, code, to)
        # One scalar change that is right, so that a function without the vector operation would be proved.
        extra = "%900:_(i32) = COPY $vgpr200", "%901:_(i32) = G_CONSTANT i32 {}", "%902:_(i32) = {} %900, %901{}", "$vgpr201 = COPY %902(i32)"
        old, new = ([*lines[:-1], *(s.format(*x) if "{" in s and "901:" in s else s for s in extra), lines[-1] + ", implicit $vgpr201"]
                    for x in ((2,), (1,)))
        old, new = ([s.replace("{} %900, %901{}", text) for s in side]
                    for side, text in ((old, "G_MUL %900, %901"), (new, "G_SHL %900, %901(i32)")))
        out[name] = old, new
    return out


@real_library_check
class Production(test_vector.Production):
    CASES = vector_flow_cases
    SHARDS = 4

    def test_the_verdicts_agree_with_langref(self):
        """The input of each refutation is a counterexample in the interpreter too, for every choice of the source."""
        for name, (source, target, expected) in self.cases.items():
            if expected == REFUTED:
                with self.subTest(name):
                    self.assertFalse(allowed(source, target, self.given(name, entry_types(source, target))))

    def test_the_facts_are_lanes_of_another_block(self):
        """27C17: the function theorem uses a fact of the old program about a register of one lane."""
        for name in ("fact_arm", "fact_phi"):
            with self.subTest(name):
                doc = json.loads((self.evidence(name) / "composition.json").read_bytes())
                self.assertTrue(any(s.get("context") for b in doc["blocks"] for s in b["steps"]))
                self.assertTrue(any(doc["facts"]))
        # The PHI of the vector has one PHI for each lane. Each fact has a reason for each edge.
        joins = json.loads((self.evidence("fact_phi") / "composition.json").read_bytes())["joins"]
        reasons = {}
        for row in joins:
            reasons.setdefault(json.dumps(row["fact"]), set()).add(row["from"])
        self.assertEqual({tuple(sorted(x)) for x in reasons.values()}, {(1, 2)})

    def test_the_choice_is_in_the_theorem(self):
        """27C17: one choice of the function model gives both lanes, in the block before the branch."""
        for name, count in (("choice_shared", 1), ("choice_split", 1)):
            old = json.loads((self.evidence(name) / "graph.old.json").read_bytes())
            sites = [i for i in old["instrs"] if i["opKey"] == "G_FREEZE"]
            self.assertEqual((len(sites), {i["block"] if "block" in i else i["id"].split("/")[0] for i in sites}), (count, {"bb.0"}))
        self.assertEqual(self.rows["choice_shared"]["function"]["status"], PROVED)

    def test_a_fact_and_a_choice_are_in_one_theorem(self):
        """The function theorem keeps the facts of block 0 over the choice sites of this block."""
        path = self.evidence("both_fact_and_choice")
        doc, old = (json.loads((path / name).read_bytes()) for name in ("composition.json", "graph.old.json"))
        self.assertTrue(any(doc["facts"]))
        self.assertTrue(doc["contexts"])
        self.assertTrue(any(i["opKey"] == "G_FREEZE" for i in old["instrs"]))
        self.assertEqual(self.rows["both_fact_and_choice"]["function"]["status"], PROVED)

    def test_forms_outside_the_model(self):
        rows = self.unclaimed(outside())
        self.assertEqual(set(rows), set(outside()))

    # These need compositions and pairs of vector_cases.py.
    test_an_order_is_checked = None
    test_equal_outputs_are_checked = None
    test_the_counterexamples = None
    test_pairs_without_a_claim = None


def functions_of(text):
    """The body lines of each function of a snapshot."""
    out = {}
    for part in re.split(r"(?m)^(?=---\nname: )", text)[1:]:
        body = part.partition("\nbody:")[2].partition("\n")[2].partition("\n...")[0]
        out[re.match(r"---\nname: +(\S+)", part)[1]] = body.splitlines()
    return out


@unittest.skipUnless(LLC, "set GMIR_LLC or put llc on PATH")
@real_library_check
class Passes(unittest.TestCase):
    """27C18: `gmir pass` runs both passes and checks their changes. Nothing in the evidence comes from this file."""
    LEGALIZER, COMBINER = 0, 1
    # The run, the function, the sides with the change, and one change of the text that makes one lane wrong.
    CHANGED = dict(
        add_lanes=(LEGALIZER, "head", "G_ADD %4, %6", "G_ADD %4, %5", [1]),
        select_lanes=(LEGALIZER, "head", "G_SELECT %17(i1), %7, %9", "G_SELECT %17(i1), %9, %7", [1]),
        reduce_add=(LEGALIZER, "head", "G_ADD %4, %5", "G_ADD %4, %4", [0]),
        shuffle_lanes=(COMBINER, "head", "G_BUILD_VECTOR %4(i32), %5(i32)", "G_BUILD_VECTOR %4(i32), %6(i32)", [1]),
        # The same change in both snapshots: the fact of the combiner is then wrong for lane 1 only.
        masked_in_arm=(COMBINER, "both", "G_BUILD_VECTOR %3(i32), %3(i32)", "G_BUILD_VECTOR %3(i32), %2(i32)", [1]),
        masked_join=(COMBINER, "head", "G_BUILD_VECTOR %3(i32), %3(i32)", "G_BUILD_VECTOR %3(i32), %2(i32)", [1]))

    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        raw = cls.root / "raw"
        cls.command(raw, "pass", INPUT, "--llc", LLC, "--diff-only")

        def changed(k):
            """The snapshots of llc with the changes of CHANGED in the functions of one run."""
            sides = []
            for side in ("base", "head"):
                head, *parts = re.split(r"(?m)^(?=---\nname: )", (raw / f"{k}-{side}.mir").read_text())
                kept = [head]
                for part in parts:
                    name = re.match(r"---\nname: +(\S+)", part)[1]
                    if name in cls.CHANGED and cls.CHANGED[name][0] == k:
                        _, where, old, new, _ = cls.CHANGED[name]
                        if where in (side, "both"):
                            if part.count(old) != 1:
                                raise AssertionError((name, side, old, part))
                            part = part.replace(old, new)
                        kept.append(part)
                sides.append(cls.root / f"changed-{k}-{side}.mir")
                sides[-1].write_text("".join(kept))
            return cls.finish(cls.root / f"wrong-{k}", "diff", *sides, "--forward")["functions"]
        with ThreadPoolExecutor(3) as pool:
            wrong = [pool.submit(changed, k) for k in (cls.LEGALIZER, cls.COMBINER)]
            cls.runs = cls.finish(cls.root / "out", "pass", INPUT, "--llc", LLC)["runs"]
            cls.wrong = {n: r for x in wrong for n, r in x.result().items()}

    @staticmethod
    def command(out, *args):
        shot = gmir(*args, "--output", out, env=environment({}))
        if shot.returncode:
            raise AssertionError(shot.stdout + shot.stderr)

    @classmethod
    def finish(cls, out, *args):
        cls.command(out, *args)
        code, _, err = replay(out)
        if code:
            raise AssertionError(err)
        return json.loads((out / "report.json").read_text())

    def path(self, name, out, run=None):
        """The evidence of one function. A function has evidence in each run."""
        found = sorted((self.root / out).glob(f"evidence/*-{name}"))
        if run is None:
            path, = found
            return path
        cut = self.runs[run]["cut"]
        path, = [p for p in found if json.loads((p / "capture.json").read_text()).get("cut", cut) == cut]
        return path

    def test_the_passes_are_proved(self):
        """All lanes are observed. A function without a change has no row with a verdict."""
        for k, run in enumerate(self.runs):
            for name, row in run["functions"].items():
                with self.subTest(run=k, name=name):
                    if row["status"] != "NO_GMIR_CHANGE":
                        self.assertEqual((row["status"], row["scope"]), (PROVED, "Function"), row)
        for name, (k, *_) in self.CHANGED.items():
            self.assertEqual(self.runs[k]["functions"][name]["status"], PROVED, name)

    def test_the_combiner_uses_facts_of_lanes(self):
        """The combiner removes a mask of a vector because of another block. Free inputs refute the region of the PHI."""
        row = self.runs[self.COMBINER]["functions"]["masked_join"]
        self.assertIn(("REGION_REFUTED", PROVED), [(x["status"], x.get("context")) for x in row["regions"]])

    def test_one_wrong_lane_is_refuted(self):
        """The witness of each mutant, with all observed lanes in the interpreter. Exactly the changed lane is wrong."""
        self.assertEqual(set(self.wrong), set(self.CHANGED))
        for name, (k, *_, lanes) in self.CHANGED.items():
            with self.subTest(name):
                row = self.wrong[name]
                self.assertEqual((row["status"], row["scope"]), (REFUTED, "Function"), row)
                sides = [functions_of((self.root / f"changed-{k}-{side}.mir").read_text())[name] for side in ("base", "head")]
                given = test_vector.Production.given(self.Row(self.wrong), name, entry_types(*([s.strip() for s in x] for x in sides)))
                old, new = ([y for x in run(side, given).values() for y in flat(x)] for side in sides)
                self.assertEqual([j for j, (a, b) in enumerate(zip(old, new, strict=True)) if a not in (None, b)], lanes, (given, old, new))
                self.assertNotIn(None, [old[j] for j in lanes])

    class Row:
        def __init__(self, rows):
            self.rows = rows

    def test_the_evidence_names_the_compiler(self):
        """The snapshots come from one run of the real pass. No file was changed by hand."""
        self.assertEqual([x["cut"] for x in self.runs], ["-run-pass=legalizer", "-run-pass=amdgpu-prelegalizer-combiner"])
        digest = hashlib.sha256(Path(LLC).resolve().read_bytes()).hexdigest()
        paths = [*(self.root / "out").glob("evidence/*-masked_join"), *(self.root / "out").glob("evidence/*-add_lanes")]
        self.assertTrue(paths)
        for path in paths:
            capture = json.loads((path / "capture.json").read_text())
            self.assertEqual((capture["source"], capture["pairCheck"]["status"]), ("paired-replay", "pass"), capture["pairCheck"])
            self.assertEqual(capture["captureCompiler"]["sha256"], digest)


if __name__ == "__main__":
    unittest.main()
