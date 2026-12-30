"""Arithmetic flags in the function theorem (I01): acceptance cases B01 to B08.

`Meaning` compares three independent statements of each flagged instruction: the
Lean evaluator on the rendered text, the untrusted executor, and `value` below,
which is written from LangRef in unbounded integers. `Production` runs the pairs
of flag_cases.py through `gmir diff` and strict replay.
"""
import itertools
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

import region_fixtures as fx
import families
import flag_cases
import legal_mir
import legal_pairs
import native_report
import region_program
import region_replay
from region_core.canon import RegionError
from region_core.exec import POISON
from explicit_semantics import Semantics
from slots import each, slot
from test_region_compose import AXIOMS
from test_region_replay import edit, reseal
from test_region_report import environment, replay
from test_regions import gmir
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

# The flags of section 5.2, by operation. The names are the definitions of GMIR/Flags.lean.
DEFINITIONS = {
    "G_ADD+nuw": "addNUW", "G_ADD+nsw": "addNSW", "G_ADD+nuw+nsw": "addBoth",
    "G_SUB+nuw": "subNUW", "G_SUB+nsw": "subNSW", "G_SUB+nuw+nsw": "subBoth",
    "G_MUL+nuw": "mulNUW", "G_MUL+nsw": "mulNSW", "G_MUL+nuw+nsw": "mulBoth",
    "G_UDIV+exact": "udivExact", "G_SDIV+exact": "sdivExact", "G_OR+disjoint": "orDisjoint",
    "G_TRUNC+nuw": "truncNUW", "G_TRUNC+nsw": "truncNSW", "G_TRUNC+nuw+nsw": "truncBoth", "G_ZEXT+nneg": "zextNNEG"}
RESIZES = ("G_TRUNC", "G_ZEXT")
SHIFTS = ("G_SHL", "G_LSHR", "G_ASHR")
DIVISIONS = ("G_UDIV", "G_SDIV", "G_UREM", "G_SREM")
TRAP = "trap"


def signed(x, w):
    return x - (1 << w) if x >> (w - 1) else x


def value(op, flags, w, args, widths):
    """One instruction, from LangRef. The answer is a number, None for poison, or TRAP."""
    iw, (a, b) = widths[0], (args[0], args[-1])
    if op in DIVISIONS:
        # Immediate undefined behavior. A poison operand can be each value.
        if b in (None, 0) or op[2] == "S" and signed(b, w) == -1 and (a is None or signed(a, w) == -(1 << (w - 1))):
            return TRAP
    if op == "G_SELECT":
        return None if a is None else args[1] if a else args[2]
    if None in args:
        return None
    if op in ("G_SSHLSAT", "G_USHLSAT", "G_FSHL", "G_FSHR", "G_ROTL", "G_ROTR"):
        # The scalar reference delegates ordinary flagged shifts back to this module.
        from test_scalar_domains import reference
        assert not flags
        result, = reference(op, widths, (w,), args)
        return result
    s, t = signed(a, iw), signed(b, widths[-1])
    low, high = -(1 << (w - 1)), (1 << (w - 1)) - 1
    if op in ("G_ADD", "G_SUB", "G_MUL"):
        f = dict(G_ADD=int.__add__, G_SUB=int.__sub__, G_MUL=int.__mul__)[op]
        bad = "nuw" in flags and not 0 <= f(a, b) < 1 << w or "nsw" in flags and not low <= f(s, t) <= high
        return None if bad else f(a, b) % (1 << w)
    if op == "G_UDIV":
        return None if "exact" in flags and a % b else a // b
    if op == "G_SDIV":
        q = abs(s) // abs(t) * (1 if (s < 0) == (t < 0) else -1)
        return None if "exact" in flags and q * t != s else q % (1 << w)
    if op == "G_UREM":
        return a - a // b * b
    if op == "G_SREM":
        # Zero, or a value with the sign of the dividend.
        return abs(s) % abs(t) * (-1 if s < 0 else 1) % (1 << w)
    if op == "G_TRUNC":
        return None if "nuw" in flags and a >= 1 << w or "nsw" in flags and not low <= s <= high else a % (1 << w)
    if op == "G_ZEXT":
        return None if "nneg" in flags and s < 0 else a
    if op == "G_SEXT":
        return s % (1 << w)
    if op in SHIFTS:
        # The amount is unsigned in its own type. Division and multiplication, so that no shift of the host counts.
        if b >= w or "exact" in flags and a % 2 ** b:
            return None
        if op != "G_SHL":
            return (a if op == "G_LSHR" else s) // 2 ** b % 2 ** w
        lost = a // 2 ** (w - b)
        sign = a * 2 ** b % 2 ** w // 2 ** (w - 1)
        # `nuw`: no lost bit is set. `nsw`: each lost bit equals the sign bit of the result.
        bad = "nuw" in flags and lost or "nsw" in flags and lost != sign * (2 ** b - 1)
        return None if bad else a * 2 ** b % 2 ** w
    if op == "G_ICMP":
        return None if "samesign" in flags and (s < 0) != (t < 0) else int(a < b)
    if op == "G_OR":
        return None if "disjoint" in flags and any(a >> k & b >> k & 1 for k in range(w)) else a | b
    return dict(G_AND=a & b, G_XOR=a ^ b)[op]


def seen(code, regs, types):
    """What a function shows at the end of the block `code`: the kind of the return and the list of values.

    Each value has its place, its width and its bits. The order counts, and also a place that occurs twice. A
    virtual register has no name outside the function, so its place is None. A fixture without a return shows
    its last output copies, in the order of the names.
    """
    if code and code[-1].startswith("S_ENDPGM"):
        tag, *operands = code[-1].split(", ")
        names = [re.fullmatch(r"implicit ([$%]\w+)(?:\(i\d+\))?", x)[1] for x in operands]
    else:
        ends = itertools.takewhile(lambda x: re.match(r"\$\w+ = COPY ", x), reversed(code))
        tag, names = "fixture-end", sorted({line.split()[0] for line in ends})
    return tag, tuple((x if x[0] == "$" else None, types[x], regs[x]) for x in names)


def observed(result):
    """The values of a return, by place."""
    return {place: value for place, _, value in result[1]}


def run(lines, inputs):
    """Run MIR text without PHIs and loops. Return TRAP or `seen`."""
    regs, types = dict(inputs), {x: 32 for x in inputs}
    at = 0
    while at < len(lines):
        line = lines[at]
        at += 1
        if line.startswith("S_ENDPGM"):
            return seen(lines[:at], regs, types)
        if line.startswith("G_BR"):
            if line.startswith("G_BRCOND"):
                taken = regs[re.search(r"%\d+", line)[0]]
                if taken is None:
                    return TRAP
                if not taken:
                    continue
            at = lines.index(line.split("%")[-1] + ":")
            continue
        target, _, code = line.rpartition(" = ")
        if not target:
            continue
        place, _, typ = target.partition(":")
        w = int(re.search(r"i(\d+)\)", typ)[1]) if typ else 32
        assert "G_ICMP" not in code or "intpred(ult)" in code, code
        *flags, op = re.match(r"(?:[a-z]+ )*[A-Z_0-9a-z]+", code)[0].split()
        names = re.findall(r"%\d+|\$\w+", code)
        if op == "G_CONSTANT":
            regs[place] = int(code.split()[-1]) % (1 << w)
        elif op == "COPY":
            regs[place] = regs[names[0]]
        else:
            regs[place] = value(op, flags, w, [regs[x] for x in names], [types[x] for x in names])
            if regs[place] == TRAP:
                return TRAP
        types[place] = w
    return seen(lines, regs, types)


def registers(point):
    """The inputs of a pair: two registers of 32 bits, the same bits as one register of 64 bits, and a third register."""
    low, high = point
    return {"$vgpr0": low, "$vgpr1": high, "$vgpr2": low, "$vgpr0_vgpr1": None if None in point else high << 32 | low}


def allowed(source, target):
    """`ObsRefines` of GMIR/Program.lean: one kind of return, the same places in one order, and nothing more."""
    if TRAP in (source, target):
        return source == TRAP
    return source[0] == target[0] and len(source[1]) == len(target[1]) and all(
        a[:2] == b[:2] and a[2] in (None, b[2]) for a, b in zip(source[1], target[1]))


class Observation(unittest.TestCase):
    """F26-021: the reference compares the complete observation."""

    def test_dropping_nsw_at_the_last_signed_sum(self):
        source, target, _ = flag_cases.build()["add_nsw_drop"]
        # The last instruction XORs the sum with the second operand.
        for lines in (source, target):
            self.assertEqual(observed(run(lines, registers((0x7ffffffe, 1)))), {"$vgpr0": 0x7ffffffe})
        overflow = registers((0x7fffffff, 1))
        self.assertEqual(observed(run(source, overflow)), {"$vgpr0": None})
        self.assertEqual(observed(run(target, overflow)), {"$vgpr0": 0x80000001})

    def test_the_place_the_order_and_the_count(self):
        code = ["%0:_(i32) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1", "$vgpr2 = COPY %0(i32)"]
        ends = {n: f"S_ENDPGM {k}" + "".join(", implicit " + x for x in places.split()) for n, k, places in (
            ("plain", 0, "$vgpr0 $vgpr1"), ("exchanged", 0, "$vgpr1 $vgpr0"), ("more", 0, "$vgpr0 $vgpr1 $vgpr1"),
            ("less", 0, "$vgpr0"), ("twice", 0, "$vgpr0 $vgpr0"), ("place", 0, "$vgpr2 $vgpr1"),
            ("kind", 1, "$vgpr0 $vgpr1"), ("virtual", 0, "%0(i32) %1(i32)"))}
        ends["copies"] = "$vgpr3 = COPY %1(i32)"
        # The two inputs are equal, so the values alone do not separate these returns.
        def check(point):
            found = {n: run([*code, end], registers(point)) for n, end in ends.items()}
            for a, left in found.items():
                for b, right in found.items():
                    with self.subTest(source=a, target=b, point=point):
                        self.assertEqual(allowed(left, right), a == b)
            return found

        check((5, 5))
        found = check((None, None))
        self.assertEqual(found["copies"], ("fixture-end", (("$vgpr2", 32, None), ("$vgpr3", 32, None))))
        # The name of a virtual register does not count.
        named = [run([f"%{k}:_(i32) = COPY $vgpr0", f"S_ENDPGM 0, implicit %{k}(i32)"], registers((3, 4))) for k in (1, 7)]
        self.assertTrue(allowed(*named))

    def test_poison_and_traps(self):
        def result(value):
            return "S_ENDPGM 0", (("$vgpr0", 32, value),)
        for source, target, good in ((None, 3, True), (3, None, False), (3, 3, True), (3, 4, False)):
            with self.subTest(source=source, target=target):
                self.assertEqual(allowed(result(source), result(target)), good)
        self.assertEqual([allowed(TRAP, result(3)), allowed(result(None), TRAP), allowed(TRAP, TRAP)], [True, False, True])


class Comparison:
    """Compare the rendered Lean text, the executor and `value` on given operands."""
    # (result, operand) widths.
    WIDTHS = {"G_TRUNC": ((1, 2), (1, 32), (7, 33), (8, 16), (16, 32), (32, 64), (64, 96)),
              "G_ZEXT": ((2, 1), (32, 1), (33, 7), (16, 8), (32, 16), (64, 32), (96, 64))}
    SAME = tuple((w, w) for w in (1, 7, 8, 16, 32, 64, 96))

    def lean(self, body):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Flags.lean"
            path.write_text("import GMIR\nopen GMIR\nset_option maxRecDepth 4096\n" + body)
            run = subprocess.run(["lake", "env", "lean", str(path)], cwd=fx.ROOT, capture_output=True, text=True,
                                 env={"LEAN_NUM_THREADS": "4", **os.environ})
        self.assertEqual(run.returncode, 0, run.stdout[:3000] + run.stderr[:1000])
        return run.stdout.splitlines()

    def expressions(self, jobs):
        """Compare each rendered expression at the input of its named regression."""
        body = ["def shown {w : Nat} (x : Expr w) (e : Env) : String :=",
                '  if x.traps e then "t" else match x.eval e with | .poison => "p" | .val y => toString y.toNat']
        want = []
        for label, text, w, widths, args, expected in jobs:
            regs = "(fun _ _ => .poison)"
            for k, (v, x) in enumerate(zip(widths, args, strict=True)):
                if x is not None:
                    regs = f"(Regs.set {regs} {v} {k} (.val (BitVec.ofNat {v} {x})))"
            body.append(f"#eval IO.println (shown ({text} : Expr {w}) (Regs.env {regs}))")
            want.append((label, {None: "p", TRAP: "t"}.get(expected, str(expected))))
        for (label, expected), seen in zip(want, self.lean("\n".join(body)), strict=True):
            self.assertEqual(seen, expected, label)

    def agree(self, jobs):
        checks = []
        for key, w, iw, *amount in jobs:
            op, *flags = key.split("+")
            aw = amount[0] if amount else iw
            widths = [iw] if op in RESIZES else [iw, aw]
            types = tuple(f"i{v}" for v in widths)
            execute = Semantics.function(op, tuple(flags), types, (f"i{w}",))
            text = region_program.lean_expr(("op", key, w, [("in", k, v) for k, v in enumerate(widths)]))

            def check(branch, *args):
                want = value(op, flags, w, args, widths)
                given = [POISON if x is None else x for x in args]
                label = key, widths, branch
                self.assertEqual(Semantics.traps(op, types, given) if len(args) == 2 else False, want == TRAP, label)
                if want != TRAP:
                    self.assertEqual(execute(*given), (POISON if want is None else want,), label)
                checks.append((label, text, w, widths, args, want))

            sign, mask = 1 << (iw - 1), (1 << iw) - 1
            if op in RESIZES:
                check("poison", None)
                check("nonnegative", 0)
                check("negative", sign)
                if op == "G_TRUNC":
                    check("first lost bit", 1 << w)
                    check("sign changes", 1 << (w - 1))
                continue
            check("poison operand", None, 1)
            check("defined zero", 0, 1)
            if op in SHIFTS:
                check("zero shift", sign, 0)
                check("poison shift", 1, None)
                check("shift out a set bit", mask, 1)
                if w < 1 << aw:
                    check("full shift", 1, w)
                if w - 1 < 1 << aw:
                    check("last bit", 1, w - 1)
            elif op in DIVISIONS:
                check("zero divisor", mask, 0)
                check("poison divisor", 1, None)
                check("signed overflow", sign, mask)
                if w >= 3:
                    check("negative remainder", mask, 2)
                    check("exact quotient", 2, 2)
            elif op == "G_MUL" and w > 1:
                check("unsigned overflow", sign, 2)
                check("signed overflow", sign, mask)
            else:
                check("carry or overlap", mask, 1)
                check("signed overflow", sign if op == "G_SUB" else sign - 1, 1)
        self.expressions(checks)


class Meaning(Comparison, unittest.TestCase):
    def test_the_model_has_each_legal_combination(self):
        """No legal flag of section 5.2 is missing, and no illegal one is present."""
        combinations = set()
        # The flags of another family are the subject of its own tests.
        here = {op.name for f in families.FAMILIES if {"test_flags", "test_divisions"} & set(f.tests)
                for op in f.operations if op.flags}
        self.assertLessEqual(here, region_program.FLAGGED - set(SHIFTS))
        for op in here:
            flags = region_program.legal_flags(op)
            combinations |= {"+".join((op, *some)) for n in range(1, len(flags) + 1)
                             for some in itertools.combinations(flags, n)}
        self.assertEqual(combinations, set(DEFINITIONS))
        for op in ("G_AND", "G_XOR", "G_UREM", "G_SREM", "G_SEXT"):
            self.assertEqual(region_program.legal_flags(op), [])
        # test_truths.py has the tests of this flag.
        self.assertEqual(region_program.legal_flags("G_ICMP:ult"), ["samesign"])
        for key in ("G_ADD+exact", "G_ADD+disjoint", "G_ZEXT+nuw", "G_UREM+exact", "G_OR+nuw"):
            with self.subTest(key), self.assertRaises(RegionError):
                region_program.lean_expr(("op", key, 32, [("in", 0, 32), ("in", 1, 32)]))

    def test_the_rendered_text_is_the_definition(self):
        """Lean accepts `rfl` between each rendered instruction and GMIR/Flags.lean."""
        body = []
        for key, name in DEFINITIONS.items():
            op = key.partition("+")[0]
            for w, iw in self.WIDTHS.get(op, self.SAME):
                second = ("lit", iw, format((1 << iw) - 1, f"0{(iw + 3) // 4}x"))
                for args in ([("in", 3, iw)],) if op in RESIZES else ([("in", 3, iw), ("in", 5, iw)], [("in", 3, iw), second]):
                    given = " ".join(region_program.lean_atom(a) for a in args)
                    head = f"Flags.{name} {w}" if op in RESIZES else f"Flags.{name}"
                    text = region_program.lean_expr(("op", key, w, args))
                    body.append(f"example : ({text} : Expr {w}) = {head} {given} := rfl")
        self.assertGreater(len(body), 100)
        self.lean("\n".join(body))

    def test_lean_the_executor_and_langref_agree(self):
        """Small-width arithmetic and poison for each flag combination."""
        jobs = []
        for key in sorted({*DEFINITIONS, *(k.partition("+")[0] for k in DEFINITIONS)}):
            op = key.partition("+")[0]
            sizes = [(w, iw) for w in (1, 2, 3) for iw in (1, 2, 3, 4)
                     if (iw > w if op == "G_TRUNC" else iw < w if op == "G_ZEXT" else iw == w)]
            jobs += [(key, w, iw) for w, iw in sizes]
        self.agree(jobs)

    def test_they_agree_at_the_limits_of_each_width(self):
        self.agree([(key, w, iw) for key in sorted({*DEFINITIONS, *(k.partition("+")[0] for k in DEFINITIONS)})
                    for w, iw in self.WIDTHS.get(key.partition("+")[0], self.SAME)])


SHARDS = 10
# Each shard rechecks the library in the kernel. More of these checks at the same time only wait for each other.
LIBRARY_CHECKS = 8


@real_library_check
class Pairs(native_report.Gaps):
    """Run the pairs of `CASES` through `gmir diff` and strict replay, and compare them with `run`."""
    CASES = None
    # Gives the text of one side for {name: lines}. A narrow input is a full copy and a G_TRUNC.
    MODULE = staticmethod(lambda functions: fx.module({n: legal_mir.wide(x) for n, x in functions.items()}))
    # The functions that LLVM rejects. The test of the class that has one says why it is there.
    ILLEGAL = ()
    SHARDS = SHARDS
    # The results of a correct pair that the tool does not prove.
    UNDECIDED = ("PROVED", "REGIONS_PROVED", "UNKNOWN", "UNSUPPORTED")

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        cls.cases, shards = cls.CASES.build(), min(cls.SHARDS, LIBRARY_CHECKS)

        def shard(k):
            # LLVM rejects a file with an illegal function. test_the_tool_refuses_an_illegal_pair has these pairs.
            part = dict([x for x in cls.cases.items() if x[0] not in cls.ILLEGAL][k::shards])
            here = cls.root / str(k)
            here.mkdir()
            run = cls.compare(here, *(cls.MODULE({n: c[side] for n, c in part.items()}) for side in (0, 1)))
            native_report.completed(run)
            code, answer, err = replay(here / "out")
            if code:
                raise AssertionError(err)
            return native_report.functions(here / "out"), native_report.manifests(here / "out", answer)
        # Each shard rechecks the Lean library with a time limit. On a busy machine only four run at the same time.
        # A gate can limit the number of shards at the same time.
        busy = os.getloadavg()[0] > (os.cpu_count() or 1)
        width = min(shards, int(os.environ.get("GMIR_TEST_JOBS") or (4 if busy else 16)),
                    int(os.environ.get("GMIR_TEST_SHARD_JOBS", shards)))
        parts = [p for k in range(0, shards, width) for p in each(shard, range(k, min(k + width, shards)))]
        cls.enterClassContext(slot())  # The tests of this class are one more job.
        cls.rows = {n: r for rows, _ in parts for n, r in rows.items()}
        cls.replays = {x["name"]: x for _, found in parts for x in found}
        open_pairs = cls.without_gaps({n: c[2] for n, c in cls.cases.items()})
        cls.cases = {n: (*c[:2], flag_cases.OPEN, *c[3:]) if n in open_pairs else c for n, c in cls.cases.items()}

    @staticmethod
    def compare(here, before, after):
        for which, text in (("before", before), ("after", after)):
            (here / (which + ".mir")).write_text(text)
        return gmir("diff", here / "before.mir", here / "after.mir", "--forward", "--output", here / "out",
                    env=environment({}))

    def test_verdicts_and_strict_replay(self):
        self.assertEqual(set(self.rows), set(self.cases) - set(self.ILLEGAL))
        for name in self.rows:
            _, _, expected = self.cases[name]
            with self.subTest(name):
                row, again = self.rows[name], self.replays[name]
                self.assertNotIn("internal: ", str(row), name)
                self.assertEqual((again["status"], again["claim"]["status"]), ("ACCEPTED", row["status"]))
                function = row.get("function") or {}
                if expected == "UNKNOWN":
                    self.assertEqual(row["status"], "UNKNOWN")
                    self.assertNotIn(function.get("status"), ("PROVED", "REFUTED"))
                    self.assertFalse(again.get("function"))
                elif expected == flag_cases.OPEN:
                    self.assertNotIn(row["status"], ("PROVED", "REFUTED"))
                    self.assertNotIn(function.get("status"), ("PROVED", "REFUTED"))
                    self.assertFalse(again.get("function"))
                elif expected == flag_cases.VALID:
                    self.assertIn(row["status"], (*self.UNDECIDED, native_report.UNCHANGED))
                    self.assertNotEqual(function.get("status"), "REFUTED")
                else:
                    self.assertEqual((row["status"], row["scope"]), (expected, "Function"), row)
                    self.assertEqual((function["status"], again["function"]["status"]), (expected, expected))
                    self.assertEqual(function["axioms"], AXIOMS)

    def test_the_tool_refuses_an_illegal_pair(self):
        """No report and no verdict, because LLVM does not accept the file."""
        for name in self.ILLEGAL:
            with self.subTest(name), tempfile.TemporaryDirectory() as tmp:
                here = Path(tmp)
                run = self.compare(here, *(self.MODULE({name: self.cases[name][k]}) for k in (0, 1)))
                self.assertEqual((run.returncode, run.stdout), (2, ""), run.stderr)
                self.assertIn("Bad machine code", run.stderr)
                self.assertFalse((here / "out/report.json").exists())

    def test_machine_verifier_accepts_each_input(self):
        """The two files of each shard are MIR that LLVM accepts."""
        if not fx.LLC:
            self.skipTest("needs llc")
        # The name of a shard is a number. Another test of the class can write illegal inputs to its own directory.
        texts = {str(p.relative_to(self.root)): p.read_text() for p in sorted(self.root.glob("[0-9]*/*.mir"))}
        if self.ILLEGAL:
            self.assertLessEqual(set(self.ILLEGAL), set(self.cases))
            for name in self.ILLEGAL:
                with self.subTest(name):
                    self.assertTrue(any(legal_mir.errors(fx.LLC, self.MODULE({name: self.cases[name][k]})) for k in (0, 1)))
            texts = {str(k): self.MODULE({n: c[k] for n, c in self.cases.items() if n not in self.ILLEGAL}) for k in (0, 1)}
        self.assertTrue(texts)
        for name, said in zip(texts, each(lambda x: legal_mir.errors(fx.LLC, x), texts.values()), strict=True):
            with self.subTest(name):
                self.assertIsNone(said)

    def test_the_verdicts_agree_with_langref(self):
        """`run` interprets the MIR text and uses nothing of the pipeline."""
        for name, (source, target, expected) in self.cases.items():
            if expected == flag_cases.OPEN:
                continue
            with self.subTest(name):
                if expected != flag_cases.REFUTED:
                    # Adding one crosses the signed 32-bit boundary.
                    given = registers((0x7fffffff, 1))
                    self.assertTrue(allowed(run(source, given), run(target, given)))
                if expected == flag_cases.REFUTED:
                    # The input of the kernel theorem is a counterexample here too.
                    given = registers((None, None)) | self.rows[name]["function"]["inputs"]
                    self.assertFalse(allowed(run(source, given), run(target, given)), given)


class Production(legal_pairs.Verified, Pairs, unittest.TestCase):
    CASES = flag_cases

    def test_an_overflowing_input_refutes_a_new_flag(self):
        """B02 and B03: the counterexample overflows, in the sense of the flag that the target adds."""
        for op, f in dict(add=int.__add__, sub=int.__sub__, mul=int.__mul__).items():
            for name in (f"{op}_nuw_add", f"{op}_nsw_add", f"{op}_nuw_to_nsw", f"{op}_nsw_to_nuw"):
                a, b = (self.rows[name]["function"]["inputs"][f"$vgpr{k}"] for k in (0, 1))
                wraps = dict(nuw=not 0 <= f(a, b) < 1 << 32,
                             nsw=not -(1 << 31) <= f(signed(a, 32), signed(b, 32)) < 1 << 31)
                with self.subTest(name):
                    if "_to_" in name:
                        old, new = name.split("_")[1], name.split("_")[3]
                        self.assertEqual((wraps[old], wraps[new]), (False, True))
                    else:
                        self.assertTrue(wraps[name.split("_")[1]])

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_flag_is_in_the_theorem(self):
        """The Lean text of each function theorem has the condition of each flag."""
        for name, want in dict(add_both_drop=2, mul_nsw_drop=1, trunc_both_drop=2, zext_nneg_drop=1, or_disjoint_drop=1,
                               sdiv_exact_drop=1, icmp_samesign_drop=1).items():
            path, = self.root.glob(f"*/out/evidence/*-{name}")
            graph = json.loads((path / "graph.old.json").read_bytes())
            text = "".join(map(region_program.lean_inst, region_program.program(graph).blocks[0][0]))
            self.assertEqual(text.count("requireBit"), want, name)

    @native_report.retired(native_report.DOCUMENTS)
    def test_evidence_without_the_flag_is_rejected(self):
        """A graph that omits a flag, with correct digests, is not a graph of the captured MIR."""
        for name, side in (("add_nuw_add", "new"), ("or_disjoint_is_add", "old"), ("trunc_nsw_drop", "old")):
            path, = self.root.glob(f"*/out/evidence/*-{name}")

            def omit(doc):
                flagged = [x for x in doc["instrs"] if x["flags"]]
                self.assertTrue(flagged)
                for x in flagged:
                    x["flags"] = []
            before = {p: p.read_bytes() for p in path.iterdir() if p.is_file()}
            try:
                edit(path, f"graph.{side}.json", omit)
                reseal(path)
                with self.subTest(name), self.assertRaises((RegionError, region_replay.proof.Rejected)):
                    region_replay.strict(path)
            finally:
                for p, data in before.items():
                    p.write_bytes(data)


if __name__ == "__main__":
    unittest.main()
