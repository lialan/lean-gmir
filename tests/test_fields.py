"""`G_EXTRACT`, `G_INSERT` and the bit fields in the function theorem (Phase 2.7, 27B02 to 27B04).

`Meaning` and `Forms` use the built worker and do not start Lean. `Meaning` compares the compiled Lean
evaluator, the untrusted executor and `reference`, which works on lists of bits. `Production` runs the pairs of
field_cases.py through `gmir diff` and strict replay.
"""
import itertools
import json
import random
import re
import unittest

import region_fixtures as fx
import field_cases
import flag_cases
import legal_pairs
import region_program
import region_replay
import test_flags
from mir import Invalid
from region_core.exec import POISON
from region_semantics import Semantics
from test_generic import evaluate
from test_region_replay import edit, reseal
from test_regions import gmir
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


# The operands of an operation are outside the range that LLVM gives, in it, or not defined.
OUTSIDE, INSIDE, UNDEFINED = "outside", "inside", "undefined"
# Each shard checks the complete library in the kernel two times, so more shards are not faster.
SHARDS = 5


def split(x, w):
    return [x >> k & 1 for k in range(w)]


def join(bits):
    return sum(b << k for k, b in enumerate(bits))


# Other operations that `run` must know, and the operations with a range. test_fixed_point.py adds its own.
REFERENCES = {}


def field_state(w, args, sizes, code):
    """The state of the offset and the size of a field."""
    return UNDEFINED if None in args[1:] else INSIDE if args[1] < args[1] + args[2] <= w else OUTSIDE


RANGES = dict(G_UBFX=field_state, G_SBFX=field_state)


def reference(op, w, args, widths, at=None):
    """One instruction on lists of bits, from MachineVerifier.cpp and GenericOpcodes.td. None is poison."""
    if None in args:
        return None
    if op == "G_MERGE_VALUES":
        return join([b for x, v in zip(args, widths) for b in split(x, v)])
    bits = split(args[0], widths[0])
    if op == "G_EXTRACT":
        return join(bits[at:at + w])
    if op == "G_INSERT":
        return join(bits[:at] + split(args[1], widths[1]) + bits[at + widths[1]:])
    _, start, size = args
    if not start < start + size <= w:
        return OUTSIDE
    part = bits[start:start + size]
    return join(part + [part[-1] if op == "G_SBFX" else 0] * (w - size))


def run(lines, inputs, outside=None, states=None):
    """Run straight-line MIR text. Return TRAP or `test_flags.seen`. It uses nothing of the pipeline.

    `outside` is the reading of a field outside the range: None is poison, and TRAP is undefined behavior. The set
    `states` gets the state of each operation with a range that runs.
    """
    regs = {"$vgpr3": inputs["$vgpr1"], **inputs}
    widths = {**dict.fromkeys(regs, 32), "$vgpr0_vgpr1": 64}
    for line in lines:
        target, _, code = line.rpartition(" = ")
        if not target:
            continue
        place, _, typ = target.partition(":")
        w = int(re.search(r"i(\d+)\)", typ)[1]) if typ else None
        *flags, op = re.match(r"(?:[a-z]+ )*[A-Z_0-9a-z]+", code)[0].split()
        names = re.findall(r"%\d+|\$\w+", code)
        given, sizes = [regs[x] for x in names], [widths.get(x, 32) for x in names]
        if states is not None and op in RANGES:
            states.add(RANGES[op](w, given, sizes, code))
        if op in REFERENCES:
            value = REFERENCES[op](w, given, sizes, code)
            if value == test_flags.TRAP:
                return value
        elif op == "G_CONSTANT":
            value = int(code.split()[-1]) % (1 << w)
        elif op == "COPY":
            value = given[0]
        elif op in ("G_EXTRACT", "G_INSERT"):
            value = reference(op, w, given, sizes, int(code.rpartition(", ")[2]))
        elif op in ("G_MERGE_VALUES", "G_UBFX", "G_SBFX"):
            value = reference(op, w, given, sizes)
        else:
            value = test_flags.value(op, flags, w, given, sizes)
            if value == test_flags.TRAP:
                return value
        if value == OUTSIDE or op in ("G_UBFX", "G_SBFX") and None in given[1:]:
            if outside == test_flags.TRAP:
                return test_flags.TRAP
            value = None
        regs[place], widths[place] = value, w or sizes[0]
    return test_flags.seen(lines, regs, widths)


def forms(top):
    """Each legal form up to the width `top`: opcode, result width, operand widths and offset."""
    for wide in range(2, top + 1):
        for small in range(1, wide):
            for at in range(wide - small + 1):
                yield "G_EXTRACT", small, [wide], at
                yield "G_INSERT", wide, [wide, small], at


class Meaning(unittest.TestCase):
    def agree(self, op, w, widths, at, rows):
        execute = Semantics.function(f"{op}:{at}", (), tuple(f"i{v}" for v in widths), (f"i{w}",))
        lean = evaluate(f"{op}:{at}", widths, [w], rows)
        for row, (seen,) in zip(rows, lean, strict=True):
            want = reference(op, w, row, widths, at)
            mine, = execute(*(POISON if x is None else x for x in row))
            self.assertEqual(None if mine == POISON else mine, want, (op, w, widths, at, row))
            self.assertEqual(None if seen == "poison" else int(seen, 16), want, (op, w, widths, at, row))

    def test_each_value_at_small_widths(self):
        for op, w, widths, at in forms(4):
            self.agree(op, w, widths, at, list(itertools.product(*((None, *range(1 << v)) for v in widths))))

    def test_limits_of_larger_widths(self):
        rng = random.Random(7)
        for wide, small in ((8, 7), (24, 7), (32, 1), (32, 8), (64, 32), (96, 32), (128, 64), (128, 24), (256, 1)):
            for at in sorted({0, 1, (wide - small) // 2, wide - small - 1, wide - small}):
                def some(v):
                    return (None, 0, 1, (1 << v) - 1, 1 << v - 1, rng.getrandbits(v))
                self.agree("G_EXTRACT", small, [wide], at, [(x,) for x in some(wide)])
                self.agree("G_INSERT", wide, [wide, small], at, list(itertools.product(some(wide), some(small))))

    def test_fields_outside_the_range_have_no_value(self):
        """The executor uses natural numbers, so the sum of the offset and the size cannot wrap."""
        for w, v in ((4, 3), (4, 4), (32, 32)):
            points = range(1 << v) if v < 8 else (0, 1, 4, 31, 32, 33, (1 << 32) - 1)
            for op in ("G_UBFX", "G_SBFX"):
                execute = Semantics.function(op, (), (f"i{w}", f"i{v}", f"i{v}"), (f"i{w}",))
                for x, at, size in itertools.product((0, 5, (1 << w) - 1, 1 << w - 1), points, points):
                    legal = at < at + size <= w
                    want = reference(op, w, [x, at, size], [w, v, v]) if legal else POISON
                    self.assertEqual(execute(x, at, size), (want,), (op, w, x, at, size))


def graph(code, outputs="%r"):
    return region_replay.project(fx.module({"f": fx.block(code, outputs)}), "f", "old")[2].doc


class Forms(unittest.TestCase):
    """27B03 and 27B16: an illegal form is an error, and an unknown form is a gap. Neither is resized."""

    def test_illegal_ranges_are_invalid(self):
        for code in ("%b:_(i8) = G_TRUNC %y(i32)\n%r = G_INSERT %x, %b(i8), 25", "%r = G_INSERT %x, %y(i32), 0",
                     "%e:_(i8) = G_EXTRACT %x(i32), 25\n%r = G_ZEXT %e(i8)", "%r = G_EXTRACT %x(i32), 0",
                     "%e:_(i64) = G_EXTRACT %x(i32), 0\n%r = G_TRUNC %e(i64)", "%r = G_EXTRACT %x(i32)",
                     "%b:_(i64) = G_ZEXT %y(i32)\n%r = G_INSERT %x, %b(i64), 0",
                     "%b:_(i8) = G_TRUNC %y(i32)\n%r = G_INSERT %b(i8), %b(i8), 0"):
            with self.subTest(code), self.assertRaises(Invalid):
                graph(code)

    def test_other_offsets_are_gaps(self):
        for offset in ("-1", "08", "1000", "%y", "i32 8"):
            code = f"%e:_(i8) = G_EXTRACT %x(i32), {offset}\n%r = G_ZEXT %e(i8)"
            with self.subTest(offset):
                try:
                    doc = graph(code)
                except Invalid:
                    continue
                with self.assertRaises(region_program.Unsupported):
                    region_program.program(doc)

    def test_the_program_has_the_operation(self):
        doc = graph("%b:_(i8) = G_TRUNC %y(i32)\n%i = G_INSERT %x, %b(i8), 8\n%e:_(i16) = G_EXTRACT %i(i32), 0\n"
                    "%r = G_ZEXT %e(i16)")
        text = [region_program.lean_inst(i) for i in region_program.program(doc).blocks[0][0]]
        self.assertEqual([s for s in text if ".extract" in s or ".insert" in s],
                         ["⟨32, 3, .insert 8 (.input 0 : Expr 32) (.input 2 : Expr 8)⟩",
                          "⟨16, 4, .extract 0 (.input 3 : Expr 32)⟩"])

    def test_the_range_of_a_constant_field(self):
        for op in ("G_UBFX", "G_SBFX"):
            for at, size, legal in ((0, 32, True), (31, 1, True), (4, 4, True), (4, 0, False), (32, 1, False),
                                    (31, 2, False), (1, 32, False), (-1, 2, False), (32, 0, False)):
                doc = graph(f"%r = {op} %x, #{at}, #{size}")
                with self.subTest(op=op, at=at, size=size):
                    if legal:
                        self.assertTrue(region_program.program(doc).blocks)
                    else:
                        with self.assertRaisesRegex(region_program.Unsupported, "unmodeled-opcode"):
                            region_program.program(doc)
            for operands in ("%y, #1", "#0, %y", "%y, %y"):
                insts = region_program.program(graph(f"%r = {op} %x, {operands}")).blocks[0][0]
                self.assertIn(".field " + str(op == "G_SBFX").lower(), region_program.lean_inst(insts[-2]))
            with self.assertRaises(Invalid):
                graph(f"%n:_(i8) = G_TRUNC %y(i32)\n%r = {op} %x, %y, %n(i8)")


def in_one_block(lines):
    """`run` has no branch."""
    return not any(x.startswith("G_BR") for x in lines)


def execute(lines, inputs, outside=None, states=None):
    """`run` for a function with one conditional branch (`field_cases.guarded`), and with one join (`field_cases.joined`)."""
    if in_one_block(lines):
        return run(lines, inputs, outside, states)
    at = next(k for k, x in enumerate(lines) if x.startswith("G_BRCOND"))
    compare, = [x for x in lines[:at] if "G_ICMP" in x]
    predicate, a, b = re.search(r"intpred\((\w+)\), (%\d+)\(i32\), (%\d+)", compare).groups()
    copies = {m[1]: inputs[m[2]] for x in lines if (m := re.match(r"(%\d+):_\(i32\) = COPY (\$\w+)", x))}
    copies |= {m[1]: int(m[2]) for x in lines if (m := re.match(r"(%\d+):_\(i32\) = G_CONSTANT i32 (\d+)", x))}
    x, y = copies[a], copies[b]
    if x is None:
        return test_flags.TRAP
    if predicate[0] == "s":
        x, y = (test_flags.signed(v, 32) for v in (x, y))
    taken = dict(ule=x <= y, ult=x < y, ugt=x > y, sle=x <= y, slt=x < y)[predicate]
    first, second = lines.index("bb.1:"), lines.index("bb.2:")
    head = [x for x in lines[:at] if x != compare]
    end = lines.index("bb.3:") if "bb.3:" in lines else len(lines)
    body = head + (lines[second + 1:end] if taken else lines[first + 1:second])
    # Each PHI of the join is a copy of the value from the arm that ran. No PHI reads another PHI here.
    came = "%bb.2" if taken else "%bb.1"
    for x in lines[end + 1:]:
        target, _, code = x.partition(" = G_PHI ")
        body.append(f"{target} = COPY {dict((b, v) for v, b in re.findall(r'(%[0-9]+)[(]i32[)], (%bb[.][0-9]+)', code))[came]}(i32)" if code else x)
    return run(body, inputs, outside, states)


class Cases(unittest.TestCase):
    def test_the_new_side_is_wrong_only_for_a_poison_input(self):
        cases = field_cases.build()
        values = (0, 1, 0x80, 0x12345678, (1 << 32) - 1)
        for name in field_cases.READS_MORE:
            def wrong(x, y):
                source, target = (run(c, test_flags.registers((x, y))) for c in cases[name][:2])
                return not test_flags.allowed(source, target)
            self.assertTrue(wrong(None, 1), name)
            self.assertFalse(any(itertools.starmap(wrong, itertools.product(values, values))), name)

    def test_the_expectations_agree_with_the_reference(self):
        """`execute` decides each pair on samples. A PROVED pair has no counterexample, a REFUTED pair has one.

        Both readings of a poison operand must give the same answer. No sample of a PROVED pair leaves a range. A
        REFUTED pair has a counterexample in which each operand is defined and in its range. An OPEN pair with a field
        that has operands from registers has no such counterexample.
        """
        rng = random.Random(5)
        samples = (*test_flags.SAMPLES, 4, 8, 16, 17, 29, 0x80, 0xab00, 0x12345678, 0x00ff0000, 0x00040004, 0xff000000)
        points = [*itertools.product(samples, samples), *((rng.getrandbits(32), rng.getrandbits(32)) for _ in range(200))]
        for name, (source, target, expected) in field_cases.build().items():
            if expected == flag_cases.OPEN and "dynamic" not in name and "unbounded" not in name:
                continue
            with self.subTest(name):
                good = decisive = False
                bad = outside = 0
                for p in points:
                    states = set()
                    wrong = [not test_flags.allowed(*(execute(x, test_flags.registers(p), r, states) for x in (source, target)))
                             for r in (None, test_flags.TRAP)]
                    bad += any(wrong)
                    outside += OUTSIDE in states
                    good |= not any(wrong)
                    decisive |= all(wrong) and states <= {INSIDE}
                self.assertEqual(decisive, expected == flag_cases.REFUTED)
                if expected in (flag_cases.PROVED, flag_cases.VALID):
                    self.assertEqual((bad, outside), (0, 0))
                elif expected == flag_cases.OPEN:
                    self.assertTrue(bad or outside)


@real_library_check
class Production(legal_pairs.Verified, test_flags.Pairs, unittest.TestCase):
    CASES = field_cases
    SHARDS = SHARDS

    def test_the_verdicts_agree_with_langref(self):
        """`Cases` checks the expectations. Here the input of each kernel theorem is a counterexample too."""
        for name, (source, target, expected) in self.cases.items():
            if expected == flag_cases.REFUTED:
                with self.subTest(name):
                    given = test_flags.registers((None, None)) | self.rows[name]["function"]["inputs"]
                    states = set()
                    for reading in (None, test_flags.TRAP):
                        self.assertFalse(test_flags.allowed(*(execute(x, given, reading, states) for x in (source, target))),
                                         given)
                    self.assertLessEqual(states, {INSIDE}, given)

    def test_the_theorem_has_the_range(self):
        """A claim about a field from registers is the claim with the range. Without a range proof, the reason says so."""
        for name in ("ubfx_dynamic_both", "sbfx_dynamic_guard", "real_ubfx_s64"):
            self.assertRegex(self.rows[name]["function"]["theorem"], r"^GMIR\.Program\.RefinesInRange ", name)
        for name in ("ubfx_dynamic_offset_wrong_size", "sbfx_dynamic_guard_wrong", "dynamic_field_sign"):
            self.assertRegex(self.rows[name]["function"]["theorem"], r"^GMIR\.Program\.RefutedInRange ", name)
        for name in ("ubfx_dynamic_offset_unbounded", "sbfx_dynamic_guard_too_large", "ubfx_dynamic_size_can_be_zero",
                     "real_sbfx_s64_unbounded"):
            self.assertIn("unspecified-result: no proof that each operand of G_", json.dumps(self.rows[name]), name)

    def test_evidence_with_another_offset_is_rejected(self):
        """A graph with another offset, with correct digests, is not a graph of the captured MIR."""
        for name, side in (("insert_lowered_wrong_offset", "old"), ("extract_high_off_by_one", "old")):
            path, = self.root.glob(f"*/out/evidence/*-{name}")
            before = {p: p.read_bytes() for p in path.iterdir() if p.is_file()}

            def change(doc):
                ins, = [x for x in doc["instrs"] if x["opKey"].startswith(("G_INSERT:", "G_EXTRACT:"))]
                op, at = ins["opKey"].split(":")
                ins["opKey"] = f"{op}:{int(at) - 1}"
            try:
                edit(path, f"graph.{side}.json", change)
                reseal(path)
                with self.subTest(name), self.assertRaises(
                        (region_replay.RegionError, region_replay.proof.Rejected)):
                    region_replay.strict(path)
            finally:
                for p, data in before.items():
                    p.write_bytes(data)

    def test_a_statement_that_needs_the_range_is_no_verdict_alone(self):
        """The certificate of a region with a field from registers is correct, but only a function claim shows the range."""
        path, = self.root.glob("*/out/evidence/*-ubfx_dynamic_both")
        found = [p for p in path.glob("*.gmir") if "partial results" in json.loads(p.read_bytes())["body"]["rewrite"]]
        self.assertTrue(found)
        text, plain = found[0].with_suffix(".mir"), self.root / "plain.mir"
        plain.write_text(text.read_text().replace("partial results\n", "", 1))
        for args, reason in ((("replay", found[0]), "unspecified-result"), (("replay", found[0], "--rewrite", text), "unspecified-result"),
                             (("export-lean", text), "unspecified-result"), (("verify", text), "unspecified-result"),
                             (("prove", text), "unspecified-result"), (("verify", plain), "variable bitfield range")):
            with self.subTest(args[0], reason=reason):
                run = gmir(*args)
                self.assertEqual(run.returncode, 3, run.stdout + run.stderr)
                answer = json.loads(run.stdout)
                answer = answer["results"][0] if "results" in answer else answer
                self.assertEqual(answer["status"], "UNSUPPORTED")
                self.assertIn(reason, answer["reason"])

    def test_an_illegal_constant_range_is_invalid_input(self):
        """27B03: the decoder rejects the region, and the function is UNSUPPORTED with the reason of the region. It is no claim."""
        names = [n for n in self.cases if n.startswith(("ubfx_", "sbfx_")) and self.rows[n]["status"] == "UNSUPPORTED"
                 and self.rows[n]["reason"] == "bitfield range"
                 and [r["status"] for r in self.rows[n]["regions"]] == ["INVALID_INPUT"]]
        for key in ("ubfx", "sbfx"):
            for name in ("size_zero", "offset_at_width", "past_the_end", "sum_wraps"):
                self.assertIn(f"{key}_{name}", names)
        for name, row in self.rows.items():
            if row["status"] == "REGIONS_PROVED":
                self.assertEqual({r["status"] for r in row["regions"]}, {"REGION_PROVED"}, name)

    def test_a_local_counterexample_with_poison_is_not_a_function_refutation(self):
        for name in field_cases.READS_MORE:
            row = self.rows[name]
            self.assertEqual((row["status"], row["witnesses"], row.get("function")), ("REGIONS_REFUTED", [], None), name)
            values = [v[0] for r in row["regions"] for v in r["counterexample"]["witness"].values()]
            self.assertIn("poison", values, name)

    def test_the_operation_is_in_the_theorem(self):
        for name, want in dict(real_insert_s64_s32_16=".insert 16", extract_i96=".extract 32").items():
            path, = self.root.glob(f"*/out/evidence/*-{name}")
            doc = json.loads((path / "graph.old.json").read_bytes())
            text = "".join(map(region_program.lean_inst, region_program.program(doc).blocks[0][0]))
            self.assertEqual(text.count(want), 1, name)


if __name__ == "__main__":
    unittest.main()
