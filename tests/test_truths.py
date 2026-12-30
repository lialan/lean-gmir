"""Truth values with more than one bit, `samesign` and `unpredictable` in production (Phase 2.7, 27B08, 27B13 and 27B16).

`run` interprets the MIR text with its blocks and uses nothing of the pipeline. A condition or a carry input that is not 0 or
1 has no single meaning at the pin (docs/families/truths.md). `run` then says UNSPECIFIED, and such a run decides nothing.
"""
import json
import re
import unittest

import legal_mir
import legal_pairs
import native_report
import region_fixtures as fx
import region_capture
import region_program
import region_replay
import test_flags
import truth_cases
from region_core.canon import RegionError
from region_core.exec import POISON
from test_region_replay import edit, reseal
from test_scalar_domains import reference
from truth_cases import OPEN, PROVED, REFUTED

UNDEFINED, UNSPECIFIED, DIVERGES = "undefined", "unspecified", "diverges"
STEPS = 100     # Block visits. The loops of the cases halve a 32-bit register, so a longer run repeats a state.


class Stop(Exception):
    """The run ends without an output: one of the three words above."""


TYPE = r"<\d+ x \w+>|\w+"


def width(ty):
    """The width of a scalar, or of one lane."""
    return int(re.fullmatch(r"(?:<\d+ x )?[si](\d+)>?", ty)[1])


def truth(value):
    """A condition or a carry input. Poison is undefined behavior for a branch only, so the caller handles it."""
    if value not in (0, 1, None):
        raise Stop(UNSPECIFIED)
    return value


def split(lines):
    """The lines of each block, by its number."""
    blocks, now = {}, None
    for line in lines:
        if m := re.match(r"bb\.(\d+):$", line):
            now = blocks.setdefault(int(m[1]), [])
        elif line and not line.startswith(("liveins:", "successors:")):
            now.append(line)
    return blocks


def apply(code, outs, args, sizes):
    """The results of one operation. None is poison."""
    op = re.match(r"(?:[a-z]+ )*([A-Z_0-9]+)", code)[1]
    if op == "COPY":
        return args
    if op == "G_BUILD_VECTOR":
        return [tuple(args)]
    if any(type(a) is tuple for a in args):
        if op == "G_UNMERGE_VALUES":
            return list(args[0])
        if op == "G_SHUFFLE_VECTOR":
            return [tuple((args[0] + args[1])[int(k)] for k in re.search(r"shufflemask\((.*)\)", code)[1].split(","))]
        # Each lane alone. A scalar condition is the condition of each lane.
        count, = {len(a) for a in args if type(a) is tuple}
        rows = [apply(code, outs, [a[k] if type(a) is tuple else a for a in args], sizes) for k in range(count)]
        return [tuple(x) for x in zip(*rows)]
    if op == "G_CONSTANT":
        return [int(code.split()[-1]) % (1 << outs[0])]
    if op == "G_ICMP":
        found, = reference("G_ICMP:" + re.search(r"intpred\((\w+)\)", code)[1], sizes, [1], args)
        if code.startswith("samesign") and None not in args and args[0] >> sizes[0] - 1 != args[1] >> sizes[1] - 1:
            return [None]
        return [found]      # The scalar boolean content of the target is zero or one.
    if op == "G_SELECT":
        c = truth(args[0])
        return [None if c is None else args[1] if c else args[2]]
    if op in ("G_MERGE_VALUES", "G_UNMERGE_VALUES"):
        if None in args:
            return [None] * len(outs)
        whole = sum(v << sizes[0] * k for k, v in enumerate(args))
        return [whole >> outs[0] * k & (1 << outs[0]) - 1 for k in range(len(outs))]
    if re.fullmatch(r"G_[US](ADD|SUB|MUL)[OE]", op):
        args = [*args[:2], *map(truth, args[2:])]
        return list(reference(op, [*sizes[:2], *(1 for _ in sizes[2:])], [outs[0], 1], args))
    return list(reference(op, sizes, outs, args))


def run(lines, given):
    """The output registers of the function, or the reason why there are none."""
    blocks, regs, sizes, state, written, at, before = split(lines), {}, {}, dict(given), {}, 0, None
    try:
        for _ in range(STEPS):
            following, phis = None, {}
            for line in blocks[at]:
                target, _, code = line.rpartition(" = ")
                if code.startswith("G_PHI"):
                    name, ty = re.fullmatch(r"(%\w+):_\((\w+)\)", target).groups()
                    value, = (v for v, b in re.findall(r"(%\d+)\(\w+\), %bb\.(\d+)", code) if int(b) == before)
                    phis[name], sizes[name] = regs[value], width(ty)
                    continue
                regs.update(phis)
                phis = {}
                if m := re.match(r"G_BRCOND (%\w+)\(\w+\), %bb\.(\d+)", line):
                    c = truth(regs[m[1]])
                    if c is None:
                        raise Stop(UNDEFINED)
                    if c:
                        following = int(m[2])
                        break
                elif m := re.match(r"G_BR %bb\.(\d+)", line):
                    following = int(m[1])
                    break
                elif line.startswith("S_ENDPGM"):
                    return written
                elif target.startswith("$"):
                    written[target] = regs[re.search(r"%\w+", code)[0]]
                elif target:
                    defs = re.findall(rf"(%\w+):_\(({TYPE})\)", target)
                    names = re.findall(r"%\w+|\$\w+", code)
                    args = [state[n] if n[0] == "$" else regs[n] for n in names]
                    outs = [width(t) for _, t in defs]
                    found = apply(code, outs, args, [32 if n[0] == "$" else sizes[n] for n in names])
                    for (n, _), w, v in zip(defs, outs, found, strict=True):
                        assert all(x is None or 0 <= x < 1 << w for x in (v if type(v) is tuple else [v])), (line, v)
                        regs[n], sizes[n] = v, w
                else:
                    raise AssertionError(line)
            assert following is not None, at
            before, at = at, following
        return DIVERGES
    except Stop as exc:
        return exc.args[0]


def allowed(source, target):
    """The target result refines the source result, or None if one of the runs has no single meaning."""
    if UNSPECIFIED in (source, target):
        return None
    if source == UNDEFINED or type(source) is str or type(target) is str:
        return source == UNDEFINED or source == target
    return source.keys() == target.keys() and all(v in (None, target[k]) for k, v in source.items())


def registers(values):
    return {f"$vgpr{k}": v for k, v in enumerate(values)}


class Reference(unittest.TestCase):
    def test_wide_select_ignores_only_the_unselected_poison(self):
        source, target, _ = truth_cases.build()["select_compared"]
        for lines in (source, target):
            self.assertEqual(run(lines, registers((1, 2, None))), {"$vgpr0": 1})
            self.assertEqual(run(lines, registers((2, 2, None))), {"$vgpr0": None})
            self.assertEqual(run(lines, registers((None, 2, 9))), {"$vgpr0": None})

    def test_wide_branch_requires_a_defined_boolean(self):
        source, _, _ = truth_cases.build()["branch_free"]
        self.assertEqual(run(source, registers((3, 1, 1))), {"$vgpr0": 4})
        self.assertEqual(run(source, registers((3, 1, 0))), {"$vgpr0": 2})
        self.assertEqual(run(source, registers((3, 1, None))), UNDEFINED)
        self.assertEqual(run(source, registers((3, 1, 2))), UNSPECIFIED)

    def test_the_expected_verdicts(self):
        given = registers((1, 2, 0))
        for name, (source, target, expected) in truth_cases.build().items():
            if expected == PROVED:
                with self.subTest(name):
                    self.assertTrue(allowed(run(source, given), run(target, given)))

    def test_a_truth_value_is_not_all_ones(self):
        """The register of a true comparison is 1, and the one of `G_SEXT` is all ones."""
        source, target, _ = truth_cases.build()["icmp_sign_extended"]
        given = registers((1, 2, 0))
        self.assertEqual((run(source, given), run(target, given)), ({"$vgpr0": 1}, {"$vgpr0": 0xffffffff}))


class Reader(unittest.TestCase):
    @staticmethod
    def graph(code, **form):
        return region_replay.project(fx.module({"f": code}, **form), "f", "old")[2].doc

    def test_the_rows(self):
        """A wide operand is `TRUTH`, a wide result is an extension, and a one-bit form does not change."""
        cases = truth_cases.build()
        for name, side, want in (("select_compared", 0, ["TRUTH", "G_ZEXT"]), ("select_compared", 1, []),
                                 ("branch_compared", 0, ["TRUTH", "G_ZEXT"]), ("branch_compared", 1, []),
                                 ("uadde", 0, ["TRUTH", "G_ZEXT"]), ("uaddo", 0, ["G_ZEXT"]),
                                 ("lanes_icmp", 0, ["G_ZEXT"] * 2), ("lanes_select_each", 0, ["TRUTH", "G_ZEXT"] * 2),
                                 ("uadde_lanes", 0, ["TRUTH", "G_ZEXT"] * 2)):
            keys = [x["opKey"] for x in self.graph(cases[name][side])["instrs"]]
            with self.subTest(name, side=side):
                self.assertEqual(sorted(k for k in keys if k in ("TRUTH", "G_ZEXT")), sorted(want))

    def test_a_lane_needs_the_vector_content_of_the_target(self):
        """AArch64ISelLowering.cpp: a true lane is all ones there, and a true scalar is 1. So only the scalar has a rule."""
        arm = dict(triple="aarch64-unknown-linux-gnu", cpu="generic", features="")
        cases = truth_cases.build()
        for name in ("lanes_icmp", "lanes_select_each", "uaddo_lanes", "uadde_lanes"):
            with self.subTest(name):
                graph = self.graph(cases[name][0], **arm)
                self.assertNotIn("TRUTH", [x["opKey"] for x in graph["instrs"]])
                with self.assertRaises(region_program.Unsupported):
                    region_program.Program(graph)
        self.assertIn("TRUTH", [x["opKey"] for x in self.graph(cases["select_masked"][0], **arm)["instrs"]])

    def test_a_target_without_the_boolean_content_has_a_gap(self):
        """The reader knows the content for AMDGPU and AArch64. For another target a wide condition has no meaning."""
        graph = self.graph(truth_cases.build()["branch_compared"][0], triple="riscv64-unknown-elf", cpu="generic", features="")
        self.assertNotIn("TRUTH", [x["opKey"] for x in graph["instrs"]])
        self.assertTrue(graph["unknowns"])

    def test_a_capture_is_compared_without_a_source(self):
        """`region_capture` reads a function without its module. A wide truth value must not stop it or hide a change."""
        for name in ("select_compared", "branch_compared", "uadde", "uaddo"):
            source, target, _ = truth_cases.build()[name]
            text, other = fx.module({"f": source}), fx.module({"f": target})
            with self.subTest(name):
                self.assertTrue(region_capture.same_function(text, text, "f"))
                self.assertFalse(region_capture.same_function(text, other, "f"))


@fx.real_library_check
class Production(legal_pairs.Verified, test_flags.Pairs, unittest.TestCase):
    CASES = truth_cases
    SHARDS = 8

    def test_the_verdicts_agree_with_langref(self):
        """The input of each kernel refutation is a counterexample of `run`, and no operand there is outside the range."""
        for name, (source, target, expected) in self.cases.items():
            if expected == REFUTED:
                given = registers((None,) * 3)
                given.update({k: None if v == POISON else v for k, v in self.rows[name]["function"]["inputs"].items()})
                with self.subTest(name):
                    self.assertIs(allowed(run(source, given), run(target, given)), False, given)

    @native_report.retired("the theorem names RefinesInRangeOn and RefutedInRangeOn")
    def test_the_claim_has_the_range(self):
        for name, want in (("select_masked", "GMIR.Program.RefinesInRangeOn "), ("select_free_wrong", "GMIR.Program.RefutedInRangeOn "),
                           ("branch_loop", "GMIR.Program.RefinesInRangeOn "), ("uaddo", "GMIR.Program.RefinesOn ")):
            with self.subTest(name):
                self.assertIn(want, self.rows[name]["function"]["theorem"])
        for name, (_, _, expected) in self.cases.items():
            if expected == OPEN:
                with self.subTest(name):
                    self.assertIn("unspecified-result", json.dumps(self.rows[name]))

    @native_report.retired(native_report.DOCUMENTS)
    def test_evidence_without_the_range_is_rejected(self):
        """`G_TRUNC` has the same value as `TRUTH` and no range. A graph with it is no graph of the captured MIR."""
        for name in ("select_masked", "branch_loop"):
            path, = self.root.glob(f"*/out/evidence/*-{name}")

            def total(doc):
                found = [x for x in doc["instrs"] if x["opKey"] == "TRUTH"]
                self.assertTrue(found)
                for x in found:
                    x["opKey"] = "G_TRUNC"
            before = {p: p.read_bytes() for p in path.iterdir() if p.is_file()}
            try:
                edit(path, "graph.old.json", total)
                reseal(path)
                with self.subTest(name), self.assertRaises((RegionError, region_replay.proof.Rejected)):
                    region_replay.strict(path)
            finally:
                for p, data in before.items():
                    p.write_bytes(data)


class Verifier(unittest.TestCase):
    """`legal_pairs.Verified` checks the files of each production test. Here are the inputs that this check must reject."""

    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_the_check_finds_each_illegal_form(self):
        body = {"f": truth_cases.build()["select_masked"][0]}
        text = legal_pairs.text(body)
        self.assertIsNone(legal_mir.errors(fx.LLC, text))
        self.assertEqual(legal_pairs.faults(text), [])
        entry = "    liveins: $vgpr0, $vgpr1, $vgpr2\n"
        listed = "liveins:\n  - { reg: '$vgpr0' }\n  - { reg: '$vgpr1' }\n  - { reg: '$vgpr2' }\n"
        self.assertEqual((text.count(entry), text.count(listed)), (1, 1), text)
        for name, changed in dict(no_function_list=text.replace(listed, ""), short_function_list=text.replace("  - { reg: '$vgpr2' }\n", ""),
                                  two_entry_lists=text.replace(entry, entry * 2), no_entry_list=text.replace(entry, ""),
                                  legalized=text.replace("legalized:       false", "legalized:       true"),
                                  the_table=fx.module(body)).items():
            with self.subTest(name):
                self.assertNotEqual(changed, text)
                self.assertEqual(len(legal_pairs.faults(changed)) > 0, True)
        self.assertIn("undefined physical register", legal_mir.errors(fx.LLC, text.replace(entry, "")))


if __name__ == "__main__":
    unittest.main()
