"""The final acceptance of Phase 2.8 that no other module has (28D09.3, 28D10.1, 28D10.3, and the interface for Phase 2.9).

* `Lanes`: a vector in an entry register. A counterexample selects each lane. Two views of one register give no counterexample.
* `Bits`: the interface for Phase 2.9. The memory keeps the exact bits of each floating-point number.
* `Frames`: an address below or behind an object of the function gives no access to it.
* `Entries`: `diff`, `diff --forward`, `offline` and `pass` make one claim about a function with memory.
* `OtherTarget`: a function of AArch64 with memory has no verdict, or a verdict that is correct and that strict replay accepts.
"""
from collections import Counter
from pathlib import Path
import tempfile
import unittest

# This import gives the path of the product modules.
from byte_model import run, ModelPairs, select
import acceptance_cases
import bulk_cases
import memory_cases
import native_report
import region_fixtures as fx
import store_cases
import test_memory
import test_stores
from flag_cases import PROVED, REFUTED
from slots import each
from test_entry_parity import FIELDS, FORWARD, claims, replayed, statements
from test_regions import gmir

CASES = acceptance_cases.build()
KERNEL = fx.ROOT / "tests/gmir/fixtures/memory-only-kernel"
CLAIMS = {PROVED, REFUTED}
MODEL = dict(model="sequential", scope="one-execution-context", interference="no-other-agent")


@fx.real_library_check
class Lanes(ModelPairs, unittest.TestCase):
    TABLE, IDS = acceptance_cases, ("lanes",)

    def test_the_counterexample_selects_lanes(self):
        for name, place in (("lanes_wrong", "$vgpr8_vgpr9"), ("lanes_result_wrong", "$vgpr16_vgpr17")):
            if name in self.gaps:
                continue
            inputs, _ = self.witness(name)
            values = [inputs.get(f"{place}[{k}:2xi32]") for k in range(2)]
            self.assertNotEqual(*values, name)

    def test_two_views_of_one_register_have_no_verdict(self):
        for name in ("view_of_a_part", "view_of_another_shape"):
            self.unsupported(name, self.rows[name])


@fx.real_library_check
class Bits(ModelPairs, unittest.TestCase):
    TABLE, IDS = acceptance_cases, ("bits",)


@fx.real_library_check
class Frames(ModelPairs, unittest.TestCase):
    """A store below the base, across the base, or behind the end of an object of the function is undefined behavior."""
    TABLE, IDS = acceptance_cases, ("frames",)
    SHARDS = 3


@fx.real_library_check
class Entries(unittest.TestCase):
    """28D10.1: one meaning for each command."""
    PAIRS = dict(forward_apart=memory_cases, adjacent_byte=memory_cases, frame_forward=memory_cases, branch_used=memory_cases,
                 order_apart=store_cases, copy_two=bulk_cases, copy_first_byte=bulk_cases)

    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        cls.pairs = {n: t.build()[n] for n, t in cls.PAIRS.items()}
        texts = {k: store_cases.module({n: p[i] for n, p in cls.pairs.items()}) for i, k in enumerate(("before", "after"))}
        for k, text in texts.items():
            (cls.root / (k + ".mir")).write_text(text)
        files = [cls.root / (k + ".mir") for k in texts]
        commands = dict(both=["diff", *files], forward=["diff", *files, "--forward"],
                        offline=["offline", fx.offline(cls.root / "saved", dict(base=texts))])
        if fx.LLC:
            run = "llc -mtriple=amdgcn-amd-amdhsa -mcpu=gfx1250 -mattr=+wavefrontsize32 -run-pass=amdgpu-prelegalizer-combiner %s"
            commands["pass"] = ["pass", KERNEL / "input.mir", "--run", run]
        cls.out = {k: cls.root / k for k in commands}

        each(lambda k: native_report.completed(gmir(*commands[k], "--output", cls.out[k])), commands)

    def compare(self, tables, key):
        rows = {k: t[key] for k, t in tables.items()}
        name, first = next(iter(rows.items()))
        for k, row in rows.items():
            self.assertEqual([row[f] for f in FIELDS], [first[f] for f in FIELDS], (k, key))
            # A function without a verdict has no Lean file. Each command must agree on this, and it is never a claim.
            made = statements(self.out[k], row)
            self.assertEqual(made, statements(self.out[name], first), (k, key))
            self.assertEqual(made is not None, row["status"] in CLAIMS, (k, key))
        return first

    def test_the_function_commands_make_one_claim(self):
        tables = {k: claims(self.out[k]) for k in ("forward", "both", "offline")}
        for name, (_, _, want) in self.pairs.items():
            with self.subTest(name):
                row = self.compare(tables, (name, FORWARD))
                self.assertEqual((row["status"], row["scope"]), (want, "Function"))
                self.assertEqual({k: row["memory"][k] for k in MODEL}, MODEL)

    def test_strict_replay_accepts_each_command(self):
        names = "forward", "both", "offline"
        for name, answer in zip(names, each(lambda k: replayed(self.out[k]), names)):
            with self.subTest(name):
                self.assertEqual(answer, Counter(x["status"] for x in native_report.functions(self.out[name]).values()))

    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_the_output_of_a_pass(self):
        """`pass` runs the compiler. `diff` and `offline` get its two outputs."""
        sides = {k: (self.out["pass"] / f"{side}.mir").read_text() for k, side in (("before", "old"), ("after", "new"))}
        for k, text in sides.items():
            (self.root / f"pass.{k}.mir").write_text(text)
        commands = dict(pass_diff=["diff", self.root / "pass.before.mir", self.root / "pass.after.mir", "--forward"],
                        pass_offline=["offline", fx.offline(self.root / "pass-saved", dict(base=sides), name="amdgpu-prelegalizer-combiner")])
        self.out.update({k: self.root / k for k in commands})
        for done in each(lambda k: gmir(*commands[k], "--output", self.out[k]), commands):
            native_report.completed(done)
        tables = {k: claims(self.out[k]) for k in ("pass", *commands)}
        changed = tables["pass"].keys()
        self.assertIn(("shuffle_vector_to_copy", FORWARD), changed)
        for key in changed:
            self.compare(tables, key)
        self.assertEqual(tables["pass"]["shuffle_vector_to_copy", FORWARD]["status"], PROVED)
        for name, answer in zip(tables, each(lambda k: replayed(self.out[k]), tables)):
            with self.subTest(name):
                self.assertEqual(answer, Counter(x["status"] for x in native_report.functions(self.out[name]).values()))


@fx.real_library_check
class OtherTarget(unittest.TestCase):
    """28D09.3, "by scope decision 1 of the user: a result, or no verdict". A result must be the correct one."""
    LAYOUT = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32"
    HEAD = "%0:_(p0) = COPY $x0\n%1:_(s32) = COPY $w1\nG_STORE %1(s32), %0(p0) :: (store (s32))\n"
    LOAD = HEAD + "%2:_(s32) = G_LOAD %0(p0) :: (load (s32))\n$w0 = COPY %2(s32)\nRET_ReallyLR implicit $w0"
    PAIRS = dict(right=(LOAD, HEAD + "$w0 = COPY %1(s32)\nRET_ReallyLR implicit $w0"),
                 wrong=(LOAD, HEAD + "%2:_(s32) = G_CONSTANT i32 7\n$w0 = COPY %2(s32)\nRET_ReallyLR implicit $w0"),
                 indexed=("%0:_(p0) = COPY $x0\n%1:_(s32) = COPY $w1\n%2:_(s64) = G_CONSTANT i64 4\n%3:_(p0) = G_PTR_ADD %0, %2(s64)\n"
                          "G_STORE %1(s32), %3(p0) :: (store (s32))\n$x0 = COPY %3(p0)\nRET_ReallyLR implicit $x0",
                          "%0:_(p0) = COPY $x0\n%1:_(s32) = COPY $w1\n%2:_(s64) = G_CONSTANT i64 4\n"
                          "%3:_(p0) = G_INDEXED_STORE %1(s32), %0, %2(s64), 1 :: (store (s32))\n$x0 = COPY %3(p0)\nRET_ReallyLR implicit $x0"))

    WANT = dict(right=PROVED, wrong=REFUTED, indexed=PROVED)

    def test_a_function_with_memory_has_a_correct_verdict_or_none(self):
        with tempfile.TemporaryDirectory() as tmp:
            for i, k in enumerate(("before", "after")):
                text = fx.module({n: p[i] for n, p in self.PAIRS.items()}, cpu="generic", features="", triple="aarch64-unknown-linux-gnu")
                self.assertEqual(text.count(fx.LAYOUT), 1)
                (Path(tmp) / f"{k}.mir").write_text(text.replace(fx.LAYOUT, self.LAYOUT))
            done = gmir("diff", Path(tmp) / "before.mir", Path(tmp) / "after.mir", "--forward", "--output", Path(tmp) / "out")
            native_report.completed(done)
            rows = native_report.functions(Path(tmp) / "out")
            self.assertEqual(replayed(Path(tmp) / "out"), Counter(row["status"] for row in rows.values()))
        self.assertEqual(rows.keys(), self.PAIRS.keys())
        for name, row in rows.items():
            with self.subTest(name):
                if row["status"] in native_report.OPEN:
                    self.assertTrue(row["reason"])
                    self.assertIsNone(row["function"])
                else:
                    self.assertEqual((row["status"], row["scope"]), (self.WANT[name], "Function"))
                    self.assertTrue(native_report.stated(row["function"]), row["function"]["theorem"])


class Table(unittest.TestCase):
    def test_result_register_has_distinct_entry_lanes(self):
        inputs, cells, rights = test_memory.word_state()
        inputs["$vgpr16_vgpr17"] = (9 << 32) | 7
        old, new, expected = CASES["lanes_result_wrong_result"]
        self.assertEqual(expected, REFUTED)
        self.assertEqual([run(x, test_memory.State(inputs, cells, rights))[0] for x in (old, new)], [9, 7])

    def test_each_pair_is_in_a_class(self):
        self.assertEqual(set(select(acceptance_cases, acceptance_cases.ID)), set(CASES))


class Verifier(test_stores.Verifier):
    """MachineVerifier of the pin accepts both sides of each pair."""
    TABLE = acceptance_cases


if __name__ == "__main__":
    unittest.main()
