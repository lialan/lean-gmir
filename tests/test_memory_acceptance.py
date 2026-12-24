"""The final acceptance of Phase 2.8 that no other module has (28D09.3, 28D10.1, 28D10.3, and the interface for Phase 2.9).

* `Lanes`: a vector in an entry register. A counterexample selects each lane. Two views of one register give no counterexample.
* `Bits`: the interface for Phase 2.9. The memory keeps the exact bits of each floating-point number.
* `Frames`: an address below or behind an object of the function gives no access to it.
* `Entries`: `diff`, `diff --forward`, `offline` and `pass` make one claim about a function with memory.
* `Cache`: functions with and without memory use one proof cache. A stored proof changes no verdict.
* `OtherTarget`: a function of AArch64 with memory has no verdict, because the memory model has the address spaces of AMDGPU only.
"""
from collections import Counter
import json
import os
from pathlib import Path
import tempfile
import unittest

# This import gives the path of the product modules.
from byte_model import ModelPairs, model_check, select
import acceptance_cases
import bulk_cases
import memory_cases
import region_fixtures as fx
import region_memory
import region_replay
import store_cases
import test_stores
from flag_cases import PROVED, REFUTED
from slots import each
from test_entry_parity import FIELDS, FORWARD, claims, replayed, statements
from test_regions import gmir

CASES = acceptance_cases.build()
KERNEL = fx.ROOT / "tests/gmir/fixtures/memory-only-kernel"
CLAIMS = {PROVED, REFUTED}


@fx.real_library_check
class Lanes(ModelPairs, unittest.TestCase):
    TABLE, IDS = acceptance_cases, ("lanes",)

    def test_the_counterexample_selects_lanes(self):
        for name, place in (("lanes_wrong", "$vgpr8_vgpr9"), ("lanes_result_wrong", "$vgpr16_vgpr17")):
            inputs, _ = self.witness(name)
            values = [inputs[f"{place}[{k}:2xi32]"] for k in range(2)]
            self.assertNotEqual(*values, name)

    def test_two_views_of_one_register_have_no_verdict(self):
        for name in ("view_of_a_part", "view_of_another_shape"):
            row = self.all[1][name]
            self.assertNotIn(row["status"], CLAIMS, name)
            self.assertIn("register-", json.dumps(row), name)

    def test_the_checker_refuses_a_state_with_two_views(self):
        """The proposal of a search is not trusted. The renderer has its own check of the entry registers."""
        names = ["$vgpr8_vgpr9[0:2xi32]", "$vgpr8_vgpr9[1:2xi32]"]
        self.assertFalse(region_memory.clashing(names))
        for other in ("$vgpr9", "$vgpr8_vgpr9", "$vgpr8_vgpr9[0:4xi16]", "$unknown"):
            pair = region_memory.clashing(["$vgpr0", *names, other])
            # The answer has the two registers that share storage, so the message of the renderer names no other one.
            self.assertIn(other, pair)
            self.assertNotEqual(*pair)
            self.assertNotIn("$vgpr0", pair if other != "$unknown" else ())


@fx.real_library_check
class Bits(ModelPairs, unittest.TestCase):
    TABLE, IDS = acceptance_cases, ("bits",)

    def test_the_program_has_the_exact_access(self):
        """Phase 2.9 needs the size, the alignment, the space and the bytes of each access in the program that Lean checks."""
        found = {}
        for name in ("bits_half", "bits_single_local", "bits_single_frame", "bits_double"):
            graph = json.loads((self.evidence(name) / "graph.old.json").read_bytes())
            found[name] = [(e["kind"], e["place"][0], e["size"], e["align"]) for e in region_memory.effects(graph).values()]
        self.assertEqual(found, dict(
            bits_half=[("store", "space", 2, 2), ("load", "space", 2, 2)], bits_single_local=[("store", "space", 4, 4), ("load", "space", 4, 4)],
            bits_single_frame=[("store", "frame", 4, 4), ("load", "frame", 4, 4)], bits_double=[("store", "space", 8, 8), ("load", "space", 4, 4)]))

    def test_the_contract_has_what_the_next_phase_needs(self):
        made = json.loads((self.evidence("bits_single") / "contract.json").read_bytes())
        self.assertEqual((made["memory"]["interference"], made["memory"]["observed"]), ("no-other-agent", region_memory.OBSERVED))
        self.assertEqual(len(made["observations"]), 1)     # The register and the memory are one observation (28A12).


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
            commands["pass"] = ["pass", KERNEL / "input.mir", "--llc", fx.LLC, "--run", run]
        cls.out = {k: cls.root / k for k in commands}

        def one(name):
            done = gmir(*commands[name], "--output", cls.out[name])
            if done.returncode:
                raise AssertionError(done.stdout + done.stderr)
        each(one, commands)

    def compare(self, tables, key):
        rows = {k: t[key] for k, t in tables.items()}
        name, first = next(iter(rows.items()))
        for k, row in rows.items():
            self.assertEqual([row[f] for f in FIELDS], [first[f] for f in FIELDS], (k, key))
            # A function that has no model has no statement. Each command must agree on this, and it is never a claim.
            made = [(self.out[n] / r["path"] / "instances.json").is_file() for n, r in ((k, row), (name, first))]
            self.assertEqual(made[0], made[1], (k, key))
            self.assertTrue(made[0] or row["status"] not in CLAIMS, (k, key))
            if made[0]:
                self.assertEqual(statements(self.out[k], row), statements(self.out[name], first), (k, key))
        return first

    def test_the_function_commands_make_one_claim(self):
        tables = {k: claims(self.out[k]) for k in ("forward", "both", "offline")}
        for name, (_, _, want) in self.pairs.items():
            with self.subTest(name):
                row = self.compare(tables, (name, FORWARD))
                self.assertEqual((row["status"], row["basis"]), (want, dict(PROVED="function-theorem", REFUTED="function-refutation")[want]))
                contract = statements(self.out["forward"], row)["contract"]
                self.assertEqual({k: contract["memory"][k] for k in region_memory.MODEL}, region_memory.MODEL)

    def test_strict_replay_accepts_each_command(self):
        names = [n for n in self.out if n != "pass"]
        for name, answer in zip(names, each(region_replay.strict, [self.out[n] for n in names])):
            with self.subTest(name):
                self.assertEqual(replayed(self, answer), Counter(x["status"] for x in claims(self.out[name]).values()))

    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_the_output_of_a_pass(self):
        """`pass` runs the compiler. `diff` and `offline` get its two outputs."""
        sides = {k: (self.out["pass"] / f"0-{side}.mir").read_text() for k, side in (("before", "base"), ("after", "head"))}
        for k, text in sides.items():
            (self.root / f"pass.{k}.mir").write_text(text)
        commands = dict(pass_diff=["diff", self.root / "pass.before.mir", self.root / "pass.after.mir", "--forward"],
                        pass_offline=["offline", fx.offline(self.root / "pass-saved", dict(base=sides), name="amdgpu-prelegalizer-combiner")])
        self.out.update({k: self.root / k for k in commands})
        for done in each(lambda k: gmir(*commands[k], "--output", self.out[k]), commands):
            self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        tables = {k: claims(self.out[k]) for k in ("pass", *commands)}
        changed = {k for k, row in tables["pass"].items() if row["status"] != "NO_GMIR_CHANGE"}
        self.assertIn(("shuffle_vector_to_copy", FORWARD), changed)
        for key in changed:
            self.compare(tables, key)
        self.assertEqual(tables["pass"]["shuffle_vector_to_copy", FORWARD]["status"], PROVED)
        for name, answer in zip(tables, each(region_replay.strict, [self.out[k] for k in tables])):
            with self.subTest(name):
                self.assertEqual(replayed(self, answer), Counter(x["status"] for x in tables[name].values()))


@fx.real_library_check
class Cache(unittest.TestCase):
    """28D10.3: a function without memory, then functions with memory that have the same changed region, with one cache."""
    WIDE = "%k = 8\n%m:_(i32) = G_MUL %x, %k\n"
    SHIFT = "%k = 3\n%m:_(i32) = G_SHL %x, %k(i32)\n"
    END = "%r:_(i32) = G_ADD %m, %y\n"
    STORE = "store i32 %m, %p\n"

    def run_pair(self, name, sides, cache):
        where = self.root / name
        where.mkdir()
        for k, side in zip(("before", "after"), sides):
            (where / f"{k}.mir").write_text(store_cases.module({"f": memory_cases.lines(side)}))
        env = {k: v for k, v in os.environ.items() if k not in ("GMIR_CACHE", "GMIR_CHUNK_CACHE")}
        if cache:
            env.update(GMIR_CACHE=str(self.root / "proofs"), GMIR_CHUNK_CACHE=str(self.root / "chunks"))
        done = gmir("diff", where / "before.mir", where / "after.mir", "--forward", "--output", where / "out", env=env)
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        claim, = claims(where / "out").values()
        return json.loads((where / "out/report.json").read_text()), claim, statements(where / "out", claim)

    def test_one_cache_for_both_packages(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        pure = self.WIDE + self.END, self.SHIFT + self.END
        memory = self.WIDE + self.STORE + self.END, self.SHIFT + self.STORE + self.END
        wrong = memory[0], memory[1].replace("store i32 %m, %p", "store i32 %x, %p")
        alone = each(lambda x: self.run_pair(*x, False), (("pure-alone", pure), ("memory-alone", memory), ("wrong-alone", wrong)))
        found = [self.run_pair(*x, True) for x in (("pure", pure), ("memory", memory), ("again", memory), ("wrong", wrong))]
        self.assertEqual([c["status"] for _, c, _ in found], [PROVED, PROVED, PROVED, REFUTED])
        for (_, claim, made), (_, first, want) in zip(found, (alone[0], alone[1], alone[1], alone[2])):
            self.assertEqual([claim[f] for f in FIELDS], [first[f] for f in FIELDS])
            self.assertEqual(made, want)
        hits = [r["cache"]["hits"] for r, *_ in found]
        self.assertEqual(hits[0], 0)
        self.assertGreater(hits[2], 0)
        # The key of a claim about memory is never the key of a claim about registers.
        self.assertEqual(len({c["semanticKey"] for _, c, _ in found}), 3)
        names = "pure", "memory", "again", "wrong"
        for name, answer in zip(names, each(region_replay.strict, [self.root / n / "out" for n in names])):
            self.assertEqual(answer["status"], "ACCEPTED", name)


class OtherTarget(unittest.TestCase):
    """28D09.3 with the scope decision of the user: no verdict is sufficient for another architecture. A claim would be an error."""
    LAYOUT = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32"
    HEAD = "%0:_(p0) = COPY $x0\n%1:_(s32) = COPY $w1\nG_STORE %1(s32), %0(p0) :: (store (s32))\n"
    LOAD = HEAD + "%2:_(s32) = G_LOAD %0(p0) :: (load (s32))\n$w0 = COPY %2(s32)\nRET_ReallyLR implicit $w0"
    PAIRS = dict(right=(LOAD, HEAD + "$w0 = COPY %1(s32)\nRET_ReallyLR implicit $w0"),
                 wrong=(LOAD, HEAD + "%2:_(s32) = G_CONSTANT i32 7\n$w0 = COPY %2(s32)\nRET_ReallyLR implicit $w0"),
                 indexed=("%0:_(p0) = COPY $x0\n%1:_(s32) = COPY $w1\n%2:_(s64) = G_CONSTANT i64 4\n%3:_(p0) = G_PTR_ADD %0, %2(s64)\n"
                          "G_STORE %1(s32), %3(p0) :: (store (s32))\n$x0 = COPY %3(p0)\nRET_ReallyLR implicit $x0",
                          "%0:_(p0) = COPY $x0\n%1:_(s32) = COPY $w1\n%2:_(s64) = G_CONSTANT i64 4\n"
                          "%3:_(p0) = G_INDEXED_STORE %1(s32), %0, %2(s64), 1 :: (store (s32))\n$x0 = COPY %3(p0)\nRET_ReallyLR implicit $x0"))

    def test_a_function_with_memory_has_no_verdict(self):
        with tempfile.TemporaryDirectory() as tmp:
            for i, k in enumerate(("before", "after")):
                text = fx.module({n: p[i] for n, p in self.PAIRS.items()}, cpu="generic", features="", triple="aarch64-unknown-linux-gnu")
                self.assertEqual(text.count(fx.LAYOUT), 1)
                (Path(tmp) / f"{k}.mir").write_text(text.replace(fx.LAYOUT, self.LAYOUT))
            done = gmir("diff", Path(tmp) / "before.mir", Path(tmp) / "after.mir", "--forward", "--output", Path(tmp) / "out")
            self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
            rows = json.loads((Path(tmp) / "out/report.json").read_text())["functions"]
        self.assertEqual(rows.keys(), self.PAIRS.keys())
        for name, row in rows.items():
            self.assertEqual(row["status"], "UNSUPPORTED", (name, row))
            self.assertTrue(row.get("reason") or row["function"]["reason"], name)


class Table(unittest.TestCase):
    def test_the_model_finds_the_expected_results(self):
        """Without the product: a counterexample exists exactly for the pairs that must be REFUTED."""
        found = model_check(acceptance_cases)
        # The model has one value for a register that no input names, so it needs the kernel state for these two pairs (`Lanes`).
        for name in ("lanes_result_wrong", "lanes_result_wrong_result"):
            found.pop(name)
        self.assertEqual(found, {n: CASES[n][2] == REFUTED for n in found})

    def test_each_pair_is_in_a_class(self):
        self.assertEqual(set(select(acceptance_cases, acceptance_cases.ID)), set(CASES))


class Verifier(test_stores.Verifier):
    """MachineVerifier of the pin accepts both sides of each pair."""
    TABLE = acceptance_cases


if __name__ == "__main__":
    unittest.main()
