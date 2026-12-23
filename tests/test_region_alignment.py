"""Real and frozen MIR: projections, keys, loops, determinism and semantics."""
import hashlib
import json
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

import region_fixtures as fx
import families
import region_graph
import regions
from region_replay import project
from region_semantics import Semantics
from region_core import statement
from region_core.canon import canonical, digest
from region_core.exec import POISON
from region_core.exec import Unsupported as NotExecutable
from region_core.store import ProofCache
from test_regions import gmir

LLC = fx.LLC


def graphs(name):
    s = fx.saved(name)
    for side, k in (("old", "before"), ("new", "after")):
        for f in region_graph.read_functions(s[k]):
            yield f, project(s[k], f, side)[2]


class Projection(unittest.TestCase):
    def test_conformance_files(self):
        for name, doc in fx.projected():
            path = fx.ROOT / "region-core/conformance" / name
            self.assertEqual(digest(json.loads(path.read_text())), digest(doc), name)

    def test_the_profile_names_the_families(self):
        """The conformance files have a fixed digest. A real profile has the digest of integration/families/."""
        s = fx.saved("diamond")
        f, = region_graph.read_functions(s["before"])
        table = project(s["before"], f, "old")[1]["provenance"]["opcodeTable"]
        self.assertEqual(table, region_graph.declarations())
        self.assertNotEqual(table, fx.SAMPLE_TABLE)

    def test_diamond(self):
        # E30: a cut at the join, with one port value per incoming edge.
        s = fx.saved("diamond")
        case, row = fx.extract((s["before"], s["after"]))
        self.assertEqual((row["status"], row["coverage"]), ("REGIONS_PROVED", "complete"))
        cuts = [c for c in case.files["alignment.json"]["cuts"] if c["kind"] == "control"]
        self.assertEqual([c["role"] for c in cuts], ["entry", "join"])
        self.assertEqual(len(case.files["alignment.json"]["arcs"]), 2)

    def test_banks(self):
        # E29: banks are notes. The same code without banks has the same keys.
        s = fx.saved("banked")
        plain = [re.sub(r":[sv]gpr\(", ":_(", s[k]).replace("regBankSelected: true", "regBankSelected: false")
                 for k in ("before", "after")]
        (a, x), (b, y) = fx.extract((s["before"], s["after"])), fx.extract(plain)
        self.assertEqual([r["statementKey"] for r in x["regions"]], [r["statementKey"] for r in y["regions"]])
        self.assertEqual(x["status"], "REGIONS_PROVED")
        keys = [[c["members"] if "members" in c else c for c in z.files["seeds.json"].get("classes", [])] for z in (a, b)]
        self.assertEqual(*keys)
        body = fx.block("%a = G_AMDGPU_SMED3 %x, %y, #3\n%r = G_XOR %a, #0", "%r")
        _, row = fx.extract((body, fx.block("%a = G_AMDGPU_SMED3 %x, %y, #3\n%r = G_XOR %a, #1", "%r")))
        self.assertIn("unmodeled-target-opcode", [g["name"] for g in row["gaps"]])


class Keys(unittest.TestCase):
    def test_short_id_is_constant(self):
        # E05: one hash bucket for everything changes no answer.
        from unittest import mock
        import region_core.alignment as alignment
        real = alignment.align
        for name in ("two_independent", "two_consumers_wrong", "same_name_different_source"):
            base = fx.extract(fx.pairs()[name])[1]
            with mock.patch.object(regions, "align", lambda *a, **kw: real(*a, **{**kw, "hints": {"short": lambda k: 0}})):
                row = fx.extract(fx.pairs()[name])[1]
            self.assertEqual(row["status"], base["status"])
            self.assertEqual(row["regions"], base["regions"])

    def test_forced_cache_collision(self):
        with tempfile.TemporaryDirectory() as tmp:
            store = ProofCache(tmp, "deps")
            a, b = dict(inputs=["i32"], nodes=[], outputs=[]), dict(inputs=["i16"], nodes=[], outputs=[])
            self.assertIsNone(store.get("same", a))
            store.put("same", a, "PROVED", dict(body="x"))
            store.release()
            self.assertEqual(store.get("same", a)["status"], "PROVED")
            self.assertIsNone(store.get("same", b))
            store.put("other", b, "UNKNOWN", {})
            self.assertFalse(store.path("other").exists())

    def test_digest_collision_in_the_statement(self):
        node = {0: ("G_AND", [], ["i32"], [("in", "x"), ("lit", "i32", "0000000f")])}
        other = {0: ("G_AND", [], ["i32"], [("in", "x"), ("lit", "i32", "0000000e")])}
        rows = [statement.build(a, b, [(("n", 0, 0), ("n", 0, 0))], {"x": "i32"}, short=lambda d: "0")["dag"]
                for a, b in ((node, node), (node, other))]
        self.assertNotEqual(*map(canonical, rows))

    def test_hash_seed(self):
        # E22
        code = ("import sys; sys.path[:0] = sys.argv[1:]; import region_fixtures as fx, hashlib, json\n"
                "from region_core.canon import canonical\n"
                "for n in ('chain-n10', 'count-mask'):\n"
                "    s = fx.saved(n); c, r = fx.extract((s['before'], s['after']))\n"
                "    print([hashlib.sha256(canonical(c.files[k])).hexdigest() for k in sorted(c.files)],"
                " sorted(c.texts_of.items()), [(x['statementKey'], x['instanceKey']) for x in r['regions']])")
        out = [subprocess.run([sys.executable, "-S", "-c", code, str(fx.ROOT / "tests")], check=True, capture_output=True,
                              env=dict(os.environ, PYTHONHASHSEED=seed)).stdout for seed in "12"]
        self.assertTrue(out[0])
        self.assertEqual(*out)


class Evaluator(unittest.TestCase):
    """The untrusted table of operations agrees with the Lean evaluator."""

    def test_random_samples(self):
        from mir import PARTIAL, Invalid, Unsupported, is_partial, read_rewrite, sample
        from worker import exchange
        rng, jobs = random.Random(3), []
        closed = set()
        for op in region_graph.opcode_table()["operations"]:
            for shape, result in self.shapes(op):
                # `i32=7` is a constant operand.
                fixed = [int(t.partition("=")[2]) if "=" in t else None for t in shape]
                types = tuple(t.partition("=")[0] for t in shape)
                immediate = families.split(op)[0].immediate
                key = op + (":5" if shape[0] == "i8" else ":8") if immediate and not immediate.values else op
                flags = rng.choice([(), ("nuw",), ("nsw",)]) if op in ("G_ADD", "G_SUB", "G_MUL", "G_SHL") else ()
                args = [f"%x{k}" if c is None else region_graph.Syntax.literal(t, f"{c:x}")
                        for k, (t, c) in enumerate(zip(types, fixed))]
                free = [k for k, c in enumerate(fixed) if c is None]
                line = region_graph.Syntax.render(key, flags, args)
                outs = tuple(result.split())  # An operation with two results names both types.
                results = [f"%{{0}}{k}" for k in range(len(outs))]
                side = f"{', '.join(f'{n}:_({t})' for n, t in zip(results, outs))} = {line}\nret {', '.join(results)}\n"
                try:
                    f = Semantics.function(key, flags, types, outs)
                    # An operation without a result for some operands needs this line. Both sides give poison there.
                    head = f"{PARTIAL}\n" * is_partial(key, [args[k] if c is None else ["lit"] for k, c in enumerate(fixed)])
                    names, dag, _ = read_rewrite(head + "inputs " + ", ".join(f"{args[k]}:_({types[k]})" for k in free) +
                                                 "\n\n" + side.format("a") + "=>\n" + side.format("b"))
                except NotExecutable:
                    closed.add(op)
                    continue
                except (Invalid, Unsupported):
                    continue
                rows, widths = [], [int(t[1:]) for t in types]
                for _ in range(16):
                    rows.append([POISON if rng.random() < .08 else rng.choice(
                        [0, 1, (1 << w) - 1, 1 << (w - 1), rng.getrandbits(w), rng.randrange(w)]) % (1 << w) for w in widths])
                    rows[-1] = [x if c is None else c for x, c in zip(rows[-1], fixed)]
                samples = [sample(names, dag, {n: x if x == POISON else f"{x:0{(w + 3) // 4}x}"
                                               for n, x, w in zip(names, [row[k] for k in free],
                                                                  [widths[k] for k in free])}) for row in rows]
                jobs.append((op, types, flags, f, rows, dict(dag=dag, samples=samples)))
        # The worker takes at most 256 requests at a time.
        answers = [x for k in range(0, len(jobs), 256)
                   for x, in exchange([("evalBatch", [j[-1]]) for j in jobs[k:k + 256]], timeout=60)]
        checked = set()
        for (op, types, flags, f, rows, _), answer in zip(jobs, answers, strict=True):
            if "diagnostic" in answer:
                continue
            checked.add(op)
            for row, out in zip(rows, answer["rows"], strict=True):
                lean = [old for old, _ in out["outputs"]]
                with self.subTest(op=op, types=types, flags=flags, row=row):
                    self.assertEqual(list(f(*row)), [POISON if x == POISON else int(x, 16) for x in lean])
        missing = set(region_graph.opcode_table()["operations"]) - checked
        self.assertEqual(missing, closed - checked)
        self.assertEqual(missing, set())

    def shapes(self, op):
        if samples := families.split(op)[0].samples:
            return samples
        widths = ("i8", "i16", "i32", "i64")
        if op.startswith("G_ICMP"):
            return [((w, w), "i1") for w in widths]
        if op == "G_SELECT":
            return [(("i1", w, w), w) for w in widths]
        if op in ("G_SEXT", "G_ZEXT"):
            return [(("i8",), "i32"), (("i16",), "i64"), (("i1",), "i32")]
        if op in ("G_UDIV", "G_SDIV", "G_UREM", "G_SREM"):
            return [((w, f"{w}={c}"), w) for w in ("i16", "i32") for c in (1, 7, 8)]
        if op in region_graph.DIVREM:
            return [((w, f"{w}={c}"), f"{w} {w}") for w in ("i16", "i32") for c in (1, 7, 8)]
        if op in region_graph.OVERFLOW:
            return [((w, w), f"{w} i1") for w in ("i8", "i32")]
        if op in region_graph.CARRY:
            return [((w, w, "i1"), f"{w} i1") for w in ("i8", "i32")]
        if op in ("G_UBFX", "G_SBFX"):
            return [(("i32", "i32=3", "i32=9"), "i32"), (("i32", "i32=3", "i32"), "i32"), (("i8", "i8", "i8"), "i8")]
        if op in ("G_UCMP", "G_SCMP"):
            return [(("i32", "i32"), "i8"), (("i16", "i16"), "i32")]
        if op in families.OPERATIONS and families.OPERATIONS[op].immediate and op not in ("G_EXTRACT", "G_INSERT"):
            return [(("i32",), "i32")]
        if op.startswith("G_TRUNC"):
            return [(("i32",), "i8"), (("i64",), "i16"), (("i32",), "i1")]
        if op == "G_MERGE_VALUES":
            return [(("i16", "i16"), "i32"), (("i32", "i32"), "i64")]
        # M02: the offset of G_EXTRACT and G_INSERT is 8 (`key` above).
        if op == "G_UNMERGE_VALUES":
            return [(("i32",), "i16 i16"), (("i64",), "i16 i16 i16 i16"), (("i24",), "i8 i8 i8")]
        if op == "G_EXTRACT":
            return [(("i32",), "i16"), (("i64",), "i32"), (("i16",), "i8"), (("i32",), "i8"), (("i96",), "i7")]
        if op == "G_INSERT":
            return [(("i32", "i16"), "i32"), (("i64", "i32"), "i64"), (("i16", "i8"), "i16"), (("i32", "i8"), "i32"),
                    (("i96", "i7"), "i96")]
        return [((w,) * n, w) for w in ("i16", "i32") for n in (1, 2, 3)]


class Legacy(unittest.TestCase):
    """The older commands keep their limits and reasons."""

    def verify(self, text):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "r.mir"
            path.write_text(text)
            run = gmir("verify", path)
            return json.loads(run.stdout or run.stderr)

    @fx.real_library_check
    def test_limits(self):
        body = "inputs %x:_(i32)\n\n" + "".join(f"%a{k}:_(i32) = G_ADD %{'x' if not k else f'a{k-1}'}, i32 1\n" for k in range(65))
        row = json.dumps(self.verify(body + "ret %a64\n=>\nret %x\n"))
        self.assertIn("UNSUPPORTED", row)
        self.assertIn("too many instructions", row)
        pad = "inputs %x:_(i32)\n\nret %x\n=>\nret %x\n"
        row = json.dumps(self.verify(pad + ";" + " " * (65537 - len(pad) - 1)))
        self.assertIn("INVALID_INPUT", row)
        self.assertIn("rewrite too large", row)

    def test_loop_reasons(self):
        from cfg import flatten
        text = fx.saved("count-mask")["before"]
        from gisel import functions
        body = functions(text, "dump", forward=True)["count_mask"][0]
        with self.assertRaisesRegex(ValueError, "unknown CFG destination"):
            flatten(body)
        with self.assertRaisesRegex(ValueError, "cyclic CFG"):
            flatten([s.replace("S_ENDPGM 0, implicit", "SI_RETURN implicit") for s in body])


@unittest.skipUnless(LLC, "llc is not on PATH")
class Compiler(unittest.TestCase):
    FLAGS = ["-mtriple=amdgcn-amd-amdhsa", "-mcpu=gfx1250", "-mattr=+wavefrontsize32"]

    def test_machine_loops(self):
        # E20: headers, latches and blocks agree with LLVM.
        inputs = {n: fx.saved(n)["before"] for n in ("count-mask", "diamond")}
        nested = fx.number(["bb.0:", "%0:_(i32) = COPY $sgpr0", "%1:_(i1) = G_TRUNC %0(i32)", "G_BR %bb.1", "bb.1:", "G_BR %bb.2",
                            "bb.2:", "G_BRCOND %1(i1), %bb.2", "G_BR %bb.3", "bb.3:", "G_BRCOND %1(i1), %bb.1", "G_BR %bb.4",
                            "bb.4:", "$sgpr0 = COPY %0(i32)", "S_ENDPGM 0, implicit $sgpr0"])
        inputs["nested"] = fx.module(dict(f=self.with_successors(nested)))
        for name, text in inputs.items():
            with self.subTest(name=name), tempfile.TemporaryDirectory() as tmp:
                path = Path(tmp) / "in.mir"
                path.write_text(text)
                run = subprocess.run([LLC, *self.FLAGS, "-passes=print<machine-loops>", "-o", "/dev/null", path],
                                     capture_output=True, text=True)
                self.assertEqual(run.returncode, 0, run.stderr)
                llvm = set()
                for line in re.findall(r"Loop at depth \d+ containing: (.*)", run.stderr + run.stdout):
                    rows = re.findall(r"%(bb\.\d+)[^<,]*((?:<\w+>)*)", line)
                    llvm.add((next(b for b, t in rows if "<header>" in t), frozenset(b for b, t in rows if "<latch>" in t),
                              frozenset(b for b, _ in rows)))
                f, = region_graph.read_functions(text)
                g = project(text, f, "old")[2]
                mine = {(g.blocks[x["header"]], frozenset(g.blocks[b] for b in x["latches"]),
                         frozenset(g.blocks[b] for b in x["blocks"])) for x in g.loops}
                self.assertEqual(mine, llvm)

    @staticmethod
    def with_successors(lines):
        result, at = [], None
        for s in lines:
            if s.startswith("bb."):
                at = len(result) + 1
                result += [s, ""]
                targets = []
            else:
                targets += re.findall(r"%bb\.\d+", s)
                if targets:
                    result[at] = "successors: " + ", ".join(dict.fromkeys(targets))
                result.append(s)
        return [s for s in result if s]

    def test_long_inputs(self):
        # E01 for 5,000 operations per half. Set GMIR_LONG=1 for 50,000.
        identity = json.loads((fx.FROZEN / "identity.json").read_text())
        same = hashlib.sha256(Path(LLC).resolve().read_bytes()).hexdigest() == identity["llc"]["sha256"]
        sizes = (5000, 50000) if os.environ.get("GMIR_LONG") else (5000,)
        small = fx.extract([fx.saved("chain-n10")[k] for k in ("before", "after")])[1]["regions"][0]["statementKey"]
        for n in sizes:
            with tempfile.TemporaryDirectory() as tmp:
                tmp = Path(tmp)
                text = subprocess.run([sys.executable, str(fx.ROOT / "tests/gmir/gen_chain.py"), str(n)],
                                      capture_output=True, text=True, check=True).stdout
                (tmp / "input.mir").write_text(text)
                flags = [LLC, *identity["flags"], "input.mir", "-o"]
                subprocess.run([*flags, "before.mir", "-run-pass=none"], cwd=tmp, check=True)
                subprocess.run([*flags, "after.mir", "-run-pass=" + fx.PASS], cwd=tmp, check=True)
                if same:
                    for k in ("input.mir", "before.mir", "after.mir"):
                        self.assertEqual(hashlib.sha256((tmp / k).read_bytes()).hexdigest(),
                                         identity["generated"][f"chain-n{n}"][k], k)
                run = gmir("diff", tmp / "before.mir", tmp / "after.mir", "--forward", "--output", tmp / "out")
                self.assertEqual(run.returncode, 0, run.stderr)
                row = json.loads((tmp / "out/report.json").read_text())["functions"]["long_chain"]
                # Phase 2 composes the chain. Past the time limit the row stays at the region level.
                self.assertNotIn("legacy", row)
                if row["status"] == "PROVED":
                    self.assertEqual((row["scope"], row["function"]["status"]), ("Function", "PROVED"))
                else:
                    self.assertEqual((row["status"], row["reason"]), ("UNKNOWN", "verifier-limit"))
                if n <= 5000:
                    self.assertEqual(row["status"], "PROVED")
                self.assertEqual([(r["oldOps"], r["newOps"], r["statementKey"]) for r in row["regions"]], [(3, 1, small)])


SUPERVISOR = """import json, resource, subprocess, sys, time
start = time.monotonic()
r = subprocess.run(sys.argv[1:], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
usage = resource.getrusage(resource.RUSAGE_CHILDREN)
print(json.dumps([r.returncode, time.monotonic() - start, usage.ru_utime + usage.ru_stime, usage.ru_maxrss, r.stderr[-2000:]]))
"""


@unittest.skipUnless(LLC and os.environ.get("GMIR_FIXED_MACHINE") == "1", "set GMIR_FIXED_MACHINE=1 and put llc on PATH")
class FixedMachine(unittest.TestCase):
    """The four chain lengths of S02 (29, 209, 10,009 and 100,009 instructions) must give PROVED.

    Only on a machine that the owner fixed for this run: test_long_inputs allows UNKNOWN/verifier-limit
    for the longest chain, this test does not. Each length runs once in the single-file mode (the default)
    and once in the chunk mode (GMIR_CHUNK_CACHE). Each run starts with an empty region proof cache
    (GMIR_CACHE) and, in the chunk mode, an empty chunk cache. A fresh Python process runs each `gmir diff`
    and reads RUSAGE_CHILDREN: `wallSeconds`, `cpuSeconds` (all descendants) and `peakRssBytes` (ru_maxrss
    of the largest descendant). `leanMs` is `function.leanMs` of report.json. If GMIR_BENCH_OUT names a
    file, the test writes the rows to it as JSON.
    """

    SIZES = (29, 209, 10009, 100009)

    def run_gmir(self, argv, env):
        child = subprocess.run([sys.executable, "-S", "-c", SUPERVISOR, *map(str, argv)], env=env,
                               capture_output=True, text=True, check=True)
        status, wall, cpu, rss, err = json.loads(child.stdout)
        self.assertEqual(status, 0, err)
        return dict(wallSeconds=round(wall, 2), cpuSeconds=round(cpu, 2), peakRssBytes=rss * 1024)

    def test_every_length_is_proved_in_both_modes(self):
        identity = json.loads((fx.FROZEN / "identity.json").read_text())
        base = {k: v for k, v in os.environ.items() if k not in ("GMIR_CHUNK_CACHE", "GMIR_CACHE")}
        rows = []
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            for size in self.SIZES:
                folder = tmp / str(size)
                folder.mkdir()
                text = subprocess.run([sys.executable, str(fx.ROOT / "tests/gmir/gen_chain.py"), str((size - 9) // 2)],
                                      capture_output=True, text=True, check=True).stdout
                (folder / "input.mir").write_text(text)
                flags = [LLC, *identity["flags"], "input.mir", "-o"]
                subprocess.run([*flags, "before.mir", "-run-pass=none"], cwd=folder, check=True)
                subprocess.run([*flags, "after.mir", "-run-pass=" + fx.PASS], cwd=folder, check=True)
                for mode in ("single", "chunks"):
                    env = dict(base, GMIR_CACHE=str(folder / mode / "proofs"))
                    if mode == "chunks":
                        env["GMIR_CHUNK_CACHE"] = str(folder / mode / "chunks")
                    out = folder / mode / "out"
                    usage = self.run_gmir([fx.ROOT / ".lake/build/bin/gmir", "diff", folder / "before.mir",
                                           folder / "after.mir", "--forward", "--output", out], env)
                    row = json.loads((out / "report.json").read_text())["functions"]["long_chain"]
                    function = row["function"] or {}
                    rows.append(dict(instructions=row["beforeInstructions"], mode=mode, status=row["status"],
                                     reason=row.get("reason"), leanMs=function.get("leanMs"),
                                     transport=function.get("transport"), **usage))
                    with self.subTest(size=size, mode=mode):
                        self.assertEqual(row["beforeInstructions"], size)
                        self.assertEqual((row["status"], row["scope"], function.get("status")),
                                         ("PROVED", "Function", "PROVED"), row.get("reason"))
                        self.assertEqual("transport" in function, mode == "chunks")
                    if os.environ.get("GMIR_BENCH_OUT"):
                        Path(os.environ["GMIR_BENCH_OUT"]).write_text(json.dumps(rows, indent=1))
                    shutil.rmtree(folder / mode)


if __name__ == "__main__":
    unittest.main()
