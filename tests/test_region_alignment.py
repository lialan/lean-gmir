"""Real and frozen MIR: projections, keys, loops, determinism and semantics."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

import command_time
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


def extract(pair):
    """Bind real local certificates before inspecting alignment and keys."""
    from test_region_repairs import case_of
    texts = pair if isinstance(pair[0], str) else [fx.module(dict(f=x)) for x in pair]
    case = case_of(texts, re.search(r"^name: +(\S+)", texts[0], re.M)[1])
    with tempfile.TemporaryDirectory() as tmp:
        batch = regions.Batch(Path(tmp), "diff", cache=False)
        batch.cases.append((case, None))
        batch.prove()
        case.answers = batch.answers
        case.settle(batch.answers)
        if case.joined and case.planner.expansions < batch.budget["maxExpansions"]:
            case.release = sorted(case.joined)
            case.realign()
            batch.prove_more([case])
            case.settle(batch.answers)
        return case, case.report()


def graphs(name):
    s = fx.saved(name)
    for side, k in (("old", "before"), ("new", "after")):
        for f in region_graph.read_functions(s[k]):
            yield f, project(s[k], f, side)[2]


class Projection(unittest.TestCase):
    def test_distinct_register_bijections_preserve_uses(self):
        text = "%2 = COPY %9\n%5 = G_ADD %2, %9"
        self.assertEqual(fx.renumber(text, fx.permutation(text)), "%9 = COPY %2\n%5 = G_ADD %9, %2")
        self.assertEqual(fx.renumber(text, fx.permutation(text, reverse=False)), "%5 = COPY %2\n%9 = G_ADD %5, %2")

    def test_conformance_files(self):
        from unittest.mock import patch
        # The saved projections include the original transport version in profileRef.
        with patch.dict(region_graph.HEADER, protocol=1):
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
        case, row = extract((s["before"], s["after"]))
        self.assertEqual((row["status"], row["coverage"]), ("REGIONS_PROVED", "complete"))
        cuts = [c for c in case.files["alignment.json"]["cuts"] if c["kind"] == "control"]
        self.assertEqual([c["role"] for c in cuts], ["entry", "join"])
        self.assertEqual(len(case.files["alignment.json"]["arcs"]), 2)

    def test_banks(self):
        # E29: banks are notes. The same code without banks has the same keys.
        s = fx.saved("banked")
        plain = [re.sub(r":[sv]gpr\(", ":_(", s[k]).replace("regBankSelected: true", "regBankSelected: false")
                 for k in ("before", "after")]
        (a, x), (b, y) = extract((s["before"], s["after"])), extract(plain)
        self.assertEqual([r["statementKey"] for r in x["regions"]], [r["statementKey"] for r in y["regions"]])
        self.assertEqual(x["status"], "REGIONS_PROVED")
        keys = [[c["members"] if "members" in c else c for c in z.files["seeds.json"].get("classes", [])] for z in (a, b)]
        self.assertEqual(*keys)
        body = fx.block("%a = G_AMDGPU_SMAX3 %x, %y, #3\n%r = G_XOR %a, #0", "%r")
        _, row = extract((body, fx.block("%a = G_AMDGPU_SMAX3 %x, %y, #3\n%r = G_XOR %a, #1", "%r")))
        self.assertIn("unmodeled-target-opcode", [g["name"] for g in row["gaps"]])
        self.assertEqual((row["status"], row["reason"]),
                         ("UNSUPPORTED", "target-model: G_AMDGPU_SMAX3: no enabled extension for this operation"))


class Keys(unittest.TestCase):
    def test_short_id_is_constant(self):
        # E05: one hash bucket for everything changes no answer.
        from unittest import mock
        import region_core.alignment as alignment
        real = alignment.align
        for name in ("two_independent", "two_consumers_wrong", "same_name_different_source"):
            base = extract(fx.pairs()[name])[1]
            with mock.patch.object(regions, "align", lambda *a, **kw: real(*a, **{**kw, "hints": {"short": lambda k: 0}})):
                row = extract(fx.pairs()[name])[1]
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
                "from test_region_alignment import extract\n"
                "from region_core.canon import canonical\n"
                "for n in ('chain-n10', 'count-mask'):\n"
                "    s = fx.saved(n); c, r = extract((s['before'], s['after']))\n"
                "    print([hashlib.sha256(canonical(c.files[k])).hexdigest() for k in sorted(c.files)],"
                " sorted(c.texts_of.items()), [(x['statementKey'], x['instanceKey']) for x in r['regions']])")
        out = [subprocess.run([sys.executable, "-S", "-c", code, str(fx.ROOT / "tests")], check=True, capture_output=True,
                              env=dict(os.environ, PYTHONHASHSEED=seed)).stdout for seed in "12"]
        self.assertTrue(out[0])
        self.assertEqual(*out)


class Evaluator(unittest.TestCase):
    """The untrusted table of operations agrees with the Lean evaluator."""

    def test_operand_semantics(self):
        from mir import PARTIAL, Invalid, Unsupported, is_partial, encode_inputs, read_rewrite
        from test_worker import exchange, explicit
        jobs = []
        closed = set()
        for op in region_graph.opcode_table()["operations"]:
            flags_for_op = [(), ("nuw",), ("nsw",)] if op in ("G_ADD", "G_SUB", "G_MUL", "G_SHL") else [()]
            for shape, result, flags in ((s, r, f) for s, r in self.shapes(op) for f in flags_for_op):
                # `i32=7` is a constant operand.
                fixed = [int(t.partition("=")[2]) if "=" in t else None for t in shape]
                types = tuple(t.partition("=")[0] for t in shape)
                immediate = families.split(op)[0].immediate
                key = op + (":5" if shape[0] == "i8" else ":8") if immediate and not immediate.values else op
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
                widths = [int(t[1:]) for t in types]
                rows = [[x if c is None else c for x, c in zip(row, fixed, strict=True)]
                        for row in self.operands(widths)]
                inputs = [encode_inputs(names, dag, {n: POISON if row[k] == POISON else
                          f"{row[k]:0{(widths[k] + 3) // 4}x}" for n, k in zip(names, free, strict=True)}) for row in rows]
                for start in range(0, len(rows), 64):
                    jobs.append((op, types, flags, f, rows[start:start+64],
                                 [dict(dag=dag, inputs=r) for r in inputs[start:start+64]]))
        # The worker takes at most 256 requests at a time.
        answers = [x for k in range(0, len(jobs), 256)
                   for x in exchange([("eval", j[-1]) for j in jobs[k:k + 256]], timeout=60)]
        checked = set()
        for (op, types, flags, f, rows, _), answer in zip(jobs, answers, strict=True):
            if any("diagnostic" in r for r in answer):
                continue
            checked.add(op)
            for row, out in zip(rows, answer, strict=True):
                lean = [old for old, _ in out["outputs"]]
                with self.subTest(op=op, types=types, flags=flags, row=row), explicit(row):
                    self.assertEqual(list(f(*row)), [POISON if x == POISON else int(x, 16) for x in lean])
        missing = set(region_graph.opcode_table()["operations"]) - checked
        self.assertEqual(missing, closed - checked)
        self.assertEqual(missing, set())

    def operands(self, widths):
        """Check each bit in isolation, both polarities, plus operand-specific poison."""
        for k in range(len(widths)):
            yield [POISON if j == k else 1 for j in range(len(widths))]
        for bit in range(max(widths)):
            single = [1 << (bit % w) for w in widths]
            yield single
            yield [((1 << w) - 1) ^ x for w, x in zip(widths, single)]
            # Contrast equal operands with a carry or borrow across this bit.
            yield [x - 1 if k == 0 else 1 for k, x in enumerate(single)]
        yield [0] * len(widths)
        yield [(1 << w) - 1 for w in widths]

    def shapes(self, op):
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
                if Path(LLC).name == "mir-llc" and os.environ.get("GMIR_MIR_ENGINE") != "paired":
                    capture = Path(tmp) / "input.run"
                    subprocess.run([LLC, *self.FLAGS, "-run-pass=none", path, "-o", "/dev/null"],
                                   env=dict(os.environ, MIR_CAPTURE=str(capture), MIR_PASSES="@import", PATH="/missing"),
                                   check=True)
                    data = subprocess.check_output([Path(LLC).with_name("mir"), "graph", capture, "0", "import"],
                                                   env=dict(os.environ, PATH="/missing"))
                    graph = json.loads(data)
                    self.assertEqual(graph["format"], "FlowGraph/v1")
                    mine = {("bb." + str(x["header"]), frozenset(f"bb.{v}" for v in x["latches"]),
                             frozenset(f"bb.{v}" for v in x["blocks"])) for x in graph["naturalLoops"]}
                    self.assertEqual(mine, llvm)
                    if name == "count-mask":
                        phi = [e for e in graph["dependencies"] if "predecessor" in e]
                        self.assertEqual(sorted(e["predecessor"] for e in phi), [0, 0, 2, 2])
                    continue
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
        native = Path(LLC).name == "mir-llc" and os.environ.get("GMIR_MIR_ENGINE") != "paired"
        if native:
            base = fx.FROZEN / "chain-n10"
            with tempfile.TemporaryDirectory() as root:
                out = Path(root) / "out"
                short = gmir("diff", base / "before.mir", base / "after.mir", "--forward",
                             "--diff-only", "--output", out)
                self.assertEqual(short.returncode, 0, short.stderr)
                reference = json.loads((out / "binding-0.json").read_bytes())["regions"][0]["dag"]
        else:
            small = extract([fx.saved("chain-n10")[k] for k in ("before", "after")])[1]["regions"][0]["statementKey"]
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
                report = json.loads((tmp / "out/report.json").read_text())
                if native:
                    self.assertEqual(report["engine"], "llvm-cpp")
                    row = report["runs"][0]["functions"]["long_chain"]
                    binding = json.loads((tmp / "out/binding-0.json").read_bytes())
                    local, = binding["regions"]
                    self.assertEqual(local["dag"], reference)
                    self.assertEqual([len(local["members"][s]) for s in ("old", "new")], [3, 1])
                    self.assertEqual(binding["slice"]["prefix"], n + 2)
                    self.assertEqual(binding["slice"]["suffix"], n + 1)
                    self.assertEqual((row["status"], row["scope"], row["theorem"]),
                                     ("PROVED", "Function", "programVerified"))
                    self.assertEqual(row["regions"][0]["status"], "REGION_PROVED")
                    self.assertIn("theorem prefixSim", (tmp / "out" / row["claim"]).read_text())
                    continue
                row = report["functions"]["long_chain"]
                # Phase 2 composes the chain. Past the time limit the row stays at the region level.
                self.assertNotIn("legacy", row)
                if row["status"] == "PROVED":
                    self.assertEqual((row["scope"], row["function"]["status"]), ("Function", "PROVED"))
                else:
                    self.assertEqual((row["status"], row["reason"]), ("UNKNOWN", "verifier-timeout"))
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

    Only on a machine that the owner fixed for this run: test_long_inputs allows UNKNOWN/verifier-timeout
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
        return dict(wallSeconds=round(wall, 2), cpuSeconds=round(cpu, 2), peakRssBytes=command_time.peak_bytes(rss))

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
