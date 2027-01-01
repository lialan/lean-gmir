"""Real and frozen MIR: keys, loops, determinism and long inputs."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

import command_time
import native_report
import region_fixtures as fx
from gmir_cli import gmir

LLC = fx.LLC
# The compiler of the product. It writes captures, and `mir` reads them.
TOOLS = fx.ROOT / ".build/mir"


class Projection(unittest.TestCase):
    def test_distinct_register_bijections_preserve_uses(self):
        text = "%2 = COPY %9\n%5 = G_ADD %2, %9"
        self.assertEqual(fx.renumber(text, fx.permutation(text)), "%9 = COPY %2\n%5 = G_ADD %9, %2")
        self.assertEqual(fx.renumber(text, fx.permutation(text, reverse=False)), "%5 = COPY %2\n%9 = G_ADD %5, %2")


class Keys(unittest.TestCase):
    def test_two_runs_give_the_same_evidence(self):
        # E22. The keys and the bindings have no address, no time and no order of a hash table.
        with tempfile.TemporaryDirectory() as tmp:
            for name in ("chain-n10", "count-mask"):
                base, found = fx.FROZEN / name, []
                for k in range(2):
                    out = Path(tmp) / f"{name}-{k}"
                    native_report.completed(gmir("diff", base / "before.mir", base / "after.mir", "--forward", "--diff-only",
                                                 "--output", out))
                    found.append({p.name: p.read_bytes() for p in out.glob("binding-*.json")})
                with self.subTest(name):
                    self.assertTrue(found[0])
                    self.assertEqual(*found)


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
        row = json.dumps(self.verify(pad + ";" + " " * (262145 - len(pad) - 1)))
        self.assertIn("UNSUPPORTED", row)
        self.assertIn("rewrite too large", row)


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
                capture = Path(tmp) / "input.run"
                subprocess.run([TOOLS / "mir-llc", *self.FLAGS, "-run-pass=none", path, "-o", "/dev/null"],
                               env=dict(os.environ, MIR_CAPTURE=str(capture), MIR_PASSES="@import", PATH="/missing"), check=True)
                data = subprocess.check_output([TOOLS / "mir", "graph", capture, "0", "import"], env=dict(os.environ, PATH="/missing"))
                graph = json.loads(data)
                self.assertEqual(graph["format"], "FlowGraph/v1")
                mine = {("bb." + str(x["header"]), frozenset(f"bb.{v}" for v in x["latches"]),
                         frozenset(f"bb.{v}" for v in x["blocks"])) for x in graph["naturalLoops"]}
                self.assertEqual(mine, llvm)
                if name == "count-mask":
                    phi = [e for e in graph["dependencies"] if "predecessor" in e]
                    self.assertEqual(sorted(e["predecessor"] for e in phi), [0, 0, 2, 2])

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
        base = fx.FROZEN / "chain-n10"
        with tempfile.TemporaryDirectory() as root:
            out = Path(root) / "out"
            native_report.completed(gmir("diff", base / "before.mir", base / "after.mir", "--forward", "--diff-only", "--output", out))
            reference = json.loads((out / "binding-0.json").read_bytes())["regions"][0]["dag"]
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
                if n == 50000:
                    # A known limit (docs/supported.md, "Input form 2"). Wanted: the verdict PROVED and the checks below.
                    self.assertEqual((run.returncode, run.stdout), (2, ""), run.stderr)
                    self.assertTrue(run.stderr.startswith("LLVM ERROR: MIR capture size exceeded\n"), run.stderr)
                    self.assertIn("before.mir [LLVM_CAPTURE] old: llc failed\n", run.stderr)
                    self.assertFalse((tmp / "out/report.json").exists())
                    continue
                native_report.completed(run)
                row, = native_report.functions(tmp / "out").values()
                binding = native_report.binding(tmp / "out", row)
                local, = binding["regions"]
                self.assertEqual(local["dag"], reference)
                self.assertEqual([len(local["members"][s]) for s in ("old", "new")], [3, 1])
                self.assertEqual(binding["slice"]["prefix"], n + 2)
                self.assertEqual(binding["slice"]["suffix"], n + 1)
                self.assertEqual((row["status"], row["scope"], row["theorem"]), ("PROVED", "Function", "programVerified"))
                self.assertEqual(row["regions"][0]["status"], "REGION_PROVED")
                self.assertIn("theorem prefixSim", native_report.claim(tmp / "out", row))


SUPERVISOR = """import json, resource, subprocess, sys, time
start = time.monotonic()
r = subprocess.run(sys.argv[1:], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
usage = resource.getrusage(resource.RUSAGE_CHILDREN)
print(json.dumps([r.returncode, time.monotonic() - start, usage.ru_utime + usage.ru_stime, usage.ru_maxrss, r.stderr[-2000:]]))
"""


@unittest.skipUnless(LLC and os.environ.get("GMIR_FIXED_MACHINE") == "1", "set GMIR_FIXED_MACHINE=1 and put llc on PATH")
class FixedMachine(unittest.TestCase):
    """The four chain lengths of S02 (29, 209, 10,009 and 100,009 instructions) must give PROVED.

    Only on a machine that the owner fixed for this run. Each length runs once. A fresh Python process runs each `gmir diff` and reads RUSAGE_CHILDREN: `wallSeconds`, `cpuSeconds` (all descendants) and
    `peakRssBytes` (ru_maxrss of the largest descendant). If GMIR_BENCH_OUT names a file, the test writes the rows to it as JSON.
    """

    SIZES = (29, 209, 10009, 100009)

    def run_gmir(self, argv):
        child = subprocess.run([sys.executable, "-S", "-c", SUPERVISOR, *map(str, argv)],
                               capture_output=True, text=True, check=True)
        status, wall, cpu, rss, err = json.loads(child.stdout)
        self.assertEqual(status, 0, err)
        return dict(wallSeconds=round(wall, 2), cpuSeconds=round(cpu, 2), peakRssBytes=command_time.peak_bytes(rss))

    def test_every_length_is_proved(self):
        identity = json.loads((fx.FROZEN / "identity.json").read_text())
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
                out = folder / "out"
                usage = self.run_gmir([fx.ROOT / ".lake/build/bin/gmir", "diff", folder / "before.mir", folder / "after.mir",
                                       "--forward", "--output", out])
                row = native_report.functions(out)["long_chain"]
                rows.append(dict(instructions=size, status=row["status"], reason=row.get("reason"), **usage))
                with self.subTest(size=size):
                    self.assertEqual((row["status"], row.get("scope")), ("PROVED", "Function"), row.get("reason"))
                if os.environ.get("GMIR_BENCH_OUT"):
                    Path(os.environ["GMIR_BENCH_OUT"]).write_text(json.dumps(rows, indent=1))


if __name__ == "__main__":
    unittest.main()
