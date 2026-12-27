"""Regression tests for the deferred review findings of Phase 2.6. Each class names its finding, F26-NNN.

F26-008 has its test in test_live_extraction.py: that file must run alone.
"""
import ast
import hashlib
import inspect
import io
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import region_fixtures as fx
import proof
import region_capture
import region_plan
import region_program
import region_replay
import regions
import traps
import worker
from control_cases import END, HEAD, branch, graph as control
from division_cases import arm, lowered
from mir import Unsupported, evaluate, read_rewrite, encode_inputs
from region_core import contract
from region_core.binding import BindingError, check_binding, check_function, relate
from region_core.canon import RegionError, canonical, digest, loads
from region_core.discovery import discover
from test_worker import explicit
from region_core.exec import run as execute
from region_core.graph.ports import check_order, joints_of
from region_core.storage import shared_inputs
from region_graph import Syntax
from region_replay import project
from region_semantics import Semantics
import slots
from slots import slot
from test_region_replay import edit, reseal
from test_regions import gmir

PIN = worker.HEADER["llvm"]


def setUpModule():
    fx.real_library_checks()


class Folder(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)


@fx.real_library_check
class InstallScript(Folder):
    """F26-002: integration/ir_tools.sh replaces only a directory that it wrote."""
    FILES = ("bin/llvm-as", "bin/llvm-dis", "include/llvm/Support/VCSRevision.h")

    def setUp(self):
        super().setUp()
        # Stand-ins for the commands that take minutes. They write what the script reads.
        tools = self.root / "tools"
        tools.mkdir()
        for name, code in dict(
                git=f'case "$*" in *rev-parse*) echo {PIN};; *) tar -c -T /dev/null;; esac',
                cmake='while [ "$1" != -B ]; do shift; done; mkdir -p "$2"',
                ninja=f'mkdir -p "$2/bin" "$2/include/llvm/Support"; echo new > "$2/bin/llvm-as"; '
                      f'echo new > "$2/bin/llvm-dis"; echo {PIN} > "$2/{self.FILES[2]}"').items():
            (tools / name).write_text("#!/bin/bash\n" + code + "\n")
            (tools / name).chmod(0o755)
        self.env = dict(os.environ, PATH=f"{tools}:{os.environ['PATH']}", TMPDIR=str(self.root))

    def install(self, output):
        return subprocess.run(["bash", fx.ROOT / "integration/ir_tools.sh", self.root, output], env=self.env,
                              capture_output=True, text=True, timeout=60)

    def content(self, output):
        return {p: p.read_bytes() for p in output.rglob("*") if p.is_file()}

    def refused(self, output):
        """The script stops and changes nothing."""
        before = self.content(output)
        run = self.install(output)
        self.assertNotEqual(run.returncode, 0)
        self.assertIn("not a directory of this script", run.stderr)
        self.assertEqual(self.content(output), before)

    def fill(self, output, *more):
        for name in (*self.FILES, *more):
            (output / name).parent.mkdir(parents=True, exist_ok=True)
            (output / name).write_text(PIN)

    def test_other_files_stay(self):
        """A build directory of LLVM has the revision header too. It is not a directory of the script."""
        self.fill(self.root / "build", "bin/clang")
        self.refused(self.root / "build")
        # The names of the script alone say nothing about the owner: these files have no record.
        self.fill(self.root / "same-names")
        self.refused(self.root / "same-names")
        alone = self.root / "alone/bin/llvm-as"
        alone.parent.mkdir(parents=True)
        alone.write_text("mine")
        self.refused(self.root / "alone")

    def test_a_changed_directory_stays(self):
        """The record has to agree with each file, and there is no other file, directory or link."""
        own = self.root / "own"
        self.assertEqual(self.install(own).returncode, 0)

        def link(path, name):
            moved = self.root / ("moved-" + path.name)
            (path / name).rename(moved)
            (path / name).symlink_to(moved)
        for name, change in dict(
                file=lambda p: (p / "bin/llvm-as").write_text("mine"), more=lambda p: (p / "notes").write_text("mine"),
                directory=lambda p: (p / "mine").mkdir(), missing=lambda p: (p / "bin/llvm-dis").unlink(),
                no_record=lambda p: (p / "ir_tools.sha256").unlink(),
                record=lambda p: (p / "ir_tools.sha256").write_text(""), link=lambda p: link(p, "bin/llvm-as"),
                dir_link=lambda p: link(p, "include"), record_link=lambda p: link(p, "ir_tools.sha256"),
                hidden=lambda p: (p / ".extra\nfile").touch()).items():
            with self.subTest(name):
                path = self.root / ("own-" + name)
                shutil.copytree(own, path)
                change(path)
                self.refused(path)
        (self.root / "link").symlink_to(own)
        self.refused(self.root / "link")
        self.assertTrue((self.root / "link").is_symlink())

    def test_own_directory_is_replaced(self):
        neighbor = self.root / "tools-out.tmp/keep"
        neighbor.parent.mkdir()
        neighbor.write_text("x")
        output = self.root / "tools-out"
        for state in ("missing", "written", "empty"):
            if state == "empty":
                shutil.rmtree(output)
                output.mkdir()
            with self.subTest(state):
                run = self.install(output)
                self.assertEqual((run.returncode, run.stdout), (0, f"{output}\n"), run.stderr)
                self.assertEqual({str(p.relative_to(output)) for p in output.rglob("*") if p.is_file()},
                                 {*self.FILES, "ir_tools.sha256"})
                self.assertEqual((output / "bin/llvm-as").read_text(), "new\n")
        self.assertEqual(neighbor.read_text(), "x")
        self.assertEqual({p.name for p in self.root.iterdir()}, {"tools", "tools-out", "tools-out.tmp"})


class SameTarget(Folder):
    """F26-004: `gmir diff` compares the targets and not their spelling."""

    def diff(self, change):
        old, new = fx.pairs()["two_consumers_wrong"]
        texts = fx.module(dict(f=old)), change(fx.module(dict(f=new)))
        self.assertNotEqual(texts[1], fx.module(dict(f=new)))
        paths = [self.root / n for n in ("before.mir", "after.mir")]
        for p, text in zip(paths, texts):
            p.write_text(text)
        out = Path(tempfile.mkdtemp(dir=self.root)) / "out"
        return out, gmir("diff", *paths, "--forward", "--output", out)

    def test_spelling(self):
        out, run = self.diff(lambda s: s.replace("target triple =", "target triple  =").replace(
            "target datalayout =", "target  datalayout ="))
        self.assertEqual(run.returncode, 0, run.stderr)
        report = json.loads((out / "report.json").read_text())
        self.assertEqual(report["functions"]["f"]["status"], "REFUTED")
        self.assertEqual(*({k: report[s][k] for k in ("triple", "layout", "littleEndian")} for s in ("base", "head")))

    def test_another_target(self):
        for change in (lambda s: s.replace('target triple = "amdgcn-amd-amdhsa"', 'target triple  = "amdgcn-amd-amdpal"'),
                       lambda s: s.replace("target triple =", "target tripel ="),
                       lambda s: s.replace('"amdgcn-amd-amdhsa"', '"amdgcn-amd-amdpal"')):
            _, run = self.diff(change)
            self.assertNotEqual(run.returncode, 0)
            self.assertIn("incompatible targets", run.stderr)


@fx.real_library_check
class TimeLimit(Folder):
    """F26-005: no process of a Lean run continues after the time limit."""

    def gone(self, pid):
        """True if the process ended. Its new parent can need a moment to collect it."""
        for _ in range(50):
            try:
                if sys.platform == "darwin":
                    os.kill(pid, 0)
                elif Path(f"/proc/{pid}/stat").read_text().rpartition(")")[2].split()[0] == "Z":
                    return True
            except (ProcessLookupError, FileNotFoundError):
                return True
            time.sleep(0.1)
        return False

    def fake(self):
        """A `lake` that starts another process and waits for it, as `lake env lean` does."""
        path = self.root / "lake"
        path.write_text(f"#!/bin/bash\nbash -c 'sleep 60 & echo $! > {self.root}/inner; wait' &\n"
                        f"echo $! > {self.root}/outer\nwait\n")
        path.chmod(0o755)
        return {"PATH": f"{self.root}:{os.environ['PATH']}"}

    def pids(self):
        found = [int((self.root / n).read_text()) for n in ("inner", "outer")]
        self.assertNotEqual(*found)
        return found

    def test_the_function_theorem(self):
        with patch.dict(os.environ, dict(self.fake(), GMIR_LEAN_SECONDS="1")):
            with self.assertRaisesRegex(region_program.Rejected, "time limit"):
                region_program.run_lean("", 600)
        self.assertTrue(all(map(self.gone, self.pids())))

    def test_the_local_proofs(self):
        with patch.dict(os.environ, self.fake()):
            with self.assertRaises(subprocess.TimeoutExpired):
                proof.run_cases(["import GMIR\n"], timeout=1)
        self.assertTrue(all(map(self.gone, self.pids())))

    def test_an_answer(self):
        done = worker.run_tree(["cat"], timeout=20, input="text", text=True, stdout=subprocess.PIPE)
        self.assertEqual((done.returncode, done.stdout), (0, "text"))
        self.assertEqual(worker.run_tree(["false"], timeout=20).returncode, 1)


class MixedPatch(unittest.TestCase):
    """F26-006: a patch after a readable one can be in a form that the reader does not follow."""
    GOOD = "diff --git a/lib/A.cpp b/lib/A.cpp\n--- a/lib/A.cpp\n+++ b/lib/A.cpp\n@@ -1 +1 @@\n-a\n+b\n"

    def test_the_second_part_counts(self):
        bad = self.GOOD.replace("A.cpp", "MIRPrinter.cpp")
        colors = "".join(f"\x1b[1m{x}\x1b[m\n" for x in bad.splitlines())
        plain = bad.partition("\n")[2]  # Without the line `diff --git`.
        forms = {"color": colors, "color without the first line": "".join(colors.splitlines(True)[1:])}
        for prefix in ("> ", "    ", "| ", "+"):
            for name, text in (("git", bad), ("plain", plain)):
                forms[f"{name} after {prefix!r}"] = "".join(prefix + x + "\n" for x in text.splitlines())
        for name, text in forms.items():
            with self.subTest(name):
                self.assertEqual(region_capture.touched(self.GOOD + text), [contract.UNREADABLE_PATCH])
        self.assertEqual(region_capture.touched(self.GOOD), [])
        self.assertEqual(region_capture.touched(self.GOOD + bad), ["lib/MIRPrinter.cpp"])

    def test_a_hunk_can_contain_a_patch(self):
        """A changed test file can contain each of these lines. The hunk counts them."""
        lines = ["+diff --git a/MIRPrinter.cpp b/MIRPrinter.cpp", "+@@ -1 +1 @@", "+\x1b[1m"]
        text = self.GOOD.replace("@@ -1 +1 @@\n-a\n+b\n", "@@ -0,0 +1,3 @@\n" + "".join(x + "\n" for x in lines))
        self.assertEqual(region_capture.touched(text), [])


@fx.real_library_check
class NoContract(Folder):
    """F26-007: strict replay checks the capture of a record that has no result."""

    def setUp(self):
        super().setUp()
        self.out = self.root / "out"
        same = fx.block("%r = G_ADD %x, %y", "%r")
        bad = fx.block("%r = G_ADD %x, %u\n%u = G_ADD %x, %y", "%r")
        cases = dict(same=(same, same), silent=fx.special()["no_observation"], invalid=(bad, bad))
        for k, which in enumerate(("before", "after")):
            (self.root / (which + ".mir")).write_text(fx.module({n: c[k] for n, c in cases.items()}))
        run = gmir("diff", self.root / "before.mir", self.root / "after.mir", "--forward", "--output", self.out)
        self.assertEqual(run.returncode, 0, run.stderr)

    def path(self, name):
        found, = (self.out / "evidence").glob("*-" + name)
        return found

    def seal(self, name, manifest, status=None):
        """Write the manifest and bind it in run.json."""
        path = self.path(name)
        (path / "manifest.json").write_bytes(canonical(manifest) + b"\n")

        def change(run):
            entry, = [x for x in run["manifests"] if x["function"] == name]
            entry.update(sha256=digest(manifest), **(dict(status=status) if status else {}))
        edit(self.out, "run.json", change)

    def test_the_records(self):
        rows = {x["evidence"].rpartition("-")[2]: x for x in region_replay.strict(self.out)["manifests"]}
        self.assertEqual({n: (x["status"], x["claim"]["status"]) for n, x in rows.items()},
                         dict(same=("ACCEPTED", "NO_GMIR_CHANGE"), silent=("NO_EVIDENCE", "UNSUPPORTED"),
                              invalid=("NO_EVIDENCE", "INVALID_INPUT")))

    def test_a_contradiction_is_rejected(self):
        untrusted = contract.capture_trust(["llvm/lib/CodeGen/MIRPrinter.cpp"])
        for name in ("silent", "invalid"):
            path = self.path(name)
            files = [path / "capture.json", path / "manifest.json", self.out / "run.json"]
            before = [p.read_bytes() for p in files]
            capture, manifest = (loads(b) for b in before[:2])

            def bind(trust, note):
                doc = dict(capture, trust=dict(capture["trust"], **trust))
                files[0].write_bytes(canonical(doc) + b"\n")
                return dict(manifest, captureHash=digest(doc), trust=dict(manifest["trust"], capture=note))
            local, other = capture["trust"]["capture"], untrusted["capture"]
            for reason, make in {
                    "manifest.captureHash": lambda: dict(manifest, captureHash="0" * 64),
                    "manifest.trust.capture": lambda: bind({}, other),
                    "capture.json.trust": lambda: bind(dict(paths=untrusted["paths"]), local),
                    "capture.pairing.function": lambda: dict(manifest, identity=dict(manifest["identity"], function="same")),
                    "manifest.functionHash": lambda: dict(manifest, functionHash="0" * 64),
                    "manifest.trust.binding": lambda: dict(manifest, trust=dict(manifest["trust"], binding="lean-checked")),
                    }.items():
                with self.subTest(name, reason=reason):
                    self.seal(name, make())
                    with self.assertRaisesRegex(proof.Rejected, reason.replace(".", r"\.")):
                        region_replay.strict(self.out)
                for p, data in zip(files, before):
                    p.write_bytes(data)
            # An untrusted capture says nothing about the function, so the input is not known to be invalid.
            with self.subTest(name, reason="status"):
                self.seal(name, bind(untrusted, other))
                if name == "invalid":
                    with self.assertRaisesRegex(proof.Rejected, r"\.status"):
                        region_replay.strict(self.out)
                    self.seal(name, bind(untrusted, other), "UNKNOWN")
                self.assertEqual(region_replay.strict(self.out)["status"], "ACCEPTED")
            for p, data in zip(files, before):
                p.write_bytes(data)


class Samples(unittest.TestCase):
    """Regression witnesses for truncation, shifts and hidden traps."""

    @staticmethod
    def outcome(lines, given, side="old"):
        graph = project(fx.module(dict(f=lines)), "f", side)[2]
        with explicit(given):
            return execute(graph, given, Semantics)

    def witness(self, given, old, new):
        from test_region_realign import run
        with tempfile.TemporaryDirectory() as tmp:
            row, _, _ = run(Path(tmp), "wrong", (old, new))
            self.assertEqual((row["status"], row["scope"]), ("REFUTED", "Function"), row)
        ends = [self.outcome(old, given), self.outcome(new, given, "new")]
        self.assertEqual([e["status"] for e in ends], ["done", "done"])
        self.assertNotEqual(*(e["observed"] for e in ends))
        return [given[f"$vgpr{k}"] for k in range(len(given))]

    def test_the_fourth_input(self):
        """F26-009: only the fourth input reaches the changed truncation. 64 fits in `i7` without a sign."""
        for order in ("xyzw", "wzyx"):
            a, b, c, d = order
            code = (f"%t:_(i7) = {{}}G_TRUNC %{d}(i32)\n%e = G_ZEXT %t(i7)\n%f = G_XOR %{a}, %{b}\n%g = G_XOR %f, %{c}\n"
                    "%r = G_XOR %g, %e")
            with self.subTest(order):
                inputs = {f"$vgpr{k}": 64 if c == d else 0 for k, c in enumerate("xyzw")}
                given = self.witness(inputs, *(fx.block(code.format(f), "%r", 4) for f in ("nuw ", "nsw ")))
                value = given["xyzw".index(d)]
                self.assertTrue(64 <= value < 128, given)

    def test_the_only_input_is_a_shift_amount(self):
        """F26-011: `2 << 95` is the only unsigned overflow of this shift. A larger amount is poison without the flag."""
        code = ["%x:_(i32) = COPY $vgpr0", "%c:_(i96) = G_CONSTANT i96 2", "%s:_(i96) = {}G_SHL %c, %x(i32)",
                "%k:_(i32) = G_CONSTANT i32 64", "%h:_(i96) = G_LSHR %s, %k(i32)", "%q:_(i32) = G_TRUNC %h(i96)",
                "$vgpr0 = COPY %q(i32)"]
        self.assertEqual(self.witness({"$vgpr0": 95}, *(fx.number([x.format(f) for x in code]) for f in ("", "nuw "))), [95])

    def test_an_unreachable_shift(self):
        """F26-012: an instruction of an unreachable block has no operands."""
        lines = ["bb.0:", "%0:_(i32) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1", "$vgpr0 = COPY %0(i32)",
                 "S_ENDPGM 0, implicit $vgpr0", "bb.1:", "%2:_(i32) = G_SHL %0, %1", "$vgpr0 = COPY %2(i32)",
                 "S_ENDPGM 0, implicit $vgpr0"]
        graph = project(fx.module(dict(f=lines)), "f", "old")[2]
        shift, = [i for i, x in enumerate(graph.instrs) if x["opKey"] == "G_SHL"]
        self.assertNotIn(shift, graph.reach_instr)
        given = {"$vgpr0": 1, "$vgpr1": 32}
        with explicit(given):
            self.assertEqual(execute(graph, given, Semantics)["status"], "done")

    def test_a_hidden_trap(self):
        """F26-016: the select hides the quotient of a division by zero. The division is undefined all the same."""
        head = "%c:_(i1) = G_ICMP intpred(eq), %y(i32), #0\n"
        body = "%q = G_UDIV %x, %y\n%r = G_SELECT %c(i1), %x, %q"
        given = {"$vgpr0": 1, "$vgpr1": 0}
        plain = self.outcome(fx.block(head + "%r = G_SELECT %c(i1), %x, #0", "%r"), given)
        hidden = self.outcome(fx.block(head + body, "%r"), given, "new")
        guarded = self.outcome(fx.block(head + body + "\n%s = G_ADD %r, #0", "%s"), given)
        self.assertEqual((plain["status"], hidden["status"], guarded["status"]), ("done", "undefined", "undefined"))
        self.assertEqual(guarded["observed"], hidden["observed"])


class BranchSamples(unittest.TestCase):
    """F26-019: a path-local definition may move to the entry block."""
    LESS = "%d:_(i1) = G_ICMP intpred({}), %x(i32), %y\n"

    def nested(self, early, late, jump):
        """The second branch is in block 1. Its condition comes from the entry block or from block 1."""
        return control(f"{HEAD}%c:_(i1) = G_ICMP intpred(ult), %x(i32), %y\n{early}{branch('%c', 2, 1)}"
                       f"bb.1:\n{late}{jump}bb.2:\nG_BR %bb.5\nbb.3:\n%a:_(i32) = G_ADD %x, %one\nG_BR %bb.5\n"
                       f"bb.4:\n%b:_(i32) = G_SUB %x, %one\nG_BR %bb.5\nbb.5:\n"
                       f"%r:_(i32) = G_PHI %y(i32), %bb.2, %a(i32), %bb.3, %b(i32), %bb.4\n{END}")

    def test_a_condition_moves_to_the_entry_block(self):
        old = self.nested("", self.LESS.format("slt"), branch("%d", 3, 4))
        for name, new in dict(
                complement=self.nested(self.LESS.format("sge"), "", branch("%d", 4, 3)),
                same=self.nested("%d:_(i1) = G_ICMP intpred(sgt), %y(i32), %x\n", "", branch("%d", 3, 4))).items():
            with self.subTest(name):
                case, _ = fx.extract((old, new))
                self.assertTrue(all(row["status"] != "REFUTED" for row in case.answers.values()))
                relation, _ = discover(case.planner.plan, case.regions, case.old, case.new, case.contract, case.budget)
                self.assertEqual(relation["regionIds"], [r["id"] for r in case.regions])
        wrong = self.nested(self.LESS.format("sge"), "", branch("%d", 3, 4))
        Samples().witness({"$vgpr0": 1, "$vgpr1": 0}, old, wrong)

    def test_the_veto_uses_common_samples(self):
        """Only the common path compares the two definitions. The other bypasses the change."""
        old = self.nested("", self.LESS.format("slt"), branch("%d", 3, 4))
        wrong = self.nested(self.LESS.format("sge"), "", branch("%d", 3, 4))
        bypass = {"$vgpr0": 0, "$vgpr1": 1}
        self.assertEqual(Samples.outcome(old, bypass)["observed"], Samples.outcome(wrong, bypass, "new")["observed"])
        Samples().witness({"$vgpr0": 1, "$vgpr1": 0}, old, wrong)


@fx.real_library_check
class EqualOutputs(Folder):
    """F26-020: two ports of one region have equal expressions, so the certificate has one output for them."""

    @staticmethod
    def two(conditions, jumps):
        """Two branches in sequence. Each one reads its own condition."""
        return control(f"{HEAD}{conditions}{branch('%c', *jumps[0])}"
                       f"bb.1:\n%a:_(i32) = G_ADD %x, %one\nG_BR %bb.3\nbb.2:\n%b:_(i32) = G_SUB %x, %one\nG_BR %bb.3\n"
                       f"bb.3:\n%p:_(i32) = G_PHI %a(i32), %bb.1, %b(i32), %bb.2\n{branch('%d', *jumps[1])}"
                       f"bb.4:\n%e:_(i32) = G_XOR %p, %y\nG_BR %bb.6\nbb.5:\n%f:_(i32) = G_AND %p, %y\nG_BR %bb.6\n"
                       f"bb.6:\n%r:_(i32) = G_PHI %e(i32), %bb.4, %f(i32), %bb.5\n{END}")

    def cases(self):
        here, there = ((2, 1), (5, 4)), ((1, 2), (4, 5))

        def pair(first, predicate, operands="%m(i32), %y"):
            return first + "".join(f"%{n}:_(i1) = G_ICMP intpred({predicate}), {operands}\n" for n in "cd")
        old = self.two(pair("%m:_(i32) = G_AND %x, %wide\n", "ult"), here)
        turned = "%m:_(i32) = G_AND %wide, %x\n"
        new = self.two(pair(turned, "uge"), there)
        divide = self.two(pair("%m:_(i32) = G_UREM %x, %y\n", "eq", "%m(i32), %zero"), here)
        lower = "%q:_(i32) = G_UDIV %x, %y\n%n:_(i32) = G_MUL %q, %y\n%m:_(i32) = G_SUB %x, %n\n"
        lowered_ = self.two(pair(lower, "ne", "%m(i32), %zero"), there)
        return dict(complement=(old, new, "PROVED"), complement_back=(new, old, "PROVED"),
                    equal=(old, self.two(pair(turned, "ugt", "%y(i32), %m"), here), "PROVED"),
                    trap=(divide, lowered_, "PROVED"),
                    wrong=(old, self.two(pair(turned, "uge"), (there[0], here[1])), "REFUTED"))

    def test_the_function_theorem_and_forged_evidence(self):
        cases = self.cases()

        def run(name):
            """One process for each pair, side by side."""
            here = self.root / name
            here.mkdir()
            for k, which in enumerate(("before", "after")):
                (here / (which + ".mir")).write_text(fx.module({name: cases[name][k]}))
            done = gmir("diff", here / "before.mir", here / "after.mir", "--forward", "--output", here / "out")
            self.assertEqual(done.returncode, 0, done.stderr)
            answer, = region_replay.strict(here / "out")["manifests"]
            return json.loads((here / "out/report.json").read_text())["functions"][name], answer
        found = dict(zip(cases, slots.each(run, cases)))
        self.assertEqual({n: (r["status"], r["scope"], a["status"]) for n, (r, a) in found.items()},
                         {n: (c[2], "Function", "ACCEPTED") for n, c in cases.items()})
        for name in ("complement", "equal", "trap"):
            evidence, = (self.root / name / "out/evidence").iterdir()
            step, = [s for b in json.loads((evidence / "composition.json").read_text())["blocks"] for s in b["steps"]
                     if "slots" in s]
            self.assertEqual((step["slots"], "traps" in step), ([0, 0], name == "trap"))

        # The numbers must say which ports share an output of the certificate.
        def change(value):
            def apply(doc):
                step, = [s for b in doc["blocks"] for s in b["steps"] if "slots" in s]
                if value is None:
                    del step["slots"]
                else:
                    step["slots"] = value
            return apply
        evidence, = (self.root / "complement/out/evidence").iterdir()

        def forged(value):
            path = self.root / f"forged{value}"
            shutil.copytree(evidence, path)
            edit(path, "composition.json", change(value))
            reseal(path)
            try:
                region_replay.strict(path)
            except (RegionError, proof.Rejected):
                return True
            return False
        values = (None, [0, 1], [0], [1, 1], [False, False])
        self.assertEqual(slots.each(forged, values), [True] * len(values))


@fx.real_library_check
class Slots(Folder):
    """F26-014: the jobs of all test processes share one limit."""
    # Each job writes a file and counts the files of all jobs that run.
    JOBS = ("import sys, os, time; from pathlib import Path\nsys.path.insert(0, sys.argv[1])\nimport slots\n"
            "root = Path(sys.argv[2])\n"
            "def job(k):\n    mine = root / f'{os.getpid()}-{k}'\n    mine.touch()\n    time.sleep(0.05)\n"
            "    names = [p.name for p in root.iterdir()]\n    mine.unlink()\n"
            "    return len(names), sum(n.startswith(f'{os.getpid()}-') for n in names)\n"
            "rows = slots.each(job, range(12))\nassert len(rows) == 12\nprint(*map(max, zip(*rows)))\n")

    def setUp(self):
        super().setUp()
        # The gate runs this class in a slot. Each test here has slots of its own.
        changed = patch.dict(os.environ, TMPDIR=str(self.root))
        changed.start()
        self.addCleanup(changed.stop)
        os.environ.pop(slots.HELD, None)

    def test_the_limit(self):
        running, most, lock = 0, 0, threading.Lock()

        def shard():
            nonlocal running, most
            with slot(self.root):
                with lock:
                    running += 1
                    most = max(most, running)
                time.sleep(0.02)
                with lock:
                    running -= 1
        with patch.dict(os.environ, GMIR_TEST_JOBS="3"):
            threads = [threading.Thread(target=shard) for _ in range(12)]
            for t in threads:
                t.start()
            for t in threads:
                t.join()
        self.assertEqual((running, most), (0, 3))

    def test_cancel_waiting_for_admission_or_capacity(self):
        for name in ("admission", "0"):
            with self.subTest(name=name), patch.dict(os.environ, GMIR_TEST_JOBS="1"):
                with (self.root / name).open("a") as busy:
                    self.assertTrue(slots.try_lock(busy))
                    stop = iter((False, True))
                    with slot(self.root, stopped=lambda: next(stop)) as number:
                        self.assertIsNone(number)
                with slot(self.root) as number:
                    self.assertEqual(number, 0)

    def test_another_process_holds_a_slot(self):
        code = ("import sys; sys.path.insert(0, sys.argv[1])\nfrom slots import slot\n"
                "with slot(sys.argv[2]) as k:\n    print(k, flush=True)\n    sys.stdin.read()\n")
        with patch.dict(os.environ, GMIR_TEST_JOBS="2"):
            with subprocess.Popen([fx.sys.executable, "-c", code, fx.ROOT / "tests", self.root], text=True,
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE) as other:
                self.assertEqual(other.stdout.readline(), "0\n")
                with slot(self.root) as k:
                    self.assertEqual(k, 1)
                other.stdin.close()
                other.wait(20)
            with slot(self.root) as k:
                self.assertEqual(k, 0)

    def test_a_group_with_parallel_jobs(self):
        """A group in a slot runs its jobs one after the other. A group without a slot takes one for each job."""
        running = self.root / "running"
        running.mkdir()
        code = [fx.sys.executable, "-c", self.JOBS, fx.ROOT / "tests", running]
        command = [fx.sys.executable, fx.ROOT / "tests/slots.py", *code]
        with patch.dict(os.environ, GMIR_TEST_JOBS="4"):
            groups = [subprocess.Popen(c, text=True, stdout=subprocess.PIPE) for c in (command, command, code, code)]
            rows = [tuple(map(int, g.communicate(timeout=60)[0].split())) for g in groups]
        self.assertEqual([g.returncode for g in groups], [0] * 4)
        self.assertEqual([own for _, own in rows[:2]], [1, 1])
        self.assertLessEqual(max(everything for everything, _ in rows), 4)
        # Without the other groups, the jobs do run at the same time.
        with patch.dict(os.environ, GMIR_TEST_JOBS="3"):
            alone = subprocess.run(code, text=True, capture_output=True, timeout=60, check=True)
        self.assertEqual(alone.stdout.split(), ["3", "3"])

    def test_the_pool_respects_the_limit(self):
        with (patch.dict(os.environ, GMIR_TEST_JOBS="2"), patch.object(tempfile, "tempdir", str(self.root)),
              patch.object(slots, "ThreadPoolExecutor", wraps=slots.ThreadPoolExecutor) as pool):
            self.assertEqual(slots.each(abs, iter([-1, -2, -3, -4])), [1, 2, 3, 4])
            pool.assert_called_once_with(2)

    def test_a_slot_in_a_slot(self):
        """With one slot in total, a second one would never come."""
        code = ("import sys; sys.path.insert(0, sys.argv[1])\nimport slots\nwith slots.slot() as a, slots.slot() as b:\n"
                "    print(a, b, slots.each(abs, [-1, -2]))\n")
        run = subprocess.run([fx.sys.executable, fx.ROOT / "tests/slots.py", fx.sys.executable, "-c", code, fx.ROOT / "tests"],
                             env=dict(os.environ, GMIR_TEST_JOBS="1"), capture_output=True, text=True, timeout=20)
        self.assertEqual((run.returncode, run.stdout), (0, "0 0 [1, 2]\n"), run.stderr)

    def test_the_command(self):
        run = subprocess.run([fx.sys.executable, fx.ROOT / "tests/slots.py", "bash", "-c", "echo text; exit 3"],
                             env=dict(os.environ, TMPDIR=str(self.root)), capture_output=True, text=True, timeout=20)
        self.assertEqual((run.returncode, run.stdout), (3, "text\n"), run.stderr)


class Schedule(Folder):
    """F26-014: the three parts of the Integration gate that run at the same time share one limit.

    The tools are the real ones, in a small project: run_groups.py with `--slots` for the ordinary groups, without it for
    the groups that start several processes, and measure.py for the corpus. Each job writes which jobs run with it.
    """
    JOB = """import fcntl, time, uuid
from pathlib import Path
TOP = Path(__file__).resolve().parents[1]

def job(kind):
    mine = TOP / 'running' / f'{kind}-{uuid.uuid4()}'
    deadline = time.monotonic() + 30
    with (TOP / 'lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        mine.touch()
        names = sorted(p.name.split('-')[0] for p in mine.parent.iterdir())
        (TOP / 'seen' / mine.name).write_text(' '.join(names))
        if len(names) >= 4:
            (TOP / 'full').touch()
        # Keep the first worker of each parallel tool until both overlap.
        wait = kind in ('corpus', 'heavy') and names.count(kind) == 1
        if {'corpus', 'heavy'} <= set(names):
            (TOP / 'mixed').touch()
    while not (TOP / 'full').exists() or (wait and not (TOP / 'mixed').exists()):
        if time.monotonic() >= deadline:
            raise TimeoutError(f'four slots or concurrent corpus and heavy jobs missing: {list(mine.parent.iterdir())}')
        time.sleep(0.02)
    with (TOP / 'lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        mine.unlink()
"""
    TEST = "import unittest\nfrom job import job\nfrom slots import each\nclass T(unittest.TestCase):\n    def test_x(self):\n        {}\n"

    def test_the_gate_has_one_limit(self):
        def put(name, text):
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
            return path
        for name in ("tests/run_groups.py", "tests/slots.py", "tests/command_time.py", "docs/phase26/measure.py"):
            put(name, (fx.ROOT / name).read_text())
        for name in ("running", "seen", "tmp"):
            (self.root / name).mkdir()
        put("tests/job.py", self.JOB)
        put("tests/test_main.py", self.TEST.format("job('main')"))
        put("tests/test_heavy.py", self.TEST.format("each(lambda _: job('heavy'), range(5))"))
        python = f"#!{fx.sys.executable}\nimport sys\nsys.path.insert(0, {str(self.root / 'tests')!r})\n"
        put(".lake/build/bin/gmir", python + "from job import job\njob('corpus')\n").chmod(0o755)
        for k in range(8):
            for side in ("before", "after"):
                put(f"corpus/p{k}/{side}.mir", "")
        lists = {kind: put(f"jobs.{kind}", "".join(f"{kind}{k} test_{kind}\n" for k in range(n)))
                 for kind, n in (("main", 8), ("heavy", 3))}
        python = [fx.sys.executable, "-B", "-S"]
        groups = {k: [*python, "tests/run_groups.py", path, "--logs", self.root / ".build/logs" / k, "--jobs", "16", "--full"]
                  for k, path in lists.items()}
        commands = [[*groups["main"], "--slots"], groups["heavy"],
                    [*python, "docs/phase26/measure.py", "corpus", ".", "corpus", self.root / "out", "--jobs", "16", "--replay"]]
        # The gate starts without a slot, but this test can have one.
        env = {k: v for k, v in os.environ.items() if k != slots.HELD} | dict(TMPDIR=str(self.root / "tmp"), GMIR_TEST_JOBS="4")
        runs = [subprocess.Popen(c, cwd=self.root, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                for c in commands]
        texts = [r.communicate(timeout=120)[0] for r in runs]
        self.assertEqual([r.returncode for r in runs], [0, 0, 0], texts)
        seen = [p.read_text().split() for p in (self.root / "seen").iterdir()]
        self.assertEqual(len(seen), 8 + 3 * 5 + 2 * 8)
        self.assertEqual(max(map(len, seen)), 4)
        self.assertTrue(any({"corpus", "heavy"} <= set(s) for s in seen), seen)

    def test_no_test_has_a_pool_of_its_own(self):
        """`each` is the only way to start several commands at the same time."""
        # These pools have short jobs that start no Lean process: Git commands and calls with a stand-in for the check.
        known = {"test_history.py", "test_library_cache.py"}
        found = {p.name for p in (fx.ROOT / "tests").glob("test_*.py")
                 if re.search(r"^(?:from|import) (?:concurrent|multiprocessing)", p.read_text(), re.M)}
        self.assertEqual(found, known)


@fx.real_library_check
class DivisionStatements(Folder):
    """F26-015 and F26-018: the first line `undefined division` of a local statement."""
    TEXT = ("inputs %x:_(i32), %y:_(i32)\n%r:_(i32) = G_{0}REM %x, %y\nret %r\n=>\n%q:_(i32) = G_{0}DIV %x, %y\n"
            "%m:_(i32) = G_MUL %q, %y\n%s:_(i32) = G_SUB %x, %m\nret %s\n")

    def text(self, sign):
        return traps.HEADER + "\n" + self.TEXT.format(sign)

    def test_the_conditions_of_the_other_direction(self):
        """F26-015: the source values count where the source does not trap. An unsigned target allows more inputs."""
        text = traps.HEADER + ("\ninputs %x:_(i32), %y:_(i32)\n%r:_(i32) = G_SREM %x, %y\nret %r\n=>\n"
                               "%s:_(i32) = G_UREM %x, %y\nret %s\n")
        names, dag, _ = read_rewrite(text)
        minimum, ones = "80000000", "ffffffff"
        rows = [encode_inputs(names, dag, dict(zip(names, p, strict=True))) for p in
                (("00000005", "00000000"), (minimum, ones), ("00000007", "00000002"))]
        def results(d):
            answers = []
            for row in rows:
                with explicit(row):
                    answers.append(evaluate(d, row))
            return answers
        forward, back = (results(d) for d in (dag, proof.reverse_dag(dag, True)))
        # Zero is undefined for both. The signed overflow is undefined for the signed operation only.
        self.assertEqual([r["refines"] for r in forward], [True, True, True])
        self.assertEqual([r["refines"] for r in back], [True, False, True])
        self.assertEqual([r["outputs"][0][0] == "poison" for r in back], [True, False, False])
        again = proof.reverse_dag(proof.reverse_dag(dag, True), True)
        self.assertEqual(results(again), forward)
        with self.assertRaisesRegex(Unsupported, "unsupported divisor"):
            results(proof.reverse_dag(dag))  # The outputs exchanged without new conditions.

    def test_the_node_limit_counts_used_nodes(self):
        """F26-015: a statement with 64 nodes in each direction. Between them, the encoding has unused nodes."""
        for size in range(40, 64):
            pad = "".join(f"%p{k}:_(i32) = G_ADD %{f'p{k - 1}' if k else 'x'}, %y\n" for k in range(size))
            text = (f"{traps.HEADER}\ninputs %x:_(i32), %y:_(i32)\n{pad}%r:_(i32) = G_SREM %p{size - 1}, %y\nret %r\n=>\n"
                    f"{pad}%s:_(i32) = G_UREM %p{size - 1}, %y\nret %s\n")
            dag = read_rewrite(text)[1]
            if len(dag["nodes"]) == 64:
                break
        self.assertEqual(len(dag["nodes"]), 64)
        self.assertGreater(len(traps.reverse(dag)["nodes"]), 64)
        back = proof.reverse_dag(dag, True)
        self.assertLessEqual(len(back["nodes"]), 64)
        self.assertEqual(len(proof.reverse_dag(back, True)["nodes"]), 64)

    def test_equivalence_and_replay(self):
        """F26-015: both directions have a proof, and strict replay builds the same reverse statement."""
        batch, rows = regions.Batch(self.root, "verify", equiv=True), {}
        wrong = self.text("U").replace("G_SUB %x, %m", "G_SUB %m, %x")
        for name, text in dict(urem=self.text("U"), srem=self.text("S"), wrong=wrong).items():
            batch.local(text, name, name, rows.setdefault(name, {}).update)
        batch.finish()
        want = dict(urem="PROVED", srem="PROVED", wrong="REFUTED")
        self.assertEqual({n: (r["status"], r["forward"]["status"], r["reverse"]["status"]) for n, r in rows.items()},
                         {n: (s, s, s) for n, s in want.items()})
        answer = region_replay.strict(self.root)
        self.assertEqual([(x["status"], x["claim"]["status"], x["claim"]["conclusion"]) for x in answer["manifests"]],
                         [("ACCEPTED", s, "equivalence") for s in want.values()])

    def test_vectors_are_refused(self):
        """F26-018: also if a reduction or an extraction gives a scalar output."""
        vector = "%v:_(<2 x i32>) = G_BUILD_VECTOR %x, %y\n%d:_(<2 x i32>) = G_UDIV %v, %v\n"
        for last in ("%r:_(i32) = G_VECREDUCE_ADD %d", "%r:_(i32) = G_EXTRACT_VECTOR_ELT %d, i32 0"):
            side = vector + last + "\nret %r\n"
            with self.subTest(last), self.assertRaisesRegex(Unsupported, "vectors or pointers"):
                read_rewrite(f"{traps.HEADER}\ninputs %x:_(i32), %y:_(i32)\n{side}=>\n{side}")


@fx.real_library_check
class RegionPorts(Folder):
    """F26-017: a changed region in two blocks becomes two regions with a port between them."""
    UREM = (("%d = G_AND %y, %x", "%r = G_UREM %x, %d"), ("%d = G_AND %x, %y", lowered("UREM", y="%d")))
    # Two values of one type go to the arm. Their definitions have another order on the new side.
    TWO = (("%d = G_AND %y, %x\n%e = G_OR %y, %x", "%r = G_SUB %d, %e"),
           ("%e = G_OR %x, %y\n%d = G_AND %x, %y", "%m = G_XOR %e, #-1\n%n = G_ADD %d, %m\n%r = G_ADD %n, #1"))

    def divided(self, pair):
        """The case, the plan with ports between regions and its closure. No Lean process runs."""
        case, _ = fx.extract(tuple(arm(*side) for side in pair))
        region, = case.regions
        plan = case.planner.divide(region["id"])
        self.assertIsNotNone(plan)
        return case, plan, case.planner.measured(plan)

    @staticmethod
    def copy(doc):
        return loads(canonical(doc))

    def test_the_function_theorem(self):
        old, new = self.UREM
        two = (("%d = G_AND %y, %x\n%e = G_OR %y, %x", "%a = G_AND %d, #255\n%b = G_AND %a, #15\n%r = G_XOR %b, %e"),
               ("%d = G_AND %x, %y\n%e = G_OR %x, %y", "%b = G_AND %d, #15\n%r = G_XOR %e, %b"))
        cases = dict(urem=(old, new, "PROVED"), back=(new, old, "PROVED"), two=(*two, "PROVED"),
                     wrong=(old, ("%d = G_AND %x, #7", new[1]), "REFUTED"))
        for k, which in enumerate(("before", "after")):
            (self.root / (which + ".mir")).write_text(fx.module({n: arm(*c[k]) for n, c in cases.items()}))
        out = self.root / "out"
        run = gmir("diff", self.root / "before.mir", self.root / "after.mir", "--forward", "--output", out)
        self.assertEqual(run.returncode, 0, run.stderr)
        rows = json.loads((out / "report.json").read_text())["functions"]
        self.assertEqual({n: (r["status"], r["scope"]) for n, r in rows.items()},
                         {n: (c[2], "Function") for n, c in cases.items()})
        self.assertEqual([(r["oldOps"], r["newOps"]) for r in rows["urem"]["regions"]], [(1, 1), (1, 3)])
        self.assertEqual([r["status"] for r in rows["urem"]["alignmentRounds"]], ["REGIONS_PROVED", "PROVED"])
        for x in region_replay.strict(out)["manifests"]:
            name = x["evidence"].rpartition("-")[2]
            self.assertEqual((x["status"], x["function"]["status"]), ("ACCEPTED", cases[name][2]))

    def test_the_samples_select_the_mates(self):
        case, plan, closed = self.divided(self.TWO)
        names = [{g.instrs[i]["opKey"]: g.name(v) for i in range(len(g.instrs)) for v in g.results[i]}
                 for g in (case.old, case.new)]
        self.assertEqual(joints_of(plan.doc), {(names[0][op], names[1][op]) for op in ("G_AND", "G_OR")})
        self.assertEqual(len(closed.regions), 3)

    def test_no_mate_no_plan(self):
        """The new arm reads two values and the old arm one. The planner does not guess."""
        case, _ = fx.extract((arm("%d = G_AND %y, %x", "%r = G_ADD %d, #0"),
                              arm("%d = G_AND %x, %y\n%e = G_XOR %y, %y", "%r = G_ADD %d, %e")))
        self.assertEqual(len(case.regions), 2)
        for region in case.regions:
            self.assertIsNone(case.planner.divide(region["id"]))

    def test_the_checker_derives_the_port(self):
        case, plan, closed = self.divided(self.UREM)
        given = case.old, case.new, case.contract
        coverage, regions_ = closed.coverage, closed.regions
        check_function(*given, plan.doc, coverage, regions_)
        relation = relate(case.old, case.new, plan.doc, coverage)
        for r in regions_:
            check_binding(*given, relation, r, None, Syntax)
        port, = [p for c in plan.doc["cuts"] for p in c["ports"] if p["evidence"][0]["kind"] == "region"]

        def forged(change):
            """Apply one change to the port of the plan and to the output of the region."""
            doc, rows = self.copy(plan.doc), self.copy(regions_)
            for p in (p for c in doc["cuts"] for p in c["ports"] if p["id"] == port["id"]):
                change(p["evidence"])
            for o in (o for r in rows for o in r["exits"][0]["outputs"] if o["id"] == port["id"]):
                change(o["uses"])
            return doc, rows
        for name, change in dict(none=lambda e: e.clear(), other=lambda e: e[0].update(new=e[0]["new"] + "x"),
                                 twice=lambda e: e.append(dict(e[0])), index=lambda e: e[0].update(index=0),
                                 operand=lambda e: e[0].update(kind="operand", index=0)).items():
            doc, rows = forged(change)
            with self.subTest(name), self.assertRaises(BindingError):
                check_function(*given, doc, coverage, rows)
        # Without the port, the reader has no reason to use one variable for the two values.
        relation.joints = set()
        with self.assertRaisesRegex(BindingError, "entry.inputs"):
            for r in regions_:
                check_binding(*given, relation, r, None, Syntax)

    def test_a_port_without_a_reader(self):
        """Only the unchanged division reads the divisor. A plan cannot say that a region reads it too."""
        case, _ = fx.extract((arm("%d = G_AND %y, %x", "%r = G_UDIV %x, %d"), arm("%d = G_AND %x, %y", "%r = G_UDIV %x, %d")))
        plan, coverage = case.planner.plan.doc, case.files["coverage.json"]
        given = case.old, case.new, case.contract
        check_function(*given, plan, coverage, case.regions)
        plan, rows = self.copy(plan), self.copy(case.regions)
        port, = [p for c in plan["cuts"] for p in c["ports"]]
        out, = rows[0]["exits"][0]["outputs"]
        for uses in (port["evidence"], out["uses"]):
            uses.append(dict(kind="region", old=out["old"], new=out["new"]))
        with self.assertRaisesRegex(BindingError, "cite an unknown place"):
            check_function(*given, plan, coverage, rows)

    def test_no_region_relies_on_itself(self):
        def region(name, reads, writes):
            return dict(id=name, entry=dict(inputs=[dict(old=x, new=x) for x in reads]),
                        exits=[dict(outputs=[dict(old=x, new=x) for x in writes])])
        joints = {(x, x) for x in "pq"}
        check_order(joints, [region("a", "x", "p"), region("b", "p", "q"), region("c", "pq", "r")])
        for bad in ([region("a", "p", "p")], [region("a", "q", "p"), region("b", "p", "q")]):
            with self.assertRaisesRegex(RegionError, "cycle"):
                check_order(joints, bad)


class Pairs(Folder):
    """Run `gmir diff` on named pairs of functions."""

    def write(self, pairs, name="in"):
        here = self.root / name
        here.mkdir()
        for k, which in enumerate(("before", "after")):
            (here / (which + ".mir")).write_text(fx.module({n: c[k] for n, c in pairs.items()}))
        return here

    def diff(self, pairs, *flags, name="in", env=None):
        """The report rows and the output directory."""
        here = self.write(pairs, name)
        run = gmir("diff", here / "before.mir", here / "after.mir", "--forward", *flags, "--output", here / "out", env=env)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.report = json.loads((here / "out/report.json").read_text())
        return self.report["functions"], here / "out"


@fx.real_library_check
class RegisterOverlap(Pairs):
    """F26-048: two views of one register on the two sides are not two independent inputs."""
    WIDE = ["%0:_(i64) = COPY $vgpr2_vgpr3", "%1:_(i32) = G_TRUNC %0(i64)", "$vgpr0 = COPY %1(i32)",
            "SI_RETURN implicit $vgpr0"]
    LOW = ["%1:_(i32) = COPY $vgpr2", "$vgpr0 = COPY %1(i32)", "SI_RETURN implicit $vgpr0"]
    # The entry registers of one side only: the observed register, or a part of it, is also an input.
    OBSERVED = ["$vgpr0 = COPY $vgpr2", "SI_RETURN implicit $vgpr0"]
    # `region_vector.check_views` is about registers with lanes. The contract has the rule for all others.
    HALVES = tuple([f"%0:_(i16) = COPY $vgpr2_{x}", "%1:_(i32) = G_ZEXT %0(i16)", "$vgpr0 = COPY %1(i32)",
                    "SI_RETURN implicit $vgpr0"] for x in ("lo16", "hi16"))

    def cases(self):
        other = [self.WIDE[0], "%2:_(i64) = G_CONSTANT i64 4294967295", "%3:_(i64) = G_AND %0, %2",
                 "%1:_(i32) = G_TRUNC %3(i64)", *self.WIDE[2:]]
        high = [x.replace("$vgpr2", "$vgpr3") for x in self.LOW]
        # Each side leaves another view of the entry value in the observed register.
        left = ["%0:_(i32) = COPY $vgpr1", "$vgpr5 = COPY %0(i32)", "SI_RETURN implicit $vgpr0"]
        right = ["%0:_(i64) = COPY $vgpr0_vgpr1", "%1:_(i32) = G_TRUNC %0(i64)", "$vgpr0 = COPY %1(i32)",
                 "SI_RETURN implicit $vgpr0"]
        return dict(low=(self.WIDE, self.LOW), low_back=(self.LOW, self.WIDE), high=(self.WIDE, high),
                    same=(self.WIDE, other), observed=(left, right), observed_back=(right, left), halves=self.HALVES)

    def test_no_verdict(self):
        rows, out = self.diff(self.cases())
        # An observed register without a write has no type, and the contract refuses that first.
        self.assertEqual({n: (r["status"], r.get("reason")) for n, r in rows.items() if n != "same"},
                         {n: ("UNSUPPORTED", "entry input type $vgpr0" if n.startswith("observed") else "register-overlap")
                          for n in self.cases() if n != "same"})
        self.assertEqual((rows["same"]["status"], rows["same"]["scope"]), ("PROVED", "Function"))
        for x in region_replay.strict(out)["manifests"]:
            name = Path(x["evidence"]).name.split("-", 1)[1]
            self.assertEqual(x.get("function") is not None, name == "same", x)

    def test_unknown_inputs_of_dead_writes(self):
        def body(reg):
            return [f"liveins: {reg}", f"%0:_(i32) = COPY {reg}", "dead $vgpr0 = COPY %0(i32)",
                    "%1:_(i32) = G_CONSTANT i32 7", "$vgpr0 = COPY %1(i32)", "SI_RETURN implicit $vgpr0"]

        # Neither input has known storage units. Only the second write reaches the return.
        rows, out = self.diff({"dead": (body("$flat_scr_lo"), body("$xnack_mask_lo"))})
        row = rows["dead"]
        self.assertEqual((row["status"], row["reason"], row["function"]), ("UNSUPPORTED", "register-overlap", None))
        replay, = region_replay.strict(out)["manifests"]
        self.assertEqual((replay["status"], replay["claim"]["status"], replay["function"]),
                         ("ACCEPTED", "UNSUPPORTED", None))
        self.assertEqual([(x["old"], x["new"]) for x in replay["entry"]["inputs"]],
                         [("entry/$flat_scr_lo", None), (None, "entry/$xnack_mask_lo")])
        self.assertEqual(replay["gaps"], ["register-overlap"])

        # Even a resealed coverage record must account for the entry gap.
        folder = Path(replay["evidence"])
        edit(folder, "coverage.json", lambda d: d.update(status="complete", gaps=[]))
        reseal(folder)
        with self.assertRaisesRegex(proof.Rejected, "coverage[.]gaps: register-overlap"):
            region_replay.strict(folder)

    def test_evidence_of_the_earlier_rule_fails(self):
        """A tool without the rules makes a refutation from an entry state that does not exist."""
        code = ("import runpy, sys\nsys.path[:0] = [%r, %r]\nfrom region_core import contract\n"
                "import region_program, region_vector\n"
                "contract.register_overlap = region_program.shared_storage = lambda x: None\n"
                "region_vector.check_views = lambda *x: None\nsys.argv = ['gmir', *sys.argv[1:]]\n"
                "runpy.run_path(%r, run_name='__main__')\n"
                % (*(str(fx.ROOT / d) for d in ("integration", "region-core/python")), str(fx.ROOT / "integration/cli.py")))
        for name, pair, reason in (("low", (self.WIDE, self.LOW), "register-overlap"), ("halves", self.HALVES, "register-overlap")):
            with self.subTest(name):
                here = self.write({name: pair}, name)
                out = here / "out"
                run = subprocess.run([sys.executable, "-B", "-S", "-c", code, "diff", here / "before.mir", here / "after.mir",
                                      "--forward", "--output", out], capture_output=True, text=True, cwd=fx.ROOT)
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertEqual(json.loads((out / "report.json").read_text())["functions"][name]["status"], "REFUTED")
                with self.assertRaisesRegex((proof.Rejected, RegionError), reason):
                    region_replay.strict(out)

    def test_the_names(self):
        def shared(a, b):
            return shared_inputs(a.split(), b.split())
        self.assertEqual(shared("$vgpr2_vgpr3", "$vgpr2"), ("$vgpr2", "$vgpr2_vgpr3"))
        self.assertEqual(shared("$vcc", "$vcc_lo"), ("$vcc", "$vcc_lo"))
        self.assertEqual(shared("$sgpr4_sgpr5_sgpr6_sgpr7", "$sgpr6_sgpr7"), ("$sgpr4_sgpr5_sgpr6_sgpr7", "$sgpr6_sgpr7"))
        for a, b in (("$vgpr2", "$vgpr2"), ("$vgpr2", "$vgpr3"), ("$vgpr0_vgpr1", "$vgpr2_vgpr3"), ("$sgpr2", "$vgpr2"),
                     ("$vgpr2 $noreg7", "$vgpr2 $noreg7"), ("$vgpr2", "$vgpr2 $noreg7")):
            self.assertIsNone(shared(a, b), (a, b))
        # Two names of unknown families can be one register, if each side has its own.
        self.assertIsNotNone(shared("$foo", "$bar"))
        # The lanes of one vector shape are independent, and so is the address of an object.
        pair, item = "$vgpr0_vgpr1", "$object.global.a.b.size4.align4.strong"
        for a, b in ((pair + "[0:2xi32]", pair + "[1:2xi32]"), ("$xmm0[0:2xi32]", "$xmm0[1:2xi32]"), (item, "$vgpr1")):
            self.assertIsNone(shared(a, b), (a, b))
        for a, b in ((pair + "[0:2xi32]", pair + "[0:4xi16]"), (pair + "[0:2xi32]", "$vgpr1"), (pair + "[0:2xi32]", pair),
                     ("$src_shared_base", "$src_shared_base_hi")):
            self.assertIsNotNone(shared(a, b), (a, b))

    def test_the_value_slice(self):
        """The statement without a function has one variable for each name too."""
        import slices
        with self.assertRaisesRegex(Unsupported, "overlapping live-in"):
            slices.project(["bb.0:", *self.WIDE], ["bb.0:", *self.LOW], False)


@fx.real_library_check
class DefinedResults(Pairs):
    """F26-035 and F26-042: defined operands give defined results of carries and bit fields."""

    @staticmethod
    def branch(define, swap=False):
        """A branch on a computed bit. The two arms add in the two orders."""
        a, b = ("%y, %x", "%x, %y") if swap else ("%x, %y", "%y, %x")
        return fx.number(["bb.0:", "successors: %bb.1, %bb.2", "%x:_(i32) = COPY $vgpr0", "%y:_(i32) = COPY $vgpr1",
                          *define.splitlines(), "G_BRCOND %c(i1), %bb.1", "G_BR %bb.2",
                          "bb.1:", "successors: %bb.3", f"%a:_(i32) = G_ADD {a}", "G_BR %bb.3",
                          "bb.2:", "successors: %bb.3", f"%b:_(i32) = G_XOR {b}", "G_BR %bb.3",
                          "bb.3:", "%p:_(i32) = G_PHI %a(i32), %bb.1, %b(i32), %bb.2", "$vgpr0 = COPY %p(i32)",
                          "SI_RETURN implicit $vgpr0"])
    PROVED = dict(
        carry="%s:_(i32), %c:_(i1) = G_UADDO %x, %y",
        carry_in="%s:_(i32), %k:_(i1) = G_USUBO %x, %y\n%t:_(i32), %c:_(i1) = G_UADDE %s, %y, %k",
        product="%s:_(i32), %c:_(i1) = G_SMULO %x, %y",
        extract="%c:_(i1) = G_EXTRACT %x(i32), 7",
        unmerge="%l:_(i16), %h:_(i16) = G_UNMERGE_VALUES %x(i32)\n%z:_(i16) = G_CONSTANT i16 0\n"
                "%c:_(i1) = G_ICMP intpred(eq), %h(i16), %z",
        merge="%m:_(i64) = G_MERGE_VALUES %x(i32), %y(i32)\n%w:_(i64) = G_INSERT %m(i64), %x(i32), 16\n"
              "%c:_(i1) = G_TRUNC %w(i64)",
        count="%n:_(i32) = G_CTLZ %x(i32)\n%c:_(i1) = G_TRUNC %n(i32)")
    # These operations can give poison for defined operands.
    OPEN = dict(zero_poison="%n:_(i32) = G_CTLZ_ZERO_POISON %x(i32)\n%c:_(i1) = G_TRUNC %n(i32)",
                flag="%n:_(i32) = nuw G_ADD %x, %y\n%c:_(i1) = G_TRUNC %n(i32)",
                shift="%n:_(i32) = G_SHL %x, %y(i32)\n%c:_(i1) = G_TRUNC %n(i32)")

    def test_total_correctness(self):
        cases = {**self.PROVED, **self.OPEN}
        rows, out = self.diff({n: (self.branch(d), self.branch(d, True)) for n, d in cases.items()}, "--total")
        for name in self.PROVED:
            with self.subTest(name):
                row = rows[name]
                self.assertEqual((row["status"], row["scope"]), ("PROVED", "Function"), row.get("reason"))
                self.assertIn("Program.Total", row["function"]["theorem"])
        for name in self.OPEN:
            with self.subTest(name):
                self.assertNotEqual(rows[name]["status"], "PROVED")
                self.assertIn("missing-rank", rows[name]["function"]["reason"])
        for x in region_replay.strict(out)["manifests"]:
            name = Path(x["evidence"]).name.split("-", 1)[1]
            self.assertEqual((x.get("function") or {}).get("status") == "PROVED", name in self.PROVED, x)

    def test_the_checker_rejects_a_wrong_claim(self):
        """The Lean checker has its own list of operations."""
        ok = "(fun _ _ => true)"
        rows = {".carryOut .uadd (.input 0 : Expr 8) (.input 1) (.input 2)": True, ".overflow .smul (.input 0 : Expr 8) (.input 1)": True,
                ".extract 3 (.input 0 : Expr 8)": True, ".part (.input 0 : Expr 8) 5": True,
                ".merge (.more (.input 0 : Expr 1) (.last (.lit 0)))": True, ".count .leadingNZ (.input 0 : Expr 8)": False,
                ".count .trailingNZ (.input 0 : Expr 8)": False, ".shl (.input 0 : Expr 1) (.input 1 : Expr 1)": False,
                ".requireBit (.input 0) (.input 1)": False, ".division false false false (.input 0) (.input 1)": False,
                ".merge (.more (.input 0 : Expr 1) (.last (.shl (.lit 0) (.lit 0 : Expr 1))))": False}
        text = "import GMIR\nopen GMIR\n" + "".join(
            f"example : ({x} : Expr 1).defd {ok} = {str(v).lower()} := by decide\n" for x, v in rows.items())
        run, _ = region_program.run_lean(text, 300)
        self.assertEqual(run.returncode, 0, run.stdout)


class Importer(unittest.TestCase):
    """F26-039, F26-041 and F26-049."""

    @staticmethod
    def keys(line, *before):
        lines = ["%x:_(i32) = COPY $vgpr0", "%y:_(i16) = G_TRUNC %x(i32)", *before, line, "$vgpr0 = COPY %x(i32)"]
        case, _ = fx.extract((fx.number(lines),) * 2)
        doc = case.old.doc
        return [(i["opKey"], (i["effects"] or dict(unknowns=[]))["unknowns"]) for i in doc["instrs"] if i["opKey"] not in ("COPY", "const")][1:]

    def test_an_immediate_has_a_fixed_place(self):
        good = {"%r:_(i8) = G_EXTRACT %x(i32), 16": "G_EXTRACT:16", "%r:_(i32) = G_INSERT %x(i32), %y(i16), 16": "G_INSERT:16",
                "%r:_(i32) = G_SEXT_INREG %x, 8": "G_SEXT_INREG:8",
                "%r:_(i1) = G_ICMP intpred(eq), %x(i32), %x": "G_ICMP:eq"}
        for line, key in good.items():
            with self.subTest(line):
                self.assertEqual(self.keys(line), [(key, [])])
        for line in ("%r:_(i8) = G_EXTRACT 16, %x(i32)", "%r:_(i32) = G_INSERT %x(i32), 16, %y(i16)",
                     "%r:_(i32) = G_INSERT 16, %x(i32), %y(i16)", "%r:_(i32) = G_SEXT_INREG 8, %x",
                     "%r:_(i1) = G_ICMP %x(i32), intpred(eq), %x"):
            with self.subTest(line):
                (_, unknowns), = self.keys(line)
                self.assertEqual(unknowns, ["unmodeled-opcode"])

    def test_an_undef_use_has_the_type_of_its_register(self):
        define = "%f:_(f32) = G_BITCAST %x(i32)"
        plain, = self.keys("%r:_(i32) = G_BITCAST undef %f", define)[1:]
        typed, = self.keys("%r:_(i32) = G_BITCAST undef %f(f32)", define)[1:]
        self.assertEqual(plain, typed)
        self.assertEqual(typed, ("G_BITCAST undef:0:i32:0", ["nondeterministic-value"]))
        lines = fx.number(["%x:_(i32) = COPY $vgpr0", define, "%r:_(i32) = G_BITCAST undef %f(i32)", "$vgpr0 = COPY %x(i32)"])
        case, _ = fx.extract((lines, lines))
        self.assertIn("inconsistent type", case.reason)
        # Another operation cannot read the bits of a floating-point register, also through an undef use.
        _, unknowns = self.keys("%r:_(i32) = G_ADD undef %f(f32), %x", define)[-1]
        self.assertIn("unmodeled-type", unknowns)

    def test_two_splits_of_one_value(self):
        """The parts of two widths of one value are two operations of a statement."""
        head = ["bb.0:", "%x:_(i64) = COPY $vgpr2_vgpr3", "%f:_(i64) = G_FREEZE %x"]
        tail = ["%r:_(i32) = G_ADD %b, %h", "$vgpr0 = COPY %r(i32)", "S_ENDPGM 0, implicit $vgpr0"]
        halves = "%a:_(i32), %b:_(i32) = G_UNMERGE_VALUES %f(i64)"
        quarters = "%c:_(i16), %d:_(i16), %e:_(i16), %g:_(i16) = G_UNMERGE_VALUES %f(i64)"

        def shifted(name, ty, by):
            return [f"%k{by}:_(i64) = G_CONSTANT i64 {by}", f"%s{by}:_(i64) = G_LSHR %f, %k{by}(i64)", f"%{name}:_({ty}) = G_TRUNC %s{by}(i64)"]
        for k, part in enumerate("cdeg"):
            with self.subTest(part):
                old = [halves, quarters, f"%h:_(i32) = G_ZEXT %{part}(i16)"]
                new = [*shifted("b", "i32", 32), *(shifted("q", "i16", 16 * k) if k != 2 else ["%q:_(i16) = G_TRUNC %s32(i64)"]),
                       "%h:_(i32) = G_ZEXT %q(i16)"]
                pair = tuple(fx.number([*head, *code, *tail]) for code in (old, new))
                case, _ = fx.extract(pair)
                case.answers = {}
                plan = region_plan.compose({s: case.files[f"graph.{s}.json"] for s in ("old", "new")},
                                           case.files["coverage.json"], [])
                text, = plan[1]
                self.assertRegex(text, r"%\w+:_\(i32\), %\w+:_\(i32\) = G_UNMERGE_VALUES")
                self.assertRegex(text, r"(%\w+:_\(i16\), ){3}%\w+:_\(i16\) = G_UNMERGE_VALUES")
                read_rewrite(text)


@fx.real_library_check
class ProofReuse(Pairs):
    """F26-032, F26-044, F26-050 and F26-051: what a command reuses, and what it says about that."""

    def test_planned_statements_use_the_proof_cache(self):
        import choice_flows
        env = dict(os.environ, GMIR_CACHE=str(self.root / "cache"))
        old, new, _ = choice_flows.build()["c09_zext_wide"]
        found = []
        for k in range(2):
            rows, out = self.diff(dict(f=(old, new)), name=f"run{k}", env=env)
            self.assertEqual((rows["f"]["status"], rows["f"]["scope"]), ("PROVED", "Function"))
            composition, = out.glob("evidence/*/composition.json")
            self.assertIn('"planned"', composition.read_text())
            found.append((self.report["cache"]["hits"], self.report["cache"]["misses"]))
        self.assertGreaterEqual(found[0][1], 1)
        self.assertEqual(found[0][0], 0)
        self.assertEqual(found[1], (found[0][1], 0))
        self.assertEqual(region_replay.strict(self.root / "run1/out")["status"], "ACCEPTED")

    def test_a_batch_counts_its_own_processes(self):
        with patch.dict(proof.STATS, {k: 7 for k in proof.STATS}):
            clock = regions.Clock()
            self.assertEqual(set(clock.counted().values()), {0})
            self.assertEqual((clock.row("diff")["library_check_count"], clock.row("diff")["lean_elab_ms"]), (0, None))
            self.assertNotIn("library_reuse_count", clock.row("diff"))
            proof.STATS["library_reuse_count"] += 2
            proof.STATS["library_check_count"] += 1
            batch = regions.Batch(self.root, "diff", clock=clock)
            batch.rewrites = {}
            totals = batch.totals([])
            self.assertEqual((totals["libraryReuses"], totals["libraryChecks"]), (2, 1))
            self.assertNotIn("libraryReplayReuses", totals)

    def test_an_earlier_certificate_gets_a_real_check(self):
        import verify
        text = "inputs %x:_(i32), %y:_(i32)\n%r:_(i32) = G_ADD %x, %y\nret %r\n=>\n%r:_(i32) = G_ADD %y, %x\nret %r\n"
        other = text.replace("G_ADD", "G_AND")
        for name, known, want in (("none", {}, True), ("one", {text: "old"}, False),
                                  ("all", {text: "old", other: "old"}, False)):
            with self.subTest(name):
                (self.root / name).mkdir()
                with patch.object(verify, "prove_batch", side_effect=lambda rows, _: [(None, "new") for _ in rows]), \
                        patch.object(verify, "checked_results", side_effect=InterruptedError) as check:
                    with self.assertRaises(InterruptedError):
                        verify.verify_batch(self.root / name, [text, other], {}, known=known)
                self.assertEqual(check.call_args.kwargs, dict(fresh=want))
        for fresh in (True, False):
            with patch.object(proof.library_cache, "replays", return_value=True), \
                    patch.object(proof, "run_tree", side_effect=InterruptedError) as run:
                with self.assertRaises(InterruptedError):
                    proof.checked_results([], fresh=fresh)
                self.assertEqual(proof.REUSE in run.call_args.args[0], fresh)

    def test_prove_reports_the_first_replay(self):
        import cli
        path = self.root / "a.mir"
        for row, want in ((dict(libraryCheck="reused"), dict(libraryCheck="reused")), ({}, None)):
            def verification(args, row=row):
                args.output.mkdir()
                (args.output / "c.gmir").write_text("{}")
                return dict(results=[dict(row, certificate="c.gmir")], summary={})
            args = SimpleNamespace(file=path, equiv=False, explain=False, certificate=None)
            with patch("verify.run_verification", side_effect=verification), \
                    patch.object(cli, "replay_many", return_value=[dict(status="PROVED")]):
                self.assertEqual(cli.prove(args, b"").get("firstReplay"), want)


@fx.real_library_check
class PhysicalOutputs(Pairs):
    """F26-036: a changed region can end at the writes of physical registers."""

    def cases(self):
        import choice_flows
        freeze, second = "%f:_(i32) = G_FREEZE %x\n", "%g:_(i32) = G_FREEZE %y\n"
        pair, compare = "%s:_(i32), %c:_(i1) = G_UADDO %f, %y\n", "%s:_(i32) = G_ADD %f, %y\n%c:_(i1) = G_ICMP intpred(ult), %s(i32), %y\n"
        carry = "%b:_(i32) = G_ZEXT %c(i1)\n"
        # No unchanged instruction stands between the changed code and the copies.
        old = choice_flows.block(freeze + second + pair + carry + "%d:_(i32) = G_SUB %f, %g", "%s", "%b", "%d")
        new = choice_flows.block(freeze + second + compare + carry + "%n:_(i32) = G_SUB %g, %f\n%d:_(i32) = G_SUB %zero, %n",
                                 "%s", "%b", "%d")
        wrong = choice_flows.block(freeze + second + compare + carry + "%d:_(i32) = G_SUB %g, %f", "%s", "%b", "%d")
        return dict(direct=(old, new), direct_back=(new, old), wrong=(old, wrong))

    def test_direct_outputs(self):
        rows, out = self.diff(self.cases())
        for name, row in rows.items():
            with self.subTest(name):
                self.assertNotIn("kill-set-id", json.dumps(row))
                if name == "wrong":
                    self.assertNotEqual(row["status"], "PROVED")
                else:
                    self.assertEqual((row["status"], row["scope"]), ("PROVED", "Function"), row["function"])
        self.assertEqual(region_replay.strict(out)["status"], "ACCEPTED")

    def test_each_register_has_its_own_number(self):
        names = [f"${c}{k}" for c in ("vgpr", "sgpr", "agpr", "ttmp", "w", "x", "b", "h", "s", "d", "q", "r") for k in range(1000)]
        names += ["$" + "_".join(f"{c}{k + j}" for j in range(n)) for c in ("vgpr", "sgpr", "agpr", "ttmp") for k in range(300)
                  for n in (2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 32, 64)]
        names += ["$" + n for n in region_program.SPECIAL]
        # These names are no class with a number: a gap in a tuple, another spelling, a class that nobody knows.
        odd = ["$vgpr1_vgpr3", "$vgpr2_sgpr3", "$vgpr01", "$vgpr1000", "$vgpr2_lo16", "$noreg", "vgpr1", "$SCC", "$",
               "$" + "_".join(f"vgpr{k}" for k in range(65))]
        numbers = [region_program.location(n) for n in (*names, *odd)]
        self.assertEqual(len(set(numbers)), len(names) + len(odd))
        self.assertTrue(all(region_program.LOCATIONS <= n < region_program.COMPACT for n in numbers[:len(names)]))
        self.assertTrue(all(n >= region_program.NAMED for n in numbers[len(names):]))

    def test_the_theorem_sees_the_return_register(self):
        """The same value in another return register is another observation. `firstLocation` must agree with `location`."""
        a, b, odd = (region_program.location(n) for n in ("$vgpr0", "$sgpr0", "$vgpr1_vgpr3"))
        lines = ["import GMIR", "open GMIR", region_program.PLACES,
                 f"def left : Program := ⟨[⟨[], .ret \"ret\" [(32, {a})]⟩], by decide +kernel⟩"]
        for k, to in enumerate((b, odd, 7)):
            lines += [f"def right{k} : Program := ⟨[⟨[⟨32, {to}, .input {a}⟩], .ret \"ret\" [(32, {to})]⟩], by decide +kernel⟩",
                      f"example : ¬ left.Refines right{k} := Program.not_refines_of_refutes (z := entryRegs [(32, {a}, 5)]) "
                      "(eo := .stop 1) (en := .stop 1) (by decide +kernel)"]
        run, _ = region_program.run_lean("\n".join(lines) + "\n", 300)
        self.assertEqual((run.returncode, run.stdout), (0, ""))


@fx.real_library_check
class SharedDefinition(Folder):
    """Release: the local freeze statements read a G_IMPLICIT_DEF as `ChoiceProgram` does, or they refuse it.

    `ChoiceProgram` gives one value to all reads of one definition. The local model has a choice for each freeze.
    """
    LANES = """%x:_(<2 x i32>) = G_IMPLICIT_DEF
%v:_(<2 x i32>) = G_FREEZE %x
%a:_(i32), %b:_(i32) = G_UNMERGE_VALUES %v
ret %a, %b, %a
"""
    SHARED = """%x:_(i32) = G_IMPLICIT_DEF
%a:_(i32) = G_FREEZE %x
%b:_(i32) = G_FREEZE %x
ret %a, %b, %a
"""
    SPLAT = """%x:_(i32) = G_IMPLICIT_DEF
%s:_(<2 x i32>) = G_BUILD_VECTOR %x, %x
%v:_(<2 x i32>) = G_FREEZE %s
%a:_(i32), %b:_(i32) = G_UNMERGE_VALUES %v
ret %a, %b, %a
"""
    TWO = SHARED.replace("%a:_", "%y:_(i32) = G_IMPLICIT_DEF\n%a:_", 1).replace("%b:_(i32) = G_FREEZE %x", "%b:_(i32) = G_FREEZE %y")
    # A second freeze of a frozen value makes no choice.
    AGAIN = SHARED.replace("%b:_(i32) = G_FREEZE %x", "%b:_(i32) = G_FREEZE %a")
    REASON = "ambiguous-undefined-value: several G_FREEZE read one G_IMPLICIT_DEF"

    # The decoder before the correction. The source of `frozen.py` stays as it is, so the checker digest is the present one.
    EARLIER = """import frozen, inspect
source = inspect.getsource(frozen.decode)
assert source.count("if args[0] in undefined:") == 1
exec(source.replace("if args[0] in undefined:", "if False:"), vars(frozen))
"""

    def write(self, name, *sides):
        path = self.root / (name + ".mir")
        path.write_text("=>\n".join(sides))
        return path

    def test_both_directions(self):
        cases = dict(split=(self.LANES, self.SHARED), join=(self.SHARED, self.LANES), splat=(self.LANES, self.SPLAT),
                     same=(self.SHARED, self.SHARED), one=(self.AGAIN, self.SHARED),
                     two=(self.LANES, self.TWO), again=(self.AGAIN, self.AGAIN), wrong=(self.LANES, self.AGAIN))
        out = self.root / "out"
        run = gmir("verify", *(self.write(n, *pair) for n, pair in cases.items()), "--equiv", "--output", out)
        rows = dict(zip(cases, json.loads(run.stdout)["results"], strict=True))
        for name in ("split", "join", "splat", "same", "one"):
            self.assertEqual((rows[name]["status"], rows[name]["reason"]), ("UNSUPPORTED", self.REASON), name)
            self.assertNotIn("certificate", rows[name])
        self.assertEqual({n: rows[n]["status"] for n in ("two", "again", "wrong")},
                         dict(two="PROVED", again="PROVED", wrong="REFUTED"))
        # One value for two outputs is a possible result of two values, and not the other way round.
        self.assertEqual([rows["wrong"][d]["status"] for d in proof.DIRECTIONS], ["PROVED", "REFUTED"])
        self.assertEqual(region_replay.strict(out)["status"], "ACCEPTED")

    def test_replay_rejects_the_earlier_reading(self):
        """An earlier tool made certificates for both directions. The certificate alone and the directory are rejected."""
        code = ("import runpy, sys\nsys.path[:0] = [%r, %r]\n" % tuple(
            str(fx.ROOT / d) for d in ("integration", "region-core/python")) + self.EARLIER + """
import proof
from worker import canonical

def checked(jobs, *, fresh=True):
    # `proof.checked_results` without its new process, which has the present decoder.
    data = [canonical(package) + bytes([10]) for package, _, _ in jobs]
    results = proof.replay_many([(raw, path.read_bytes()) for raw, (_, path, _) in zip(data, jobs)])
    for raw, result, (_, _, certificate) in zip(data, results, jobs):
        certificate.write_bytes(raw)
        result["certificate"] = str(certificate)
    return results

proof.checked_results = checked
sys.argv = ["gmir", *sys.argv[1:]]
runpy.run_path(%r, run_name="__main__")
""" % str(fx.ROOT / "integration/cli.py"))
        path, out = self.write("split", self.LANES, self.SHARED), self.root / "out"
        run = subprocess.run([sys.executable, "-B", "-S", "-c", code, "verify", path, "--equiv", "--output", out],
                             capture_output=True, text=True, cwd=fx.ROOT)
        self.assertEqual(run.returncode, 0, run.stderr)
        row, = json.loads(run.stdout)["results"]
        # The reverse direction is wrong for a definition with one value.
        self.assertEqual([row[d]["status"] for d in ("forward", "reverse")], ["PROVED", "PROVED"])
        with self.assertRaisesRegex(proof.Rejected, "statement semanticKey"):
            region_replay.strict(out)
        certificate, = out.glob("*.gmir")
        single = gmir("replay", certificate, "--rewrite", path)
        self.assertEqual((single.returncode, json.loads(single.stderr)["diagnostic"]), (1, "REPLAY_REJECTED"))

    @staticmethod
    def sides():
        """Each side with a live-in, two definitions, two freezes and two outputs, without its unused lines."""
        for first, second in itertools.product(("%x", "%u", "%v"), ("%x", "%u", "%v", "%a")):
            for outputs in itertools.product(("%a", "%b"), repeat=2):
                freezes = {"%a": first, "%b": second}
                used = set(outputs) | ({"%a"} if "%b" in outputs and second == "%a" else set())
                yield {n: r for n, r in freezes.items() if n in used}, outputs

    @staticmethod
    def text(side):
        freezes, outputs = side
        lines = [f"{n}:_(i1) = G_IMPLICIT_DEF" for n in ("%u", "%v") if n in freezes.values()]
        return "\n".join([*lines, *(f"{n}:_(i1) = G_FREEZE {r}" for n, r in freezes.items()), "ret " + ", ".join(outputs), ""])

    @staticmethod
    def constraints(side, poison):
        """Equalities shared by all outputs. Every fresh symbol is independent."""
        freezes, outputs = side
        values = {"%x": None if poison else "%x", "%u": "%u", "%v": "%v"}
        for name, read in freezes.items():
            values[name] = values[read] or name
        terms = [values[n] for n in outputs] + ["%x"]
        return {(i, j) for i, a in enumerate(terms) for j, b in enumerate(terms) if i < j and a == b}

    def test_each_small_statement_agrees_with_the_choice_model(self):
        import frozen
        earlier = dict(vars(frozen))
        exec(self.EARLIER.replace("import frozen, inspect", "").replace("vars(frozen)", "earlier"),
             dict(frozen=frozen, inspect=inspect, earlier=earlier))
        sides = list({self.text(s): s for s in self.sides()}.values())
        table = {self.text(s): [self.constraints(s, poison) for poison in (False, True)] for s in sides}

        def shared(side):
            reads = [r for r in side[0].values() if r in ("%u", "%v")]
            return len(reads) != len(set(reads))
        counts, wrong = dict(PROVED=0, REFUTED=0, refused=0), set()
        for old, new in itertools.product(sides, repeat=2):
            a, b = self.text(old), self.text(new)
            text = "inputs %x:_(i1)\n" + a + "=>\n" + b
            want = "PROVED" if all(s <= t for s, t in zip(table[a], table[b])) else "REFUTED"
            if shared(old) or shared(new):
                counts["refused"] += 1
                with self.assertRaisesRegex(Unsupported, self.REASON):
                    read_rewrite(text)
                with patch.object(frozen, "decode", earlier["decode"]):
                    _, dag, _ = read_rewrite(text)
                got = "PROVED" if "choices" in frozen.search(dag["outputs"]) else "REFUTED"
                if got != want:
                    wrong.add((got, want))
                continue
            _, dag, _ = read_rewrite(text)
            self.assertEqual("PROVED" if "choices" in frozen.search(dag["outputs"]) else "REFUTED", want, text)
            counts[want] += 1
        self.assertTrue(all(n >= 50 for n in counts.values()), counts)
        # The earlier decoder gave wrong verdicts of both kinds.
        self.assertEqual(wrong, {("PROVED", "REFUTED"), ("REFUTED", "PROVED")})


@fx.real_library_check
class Package(Folder):
    """F26-037: the archive of cli-package.sh has each file that a build and a strict replay read."""

    def run_in(self, where, *command, **kw):
        run = subprocess.run(command, cwd=where, capture_output=True, text=True, **kw)
        self.assertEqual(run.returncode, 0, run.stdout[-1500:] + run.stderr[-1500:])
        return run.stdout

    def test_the_unpacked_archive_replays(self):
        # The script packs a commit, so a new repository gets the files of this checkout as one commit.
        source, unpacked = self.root / "source", self.root / "lean-gmir"
        for name in self.run_in(fx.ROOT, "git", "ls-files", "-z", "-co", "--exclude-standard").split("\0"):
            if name and (fx.ROOT / name).is_file():
                (source / name).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(fx.ROOT / name, source / name)
        git = ("git", "-c", "user.name=test", "-c", "user.email=test@example.invalid", "-c", "commit.gpgsign=false")
        for command in (("init", "-q"), ("add", "-A"), ("commit", "-q", "-m", "x")):
            self.run_in(source, *git, *command)
        archive = self.root / "checker.tar.gz"
        with archive.open("wb") as out:
            subprocess.run(["bash", "integration/cli-package.sh"], cwd=source, stdout=out, check=True)
        self.run_in(self.root, "tar", "xzf", archive)
        packed = {str(p.relative_to(unpacked)) for p in unpacked.rglob("*") if p.is_file()}
        self.assertLessEqual({"MainCore.lean", "integration/region_program.py", "integration/region_choice.py",
                              "integration/region_plan.py", "region-core/python/region_core/storage.py"}, packed)
        self.assertEqual([x for x in packed if x.startswith(("tests/", "docs/"))], [])
        # Each root of the package is there, so `lake build` finds its modules. The built library is the same text.
        text = (unpacked / "lakefile.toml").read_text()
        for name in re.findall(r'^root = "(\w+)"', text, re.M):
            self.assertIn(name + ".lean", packed)
        (unpacked / ".lake").symlink_to(fx.ROOT / ".lake")
        import choice_flows
        old, new, _ = choice_flows.build()["c18_multi_region"]
        for side, lines in (("before", old), ("after", new)):
            (self.root / f"{side}.mir").write_text(fx.module(dict(f=lines)))
        evidence, cli = self.root / "evidence", [sys.executable, "-B", "-E", "-s", "-S", "integration/cli.py"]
        self.run_in(unpacked, *cli, "diff", self.root / "before.mir", self.root / "after.mir", "--forward", "--output", evidence)
        self.assertEqual(json.loads((evidence / "report.json").read_text())["functions"]["f"]["status"], "PROVED")
        self.assertIn("ACCEPTED", self.run_in(unpacked, *cli, "replay", "--evidence", evidence, "--strict"))


@fx.real_library_check
class GateTools(Folder):
    """The two tools of the Integration gate that failed on a busy machine or on an output without evidence."""

    def output(self, name, status, contract, reason, schema="GMIRRegionEvidence/v1"):
        path = self.root / name / "evidence/0000-f"
        path.mkdir(parents=True)
        (self.root / name / "report.json").write_text(json.dumps(dict(functions=dict(f=dict(status=status)))))
        (path / "manifest.json").write_text(json.dumps(dict(schema=schema, contractHash=contract)))
        (self.root / f"{name}.replay.log").write_text(json.dumps(dict(diagnostic="REPLAY_REJECTED", reason=reason)) + "\n")
        return self.report.nothing_to_replay(self.root, name)

    def test_only_an_output_without_a_claim_has_nothing_to_replay(self):
        sys.path.insert(0, str(fx.ROOT / "docs/phase26"))
        self.addCleanup(sys.path.remove, str(fx.ROOT / "docs/phase26"))
        import report
        self.report, none = report, "no region evidence below /x"
        self.assertTrue(self.output("empty", "UNSUPPORTED", None, none))
        for status in ("PROVED", "REFUTED", "REGIONS_PROVED", "REGIONS_REFUTED", "SLICE_PROVED", "SLICE_REFUTED"):
            self.assertFalse(self.output(status, status, None, none), status)
        self.assertFalse(self.output("bound", "UNSUPPORTED", "0" * 64, none))
        self.assertFalse(self.output("statement", "UNSUPPORTED", None, none, schema="RegionStatement/v1"))
        self.assertFalse(self.output("other", "UNSUPPORTED", None, "no evidence manifest below /x"))
        self.assertFalse(self.output("forged", "UNSUPPORTED", None, "/x: manifest.trust"))
        (self.root / "empty.replay.log").write_text("Traceback\n")
        self.assertFalse(report.nothing_to_replay(self.root, "empty"))

    def test_a_missing_record_stops_the_comparison(self):
        """F26-056: the fixtures, the runs, the reports and the replays have the same names."""
        sys.path.insert(0, str(fx.ROOT / "docs/phase26"))
        self.addCleanup(sys.path.remove, str(fx.ROOT / "docs/phase26"))
        import report
        names = ("a", "b", "c")
        side = dict(sha256="0", triple="amdgcn", layout="")
        row = dict(status="PROVED", comparison="c", direction="d", basis="function-theorem", scope="Function")

        def compare(*, check=True, old=lambda runs, root: None, new=lambda runs, root: None):
            with tempfile.TemporaryDirectory(dir=self.root) as tmp:
                for which, change in (("old", old), ("new", new)):
                    use = dict(seconds=1, cpu=1, peakKB=1, code=0)
                    rows = {n: dict(use) for n in names}
                    if which == "new":
                        rows |= {n + ".replay": dict(use, replay="ACCEPTED") for n in names}
                    for n in names:
                        (Path(tmp, which, n)).mkdir(parents=True)
                        Path(tmp, which, n, "report.json").write_text(json.dumps(
                            dict(base=side, head=side, forwardOnly=True, functions=dict(f=row))))
                    runs = dict(checkout="x", jobs=1, pairs=len(names), runs=rows)
                    change(runs, Path(tmp, which))
                    Path(tmp, which, "runs.json").write_text(json.dumps(runs))
                args = SimpleNamespace(old=Path(tmp, "old"), new=Path(tmp, "new"), csv=None, check=check, inputs=None)
                with patch("sys.stdout", io.StringIO()):
                    return report.corpus(args)

        def without(name):
            return lambda runs, root: runs["runs"].pop(name)
        self.assertFalse(compare())
        self.assertFalse(compare(check=False, new=lambda runs, root: [runs["runs"].pop(n + ".replay") for n in names]))
        for name, change in dict(
                replay=dict(new=without("b.replay")), run=dict(new=without("b")), old_run=dict(old=without("b")),
                replays=dict(new=lambda runs, root: [runs["runs"].pop(n + ".replay") for n in names]),
                report=dict(new=lambda runs, root: (root / "b/report.json").unlink()),
                old_report=dict(old=lambda runs, root: (root / "b/report.json").unlink()),
                other=dict(new=lambda runs, root: runs["runs"].update({"d.replay": runs["runs"]["a.replay"]})),
                pairs=dict(new=lambda runs, root: runs.update(pairs=4)),
                fixture=dict(new=lambda runs, root: (runs["runs"].pop("b"), runs["runs"].pop("b.replay"),
                                                     runs.update(pairs=2), (root / "b/report.json").unlink()))).items():
            with self.subTest(name), self.assertRaisesRegex(SystemExit, "differ"):
                compare(**change)

        # F26-059: a failed command of either run stops the check. The verdicts of both runs are equal here.
        def failed(name, code=1):
            return lambda runs, root: runs["runs"][name].update(code=code)
        self.assertTrue(compare(old=failed("b")))
        self.assertTrue(compare(new=failed("b")))
        self.assertTrue(compare(new=failed("b.replay", code=2)))

    def test_an_unchanged_function_needs_equal_text(self):
        """F28 stage D: UNSUPPORTED that becomes NO_GMIR_CHANGE is no loss only if both inputs have the same text."""
        sys.path.insert(0, str(fx.ROOT / "docs/phase26"))
        self.addCleanup(sys.path.remove, str(fx.ROOT / "docs/phase26"))
        import report
        text = "--- |\n  define void @f() {{ ret void }}\n...\n---\nname: f\nbody: |\n  bb.0:\n    {}\n...\n---\nname: g\nbody: |\n  bb.0:\n    S_ENDPGM 0\n"
        sides = {"before": text.format("S_ENDPGM 0 ; one"), "after": text.format("S_ENDPGM 0"), "other": text.format("S_ENDPGM 1")}
        for case, after in (("equal", "after"), ("changed", "other")):
            (self.root / case).mkdir()
            for name, key in (("before", "before"), ("after", after)):
                (self.root / case / f"{name}.mir").write_text(sides[key])
        hashes = {k: hashlib.sha256(v.encode()).hexdigest() for k, v in sides.items()}
        reports = {n: dict(base=dict(sha256=hashes["before"]), head=dict(sha256=hashes[k])) for n, k in (("equal", "after"), ("changed", "other"))}
        self.assertEqual(report.unchanged(self.root, reports), {("equal", "f"), ("equal", "g"), ("changed", "g")})
        reports["equal"]["head"]["sha256"] = hashes["other"]
        with self.assertRaisesRegex(SystemExit, "not the input of the run"):
            report.unchanged(self.root, reports)
        old, new = dict(status="UNSUPPORTED"), dict(status="NO_GMIR_CHANGE")
        self.assertNotIn("investigate", report.classify(old, new, True))
        self.assertIn("investigate", report.classify(old, new))
        # Equal text excuses nothing else.
        for before in ("PROVED", "REFUTED"):
            self.assertIn("lost claim: investigate", report.classify(dict(status=before), new, True))
        self.assertIn("investigate", report.classify(new, old, True))

    def test_the_replay_counter_is_used_for_one_replay_at_a_time(self):
        """F26-060: `libraryChecks` is the difference of a counter of the process. Production makes one replay in each
        process, and a test class that replays in several threads does not read the number."""
        def names(node):
            return {getattr(x, "attr", getattr(x, "id", None)) for x in ast.walk(node)}

        def replays(node, functions, seen=()):
            """Does this code use `region_replay.strict`, also through functions of its file?"""
            if any(isinstance(x, ast.Attribute) and x.attr == "strict" for x in ast.walk(node)):
                return True
            return any(replays(f, functions, (*seen, n)) for n in names(node) - set(seen) for f in functions.get(n, ()))
        parallel, readers = set(), set()
        for path in sorted((fx.ROOT / "tests").glob("test_*.py")):
            tree, functions = ast.parse(path.read_text()), {}
            for x in ast.walk(tree):
                if isinstance(x, ast.FunctionDef):
                    functions.setdefault(x.name, []).append(x)
            for part in tree.body:
                name = path.stem, getattr(part, "name", None)
                for x in ast.walk(part):
                    if isinstance(x, ast.Call) and names(x.func) & {"each", "map", "submit", "Thread"} and \
                            any(replays(a, functions) for a in (*x.args, *(k.value for k in x.keywords))):
                        parallel.add(name)
                    if isinstance(x, ast.Subscript) and getattr(x.slice, "value", None) == "libraryChecks":
                        readers.add(name)
        self.assertLessEqual({("test_entry_parity", "Examples"), ("test_legalizer", "Legalizer"),
                              ("test_phase26_fixes", "EqualOutputs")}, parallel)
        self.assertLessEqual({"test_refinement", "test_regions", "test_library_cache"}, {m for m, _ in readers})
        self.assertFalse(parallel & readers)
        calls = [p.name for p in sorted((fx.ROOT / "integration").rglob("*.py")) for x in ast.walk(ast.parse(p.read_text()))
                 if isinstance(x, ast.Call) and getattr(x.func, "attr", getattr(x.func, "id", None)) == "strict"]
        self.assertEqual(calls, ["cli.py"])

    def test_a_command_of_a_test_has_time_for_a_library_check(self):
        self.assertGreater(fx.COMMAND_LIMIT, proof.replay_limit(1))
        for name in ("cli", "cli_automatic", "analysis"):
            text = (fx.ROOT / f"tests/test_{name}.py").read_text()
            self.assertRegex(text, r"subprocess\.run\(\[BIN, \*args\][^)]*timeout=COMMAND_LIMIT", name)


if __name__ == "__main__":
    unittest.main()
