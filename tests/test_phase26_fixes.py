"""Regression tests for the deferred review findings of Phase 2.6. Each class names its finding, F26-NNN.

F26-008 has its test in test_live_extraction.py: that file must run alone.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import threading
import time
import unittest
from unittest.mock import patch

import region_fixtures as fx
import proof
import region_capture
import region_program
import region_replay
import regions
import traps
import worker
from control_cases import END, HEAD, branch, graph as control
from division_cases import arm, lowered
from mir import Unsupported, evaluate, read_rewrite, sample
from region_core import contract
from region_core.binding import BindingError, check_binding, check_function, relate
from region_core.canon import RegionError, canonical, digest, loads
from region_core.discovery import veto
from region_core.exec import boundary_rows, check_statement, limits, run as execute
from region_core.graph.ports import check_order, joints_of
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

        def link(path):
            (path / "bin/llvm-as").rename(self.root / "moved")
            (path / "bin/llvm-as").symlink_to(self.root / "moved")
        for name, change in dict(
                file=lambda p: (p / "bin/llvm-as").write_text("mine"), more=lambda p: (p / "notes").write_text("mine"),
                directory=lambda p: (p / "mine").mkdir(), missing=lambda p: (p / "bin/llvm-dis").unlink(),
                no_record=lambda p: (p / "ir_tools.sha256").unlink(),
                record=lambda p: (p / "ir_tools.sha256").write_text(""), link=link).items():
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


class TimeLimit(Folder):
    """F26-005: no process of a Lean run continues after the time limit."""

    def gone(self, pid):
        """True if the process ended. Its new parent can need a moment to collect it."""
        for _ in range(50):
            try:
                state = Path(f"/proc/{pid}/stat").read_text().rpartition(")")[2].split()[0]
            except FileNotFoundError:
                return True
            if state == "Z":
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
    """F26-009, F26-011, F26-012 and F26-016: rows of the untrusted search. Lean checks each witness later."""

    def witness(self, old, new):
        case, _ = fx.extract((old, new))
        self.assertTrue(case.witness)
        given = case.witness["inputs"]
        ends = [execute(g, given, Semantics) for g in (case.old, case.new)]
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
                given = self.witness(*(fx.block(code.format(f), "%r", 4) for f in ("nuw ", "nsw ")))
                value = given["xyzw".index(d)]
                self.assertTrue(64 <= value < 128, given)

    def test_the_only_input_is_a_shift_amount(self):
        """F26-011: `2 << 95` is the only unsigned overflow of this shift. A larger amount is poison without the flag."""
        code = ["%x:_(i32) = COPY $vgpr0", "%c:_(i96) = G_CONSTANT i96 2", "%s:_(i96) = {}G_SHL %c, %x(i32)",
                "%k:_(i32) = G_CONSTANT i32 64", "%h:_(i96) = G_LSHR %s, %k(i32)", "%q:_(i32) = G_TRUNC %h(i96)",
                "$vgpr0 = COPY %q(i32)"]
        self.assertEqual(self.witness(*(fx.number([x.format(f) for x in code]) for f in ("", "nuw "))), [95])

    def test_an_unreachable_shift(self):
        """F26-012: an instruction of an unreachable block has no operands."""
        lines = ["bb.0:", "%0:_(i32) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1", "$vgpr0 = COPY %0(i32)",
                 "S_ENDPGM 0, implicit $vgpr0", "bb.1:", "%2:_(i32) = G_SHL %0, %1", "$vgpr0 = COPY %2(i32)",
                 "S_ENDPGM 0, implicit $vgpr0"]
        graph = project(fx.module(dict(f=lines)), "f", "old")[2]
        shift, = [i for i, x in enumerate(graph.instrs) if x["opKey"] == "G_SHL"]
        self.assertNotIn(shift, graph.reach_instr)
        self.assertEqual(limits((graph, graph), Semantics), [])
        inputs = [dict(location=f"$vgpr{k}", type="i32") for k in range(2)]
        self.assertTrue(boundary_rows(inputs, (graph, graph), Semantics))

    @staticmethod
    def dag(nodes, outputs):
        return dict(inputs=["i32", "i32"], nodes=nodes, outputs=outputs)

    def test_a_hidden_trap(self):
        """F26-016: the select hides the quotient of a division by zero. The division is undefined all the same."""
        x, y, zero = ["in", 0], ["in", 1], ["lit", "i32", "00000000"]
        total = ["G_ADD", [], ["i32"], [x, y]]
        nodes = [total, ["G_ICMP:eq", [], ["i1"], [y, zero]], ["G_UDIV", [], ["i32"], [x, y]],
                 ["G_SELECT", [], ["i32"], [["n", 1, 0], x, ["n", 2, 0]]]]
        same = nodes + [["G_SELECT", [], ["i32"], [["n", 1, 0], x, zero]]]
        # The target selects its operand `x` for a zero divisor, and it traps before that.
        guarded = same + [["G_ADD", [], ["i32"], [["n", 3, 0], zero]]]
        found = check_statement(self.dag(guarded, [[["n", 3, 0], ["n", 5, 0]]]), Semantics)
        self.assertIsNone(found)
        only_target = [["G_ICMP:eq", [], ["i1"], [y, zero]], ["G_UDIV", [], ["i32"], [x, y]],
                       ["G_SELECT", [], ["i1"], [["n", 0, 0], ["n", 0, 0], ["n", 0, 0]]],
                       ["G_ICMP:eq", [], ["i1"], [["n", 1, 0], ["n", 1, 0]]],
                       ["G_SELECT", [], ["i1"], [["n", 0, 0], ["n", 0, 0], ["n", 3, 0]]]]
        found = check_statement(self.dag(only_target, [[["lit", "i1", "1"], ["n", 4, 0]]]), Semantics)
        self.assertEqual((found["output"], found["new"]), (None, "undefined"))
        self.assertIn(found["inputs"][1], (0, "poison"))
        # The other direction: the source is undefined for a zero divisor, and equal for each other one.
        self.assertIsNone(check_statement(self.dag(only_target, [[["n", 4, 0], ["lit", "i1", "1"]]]), Semantics))


class BranchSamples(unittest.TestCase):
    """F26-019: a value on one path only has no sample on the other path. The two sides keep the same sample."""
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
                self.assertIsNone(case.witness)
                self.assertEqual([a["failure"] for a in case.attempts], [None])
                rows = [b[s][n] for b in case.banks for s, n in (("old", "bb.1/0#0"), ("new", "bb.0/7#0"))]
                self.assertIn(None, rows[0])
                self.assertNotIn(None, rows[1])
        # A wrong condition is still refused, by the samples that both sides have.
        case, _ = fx.extract((old, self.nested(self.LESS.format("sge"), "", branch("%d", 3, 4))))
        self.assertTrue(case.witness)

    def test_the_veto_uses_common_samples(self):
        def bank(old, new):
            return dict(source="data", old=dict(a=old), new=dict(b=new))
        for old, new, want in (((None, (1,)), ((0,), (1,)), True), ((None, (1,)), ((1,), (0,)), False)):
            self.assertEqual(veto([bank(old, new)], "a", "b")[0], want)
        # A bank without a common sample says nothing. The next one decides.
        empty = bank((None, (1,)), ((1,), None))
        for value, want in ((1, True), (0, False)):
            self.assertEqual(veto([empty, bank(((1,),), ((value,),))], "a", "b")[0], want)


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
        rows = [sample(names, dag, dict(zip(names, p, strict=True))) for p in
                (("00000005", "00000000"), (minimum, ones), ("00000007", "00000002"))]
        forward, back = (evaluate(d, rows) for d in (dag, proof.reverse_dag(dag, True)))
        # Zero is undefined for both. The signed overflow is undefined for the signed operation only.
        self.assertEqual([r["refines"] for r in forward], [True, True, True])
        self.assertEqual([r["refines"] for r in back], [True, False, True])
        self.assertEqual([r["outputs"][0][0] == "poison" for r in back], [True, False, False])
        again = proof.reverse_dag(proof.reverse_dag(dag, True), True)
        self.assertEqual(evaluate(again, rows), forward)
        with self.assertRaisesRegex(Unsupported, "unsupported divisor"):
            evaluate(proof.reverse_dag(dag), rows)  # The outputs exchanged without new conditions.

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
        return case, plan, case.planner.measured(plan)[0]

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
        region, = case.regions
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


if __name__ == "__main__":
    unittest.main()
