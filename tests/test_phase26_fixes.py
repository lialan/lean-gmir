"""Regression tests for the deferred review findings of Phase 2.6. Each class names its finding, F26-NNN."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import threading
import time
import unittest
from unittest.mock import patch

import native_report
import region_fixtures as fx
from control_cases import END, HEAD, branch, graph as control
from division_cases import arm, lowered
import slots
from slots import slot
from test_region_report import compared, replay
from test_regions import gmir

PIN = fx.PIN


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
        native_report.completed(run)
        self.assertEqual(native_report.functions(out)["f"]["status"], "REFUTED")

    def test_another_target(self):
        for change in (lambda s: s.replace('target triple = "amdgcn-amd-amdhsa"', 'target triple  = "amdgcn-amd-amdpal"'),
                       lambda s: s.replace('"amdgcn-amd-amdhsa"', '"amdgcn-amd-amdpal"')):
            out, run = self.diff(change)
            native_report.completed(run)
            row = native_report.functions(out)["f"]
            self.assertEqual((row["status"], row["reason"], row["function"]), ("UNSUPPORTED", "target or SSA transition", None))
        _, run = self.diff(lambda s: s.replace("target triple =", "target tripel ="))
        self.assertEqual((run.returncode, run.stdout), (2, ""))
        self.assertIn("LLVM_MIR_INPUT", run.stderr)


@fx.real_library_check
class NoContract(Folder):
    """F26-007: strict replay checks the record of a function that has no result."""

    def test_the_records(self):
        same = fx.block("%r = G_ADD %x, %y", "%r")
        out, rows, again = compared(self.root, dict(same=(same, same), silent=fx.special()["no_observation"]))
        self.assertEqual({n: r["status"] for n, r in rows.items()}, dict(same=native_report.UNCHANGED, silent="UNSUPPORTED"))
        self.assertEqual((again["silent"]["status"], again["silent"]["claim"]["status"], again["silent"]["function"]),
                         ("ACCEPTED", "UNSUPPORTED", None))

        def silent(**fields):
            return lambda report: report["runs"][0]["functions"]["silent"].update(fields)
        for k, change in enumerate((silent(status="UNKNOWN"), silent(status="PROVED"), silent(reason="another reason"),
                                    lambda report: report["runs"][0]["unchangedFunctions"].append("silent"))):
            with self.subTest(k):
                copy = native_report.forged(out, self.root / f"forged-{k}", "report.json", change)
                self.assertEqual(native_report.rejected(gmir("replay", "--evidence", copy, "--strict")),
                                 ("REPLAY_FAILED", "mismatched report.json"))


@fx.real_library_check
class EqualOutputs(Folder):
    """F26-020: two ports of one region have equal expressions."""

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

    def test_the_function_theorem(self):
        cases = self.cases()
        _, rows, again = compared(self.root, {n: c[:2] for n, c in cases.items()})
        self.assertEqual({n: (r["status"], r["scope"], again[n]["status"]) for n, r in rows.items()},
                         {n: (c[2], "Function", "ACCEPTED") for n, c in cases.items()})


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
    """F26-014: the two parts of the Integration gate that run at the same time share one limit.

    The tools are the real ones, in a small project: run_groups.py with `--slots` for the ordinary groups, and without it
    for the groups that start several processes. Each job writes which jobs run with it.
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
        wait = names.count(kind) == 1
        if {'main', 'heavy'} <= set(names):
            (TOP / 'mixed').touch()
    while not (TOP / 'full').exists() or (wait and not (TOP / 'mixed').exists()):
        if time.monotonic() >= deadline:
            raise TimeoutError(f'four slots or concurrent main and heavy jobs missing: {list(mine.parent.iterdir())}')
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
        for name in ("tests/run_groups.py", "tests/slots.py", "tests/command_time.py"):
            put(name, (fx.ROOT / name).read_text())
        for name in ("running", "seen", "tmp"):
            (self.root / name).mkdir()
        put("tests/job.py", self.JOB)
        put("tests/test_main.py", self.TEST.format("job('main')"))
        put("tests/test_heavy.py", self.TEST.format("each(lambda _: job('heavy'), range(5))"))
        lists = {kind: put(f"jobs.{kind}", "".join(f"{kind}{k} test_{kind}\n" for k in range(n)))
                 for kind, n in (("main", 8), ("heavy", 3))}
        python = [fx.sys.executable, "-B", "-S"]
        groups = {k: [*python, "tests/run_groups.py", path, "--logs", self.root / ".build/logs" / k, "--jobs", "16", "--full"]
                  for k, path in lists.items()}
        commands = [[*groups["main"], "--slots"], groups["heavy"]]
        # The gate starts without a slot, but this test can have one.
        env = {k: v for k, v in os.environ.items() if k != slots.HELD} | dict(TMPDIR=str(self.root / "tmp"), GMIR_TEST_JOBS="4")
        runs = [subprocess.Popen(c, cwd=self.root, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                for c in commands]
        texts = [r.communicate(timeout=120)[0] for r in runs]
        self.assertEqual([r.returncode for r in runs], [0, 0], texts)
        seen = [p.read_text().split() for p in (self.root / "seen").iterdir()]
        self.assertEqual(len(seen), 8 + 3 * 5)
        self.assertEqual(max(map(len, seen)), 4)
        self.assertTrue(any({"main", "heavy"} <= set(s) for s in seen), seen)

    def test_no_test_has_a_pool_of_its_own(self):
        """`each` is the only way to start several commands at the same time."""
        # These pools have short jobs that start no Lean process: Git commands and calls with a stand-in for the check.
        known = {"test_library_cache.py"}
        found = {p.name for p in (fx.ROOT / "tests").glob("test_*.py")
                 if re.search(r"^(?:from|import) (?:concurrent|multiprocessing)", p.read_text(), re.M)}
        self.assertEqual(found, known)


@fx.real_library_check
class RegionPorts(Folder):
    """F26-017: a changed region can have instructions in two blocks."""
    UREM = (("%d = G_AND %y, %x", "%r = G_UREM %x, %d"), ("%d = G_AND %x, %y", lowered("UREM", y="%d")))
    # Two values of one type go to the arm. Their definitions have another order on the new side.
    TWO = (("%d = G_AND %y, %x\n%e = G_OR %y, %x", "%r = G_SUB %d, %e"),
           ("%e = G_OR %x, %y\n%d = G_AND %x, %y", "%m = G_XOR %e, #-1\n%n = G_ADD %d, %m\n%r = G_ADD %n, #1"))

    def test_the_function_theorem(self):
        old, new = self.UREM
        two = (("%d = G_AND %y, %x\n%e = G_OR %y, %x", "%a = G_AND %d, #255\n%b = G_AND %a, #15\n%r = G_XOR %b, %e"),
               ("%d = G_AND %x, %y\n%e = G_OR %x, %y", "%b = G_AND %d, #15\n%r = G_XOR %e, %b"))
        cases = dict(urem=(old, new, "PROVED"), back=(new, old, "PROVED"), two=(*two, "PROVED"),
                     wrong=(old, ("%d = G_AND %x, #7", new[1]), "REFUTED"))
        _, rows, again = compared(self.root, {n: [arm(*x) for x in c[:2]] for n, c in cases.items()})
        for name, (*_, want) in cases.items():
            with self.subTest(name):
                self.assertEqual((rows[name]["status"], rows[name]["scope"]), (want, "Function"))
                self.assertEqual((again[name]["status"], again[name]["function"]), ("ACCEPTED", rows[name]["function"]))


@fx.real_library_check
class RegisterOverlap(Folder):
    """F26-048: two views of one register on the two sides are not two independent inputs."""
    WIDE = ["%0:_(i64) = COPY $vgpr2_vgpr3", "%1:_(i32) = G_TRUNC %0(i64)", "$vgpr0 = COPY %1(i32)",
            "SI_RETURN implicit $vgpr0"]
    LOW = ["%1:_(i32) = COPY $vgpr2", "$vgpr0 = COPY %1(i32)", "SI_RETURN implicit $vgpr0"]
    # The entry registers of one side only: the observed register, or a part of it, is also an input.
    OBSERVED = ["$vgpr0 = COPY $vgpr2", "SI_RETURN implicit $vgpr0"]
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
        _, rows, again = compared(self.root, self.cases())
        for name, row in rows.items():
            with self.subTest(name):
                self.assertEqual((again[name]["status"], again[name]["function"]), ("ACCEPTED", row["function"]))
                if name == "same":
                    self.assertEqual((row["status"], row["scope"]), ("PROVED", "Function"))
                    continue
                self.assertEqual((row["status"], row["function"]), ("UNSUPPORTED", None))
                if name in ("low", "low_back", "high"):
                    self.assertEqual(row["reason"], "overlapping GPU views")

    def test_unknown_inputs_of_dead_writes(self):
        def body(reg):
            return [f"liveins: {reg}", f"%0:_(i32) = COPY {reg}", "dead $vgpr0 = COPY %0(i32)",
                    "%1:_(i32) = G_CONSTANT i32 7", "$vgpr0 = COPY %1(i32)", "SI_RETURN implicit $vgpr0"]

        # Neither input has known storage units. Only the second write reaches the return.
        _, rows, again = compared(self.root, {"dead": (body("$flat_scr_lo"), body("$xnack_mask_lo"))})
        self.assertEqual((rows["dead"]["status"], rows["dead"]["function"]), ("UNSUPPORTED", None))
        self.assertEqual((again["dead"]["status"], again["dead"]["claim"]["status"]), ("ACCEPTED", "UNSUPPORTED"))


@fx.real_library_check
class DefinedResults(Folder):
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
        _, rows, again = compared(self.root, {n: (self.branch(d), self.branch(d, True)) for n, d in cases.items()}, "--total")
        for name in self.PROVED:
            with self.subTest(name):
                row = rows[name]
                self.assertEqual((row["status"], row["scope"]), ("PROVED", "Function"), row.get("reason"))
                self.assertIn(".Total ", row["function"]["theorem"])
                self.assertEqual((again[name]["status"], again[name]["function"]), ("ACCEPTED", row["function"]))
        for name in self.OPEN:
            with self.subTest(name):
                self.assertNotEqual(rows[name]["status"], "PROVED")


@fx.real_library_check
class PhysicalOutputs(Folder):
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
        _, rows, again = compared(self.root, self.cases())
        for name, row in rows.items():
            with self.subTest(name):
                self.assertEqual(again[name]["status"], "ACCEPTED")
                if name == "wrong":
                    self.assertNotEqual(row["status"], "PROVED")
                else:
                    self.assertEqual((row["status"], row["scope"]), ("PROVED", "Function"), row.get("reason"))


@fx.real_library_check
class SharedDefinition(Folder):
    """Release: a rewrite gives one value to all reads of one G_IMPLICIT_DEF, or the driver refuses it."""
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
    REASON = "ambiguous-undefined-value: shared implicit definition"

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
            self.assertEqual(rows[name]["status"], "UNSUPPORTED", name)
            self.assertIn(self.REASON, rows[name]["reason"], name)
        self.assertEqual({n: rows[n]["status"] for n in ("two", "again", "wrong")},
                         dict(two="PROVED", again="PROVED", wrong="REFUTED"))
        # One value for two outputs is a possible result of two values, and not the other way round.
        self.assertEqual([rows["wrong"][d]["status"] for d in ("forward", "reverse")], ["PROVED", "REFUTED"])
        code, answer, err = replay(out)
        self.assertEqual(code, 0, err)
        self.assertEqual(answer["status"], "ACCEPTED")


if __name__ == "__main__":
    unittest.main()
