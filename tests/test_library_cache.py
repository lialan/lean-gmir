"""The library cache of the tests (integration/library_cache.py).

`Fake` runs `proof.check_library` with a small stand-in for the toolchain, so each input of the check can
change. `Production` runs the real commands and needs the compiled library.
GMIR_TEST_LIBRARY_CACHE alone is the first mode. GMIR_TEST_LIBRARY_CACHE_REPLAY=1 with it is the second.
"""
from concurrent.futures import ThreadPoolExecutor
import contextlib
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

import region_fixtures as fx
import library_cache
import proof
import region_replay
from library_cache import REPLAY, VARIABLE

ROOT = fx.ROOT
CHECK = """import json, sys
sys.path[:0] = ["integration", "region-core/python"]
import proof
proof.check_library("")
print(json.dumps(proof.STATS))
"""
# The subject of these modules is strict replay, tampering or the library audit.
STRICT = ("region_replay", "region_report", "region_hardening", "refinement", "region_mutants",
          "region_loop_mutants")


class Fake(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.library, self.tools = self.root / "work/lib/lean", self.root / "tools"
        self.core, self.cache = self.tools / "lib/lean", self.root / "cache"
        self.calls = self.root / "calls"
        for name in ("GMIR.olean", "GMIR/Rule.olean", "RegionCore.olean", "AMDGCN.olean", "Other.olean"):
            self.write(self.library / name, "module " + name)
        self.write(self.core / "Init.olean", "core module")
        self.write(self.core / "libleanshared.so", "shared code")
        self.write(self.tools / "lib/libc++.so.1", "other shared code")
        self.write(self.root / "version", "Lean (version 4.37.0)")
        self.tool("lake", f'shift\nexport LEAN_PATH="{self.library}:{self.core}" LEAN_SYSROOT="{self.tools}"\n'
                          f'export PATH="{self.tools}/bin:$PATH" LD_LIBRARY_PATH="{self.core}:{self.tools}/lib"\nexec "$@"')
        self.tool("lean", f'cat "{self.root}/version"')
        # The files `slow`, `change` and `fail` control the checker. They are not inputs of the key.
        self.tool("leanchecker", f'cd "{self.root}"\necho "$@" >> calls\n'
                                 'if [ -e slow ]; then sleep "$(cat slow)"; fi\n'
                                 'if [ -e change ]; then echo new >> "$(cat change)"; fi\n'
                                 'if [ -e fail ]; then echo "wrong declaration" >&2; exit 1; fi')
        env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN", "LAKE", "GMIR_"))}
        env.update({"PATH": f"{self.tools}/bin:{os.environ['PATH']}", VARIABLE: str(self.cache)})
        patch = mock.patch.dict(os.environ, env, clear=True)
        patch.start()
        self.addCleanup(patch.stop)

    @staticmethod
    def write(path, text):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def tool(self, name, body):
        path = self.tools / "bin" / name
        self.write(path, f"#!/bin/sh\n{body}\n")
        path.chmod(0o755)

    def replace(self, path):
        """Change the content of the file, but not its size or its modification time."""
        old = path.stat()
        path.write_bytes(path.read_bytes().swapcase())
        os.utime(path, ns=(old.st_atime_ns, old.st_mtime_ns))
        self.assertEqual((path.stat().st_size, path.stat().st_mtime_ns), (old.st_size, old.st_mtime_ns))

    def ran(self):
        return len(self.calls.read_text().splitlines()) if self.calls.exists() else 0

    def entries(self):
        return sorted(self.cache.glob("*.json"))

    def check(self, source="", **kw):
        """Return (library checks, reuses) from STATS and compare the checks with the runs of the checker."""
        before, ran = dict(proof.STATS), self.ran()
        proof.check_library(source, **kw)
        delta = {k: v - before[k] for k, v in proof.STATS.items()}
        self.assertEqual(delta["library_check_count"], self.ran() - ran)
        self.assertEqual(delta["lean_processes"], delta["library_check_count"])
        if delta["library_reuse_count"]:
            self.assertEqual(delta["library_check_ms"], 0)
        self.assertEqual(delta["library_replay_reuse_count"],
                         delta["library_reuse_count"] if kw.get("replaying") else 0)
        return delta["library_check_count"], delta["library_reuse_count"]

    def process(self):
        child = subprocess.Popen([sys.executable, "-S", "-c", CHECK], cwd=ROOT, stdout=subprocess.PIPE,
                                 stderr=subprocess.PIPE, text=True, start_new_session=True)

        def stop():
            with contextlib.suppress(ProcessLookupError):
                os.killpg(child.pid, signal.SIGKILL)
            child.wait()
            child.stdout.close()
            child.stderr.close()
        self.addCleanup(stop)
        return child

    def answer(self, child):
        out, err = child.communicate(timeout=120)
        self.assertEqual(child.returncode, 0, err)
        stats = json.loads(out)
        return stats["library_check_count"], stats["library_reuse_count"]

    def until(self, condition):
        end = time.monotonic() + 60
        while not condition():
            self.assertLess(time.monotonic(), end, "the other process did not reach the expected state")
            time.sleep(0.02)

    def waits(self, child):
        """The process has the lock file open, so it computed its key before."""
        with contextlib.suppress(OSError):
            return any(os.path.realpath(f).endswith(".lock") for f in Path(f"/proc/{child.pid}/fd").iterdir())
        return False

    def test_a_success_is_reused(self):
        self.assertEqual(self.check(), (1, 0))
        self.assertEqual(self.check(), (0, 1))
        self.assertEqual(self.calls.read_text(), "GMIR RegionCore\n")
        # File times alone do not matter.
        os.utime(self.library / "GMIR.olean", (1, 1))
        self.assertEqual(self.check(), (0, 1))

    def test_a_changed_library_is_checked(self):
        self.check()
        self.replace(self.library / "GMIR/Rule.olean")
        self.assertEqual(self.check(), (1, 0))
        # Each of these changes the set of modules or their parts. `leanchecker` reads both.
        for name in ("RegionCore/New.olean", "GMIR.olean.private", "GMIR.olean.server"):
            with self.subTest(name):
                self.write(self.library / name, "new")
                self.assertEqual(self.check(), (1, 0))
        (self.library / "RegionCore/New.olean").unlink()
        self.assertEqual(self.check(), (1, 0))
        self.assertEqual(self.check(), (0, 1))

    def test_a_changed_toolchain_file_of_equal_size_and_time_is_checked(self):
        self.write(self.core / "Std/Data.olean.private", "private part")
        self.check()
        for path in (self.core / "Init.olean", self.core / "Std/Data.olean.private", self.core / "libleanshared.so",
                     self.tools / "lib/libc++.so.1"):
            with self.subTest(path.name):
                self.replace(path)
                self.assertEqual(self.check(), (1, 0))
                self.assertEqual(self.check(), (0, 1))

    def test_a_changed_module_search_is_checked(self):
        # Lean takes the package Init from the first root with a folder or a file of this name.
        self.check()
        shadow = self.library / "Init"
        shadow.mkdir()
        (self.root / "fail").touch()
        with self.assertRaisesRegex(RuntimeError, "wrong declaration"):
            self.check()
        (self.root / "fail").unlink()
        self.assertEqual(self.check(), (1, 0))
        shadow.rmdir()
        self.assertEqual(self.check(), (0, 1))
        # The same files and the same LEAN_PATH, but the two roots exchange their places.
        one, two = self.root / "one", self.root / "two"
        lake = (self.tools / "bin/lake").read_text().replace(f"{self.library}:{self.core}", f"{one}:{two}")
        (self.tools / "bin/lake").write_text(lake)
        one.symlink_to(self.library)
        two.symlink_to(self.core)
        self.assertEqual(self.check(), (1, 0))
        self.assertEqual(self.check(), (0, 1))
        one.unlink()
        two.unlink()
        one.symlink_to(self.core)
        two.symlink_to(self.library)
        self.assertEqual(self.check(), (1, 0))
        # An empty entry is the current folder. Its content is not in the key, so nothing is stored.
        (self.tools / "bin/lake").write_text(lake.replace(f"{one}:{two}", f"{one}:{two}:"))
        for _ in range(2):
            self.assertEqual(self.check(), (1, 0))

    def test_a_changed_link_is_checked(self):
        # `leanchecker` ignores a module file whose real path is outside the search roots. A regular file or
        # another link with the same content can thus change the set of checked modules.
        outside, module = self.root / "outside", self.library / "GMIR/Extra.olean"
        self.write(outside / "Extra.olean", "wrong module")
        module.symlink_to(outside / "Extra.olean")
        self.assertEqual(self.check(), (1, 0))
        self.assertEqual(self.check(), (0, 1))
        module.unlink()
        self.write(module, "wrong module")
        (self.root / "fail").touch()
        with self.assertRaisesRegex(RuntimeError, "wrong declaration"):
            self.check()
        (self.root / "fail").unlink()
        self.assertEqual(self.check(), (1, 0))
        module.unlink()
        module.symlink_to(self.library / "GMIR/Rule.olean")
        self.write(self.library / "GMIR/Rule.olean", "wrong module")
        self.assertEqual(self.check(), (1, 0))
        # The same for a linked folder.
        folder = self.library / "RegionCore"
        folder.symlink_to(outside)
        self.assertEqual(self.check(), (1, 0))
        self.assertEqual(self.check(), (0, 1))
        folder.unlink()
        self.write(folder / "Extra.olean", "wrong module")
        self.assertEqual(self.check(), (1, 0))
        # The real path of a link without a target is unclear, so nothing is stored.
        (self.library / "Gone.olean").symlink_to(outside / "Gone.olean")
        for _ in range(2):
            self.assertEqual(self.check(), (1, 0))

    def test_an_entry_that_lean_cannot_read_is_checked(self):
        # Lean reads the metadata of each entry on the search path, also if the name is not a module name.
        # With one of these links the real `leanchecker` stops with an error.
        loop, folder, closed = self.library / "GMIR/loop", self.library / "GMIR/Closed", self.root / "closed"
        self.write(closed / "in/file", "")

        def unreadable():
            closed.chmod(0)
            folder.symlink_to(closed / "in")
        self.addCleanup(closed.chmod, 0o700)
        for link, change in ((loop, lambda: loop.symlink_to(loop)), (folder, unreadable)):
            with self.subTest(link.name):
                self.check()
                self.assertEqual(self.check(), (0, 1))
                old = self.entries()
                change()
                with self.assertRaises(OSError):
                    link.stat()
                (self.root / "fail").touch()
                with self.assertRaisesRegex(RuntimeError, "wrong declaration"):
                    self.check()
                (self.root / "fail").unlink()
                for _ in range(2):
                    self.assertEqual(self.check(), (1, 0))
                self.assertEqual(self.entries(), old)
                link.unlink()
                self.assertEqual(self.check(), (0, 1))

    def test_a_new_entry_of_another_type_is_checked(self):
        self.check()
        self.write(self.library / "GMIR/note", "")
        self.assertEqual(self.check(), (1, 0))
        self.assertEqual(self.check(), (0, 1))

    def test_a_changed_tool_or_command_is_checked(self):
        self.check()
        self.assertEqual(self.check("import AMDGCN\n"), (1, 0))
        self.assertEqual(self.check("import AMDGCN\n"), (0, 1))
        self.assertEqual(self.calls.read_text().splitlines()[-1], "GMIR RegionCore AMDGCN")
        self.write(self.root / "version", "Lean (version 4.38.0)")
        self.assertEqual(self.check(), (1, 0))
        for path in (self.tools / "bin/leanchecker", self.tools / "bin/lake", self.core / "libleanshared.so",
                     self.core / "Init.olean"):
            with self.subTest(path.name):
                with path.open("a") as out:
                    out.write("# new\n")
                self.assertEqual(self.check(), (1, 0))
                self.assertEqual(self.check(), (0, 1))
        with mock.patch.dict(os.environ, LEAN_NUM_THREADS="1"):
            self.assertEqual(self.check(), (1, 0))
        self.assertEqual(self.check(), (0, 1))

    def test_no_failure_is_stored(self):
        fail = self.root / "fail"
        fail.touch()
        for _ in range(2):
            with self.assertRaisesRegex(RuntimeError, "kernel recheck returned 1: wrong declaration"):
                self.check()
        self.assertEqual((self.ran(), self.entries()), (2, []))
        fail.unlink()
        run = proof.run_tree

        def slow(command, **kw):
            if "leanchecker" in command:
                raise subprocess.TimeoutExpired(command, kw["timeout"])
            return run(command, **kw)
        with mock.patch.object(proof, "run_tree", side_effect=slow), \
                self.assertRaises(subprocess.TimeoutExpired):
            proof.check_library("")
        self.assertEqual(self.entries(), [])
        self.assertEqual(self.check(), (1, 0))
        self.assertEqual(self.check(), (0, 1))

    def test_a_library_that_changes_during_the_check(self):
        self.write(self.root / "change", str(self.library / "GMIR.olean"))
        self.assertEqual(self.check(), (1, 0))
        self.assertEqual(self.entries(), [])

    def test_a_folder_that_exists_only_during_the_check(self):
        self.tool("leanchecker", f'cd "{self.root}"\necho "$@" >> calls\nmkdir "{self.library}/Init"\n'
                                 f'rmdir "{self.library}/Init"')
        self.assertEqual(self.check(), (1, 0))
        self.assertEqual(self.entries(), [])

    def test_a_library_that_changes_during_a_reuse(self):
        # The change comes after the key was computed and before the entry is accepted.
        stored = library_cache.stored
        for change in (lambda: self.replace(self.library / "GMIR.olean"), (self.library / "Init").mkdir,
                       lambda: self.replace(self.core / "Init.olean")):
            self.check()
            self.assertEqual(self.check(), (0, 1))
            old, changes = self.entries(), [change]

            def late(path, entry):
                found = stored(path, entry)
                if changes:
                    self.assertTrue(found)
                    changes.pop()()
                return found
            with mock.patch.object(library_cache, "stored", side_effect=late):
                self.assertEqual(self.check(), (1, 0))
            # The key describes the old library, so this check stores nothing.
            self.assertEqual(self.entries(), old)
            self.assertEqual(self.check(), (1, 0))

    def test_a_library_that_changes_during_a_scan(self):
        # The change comes directly after the scan read the file, in the first or in the second scan of a reuse.
        read, path = library_cache.read, self.library / "GMIR.olean"
        for change in (lambda: self.replace(path), lambda: self.write(self.library / "New/Late.olean", "new")):
            for scan in (1, 2):
                with self.subTest(scan=scan):
                    self.check()
                    self.assertEqual(self.check(), (0, 1))
                    old, reads = self.entries(), []

                    def late(name):
                        found = read(name)
                        if name == str(path):
                            reads.append(name)
                            if len(reads) == scan:
                                change()
                        return found
                    with mock.patch.object(library_cache, "read", side_effect=late):
                        self.assertEqual(self.check(), (1, 0))
                    self.assertGreaterEqual(len(reads), scan)
                    self.assertEqual(self.entries(), old)
                    (self.library / "New/Late.olean").unlink(missing_ok=True)

    def test_a_setting_that_changes_during_a_scan(self):
        self.check()
        read, changes = library_cache.read, [1]
        lake = self.tools / "bin/lake"
        body = lake.read_text()

        def late(name):
            found = read(name)
            if name == str(lake) and changes:
                changes.pop()
                lake.write_text(body.replace("shift\n", "shift\nexport LEAN_NEW=1\n"))
            return found
        with mock.patch.object(library_cache, "read", side_effect=late):
            self.assertEqual(self.check(), (1, 0))
        self.assertEqual(len(self.entries()), 1)

    def test_a_success_that_appears_before_the_lock(self):
        self.check()
        path, = self.entries()
        good = path.read_bytes()
        path.unlink()
        stored = library_cache.stored

        def late(path, entry):
            found = stored(path, entry)
            path.write_bytes(good)
            return found
        with mock.patch.object(library_cache, "stored", side_effect=late):
            self.assertEqual(self.check(), (0, 1))

    def test_an_entry_has_no_setting(self):
        with mock.patch.dict(os.environ, LAKE_CACHE_KEY="synthetic-secret"):
            self.assertEqual(self.check(), (1, 0))
        self.assertEqual(self.check(), (1, 0))
        for path in self.cache.iterdir():
            self.assertNotIn(b"synthetic-secret", path.read_bytes())

    def test_a_damaged_entry_is_checked(self):
        self.check()
        path, = self.entries()
        good = path.read_bytes()
        for bad in (b"", good[:-20], good.replace(b"success", b"failure"), good + b"x", b"\xff"):
            with self.subTest(bad[:20]):
                self.assertNotEqual(bad, good)
                path.write_bytes(bad)
                self.assertEqual(self.check(), (1, 0))
                self.assertEqual(path.read_bytes(), good)
        # An entry of another library does not count under this name.
        self.write(self.library / "GMIR.olean", "other")
        self.check()
        other, = set(self.entries()) - {path}
        other.write_bytes(good)
        self.assertEqual(self.check(), (1, 0))
        # An entry that cannot be read or replaced has no effect on the result.
        other.unlink()
        other.mkdir()
        for _ in range(2):
            self.assertEqual(self.check(), (1, 0))
        self.assertFalse([p for p in self.cache.iterdir() if p.suffix not in (".json", ".lock")])

    def test_an_unusable_directory_or_identity(self):
        self.write(self.root / "file", "")
        with mock.patch.dict(os.environ, {VARIABLE: str(self.root / "file")}):
            for _ in range(2):
                self.assertEqual(self.check(), (1, 0))
        with mock.patch.object(library_cache, "identity", side_effect=OSError):
            for _ in range(2):
                self.assertEqual(self.check(), (1, 0))
        for setting in ("cache", str(ROOT), str(ROOT / "tests/cache"), str(ROOT / ".build/../docs")):
            with self.subTest(setting), mock.patch.dict(os.environ, {VARIABLE: setting}):
                with self.assertRaisesRegex(ValueError, VARIABLE):
                    self.check()

    def test_the_cache_is_off_by_default(self):
        self.check()
        for setting in (None, ""):
            with self.subTest(setting), mock.patch.dict(os.environ), \
                    mock.patch.object(library_cache, "reuse", side_effect=AssertionError):
                os.environ.pop(VARIABLE)
                if setting is not None:
                    os.environ[VARIABLE] = setting
                self.assertEqual(self.check(), (1, 0))

    def test_strict_replay_ignores_the_cache(self):
        self.check()
        self.assertEqual(self.check(), (0, 1))
        with mock.patch.object(library_cache, "reuse", side_effect=AssertionError):
            self.assertEqual(self.check(replaying=True), (1, 0))
        # The stored success does not hide a failure from replay.
        (self.root / "fail").touch()
        self.assertEqual(self.check(), (0, 1))
        with self.assertRaisesRegex(proof.Rejected, "wrong declaration"):
            proof.check_library("", replaying=True)
        with self.assertRaisesRegex(region_replay.BindingError, "wrong declaration"):
            region_replay.Adapter().audit()

    def replay(self):
        """The library check in the fresh process of `checked_results`."""
        return self.check(replaying=True, reuse=True)

    def test_a_replay_of_new_certificates_needs_both_variables(self):
        with mock.patch.dict(os.environ, {REPLAY: "1"}):
            self.assertEqual(self.check(), (1, 0))
            self.assertEqual(self.replay(), (0, 1))
        # With the first variable alone the replay is a check, also with a stored success.
        for setting in (None, ""):
            with self.subTest(setting), mock.patch.dict(os.environ), \
                    mock.patch.object(library_cache, "reuse", side_effect=AssertionError):
                if setting is not None:
                    os.environ[REPLAY] = setting
                self.assertEqual(self.replay(), (1, 0))
        # The second variable alone has no effect, whatever its value is.
        entries = self.entries()
        for setting in ("1", "yes"):
            for first in (None, ""):
                with self.subTest((first, setting)), mock.patch.dict(os.environ, {REPLAY: setting}), \
                        mock.patch.object(library_cache, "reuse", side_effect=AssertionError):
                    os.environ.pop(VARIABLE)
                    if first is not None:
                        os.environ[VARIABLE] = first
                    self.assertEqual(self.check(), (1, 0))
                    self.assertEqual(self.replay(), (1, 0))
        self.assertEqual(self.entries(), entries)
        with mock.patch.dict(os.environ, {REPLAY: "yes"}):
            with self.assertRaisesRegex(ValueError, REPLAY):
                self.replay()

    def test_a_replay_follows_the_rules_of_the_cache(self):
        with mock.patch.dict(os.environ, {REPLAY: "1"}):
            self.assertEqual(self.replay(), (1, 0))
            self.assertEqual(self.replay(), (0, 1))
            self.assertEqual(self.check(), (0, 1))
            path, = self.entries()
            path.write_bytes(path.read_bytes()[:-20])
            self.assertEqual(self.replay(), (1, 0))
            # A damaged library fails in each mode. The failure is not stored.
            self.replace(self.library / "GMIR/Rule.olean")
            (self.root / "fail").touch()
            for _ in range(2):
                with self.assertRaisesRegex(proof.Rejected, "wrong declaration"):
                    self.replay()
                with self.assertRaisesRegex(RuntimeError, "wrong declaration"):
                    self.check()
            self.assertEqual(self.entries(), [path])
            (self.root / "fail").unlink()
            self.assertEqual(self.replay(), (1, 0))
            self.write(self.root / "change", str(self.library / "GMIR.olean"))
            self.write(self.library / "GMIR.olean", "another library")
            entries = self.entries()
            self.assertEqual(self.replay(), (1, 0))
            self.assertEqual(self.entries(), entries)
        self.replace(self.library / "GMIR/Rule.olean")
        (self.root / "fail").touch()
        with self.assertRaisesRegex(proof.Rejected, "wrong declaration"):
            self.replay()

    def test_strict_replay_ignores_both_variables(self):
        with mock.patch.dict(os.environ, {REPLAY: "1"}):
            self.check()
            self.assertEqual(self.replay(), (0, 1))
            (self.root / "fail").touch()
            self.assertEqual(self.replay(), (0, 1))
            with mock.patch.object(library_cache, "reuse", side_effect=AssertionError):
                with self.assertRaisesRegex(proof.Rejected, "wrong declaration"):
                    proof.check_library("", replaying=True)
                with self.assertRaisesRegex(proof.Rejected, "wrong declaration"):
                    proof.replay_many([])
                with self.assertRaisesRegex(region_replay.BindingError, "wrong declaration"):
                    region_replay.Adapter().audit()

    def test_only_the_replay_of_new_certificates_asks_for_a_reuse(self):
        reply = dict(results=[], stats=dict.fromkeys(proof.STATS, 0))
        commands = []

        def answer(command, **kw):
            commands.append((command, kw["timeout"]))
            return subprocess.CompletedProcess(command, 0, json.dumps(reply).encode(), b"")
        with mock.patch.object(proof, "run_tree", side_effect=answer), \
                mock.patch.object(region_replay, "run_tree", side_effect=answer):
            for setting, expected in (("", False), ("1", True)):
                with self.subTest(setting), mock.patch.dict(os.environ, {REPLAY: setting}):
                    proof.checked_results([])
                    region_replay.Adapter().replay([])
                    (new, limit), (strict, base) = commands
                    self.assertEqual(new[5:], [proof.REUSE] if expected else [])
                    self.assertEqual(strict[5:], [])
                    # A replay can wait for the check of another process before its own check.
                    self.assertEqual(limit - base, library_cache.WAIT if expected else 0)
                    self.assertGreater(base, proof.LIBRARY_LIMIT)
                    commands.clear()

    def test_the_strict_modules_and_the_gates_turn_the_cache_off(self):
        with mock.patch.dict(os.environ, {REPLAY: "1"}):
            for name in STRICT:
                module = __import__("test_" + name)
                with self.subTest(name), mock.patch.object(unittest, "addModuleCleanup") as cleanup:
                    module.setUpModule()
                    self.assertFalse({VARIABLE, REPLAY} & set(os.environ))
                    cleanup.call_args.args[0]()
                    self.assertEqual(os.environ[REPLAY], "1")
        for name in ("integration/check.sh", "tests/accept_wordsym.sh"):
            with self.subTest(name):
                rows = [row.split() for row in (ROOT / name).read_text().splitlines() if row.startswith("unset ")]
                self.assertLessEqual({VARIABLE, REPLAY}, {word for row in rows for word in row})

    def test_processes_share_one_check(self):
        self.write(self.root / "slow", "3")
        answers = [self.answer(child) for child in [self.process() for _ in range(4)]]
        self.assertEqual(sorted(answers), [(0, 1)] * 3 + [(1, 0)])
        self.assertEqual(self.ran(), 1)

    def test_a_failure_is_not_shared(self):
        self.write(self.root / "slow", "1")
        (self.root / "fail").touch()
        for child in [self.process() for _ in range(2)]:
            _, err = child.communicate(timeout=120)
            self.assertIn("wrong declaration", err)
            self.assertNotEqual(child.returncode, 0)
        self.assertEqual((self.ran(), self.entries()), (2, []))

    def test_a_dead_owner_blocks_nobody(self):
        self.write(self.root / "slow", "600")
        owner = self.process()
        self.until(self.ran)
        waiting = self.process()
        self.until(lambda: self.waits(waiting))
        (self.root / "slow").unlink()
        time.sleep(0.5)
        self.assertIsNone(waiting.poll())
        # Only the owner dies. Its checker continues to run.
        os.kill(owner.pid, signal.SIGKILL)
        self.assertEqual(self.answer(waiting), (1, 0))
        self.assertEqual(self.ran(), 2)

    def test_a_library_that_changes_during_the_wait(self):
        # The owner continues only after the library changed.
        gate = self.root / "gate"
        self.tool("leanchecker", f'cd "{self.root}"\necho "$@" >> calls\nwhile [ ! -e gate ]; do sleep 0.1; done')
        owner = self.process()
        self.until(self.ran)
        waiting = self.process()
        self.until(lambda: self.waits(waiting))
        self.write(self.library / "GMIR.olean", "new")
        gate.touch()
        self.assertEqual(self.answer(owner), (1, 0))
        self.assertEqual(self.answer(waiting), (1, 0))
        self.assertEqual(self.entries(), [])

    def test_the_wait_is_limited(self):
        self.check()
        path, = self.entries()
        path.unlink()
        lock, = self.cache.glob("*.lock")
        with lock.open("ab") as held, mock.patch.object(library_cache, "WAIT", 0.3):
            library_cache.fcntl.flock(held, library_cache.fcntl.LOCK_EX)
            self.assertEqual(self.check(), (1, 0))


class Production(unittest.TestCase):
    """The commands with the real library. A reuse is visible in the report and is not a check."""

    def setUp(self):
        # Each test has its own cache, so the tests can run at the same time.
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for side, body in zip(("before", "after"), fx.pairs()["two_adjacent"], strict=True):
            (self.root / (side + ".mir")).write_text(fx.module(dict(neutral=body)))

    def environment(self, first=True, second=False, **extra):
        env = {k: v for k, v in os.environ.items() if k not in (VARIABLE, REPLAY, "GMIR_CACHE")}
        if first:
            env[VARIABLE] = str(self.root / "cache")
        if second:
            env[REPLAY] = "1"
        return {**env, **extra}

    def gmir(self, *args, env=None, code=0):
        run = subprocess.run([ROOT / ".lake/build/bin/gmir", *map(str, args)], cwd=ROOT,
                             env=env or self.environment(), capture_output=True, text=True)
        self.assertEqual(run.returncode, code, run.stderr or run.stdout)
        return json.loads(run.stdout) if code == 0 else run.stderr

    def diff(self, name, **kw):
        """Return (checks, all reuses, reuses of the replay) of one `gmir diff`. The two reports agree."""
        out = self.root / name
        self.gmir("diff", self.root / "before.mir", self.root / "after.mir", "--output", out, **kw)
        report = json.loads((out / "report.json").read_text())
        self.assertEqual(report["functions"]["neutral"]["status"], "PROVED")
        counts = tuple(map(report.get, ("libraryChecks", "libraryReuses", "libraryReplayReuses")))
        self.assertEqual(self.timing(out), counts)
        return counts

    @staticmethod
    def timing(out):
        row, = map(json.loads, (out / "timing.jsonl").read_text().splitlines())
        return tuple(map(row.get, ("library_check_count", "library_reuse_count", "library_replay_reuse_count")))

    def test_diff_without_the_first_variable(self):
        # One check before the search and one in the fresh process that replays the certificates.
        with ThreadPoolExecutor() as pool:
            for row in pool.map(lambda second: self.diff(f"off{second}", env=self.environment(False, second)),
                                (False, True)):
                self.assertEqual(row, (2, None, None))
        self.assertFalse((self.root / "cache").exists())

    def test_diff_reuses_and_replay_does_not(self):
        self.assertEqual(self.diff("first"), (2, None, None))
        entry, = (self.root / "cache").glob("*.json")
        with ThreadPoolExecutor() as pool:
            second = pool.submit(self.diff, "second")
            replay = pool.submit(self.gmir, "replay", "--evidence", self.root / "first", "--strict")
            # The replay of the certificates in `diff` is a check, also after a reuse.
            self.assertEqual(second.result(), (1, 1, None))
            answer = replay.result()
        self.assertEqual((answer["status"], answer["libraryChecks"]), ("ACCEPTED", 1))
        self.assertEqual(list((self.root / "cache").glob("*.json")), [entry])

    def test_both_variables(self):
        # This `lake` records each library check. It fails for a library check while the file `fail` exists.
        # The file is not an input of the key, so a stored success stays valid.
        tools, calls, fail = self.root / "tools", self.root / "calls", self.root / "fail"
        tools.mkdir()
        fake = tools / "lake"
        fake.write_text("\n".join([
            "#!/bin/sh", 'for x in "$@"; do', '  if [ "$x" = leanchecker ]; then', f'    echo "$@" >> "{calls}"',
            f'    if [ -e "{fail}" ]; then echo "wrong declaration" >&2; exit 1; fi', "  fi", "done",
            f'exec "{shutil.which("lake")}" "$@"', ""]))
        fake.chmod(0o755)
        both = self.environment(second=True, PATH=f"{tools}:{os.environ['PATH']}")
        ran = lambda: len(calls.read_text().splitlines())  # noqa: E731
        # The check before the search is real. The replay uses it, and the evidence says so.
        self.assertEqual(self.diff("cold", env=both), (1, 1, 1))
        self.assertEqual(ran(), 1)
        fail.touch()
        self.assertEqual(self.diff("warm", env=both), (0, 2, 1))
        example = ROOT / "examples/add-zero.mir"
        row = self.gmir("prove", example, "--equiv", "--certificate", self.root / "equiv.gmir", env=both)
        self.assertEqual((row["status"], row["libraryCheck"]), ("PROVED", "reused"))
        self.assertEqual(ran(), 1)
        # Each of these commands runs the check itself, so each one sees the failure.
        strict = [("replay", "--evidence", self.root / "warm", "--strict"),
                  ("replay", self.root / "equiv.gmir", "--rewrite", example),
                  ("verify", example, "--output", self.root / "failed"), ("prove", example)]
        with ThreadPoolExecutor() as pool:
            for args, err in zip(strict, pool.map(lambda args: self.gmir(*args, env=both, code=1), strict)):
                with self.subTest(args[0]):
                    self.assertIn("the kernel recheck returned 1: wrong declaration", err)
        audit = subprocess.run([sys.executable, "-B", "-S", "integration/logic_audit.py", "--check"], cwd=ROOT,
                               env=both, capture_output=True, text=True)
        self.assertNotEqual(audit.returncode, 0)
        self.assertIn("wrong declaration", audit.stderr)
        self.assertEqual(ran(), 6)
        # Evidence of a run with a reuse is not a problem for strict replay. It makes its own check.
        fail.unlink()
        answer = self.gmir("replay", "--evidence", self.root / "warm", "--strict", env=both)
        self.assertEqual((answer["status"], answer["libraryChecks"], ran()), ("ACCEPTED", 1, 7))

    def test_verify_does_not_use_the_cache(self):
        self.gmir("verify", ROOT / "examples/add-zero.mir", "--output", self.root / "verify",
                  env=self.environment(second=True))
        self.assertEqual(self.timing(self.root / "verify"), (2, None, None))
        self.assertFalse((self.root / "cache").exists())
        report, = json.loads((self.root / "verify/report.json").read_text())["results"]
        self.assertNotIn("libraryCheck", report)


if __name__ == "__main__":
    unittest.main()
