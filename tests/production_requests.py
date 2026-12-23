#!/usr/bin/env python3
"""Which production requests do the tests make, and which of them does tests/verdicts.py compare?

    PYTHONPATH=tests:region-core/tests python3 -B -S tests/production_requests.py collect INPUTS [--jobs N] [--only REGEX]
    PYTHONPATH=tests:region-core/tests python3 -B -S tests/production_requests.py check [INPUTS]

`collect` runs the tests of each module of COMPARED and copies each request that they give to `gmir`: the command, the
content of its input files, its mode and its settings. It adds the requests to INPUTS (made by `verdicts.py inputs`) if
the case tables there do not have all of their functions with the same attributes, target and mode. A pair that a test
gives to `fx.extract` or `gisel.diff` in its own process, and a rewrite that it gives to `fx.check_slice`, is a request too.
No answer of this run is used, so its commands make no library check: `run` puts a false `lake` for `leanchecker` on
their PATH. `verdicts.py record` makes the answers later, with the usual checks.

`check` fails if a test module that can reach the checker, or a case table, is in none of the lists below or in two. With
INPUTS it also fails if a module of COMPARED has no request there, or if it changed after `collect`.
"""
import argparse
import ast
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import functools
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import threading

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
FOLDERS = HERE, ROOT / "region-core/tests"
BINARY = ROOT / ".lake/build/bin/gmir"
# The answers to the requests of these modules are compared with those of the other checkout. One in each line. A test
# module that a family declares needs no line (`compared`).
COMPARED = """
    test_analysis
    test_bits
    test_cfg
    test_choice_production
    test_cli
    test_cli_automatic
    test_control
    test_divisions
    test_entry_parity
    test_flags
    test_gisel
    test_ir
    test_legalizer
    test_multi_result
    test_phase26_fixes
    test_pipeline
    test_refinement
    test_region_alignment
    test_region_baseline
    test_region_capture
    test_region_chunks
    test_region_compose
    test_region_discovery
    test_region_hardening
    test_region_incremental
    test_region_lean_binding
    test_region_loop_mutants
    test_region_mutants
    test_region_realign
    test_region_repairs
    test_region_replay
    test_region_report
    test_regions
    test_shifts
    test_slices
""".split()
# These modules can reach the checker, but they have no request that two checkouts can answer.
EXCLUDED = dict(
    test_coverage="It reads the declarations and the case tables. It gives no request.",
    test_families="Its requests need a family that the other checkout does not have, or they test verdicts.py itself.",
    test_gisel_ops="It calls the parser of rewrites. It gives no request.",
    test_library_cache="It tests the cache and the process control with false tools. Its pairs are not production cases.",
    test_live_extraction="It calls the extraction of `verify --pr` with false answers of GitHub. It proves nothing.",
    test_live_pr="`verify --pr` with a local repository: the PR numbers and the commits are random, and the answer names "
                 "them. test_entry_parity shows that `--pr` gives the answer of `diff`, and that one is compared.",
    test_region_choice="It calls the executor and the renderer for the pairs of choice_cases, which is a compared table.",
    test_region_core_exe="It tests the second executable `gmir-core`. Its pair is the count-mask fixture, which is compared.",
    test_worker="It tests the protocol of the worker process. It gives no request.",
    bench_regions="A benchmark, not a test.",
    bench_wordsym="A benchmark, not a test.",
)
# This test reads the audit that `collect` turns off, so it fails there. It gives no request: `setUpClass` makes its outputs.
AUDIT = "(test_refinement.Refinement.test_each_function_claim_has_a_library_audit)"
# A module with one of these texts can reach the checker. `worker.BIN` alone is the protocol of the worker.
REACH = re.compile(r"\bBIN\b|bin/gmir\b|\bgmir\(|\bcheck_slice\(|\bfx\.extract\(|live_repo"
                   r"|^\s*(?:import|from) (?:proof|regions|gisel|verify|offline|live_pr|cli|region_replay|region_program|mir)\b", re.M)
# Python files of the test directories that are neither a test module nor a case table.
TOOLS = set("bench_library_cache bench_regions bench_wordsym library_isolation live_repo matrix production_requests "
            "region_fixtures run_groups slots support verdicts".split())
# Commands that give an answer about a program. `replay` needs evidence: `verdicts.py record --replay` runs it.
COMMANDS = {"analyze", "check", "diff", "eval", "export-lean", "offline", "pass", "prove", "review", "validate", "verify"}
WRITTEN = {"--output": "{out}", "--certificate": "{out}.gmir"}
# An empty proof cache is no cache. The chunk mode needs a directory.
CACHES = {"GMIR_CACHE": None, "GMIR_CHUNK_CACHE": "{out}.chunks"}


def compared():
    """COMPARED, and each test module of a family that can reach the checker."""
    import families
    own = [x for x in families.tests() if (HERE / f"{x}.py").is_file() and REACH.search((HERE / f"{x}.py").read_text())]
    return sorted({*COMPARED, *own} - EXCLUDED.keys())


def sha(data):
    return hashlib.sha256(data).hexdigest()


def setting(name):
    """Is this variable a part of the request? The others are paths of tools and settings of the test programs."""
    return name.startswith("GMIR_") and not re.match(r"GMIR_(TEST_|LLC$|LONG$|JOBS$|COMPOSERS$|FIXED_MACHINE$|BENCH_OUT$)", name)


class Recorder:
    """Copy each request of this process to `folder`."""

    def __init__(self, folder):
        self.folder, self.lock = folder, threading.Lock()
        self.jobs, self.skipped, self.path = {}, Counter(), os.environ["PATH"]

    def add(self, args, env=None, cwd=None):
        env, here = os.environ if env is None else env, Path(cwd or Path.cwd())
        kind, *rest = map(str, args)
        if reason := ("strict replay: record --replay runs it" if kind == "replay" else
                      "the text of --help" if "--help" in rest else
                      "random pull request" if "--pr" in rest else
                      "no command that gives an answer" if kind not in COMMANDS else
                      "false tools on PATH" if env.get("PATH") != self.path else
                      "the answer depends on a time limit" if "GMIR_LEAN_SECONDS" in env else None):
            self.skipped[f"{kind if kind in COMMANDS else 'other'}: {reason}"] += 1
            return
        with self.lock, tempfile.TemporaryDirectory(dir=self.folder) as tmp:
            command, files = [kind], Path(tmp) / "files"
            files.mkdir()
            for k, x in enumerate(rest):
                before = rest[k - 1] if k else ""
                path = here / x
                if before in WRITTEN:
                    command[-1:] = [before, WRITTEN[before]] if before != "--output" else []
                elif x.startswith("-") or before == "--run" or not (path.exists() or os.path.isabs(x)):
                    command.append(x)
                elif before in ("--llc", "--base-llc", "--head-llc") and not path.resolve().is_relative_to(tempfile.gettempdir()):
                    command.append(x)          # The real compiler.
                else:
                    (files / str(k)).mkdir()
                    target = files / str(k) / path.name
                    if path.is_dir():
                        shutil.copytree(path, target)
                    elif path.exists():
                        shutil.copy(path, target)
                    command.append(f"{{in}}/{k}/{path.name}")
            settings = {k: CACHES.get(k, v) for k, v in env.items() if setting(k)}
            job = dict(command=command, env={k: v for k, v in sorted(settings.items()) if v is not None})
            content = {str(p.relative_to(files)): sha(p.read_bytes()) for p in sorted(files.rglob("*")) if p.is_file()}
            name = sha(json.dumps([job, content], sort_keys=True).encode())[:16]
            if name not in self.jobs:
                self.jobs[name] = job
                files.rename(self.folder / name)

    def quick(self, env):
        """The environment of a command of this run: `lake env leanchecker` does nothing, and all else is the real `lake`."""
        tools = self.folder / "tools"
        if not tools.is_dir():
            tools.mkdir()
            (tools / "lake").write_text(f'#!/bin/sh\ncase "$1 $2" in "env leanchecker") exit 0 ;; esac\nexec "{shutil.which("lake")}" "$@"\n')
            (tools / "lake").chmod(0o755)
        env = dict(os.environ if env is None else env)
        return env | dict(PATH=f"{tools}{os.pathsep}{env['PATH']}")

    def install(self):
        """Record the commands, and the three functions that do the same in this process."""
        start = subprocess.Popen.__init__
        import library_isolation
        library_isolation.remove = lambda: None     # Before the test modules read it.
        import region_fixtures as fx
        import gisel
        import library_check
        import proof

        def popen(this, args, *rest, **kw):
            if isinstance(args, (list, tuple)) and len(args) > 1 and Path(str(args[0])) == BINARY:
                self.add(args[1:], kw.get("env"), kw.get("cwd"))
                kw["env"] = self.quick(kw.get("env"))
            return start(this, args, *rest, **kw)
        subprocess.Popen.__init__ = popen
        for module in (library_check, proof):
            module.check_library = lambda *a, **kw: None

        def also(module, name, request):
            function = getattr(module, name)

            @functools.wraps(function)
            def call(*args, **kw):
                with tempfile.TemporaryDirectory() as tmp:
                    if command := request(Path(tmp), *args, **kw):
                        self.add(command)
                return function(*args, **kw)
            setattr(module, name, call)

        def pair(tmp, sides, **kw):
            texts = sides if isinstance(sides[0], str) else [fx.module(dict(f=x)) for x in sides]
            for name, text in zip(("before.mir", "after.mir"), texts, strict=True):
                (tmp / name).write_text(text)
            return ["diff", tmp / "before.mir", tmp / "after.mir", "--forward"]

        def rewrite(tmp, directory, row):
            (tmp / "rewrite.mir").write_text(row["obligation"])
            return ["verify", tmp / "rewrite.mir", "--equiv"]

        def called(tmp, args):
            return ["diff", args.before, args.after] + ["--" + x.replace("_", "-") for x in ("forward", "diff_only", "no_cache")
                                                        if getattr(args, x, False)]
        also(fx, "extract", pair)
        also(fx, "check_slice", rewrite)
        also(gisel, "diff", called)


def run(args):
    """Run the named tests in this process and save their requests."""
    import unittest
    args.folder.mkdir(parents=True)
    recorder = Recorder(args.folder.resolve())
    recorder.quick(None)
    recorder.install()
    result = unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromNames(args.tests))
    (args.folder / "requests.json").write_text(json.dumps(dict(
        jobs=recorder.jobs, skipped=recorder.skipped, ran=result.testsRun,
        failed=[str(x) for x, _ in result.failures + result.errors])))


def parts(text):
    """The header of a snapshot without the IR functions, and the text of each machine function."""
    head, *functions = re.split(r"^---\nname: +", text, flags=re.M)
    head = "\n".join(x for x in head.splitlines() if not re.match(r"\s*(define |unreachable$|\}$)", x))
    return head, functions


def pieces(source, job):
    """One key for each function of a `diff` request: attributes, target, mode, and both texts."""
    kind, *rest = job["command"]
    files = [source / x.replace("{in}/", "") for x in rest if not x.startswith("-")]
    if kind != "diff" or len(files) != 2 or not all(p.is_file() for p in files):
        return None
    mode = sorted(x for x in rest if x.startswith("-") and x not in ("--no-cache", "--kernel-only"))
    try:
        (a, old), (b, new) = (parts(p.read_text()) for p in files)
    except UnicodeDecodeError:
        return None
    named = [{x.partition("\n")[0]: x for x in side} for side in (old, new)]
    if not old or named[0].keys() != named[1].keys() or len(named[0]) != len(old) or len(named[1]) != len(new):
        return None
    return {sha(json.dumps([a, b, mode, job.get("env", {}), named[0][n], named[1][n]]).encode()) for n in named[0]}


def digest(module):
    return sha(next(p for d in FOLDERS if (p := d / f"{module}.py").is_file()).read_bytes())


def collect(args):
    import matrix
    from slots import HELD, slot
    source, jobs = args.inputs, json.loads((args.inputs / "jobs.json").read_text())
    modules = compared()
    # A new collection replaces the requests of the same modules.
    groups = [(n, w.split()) for n, w in matrix.jobs() if w.split()[0].split(".")[0] in modules and re.search(args.only, n)]
    chosen = {w[0].split(".")[0] for _, w in groups}
    table = json.loads((source / "requests.json").read_text()) if (source / "requests.json").is_file() else {}
    known = set()
    for name, job in jobs.items():
        if not name.startswith("test_"):
            known |= pieces(source, job) or set()

    with tempfile.TemporaryDirectory(prefix="gmir-requests-") as tmp:
        tmp = Path(tmp)
        (tmp / "cache").mkdir(mode=0o700)
        env = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1", "GMIR_TEST_LIBRARY_CACHE": str(tmp / "cache"),
               "GMIR_TEST_LIBRARY_CACHE_REPLAY": "1"}

        def one(group):
            name, tests = group
            command = [sys.executable, "-B", "-S", __file__, "run", str(tmp / name), *tests]
            # A module that uses `slots.each` takes a slot for each of its commands. In a slot it would run them in turn.
            own = name.endswith("-heavy") or re.search(r"\beach\(", (HERE / (tests[0].split(".")[0] + ".py")).read_text())
            held = None if own else slot()
            with open(args.logs / f"{name}.log", "wb") as log:
                if held is None:
                    done = subprocess.run(command, cwd=ROOT, env=env, stdout=log, stderr=log)
                else:
                    with held as k:
                        done = subprocess.run(command, cwd=ROOT, env={**env, HELD: str(k)}, stdout=log, stderr=log)
            if done.returncode:
                raise RuntimeError(f"{name}: no requests, log {args.logs / name}.log")
            print("read", name, flush=True)
            return tests[0].split(".")[0], tmp / name, json.loads((tmp / name / "requests.json").read_text())
        args.logs.mkdir(parents=True, exist_ok=True)
        with ThreadPoolExecutor(args.jobs) as pool:
            found = list(pool.map(one, groups))
        for old in [n for n in jobs if n.rpartition("-")[0] in chosen]:
            del jobs[old]
            shutil.rmtree(source / old, ignore_errors=True)
        seen = {}
        for module in sorted(chosen):
            rows = [x for x in found if x[0] == module]
            entry = table[module] = dict(sha256=digest(module), requests={}, skipped={}, failed=[])
            for _, folder, data in rows:
                entry["failed"] += data["failed"]
                for k, v in data["skipped"].items():
                    entry["skipped"][k] = entry["skipped"].get(k, 0) + v
                for key, job in data["jobs"].items():
                    has = pieces(folder / key, job)
                    if has and has <= known:
                        entry["requests"][key] = "tables"
                    elif key in seen:
                        entry["requests"][key] = seen[key]
                    else:
                        name = seen[key] = entry["requests"][key] = f"{module}-{key}"
                        shutil.rmtree(source / name, ignore_errors=True)
                        shutil.copytree(folder / key, source / name)
                        jobs[name] = dict(job, command=[x.replace("{in}/", f"{{in}}/{name}/") for x in job["command"]])
    (source / "requests.json").write_text(json.dumps(table, indent=1, sort_keys=True) + "\n")
    (source / "jobs.json").write_text(json.dumps(jobs, indent=1, sort_keys=True) + "\n")
    for module in sorted(chosen):
        entry = table[module]
        count = Counter("tables" if x == "tables" else "new" for x in entry["requests"].values())
        print(module, dict(count), entry["skipped"], "failed:", entry["failed"])
    print(len(jobs), "commands")


def case_tables(modules):
    """Each source of cases that no entry of `modules` reads: a file that is no test and no tool, or a test module with `cases`."""
    import families
    import verdicts
    found, family = set(), [HERE / f"{x}.py" for x in families.tests() if x in modules]
    read = {a for p in family for a in re.findall(r"^(?:import|from) (\w+)", p.read_text(), re.M)}
    for folder in FOLDERS:
        for path in folder.glob("*.py"):
            if not path.stem.startswith("test_"):
                found |= {path.stem} - TOOLS
            elif any(isinstance(n, ast.FunctionDef) and n.name == "cases" for n in ast.parse(path.read_text()).body):
                found.add(path.stem)
    return found - verdicts.SOURCES - set(modules) - read


def check(args):
    import matrix
    import verdicts
    modules = compared()
    wrong, both = [], set(COMPARED) & EXCLUDED.keys()
    paths = {p.stem: p for d in FOLDERS for p in d.glob("*.py")}
    listed = {*COMPARED, *modules, *EXCLUDED}
    wrong += [f"{m}: in both lists" for m in sorted(both)] + [f"{m}: no such module" for m in sorted(listed - paths.keys())]
    reach = {m for m, p in paths.items() if m not in matrix.CONSUMER and (m not in TOOLS or m.startswith("bench_"))
             and REACH.search(p.read_text())}
    wrong += [f"{m}: it can reach the checker, and it is in no list" for m in sorted(reach - listed)]
    # `verdicts.tables` compares a table, or the requests of a test module that has it or that a family declares.
    wrong += [f"{m}: this case table is not compared" for m in sorted(case_tables(modules))]
    if args.inputs:
        jobs = json.loads((args.inputs / "jobs.json").read_text())
        table = json.loads((args.inputs / "requests.json").read_text())
        wrong += [f"{m}: collect did not read it" for m in sorted(set(modules) - table.keys())]
        for module, entry in sorted(table.items()):
            if module not in modules:
                wrong.append(f"{module}: requests of a module that is not in COMPARED")
            elif entry["sha256"] != digest(module):
                wrong.append(f"{module}: it changed after collect")
            if not entry["requests"]:
                wrong.append(f"{module}: no request")
            wrong += [f"{module}: {x} is missing" for x in entry["requests"].values() if x != "tables" and x not in jobs]
            wrong += [f"{module}: {x} stopped, so it can have more requests" for x in entry["failed"] if AUDIT not in x]
        wrong += [f"{n}: no input file {x}" for n, j in jobs.items() for x in j["command"]
                  if x.startswith("{in}/") and not (args.inputs / x[5:]).parent.is_dir()]
        with tempfile.TemporaryDirectory() as tmp:
            again = Path(tmp) / "inputs"
            verdicts.write_inputs(again, args.corpus)
            for name, job in json.loads((again / "jobs.json").read_text()).items():
                files = [x for x in job["command"] if x.endswith(".mir")]
                if jobs.get(name) != job or any((again / x).read_bytes() != (args.inputs / x).read_bytes() for x in files):
                    wrong.append(f"{name}: the case table changed after `verdicts.py inputs`")
        total = Counter("tables" if x == "tables" else "own" for e in table.values() for x in e["requests"].values())
        skipped = Counter()
        for entry in table.values():
            skipped.update(entry["skipped"])
        print(f"{len(jobs)} commands. Requests of {len(table)} test modules: {total['own']} with an own command, "
              f"{total['tables']} in the case tables.")
        for reason, count in sorted(skipped.items()):
            print(f"  not compared, {count} times: {reason}")
    print(f"{len(modules)} modules compared, {len(EXCLUDED)} excluded, {len(verdicts.SOURCES)} case tables, {len(wrong)} errors")
    print("\n".join(wrong))
    return bool(wrong)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(required=True)
    p = sub.add_parser("collect")
    p.add_argument("inputs", type=Path)
    p.add_argument("--jobs", type=int, default=16)
    p.add_argument("--only", default="")
    p.add_argument("--logs", type=Path, default=ROOT / ".build/requests")
    p.set_defaults(run=collect)
    p = sub.add_parser("run")
    p.add_argument("folder", type=Path)
    p.add_argument("tests", nargs="+")
    p.set_defaults(run=run)
    p = sub.add_parser("check")
    p.add_argument("inputs", type=Path, nargs="?")
    p.add_argument("--corpus", type=Path)
    p.set_defaults(run=check)
    args = parser.parse_args()
    return args.run(args)


if __name__ == "__main__":
    sys.exit(main())
