#!/usr/bin/env python3
"""Which production requests do the tests make, and which of them does tests/verdicts.py compare?

    PYTHONPATH=tests:region-core/tests python3 -B -S tests/production_requests.py collect INPUTS [--jobs N] [--only REGEX]
    PYTHONPATH=tests:region-core/tests python3 -B -S tests/production_requests.py check [INPUTS]

`collect` runs the tests of each module of COMPARED and copies each request that they give to `gmir`: the command, the
content of its input files, its mode and its settings. It adds the requests to INPUTS (made by `verdicts.py inputs`) if
the case tables there do not have all of their functions with the same attributes, target and mode. These are requests too:
- a command behind another program, for example a Python process that measures it, and `integration/cli.py` in Python;
- a pair that a test gives to `fx.extract` or `gisel.diff` in its own process;
- the rewrites that it gives to `verify_batch`, `prove_batch`, `prove_many`, `fx.check_slice`, or `Batch.local` and `finish`.
  With `reverse_diagnostics` the request has the option `--reverse-diagnostics` (tests/reverse_requests.py).
No answer of this run is used, so its commands make no library check: `run` puts a false `lake` for `leanchecker` on
their PATH. `verdicts.py record` makes the answers later, with the usual checks.

`check` fails if a test module that can reach the checker, or a case table, is in none of the lists below or in two. With
INPUTS it also fails if a module of COMPARED has no request there, or if it changed after `collect`, if a request there
has another input, mode or setting than the recorded one, and if a call in a test that can reach the checker (`sites`)
made no request and is not in UNSEEN. requests.json has the requests of each such call.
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
    test_acceptance_27
    test_analysis
    test_bits
    test_bulk
    test_bulk_legalizer
    test_cfg
    test_choice_production
    test_cli
    test_cli_automatic
    test_composition
    test_control
    test_deferred_27
    test_dfp
    test_divisions
    test_edge_contract
    test_entry_contract
    test_entry_parity
    test_fact_directions
    test_facts
    test_flags
    test_float_inventory
    test_free
    test_gisel
    test_ir
    test_legalizer
    test_library_cache
    test_live_extraction
    test_loads
    test_memory
    test_memory_context
    test_memory_acceptance
    test_memory_contract
    test_memory_kernel
    test_memory_model
    test_memory_registry
    test_multi_result
    test_phase26_fixes
    test_pipeline
    test_pr_boundaries
    test_pr_frontend
    test_preisel
    test_refinement
    test_range_facts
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
    test_region_schedule
    test_region_scope
    test_regions
    test_semantic_profiles
    test_resize
    test_scalar_pairs
    test_shared_semantics
    test_shifts
    test_slices
    test_smin3
    test_stores
    test_summary
    test_vector_stores
    test_widths
""".split()
# These modules can reach the checker, but they have no request that two checkouts can answer.
EXCLUDED = dict(
    test_phase211="Its matrix jobs compare the same historical inputs and strict replays on three pinned products.",
    no_fuzzing="It audits the CLI with fixed fixtures and an isolated interpreter.",
    test_cut="It injects rejected candidates and checks verifier control flow in process.",
    test_coverage="It reads the declarations and the case tables. It gives no request.",
    test_families="Its requests need a family that the other checkout does not have, or they test verdicts.py itself.",
    test_forms="Its functions are the boundary of a rule that Phase 2.7 F0 changed, so an older checkout has other answers. "
                        "The inventory docs/phase26/coverage.json has the answers to the probes, and `form_probes.py check` compares them.",
    test_gisel_ops="It calls the parser of rewrites. It gives no request.",
    test_live_pr="`verify --pr` with a local repository: the PR numbers follow fixture order, and the answer names "
                 "them. test_entry_parity shows that `--pr` gives the answer of `diff`, and that one is compared.",
    test_region_choice="It calls the executor and the renderer for the pairs of choice_cases, which is a compared table.",
    test_ranges="It calls the renderer and the search for bounds, and checks their text with Lean. It gives no request.",
    test_region_core_exe="It tests the second executable `gmir-core`. Its pair is the count-mask fixture, which is compared.",
    test_symbolic="It calls the symbolic engine and the witness checkers in its own process. It gives no gmir request.",
    test_scalar_domains="It compares the evaluators of the operations with a reference. It gives no request.",
    test_scalar_forms="It calls the reader and the renderer for each legal form. It gives no request.",
    test_region_search="It calls search and the witness checkers in its own process. It gives no gmir request.",
    test_symbolic_float="It checks generated circuits and a pair in the compared float_cases table.",
    test_statement_nodes="It checks worker registry indices and internal DAG and schedule representations. No CLI request.",
    test_target_slices="It calls the MIR reader and checks the generated Lean source in process. No CLI request.",
    test_worker="It tests the protocol of the worker process. It gives no request.",
    bench_regions="A benchmark, not a test.",
    bench_wordsym="A benchmark, not a test.",
)
# Case tables that `verdicts.tables` cannot write, because their functions have stack objects. The test module gives the requests.
OWN = dict(generic_cases="test_cli", acceptance_cases_27="test_acceptance_27", mixed_cases="test_deferred_27", memory_cases="test_memory", load_cases="test_loads", form_cases="test_memory_forms", memory_context_cases="test_memory_context",
           historical_cases="test_historical_loads", store_cases="test_stores", resize_cases="test_resize",
           summary_cases="test_summary", discovery_cases="test_region_discovery", bulk_cases="test_bulk", composition_cases="test_composition",
           free_cases="test_free", acceptance_cases="test_memory_acceptance", width_cases="test_widths")
# Only this class of the module gives requests. The other classes test the cache and the process control with false tools.
ONLY = dict(test_library_cache="Production")
# The functions with a call that can reach the checker and that gives no request, each with its reason.
UNSEEN = {
    "test_refinement.Refinement.test_each_function_claim_has_a_library_audit":
        "The test stops at the audit that `collect` turns off (AUDIT). Its last call is a strict replay.",
    # `each` runs these strict replays in other threads, so the recorder does not see the test on the stack.
    **{f"test_memory_contract.Replay.{name}": "It asks only for strict replay, which `verdicts.py record --replay` runs."
       for name in ("test_another_value", "test_a_missing_part_and_a_new_part", "test_a_claim_without_a_model_of_the_effects")},
}
# This test reads the audit that `collect` turns off, so it fails there. It gives no request: `setUpClass` makes its outputs.
AUDIT = "(test_refinement.Refinement.test_each_function_claim_has_a_library_audit)"
# A module with one of these texts can reach the checker. `worker.BIN` alone is the protocol of the worker.
REACH = re.compile(r"\bBIN\b|bin/gmir\b|\bgmir\(|\bcheck_slice\(|\bfx\.extract\(|live_repo"
                   r"|^\s*(?:import|from) (?:proof|regions|gisel|verify|offline|live_pr|cli|region_replay|region_program|mir)\b", re.M)
# Python files of the test directories that are neither a test module nor a case table.
TOOLS = set("batch_a batch_b batch_c batch_d batch_results bench_library_cache bench_regions bench_wordsym byte_model command_time complete_domain explicit_semantics no_fuzzing float_captures float_pairs float_reference float_verdicts form_evidence form_index form_probes legal_mir legal_pairs library_isolation live_repo matrix pr_capture production_requests profile_baseline region_fixtures release27_and release27_demo reverse_requests run_groups slots support symbolic_encoding symbolic_float_cases symbolic_float_encoding verdicts".split())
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


def key_of(job, files):
    """The name of a request: its command, its settings and the content of its input files."""
    content = {str(p.relative_to(files)): sha(p.read_bytes()) for p in sorted(files.rglob("*")) if p.is_file()}
    return sha(json.dumps([job, content], sort_keys=True).encode())[:16]


def product(args):
    """The arguments of the product in the command of a process, also behind a wrapper. None if it does not start it."""
    args = [str(x) for x in args]
    for k, x in enumerate(args[:-1]):
        if Path(x) == BINARY or k and Path(x).parts[-2:] == ("integration", "cli.py"):
            return args[k + 1:]
    return None


class Recorder:
    """Copy each request of this process to `folder`."""

    def __init__(self, folder):
        self.folder, self.lock = folder, threading.Lock()
        self.jobs, self.skipped, self.path = {}, Counter(), os.environ["PATH"]
        self.calls = {}

    def add(self, args, env=None, cwd=None):
        """Save one request."""
        self.note(self.request(args, env, cwd))

    def note(self, answer):
        """Note for each line of a test on the stack what it asked for."""
        frame = sys._getframe(1)
        with self.lock:
            while frame:
                name = Path(frame.f_code.co_filename)
                if name.stem.startswith("test_") and name.parent in FOLDERS:
                    self.calls.setdefault(f"{name.stem}:{frame.f_lineno}", set()).add(answer)
                frame = frame.f_back

    def skip(self, kind, reason):
        answer = f"{kind if kind in COMMANDS else 'other'}: {reason}"
        with self.lock:
            self.skipped[answer] += 1
        return answer

    def request(self, args, env=None, cwd=None):
        env, here = os.environ if env is None else env, Path(cwd or Path.cwd())
        kind, *rest = map(str, args)
        if reason := ("strict replay: record --replay runs it" if kind == "replay" else
                      "the text of --help" if "--help" in rest else
                      "fixture pull request" if "--pr" in rest else
                      "no command that gives an answer" if kind not in COMMANDS else
                      "false tools on PATH" if env.get("PATH") != self.path else
                      "the answer depends on a time limit" if "GMIR_LEAN_SECONDS" in env else None):
            return self.skip(kind, reason)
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
            name = key_of(job, files)
            if name not in self.jobs:
                self.jobs[name] = job
                files.rename(self.folder / name)
            return name

    def quick(self, env):
        """The environment of a command of this run: `lake env leanchecker` does nothing, and all else is the real `lake`."""
        tools = self.folder / "tools"
        if not tools.is_dir():
            tools.mkdir()
            (tools / "lake").write_text(f'#!/bin/sh\ncase "$1 $2" in "env leanchecker") exit 0 ;; esac\nexec "{shutil.which("lake")}" "$@"\n')
            (tools / "lake").chmod(0o755)
        env = dict(os.environ if env is None else env)
        # A test with its own tools gets them.
        return env | dict(PATH=f"{tools}{os.pathsep}{env['PATH']}") if env.get("PATH") == self.path else env

    def install(self):
        """Record the commands, and the functions that do the same in this process."""
        start = subprocess.Popen.__init__
        import library_isolation
        library_isolation.remove = lambda: None     # Before the test modules read it.
        import region_fixtures as fx
        import gisel
        import library_check
        import proof
        import regions
        import verdicts
        import verify

        def popen(this, args, *rest, **kw):
            if isinstance(args, (list, tuple)):
                if found := product(args):
                    self.add(found, kw.get("env"), kw.get("cwd"))
                    kw["env"] = self.quick(kw.get("env"))
                elif any("runpy" in x and "integration/cli.py" in x for x in map(str, args)):
                    self.note(self.skip("other", "a checker that the test changed"))
            return start(this, args, *rest, **kw)
        subprocess.Popen.__init__ = popen
        for module in (library_check, proof):
            module.check_library = lambda *a, **kw: None

        def also(owner, name, request, direct=False):
            """`direct`: only a call from a test, not one of the checker or of a function that is recorded itself."""
            function = getattr(owner, name)

            @functools.wraps(function)
            def call(*args, **kw):
                caller = Path(sys._getframe(1).f_code.co_filename)
                if not direct or caller.parent in FOLDERS and caller.stem.startswith("test_"):
                    with tempfile.TemporaryDirectory() as tmp:
                        if command := request(Path(tmp), *args, **kw):
                            self.add(command)
                return function(*args, **kw)
            setattr(owner, name, call)

        def pair(tmp, sides, **kw):
            texts = sides if isinstance(sides[0], str) else [fx.module(dict(f=x)) for x in sides]
            for name, text in zip(("before.mir", "after.mir"), texts, strict=True):
                (tmp / name).write_text(text)
            return ["diff", tmp / "before.mir", tmp / "after.mir", "--forward"]

        def rewrite(tmp, directory, row):
            (tmp / "rewrite.mir").write_text(row["obligation"])
            return ["verify", tmp / "rewrite.mir", "--equiv"]

        def rewrites(tmp, texts, equiv=False, reverse=False):
            files = [tmp / f"{k}.mir" for k in range(len(texts))]
            for file, text in zip(files, texts, strict=True):
                file.write_bytes(text.encode())
            return files and ["verify", *files, *(["--equiv"] if equiv else [verdicts.REVERSE] if reverse else [])]

        def called(tmp, args):
            return ["diff", args.before, args.after] + ["--" + x.replace("_", "-") for x in ("forward", "diff_only", "no_cache")
                                                        if getattr(args, x, False)]
        also(fx, "extract", pair)
        also(fx, "check_slice", rewrite)
        also(gisel, "diff", called)
        also(verify, "verify_batch", lambda tmp, directory, texts, cache, *, equiv=False, reverse_diagnostics=False, **kw: rewrites(
            tmp, texts, equiv, reverse_diagnostics), True)
        # `Batch.local` puts a rewrite into the batch, and `finish` proves all of them.
        also(regions.Batch, "finish", lambda tmp, batch: rewrites(tmp, [x[0] for x in batch.leaves], batch.equiv, batch.reverse_diagnostics), True)
        for name in ("prove_batch", "prove_many"):
            also(proof, name, lambda tmp, items, *a, **kw: rewrites(tmp, [x[0] for x in items]), True)


def run(args):
    """Run the named tests in this process and save their requests."""
    import unittest
    sys.path.append(str(ROOT))  # Match matrix.py for imports from tests.
    args.folder.mkdir(parents=True)
    recorder = Recorder(args.folder.resolve())
    recorder.quick(None)
    recorder.install()
    result = unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromNames(args.tests))
    (args.folder / "requests.json").write_text(json.dumps(dict(
        jobs=recorder.jobs, skipped=recorder.skipped, ran=result.testsRun,
        calls={k: sorted(v) for k, v in sorted(recorder.calls.items())},
        failed=[str(x) for x, _ in result.failures + result.errors])))


def parts(text):
    """The header of a snapshot without the IR functions, the `define` line of each one, and each machine function."""
    head, *functions = re.split(r"^---\nname: +", text, flags=re.M)
    defines = {m[1].strip('"'): m[0].strip() for m in re.finditer(r'^\s*define .*?@("[^"]*"|[\w.$-]+)\(.*$', head, re.M)}
    head = "\n".join(x for x in head.splitlines() if not re.match(r"\s*(define |unreachable$|\}$)", x))
    return head, defines, functions


def pieces(source, job):
    """One key for each function of a `diff` request: attributes, target, mode, the header of its IR function, both texts."""
    kind, *rest = job["command"]
    files = [source / x.replace("{in}/", "") for x in rest if not x.startswith("-")]
    if kind != "diff" or len(files) != 2 or not all(p.is_file() for p in files):
        return None
    mode = sorted(x for x in rest if x.startswith("-") and x not in ("--no-cache", "--kernel-only"))
    try:
        (a, first, old), (b, second, new) = (parts(p.read_text()) for p in files)
    except UnicodeDecodeError:
        return None
    named = [{x.partition("\n")[0].strip("'\""): x for x in side} for side in (old, new)]
    if not old or named[0].keys() != named[1].keys() or len(named[0]) != len(old) or len(named[1]) != len(new):
        return None
    return {sha(json.dumps([a, b, mode, job.get("env", {}), first.get(n), second.get(n), named[0][n], named[1][n]]).encode())
            for n in named[0]}


def digest(module):
    return sha(next(p for d in FOLDERS if (p := d / f"{module}.py").is_file()).read_bytes())


def collect(args):
    import matrix
    from slots import HELD, slot
    source, jobs = args.inputs, json.loads((args.inputs / "jobs.json").read_text())
    modules = compared()
    # A new collection replaces the requests of the same modules.
    groups = [(n, w.split()) for n, w in matrix.jobs() if w.split()[0].split(".")[0] in modules and re.search(args.only, n)]
    groups = [(n, w) for n, words in groups if (w := [x for x in words if x.split(".")[1:2] in ([], [ONLY.get(x.split(".")[0], x.split(".")[1])])])]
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
               "GMIR_TEST_LIBRARY_CACHE_REPLAY": "1", "GMIR_LONG": "1", "GMIR_FIXED_MACHINE": "1"}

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
        seen = {k: x for m, e in table.items() if m not in chosen for k, x in e["requests"].items() if x in jobs}
        for module in sorted(chosen):
            rows = [x for x in found if x[0] == module]
            entry = table[module] = dict(sha256=digest(module), requests={}, skipped={}, failed=[], calls={})
            for _, folder, data in rows:
                entry["failed"] += data["failed"]
                for k, v in data["calls"].items():
                    entry["calls"][k] = sorted({*entry["calls"].get(k, ()), *v})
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


DIRECT = re.compile(r"(?:\w+\.)?(?:verify_batch|prove_batch|prove_many|check_slice)|fx\.extract|gisel\.diff|batch\.finish")
PROCESS = re.compile(r"subprocess\.(?:run|Popen|check_output|check_call|call)")
PRODUCT = re.compile(r"\bBIN\b|bin/gmir\b|integration/cli\.py")


def sites(paths):
    """Module to {(function, first line, last line)}: the calls in a test module that can reach the checker.

    Such a call names a function of the checker, gives the product to a process or to a function of the module, or calls
    a function of a test module that has such a call.
    """
    trees = {m: ast.parse(p.read_text()) for m, p in paths.items()}
    functions, bases, origin, given = {}, {}, {}, {}

    def named(body):
        """The names that these statements give to a value with the product, for example to the start of a command."""
        return {t.id for x in body if isinstance(x, ast.Assign) and not isinstance(x.value, ast.Call)
                and PRODUCT.search(ast.unparse(x.value)) for y in x.targets for t in ast.walk(y) if isinstance(t, ast.Name)}
    for module, tree in trees.items():
        origin[module] = {a.asname or a.name: (x.module, a.name) for x in ast.walk(tree) if isinstance(x, ast.ImportFrom)
                          and x.module in trees for a in x.names}
        for top in tree.body:
            if isinstance(top, ast.ClassDef):
                bases[module, top.name] = [ast.unparse(x) for x in top.bases]
            for node in top.body if isinstance(top, ast.ClassDef) else [top]:
                if isinstance(node, ast.FunctionDef):
                    where = module, None if top is node else top.name, node.name
                    functions[where] = [(x, ast.unparse(x.func)) for x in ast.walk(node) if isinstance(x, ast.Call)]
                    given[where] = named(tree.body) | named(ast.walk(node))

    def place(module, name):
        """The module and the name of a function or class that can be imported."""
        owner, _, last = name.rpartition(".")
        while not owner and last in origin[module]:
            module, last = origin[module][last]
        return (owner, last) if owner in trees else (module, name if owner else last)

    def method(module, cls, name):
        """The function that `self.name` is in this class: its own, that of a base, or that of a class of the module."""
        if (module, cls, name) in functions:
            return module, cls, name
        for base in bases.get((module, cls), ()):
            if found := method(*place(module, base), name):
                return found
        return None

    def target(where, name):
        """The function of a test module that this call names, or None."""
        module, cls, _ = where
        owner, _, last = name.rpartition(".")
        if owner in ("self", "cls"):
            return method(module, cls, last) or next((x for x in functions if x[0] == module and x[1] and x[2] == last), None)
        if owner and (found := method(*place(module, owner), last)):
            return found
        found = place(module, name)
        return (found[0], None, found[1]) if (found[0], None, found[1]) in functions else None

    def product(where, call):
        parts = [*call.args, *(k.value for k in call.keywords if k.arg == "args")]
        return any(PRODUCT.search(ast.unparse(x)) or any(isinstance(n, ast.Name) and n.id in given[where] for n in ast.walk(x)) for x in parts)
    calls = {w: [(x, n, target(w, n)) for x, n in rows] for w, rows in functions.items()}
    hot, found = set(), {}
    while True:
        size = len(hot)
        for where, rows in calls.items():
            marks = {(f"{where[1]}.{where[2]}" if where[1] else where[2], x.lineno, x.end_lineno) for x, n, to in rows if to != where and (
                DIRECT.fullmatch(n) or to in hot or (PROCESS.fullmatch(n) or to and to[0] == where[0]) and product(where, x))}
            if marks:
                hot.add(where)
                found.setdefault(where[0], set()).update(marks)
        if len(hot) == size:
            return found


def unseen(modules, table):
    """The calls of `sites` in the compared modules that made no request: (module, function, line)."""
    paths = {p.stem: p for d in FOLDERS for p in d.glob("*.py") if p.stem.startswith("test_")}
    lines = {}
    for entry in table.values():
        for x in entry["calls"]:
            module, _, line = x.partition(":")
            lines.setdefault(module, set()).add(int(line))
    return [(m, f, a) for m, rows in sorted(sites(paths).items()) if m in modules for f, a, b in sorted(rows)
            if (m not in ONLY or f.startswith(ONLY[m] + ".")) and not lines.get(m, set()).intersection(range(a, b + 1))]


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
    return found - verdicts.SOURCES - set(modules) - read - {x for x, module in OWN.items() if module in modules}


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
            for key, name in entry["requests"].items():
                if name in jobs:
                    own = dict(jobs[name], command=[x.replace(f"{{in}}/{name}/", "{in}/") for x in jobs[name]["command"]])
                    if key_of(own, args.inputs / name) != key:
                        wrong.append(f"{module}: {name} has another input, mode or setting")
        missed = unseen(modules, table)
        wrong += [f"{m}.{f}:{line}: this call made no request" for m, f, line in missed if f"{m}.{f}" not in UNSEEN]
        wrong += [f"{x}: it is in UNSEEN, and each of its calls made a request" for x in UNSEEN.keys() - {f"{m}.{f}" for m, f, _ in missed}]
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
