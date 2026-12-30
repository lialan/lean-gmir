"""Exercise the production proof path with the old input searches trapped."""
from contextlib import ExitStack, contextmanager
from pathlib import Path
import tempfile
import unittest
from unittest.mock import Mock, patch

import native_report
import region_fixtures as fx
import fact_cases
import proof
import symbolic
import region_compose
import region_program
import region_replay
import regions
from region_core import exec as execution
from test_region_realign import PLAIN, attempts, ended, run


@contextmanager
def no_trials():
    # A swallowed exception from an optional proposal must still fail the test.
    fail = Mock(side_effect=AssertionError("input generation in verification"))
    with ExitStack() as stack:
        for owner, names in ((regions.Case, ("sample",)), (proof, ("trials", "sampled")),
                             (regions, ("differential", "check_statement")),
                             (execution, ("sample_rows", "boundary_rows", "differential", "check_statement"))):
            for name in names:
                stack.enter_context(patch.object(owner, name, fail, create=True))
        for name in ("Random", "getrandbits", "randrange", "choice", "random"):
            stack.enter_context(patch("random." + name, fail))
        yield
    fail.assert_not_called()


@fx.real_library_check
class Cut(unittest.TestCase):
    def test_no_trial_before_proof(self):
        text = "inputs %x:_(i1), %y:_(i1)\n%a:_(i1) = G_AND %x, %y\n%b:_(i1) = G_OR %x, %a\nret %b\n=>\nret %x\n"
        with no_trials():
            names, dag, layout = proof.read_rewrite(text)
            self.assertIsNotNone(proof.direct(names, dag, layout))

    def test_rejected_candidate_leaves_the_proof_open(self):
        candidate = dict(status="candidate", inputs={}, ends={}, facts={})
        solver = Mock()
        solver.refute.return_value = candidate
        solver.refute_dag.return_value = dict(status="none", reason="open")
        solver.refute_path.return_value = dict(status="limit", reason="open")
        calls = []
        with tempfile.TemporaryDirectory() as root, ExitStack() as stack:
            stack.enter_context(no_trials())
            stack.enter_context(patch.object(regions, "symbolic", solver, create=True))
            check = stack.enter_context(patch.object(region_program, "check_refutation",
                                                     side_effect=region_program.Rejected("injected rejection")))
            for name in ("compose_regions", "plan_choices", "propose_context", "compose_context", "realign"):
                original = getattr(regions.Case, name)

                def record(case, *args, method=original, **kw):
                    calls.append(method.__name__)
                    return method(case, *args, **kw)
                stack.enter_context(patch.object(regions.Case, name, record))
            plain = tuple(ended(t, "%s") for t in PLAIN)
            compose = region_compose.compose

            def retry(graphs, coverage, records):
                if "realign" not in calls:
                    from region_core.canon import expand
                    failure = region_compose.Failure("try-other-cut", "move consumer")
                    failure.release = [(i, j) for b in coverage["contextBlocks"]
                                       for i, j in zip(expand(b["oldNodes"], len(graphs["old"]["instrs"])),
                                                       expand(b["newNodes"], len(graphs["new"]["instrs"])))
                                       if graphs["old"]["instrs"][i]["opKey"] == "G_ADD"]
                    raise failure
                return compose(graphs, coverage, records)

            with patch.object(region_compose, "compose", retry):
                row, path, _ = run(Path(root), "plain", plain)
            self.assertIn("realign", calls)
            self.assertGreaterEqual(calls.count("plan_choices"), 2)
            solver.refute.assert_called_once()
            check.assert_called_once()
            self.assertTrue(any("injected rejection" in (a["detail"] or "") for a in attempts(path)))
            self.assertEqual((row["status"], row["basis"]), ("PROVED", "function-theorem"))
            self.assertFalse((path / "refutation.json").exists())
            row, _, out = run(Path(root), "edge", fact_cases.build()["extend_ult_128"][:2])
            self.assertEqual((row["status"], row["basis"]), ("PROVED", "function-theorem"))
            self.assertGreater(row["contextGoals"]["proved"], 0)
            self.assertIn("compose_context", calls)
            self.assertIn("plan_choices", calls)
            self.assertIn("compose_regions", calls)
            self.assertIn("propose_context", calls)
            solver.reset_mock()
            with patch.object(proof, "search", side_effect=AssertionError("search during replay")):
                self.assertEqual(region_replay.strict(out)["status"], "ACCEPTED")
            self.assertFalse(solver.mock_calls)

    def test_rejected_facts_preserve_expansion(self):
        with patch.object(fx, "prove_local"), patch.object(regions.Case, "report"):
            case, _ = fx.extract(tuple(ended(t, "%s") for t in PLAIN))
        previous = dict(status="REGIONS_PROVED", reason="composition: need-stronger-fact")
        case.function = previous
        case.retryable = True
        case.release = [(1, 1)]
        divided = case.divided = Mock()

        def reject(batch, proposal):
            self.assertEqual((case.release, case.divided), ([], None))
            case.function = dict(status="UNKNOWN", reason="injected rejection")

        with patch.object(case, "compose_regions", side_effect=reject) as checked:
            case.compose_context(None, Mock(), {})
        checked.assert_called_once()
        self.assertIs(case.function, previous)
        self.assertTrue(case.retryable)
        self.assertIs(case.divided, divided)
        self.assertEqual(case.release, [(1, 1)])
        self.assertTrue(case.wants_other_plan())

    def test_stalled_lean_is_inconclusive(self):
        import subprocess
        import fold_hooks
        from worker import LEAN_GUARD

        timeout = subprocess.TimeoutExpired("lean", LEAN_GUARD)
        for owner, error, action in (
                (region_program, region_program.Rejected, lambda: region_program.run_lean("", None)),
                (proof, proof.Rejected, lambda: proof.elaborate(["import GMIR\n"], replaying=True)),
                (fold_hooks, RuntimeError, lambda: fold_hooks.closed_results([]))):
            with self.subTest(module=owner.__name__), patch.object(owner, "run_tree", side_effect=timeout) as call:
                with self.assertRaisesRegex(error, "verifier-timeout"):
                    action()
                self.assertEqual(call.call_args.kwargs["timeout"], LEAN_GUARD)
        text = (fx.ROOT / "examples/add-zero.mir").read_text()
        item = (text, *proof.read_rewrite(text))
        traces = [[]]
        with patch.object(proof, "run_tree", side_effect=timeout) as call:
            (_, certificate), = proof.prove_many([item], traces)
            self.assertIsNone(certificate)
            self.assertEqual(proof.unknown(traces[0]), dict(status="UNKNOWN", reason="verifier-timeout"))
            self.assertEqual(call.call_args.kwargs["timeout"], LEAN_GUARD)

    def test_diagram_exhaustion_does_not_close_the_search(self):
        from region_choice import Exhausted
        from region_plan import WORK_LIMIT

        def bounded(case, graphs):
            def limit():
                raise Exhausted(WORK_LIMIT)
            yield limit

        with tempfile.TemporaryDirectory() as root, patch.object(regions.Case, "proposals", bounded):
            row, _, out = run(Path(root), "overflow", fx.pairs()["add_nuw"])
            self.assertEqual((row["status"], row["reason"]), ("UNKNOWN", WORK_LIMIT))
            self.assertEqual(region_replay.strict(out)["status"], "ACCEPTED")
            row, path, _ = run(Path(root), "edge", fact_cases.build()["extend_ult_128"][:2])
            self.assertIn(WORK_LIMIT, [a["detail"] for a in attempts(path)])
            self.assertEqual((row["status"], row["basis"]), ("PROVED", "function-theorem"))

    def test_model_does_not_displace_a_proof(self):
        text = (fx.ROOT / "examples/unknown.mir").read_text()
        args = proof.read_rewrite(text)
        for answer in (dict(status="none"), dict(status="unsupported"), dict(status="limit"),
                       dict(status="candidate", inputs=[]), TimeoutError("solver timeout")):
            trace = []
            with self.subTest(answer=answer), no_trials(), patch.object(symbolic, "refute_dag", side_effect=[answer]) as refute:
                candidate = next(proof.candidates(*args, resolved={}, trace=trace))
                refute.assert_called_once()
                self.assertEqual(candidate, {"bitwise": True})
                self.assertEqual(trace[0]["candidate"], "symbolic")

    def test_checked_dag_and_replay(self):
        text = (fx.ROOT / "examples/weak.mir").read_text()
        model = dict(status="candidate", witness=[["00", "00", "00"], ["01", "fe", "01"]])
        with no_trials(), patch.object(symbolic, "refute_dag", return_value=model) as refute:
            (_, certificate), = proof.prove_batch([(text, *proof.read_rewrite(text))])
            self.assertEqual(certificate["body"]["status"], "REFUTED")
            refute.assert_called()
            refute.reset_mock()
            result, = proof.replay_many([(proof.canonical(certificate) + b"\n", text.encode())])
            self.assertEqual((result["status"], result["replay"]), ("REFUTED", "ACCEPTED"))
            refute.assert_not_called()

    def test_checked_function_and_replay(self):
        solver = Mock()
        solver.refute.return_value = dict(status="candidate", inputs={"$vgpr0": 2**32 - 1, "$vgpr1": 0},
                                          ends={s: region_program.stop("returns") for s in ("old", "new")})
        with tempfile.TemporaryDirectory() as root, no_trials(), patch.object(regions, "symbolic", solver):
            row, path, out = run(Path(root), "overflow", fx.pairs()["add_nuw"])
            self.assertEqual((row["status"], row["basis"]), ("REFUTED", "function-refutation"))
            self.assertTrue((path / "refutation.json").is_file())
            solver.reset_mock()
            self.assertEqual(region_replay.strict(out)["status"], "ACCEPTED")
            self.assertFalse(solver.mock_calls)

    def test_composition_precedes_refutation(self):
        with tempfile.TemporaryDirectory() as root, patch.object(regions.Case, "refute") as refute:
            row, _, _ = run(Path(root), "plain", tuple(ended(t, "%s") for t in PLAIN))
            self.assertEqual(row["status"], "PROVED")
            refute.assert_not_called()

    def test_conflicting_evidence(self):
        accept = regions.Case.accept

        def inject(case, *args, **kwargs):
            result = accept(case, *args, **kwargs)
            case.confirm(*case.refute())
            return result

        solver = Mock()
        solver.refute.return_value = dict(status="candidate", inputs={},
                                          ends={s: region_program.stop("returns") for s in ("old", "new")})
        conflict = dict(theorem="injected", lean="injected", programs=dict(old="", new=""), axioms=[], leanMs=0)
        with tempfile.TemporaryDirectory() as root, patch.object(regions, "symbolic", solver), \
                patch.object(regions.Case, "accept", inject), patch.object(region_program, "check_refutation", return_value=conflict):
            row, path, _ = run(Path(root), "plain", tuple(ended(t, "%s") for t in PLAIN))
            self.assertEqual((row["status"], row["basis"]), ("TOOL_ERROR", None))
            self.assertIn("internal error", row["reason"])
            for file in ("refutation.json", "function.json"):
                self.assertTrue((path / file).is_file())

    def test_reproducible_evidence(self):
        import json
        import os
        import subprocess
        import sys

        # gmir uses -E. Start its Python entry directly so PYTHONHASHSEED takes effect.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            good = tuple(ended(t, "%s") for t in PLAIN)
            bad = fx.pairs()["add_nuw"]
            paths = root / "before.mir", root / "after.mir"
            for i, path in enumerate(paths):
                path.write_text(fx.module(dict(good=good[i], bad=bad[i])))
            baseline = None
            for seed, jobs in (("1", "1"), ("77", "2")):
                env = dict(os.environ, PYTHONHASHSEED=seed, GMIR_COMPOSERS=jobs, GMIR_CACHE=str(root / seed))
                for mode in ("cold", "warm"):
                    out = root / (seed + mode)
                    subprocess.run([sys.executable, "-B", "-s", "-S", fx.ROOT / "integration/cli.py",
                                    "diff", *paths, "--forward", "--output", out], cwd=fx.ROOT,
                                   env=env, check=True, stdout=subprocess.PIPE)
                    report = json.loads((out / "report.json").read_bytes())
                    self.assertEqual(report["counts"], {"PROVED": 1, "REFUTED": 1})
                    self.assertEqual(bool(report["cache"]["hits"]), mode == "warm")
                    self.assertEqual(bool(report["cache"]["misses"]), mode == "cold")
                    self.assertEqual(region_replay.strict(out)["status"], "ACCEPTED")
                    claims = {k: (r["direction"], r["status"], r["basis"], r["semanticKey"],
                                  [s["statementKey"] for s in r["regions"]])
                              for k, r in report["functions"].items()}
                    files = {p.relative_to(out): p.read_bytes() for p in out.rglob("*")
                             if p.suffix == ".gmir" or p.name in ("function.json", "refutation.json",
                                                                  "proof-plan.json", "instances.json")}
                    self.assertTrue(any(p.suffix == ".gmir" for p in files))
                    if baseline is None:
                        baseline = claims, files
                    self.assertEqual(claims, baseline[0])
                    self.assertEqual(files.keys(), baseline[1].keys())
                    for path, data in files.items():
                        self.assertTrue(data == baseline[1][path], (seed, mode, path))

    def test_old_budget_and_cache(self):
        from region_core import evidence, schema
        from region_core.canon import RegionError
        from region_core.store import ProofCache
        for stale in (dict(schema="Budget/v1"), dict(differentialInputs=1)):
            with self.assertRaises(RegionError):
                schema.check(dict(evidence.budget(), **stale), "Budget/v2")
        with tempfile.TemporaryDirectory() as root:
            old = Path(root) / "checker"
            old.mkdir()
            (old / "stmt.cert").write_text('{"dag":{}}\n')
            store = ProofCache(root, "checker")
            try:
                self.assertIsNone(store.get("stmt", {}))
            finally:
                store.release()

    def test_pr_dispatch(self):
        """Exercise PR slice verification with local inputs and no Git or HTTP access."""
        from argparse import Namespace
        from contextlib import nullcontext
        import cli
        import gisel
        import live_pr
        from test_live_pr import FILE, MIR, PR

        def applied(report, files, directory):
            report["patchedTree"] = PR["head"]["sha"]
            return files

        with tempfile.TemporaryDirectory() as tmp, no_trials(), ExitStack() as stack:
            root = Path(tmp)
            args = Namespace(command="verify", pr=["1"], pr_tools=None, base_llc=None, head_llc=None,
                             equiv=False, explain=False, output=root / "slices")
            stack.enter_context(patch.object(live_pr, "fetch_lock", nullcontext))
            stack.enter_context(patch.object(live_pr, "current_main", return_value=PR["base"]["sha"]))
            stack.enter_context(patch.object(live_pr, "apply_patch", applied))
            stack.enter_context(patch.object(live_pr, "git", return_value=MIR.encode()))
            stack.enter_context(patch.object(gisel, "github", side_effect=[PR, [FILE], PR]))
            result = cli.dispatch(args, None)
            self.assertEqual(result["counts"], {"PROVED": 1})
            self.assertEqual(result["checkedDirections"], {"PROVED": 2})

    def test_pr_compilers(self):
        from argparse import Namespace
        import cli
        import gisel

        with tempfile.TemporaryDirectory() as tmp, no_trials():
            root = Path(tmp)
            args = Namespace(command="verify", pr=["1"], pr_tools=None, base_llc=root / "base", head_llc=root / "head",
                             equiv=False, explain=False, output=root / "review")
            for file, lines in zip((args.base_llc, args.head_llc), fx.pairs()["two_adjacent"], strict=True):
                mir = fx.module({"f": lines}).replace("legalized:       true", "legalized:       false")
                file.write_text("#!/bin/sh\ncat <<'END'\n" + mir + "END\n")
                file.chmod(0o755)
            with patch.object(gisel, "inputs", return_value=[("input.ll", b"; RUN: llc -global-isel %s\n")]):
                self.assertEqual(cli.dispatch(args, None)["counts"], {"PROVED": 2})


class Division(unittest.TestCase):
    def test_second_order(self):
        from types import SimpleNamespace
        from region_core import planner
        g = SimpleNamespace(instrs=range(3), results=[[0], [1], []], home=[0, 0, 1],
                            uses={0: [(2, 0)], 1: [(2, 1)]}, types=["i32"] * 2,
                            home_of=lambda v: 0, producer=lambda v: v, name=str)
        side = dict(coveredIds=[[0, 3]])
        p = planner.Planner(g, g, {}, {}, [SimpleNamespace(doc={})])
        p.closed = SimpleNamespace(regions=[dict(id="r", source=side, target=side)])
        good = object()
        with patch.object(planner, "Steps", return_value=SimpleNamespace(blocks={0: 0})), \
                patch.object(planner, "operation", return_value="same"), \
                patch.object(planner.alignment, "replan", side_effect=[planner.RegionError("refused"), good]) as build, \
                patch.object(p, "measured", return_value=SimpleNamespace(failures={})):
            self.assertIs(p.divide("r"), good)
            self.assertEqual(build.call_args.kwargs["joints"], [("0", "1"), ("1", "0")])


@fx.real_library_check
class Captures(unittest.TestCase):
    def check_capture(self, build, expected):
        import hashlib
        import json
        import os
        import subprocess
        import region_capture

        data = fx.ROOT / "tests/gmir/fixtures/pr-241191"
        meta = json.loads((data / f"{build}.json").read_text())
        log = (data / f"{build}.log").read_text().rstrip("\n") + "\n" * meta["snapshotTrailingNewlines"]
        module = (data / "module.mir").read_bytes()
        self.assertEqual(hashlib.sha256(module).hexdigest(), meta["moduleSHA256"])
        self.assertEqual(hashlib.sha256(log.encode()).hexdigest(), meta["files"]["snapshots.log"])
        items = region_capture.instances(region_capture.frames(log))
        self.assertEqual(len(items), 15)
        with ExitStack() as stack:
            if logs := os.environ.get("CUT_LOGS"):
                root = Path(tempfile.mkdtemp(prefix=build, dir=logs))
            else:
                root = Path(stack.enter_context(tempfile.TemporaryDirectory()))
            for side in ("before", "after"):
                (root / (side + ".mir")).write_text(module.decode() + "".join(x[side] for x in items))
            out = root / "out"

            def command(*args):
                proc = subprocess.run([fx.ROOT / ".lake/build/bin/gmir", *args], capture_output=True, text=True)
                self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout[-1000:])
                (root / (args[0] + ".json")).write_text(proc.stdout)
                return json.loads(proc.stdout)

            command("diff", root / "before.mir", root / "after.mir", "--forward", "--no-cache", "--output", out)
            report = json.loads((out / "report.json").read_text())
            strict = command("replay", "--strict", "--evidence", out)
            self.assertEqual(strict["status"], "ACCEPTED")
            self.assertTrue(report["forwardOnly"])
            self.assertEqual(sorted(report["functions"]), meta["functions"])
            self.assertEqual(len(strict["manifests"]), 15)
            self.assertEqual({m["status"] for m in strict["manifests"]}, {"ACCEPTED"})
            control = report["functions"]["shl_and_positive_control"]
            self.assertEqual((control["status"], control["basis"]), ("PROVED", "function-theorem"))
            if build == "fix":
                self.assertEqual(report["counts"], {"NO_GMIR_CHANGE": 14, "PROVED": 1})
            else:
                self.assertEqual(report["counts"], {"REFUTED": 11, "PROVED": 4})
                for name in ("ushlsat_or_1", "ushlsat_or_2", "ushlsat_or_3"):
                    claim = report["functions"][name]
                    self.assertEqual((claim["status"], claim["scope"], claim["basis"]),
                                     ("PROVED", "Function", "function-theorem"))
                    replay, = [m for m in strict["manifests"] if m["evidence"].endswith("-" + name)]
                    self.assertEqual(replay["function"]["status"], "PROVED")
                    self.assertEqual(replay["function"]["theorem"], claim["function"]["theorem"])
            row = report["functions"]["ushlsat_and_2"]
            self.assertEqual((row["status"], row["direction"]), (expected, "new_refines_old"))
            manifest, = [m for m in strict["manifests"] if m["evidence"].endswith("-ushlsat_and_2")]
            self.assertEqual(manifest["claim"], dict(status=expected, basis=row["basis"],
                                                     conclusion="behavioral_refinement"))
            if expected == "REFUTED":
                self.assertEqual((row["scope"], row["basis"]), ("Function", "function-refutation"))
                self.assertEqual(row["function"]["theorem"], "¬ GMIR.Program.RefinesOn Refutation.old Refutation.new (GMIR.EntryContract.Holds Refutation.inputs)")
                self.assertEqual(manifest["function"]["status"], "REFUTED")
                self.assertEqual(manifest["function"]["theorem"], row["function"]["theorem"])
                self.assertEqual(manifest["function"]["inputs"], row["function"]["inputs"])
            else:
                self.assertIsNone(row["basis"])
                self.assertIsNone(row["function"])
                self.assertIsNone(manifest["function"])

    @native_report.retired(native_report.DOCUMENTS)
    def test_parent(self):
        self.check_capture("parent", "REFUTED")

    @native_report.retired(native_report.DOCUMENTS)
    def test_fix(self):
        self.check_capture("fix", "NO_GMIR_CHANGE")


class Evaluation(unittest.TestCase):
    def test_unbound(self):
        import family
        import families
        import region_partial
        import region_semantics
        import worker
        from region_core import exec as core

        with self.assertRaisesRegex(ValueError, "unbound"):
            worker.evaluate_for("check-model", {}, lambda: None)
        with self.assertRaisesRegex(ValueError, "unbound"):
            worker.exchange([("eval", [dict(dag={}, inputs=[], purpose="user-eval")])])
        with self.assertRaisesRegex(ValueError, "unbound"):
            core.run(None, {}, None)
        with self.assertRaisesRegex(ValueError, "unbound"):
            core.insert(0, 0, {}, 8)
        with self.assertRaisesRegex(ValueError, "unbound"):
            region_partial.follow(None, {})
        with self.assertRaisesRegex(ValueError, "unbound"):
            region_semantics.function("not", (), ("i1",), ("i1",))(1)
        with self.assertRaisesRegex(ValueError, "unbound"):
            region_semantics.traps("G_UDIV", ("i8", "i8"), [1, 0])
        with self.assertRaisesRegex(ValueError, "unbound"):
            families.split("G_ADD")[0].run(family.Shape([8], [8, 8], (), ""))(1, 2)

    def test_model_scope(self):
        import worker
        args = proof.read_rewrite((fx.ROOT / "examples/weak.mir").read_text())
        row = [["00", "00", "00"], ["01", "fe", "01"]]
        model = dict(status="candidate", witness=row)
        evaluate = proof.evaluate

        def inspect(dag, encoded):
            self.assertEqual(worker.require_source(encoded), "check-model")
            with self.assertRaisesRegex(ValueError, "nested"):
                worker.evaluate_for("user-eval", encoded, lambda: None)
            with self.assertRaisesRegex(ValueError, "unbound"):
                evaluate(dag, list(reversed(encoded)))
            encoded[0][0] = "01"
            with self.assertRaisesRegex(ValueError, "unbound"):
                evaluate(dag, encoded)
            raise RuntimeError("rejected")

        trace = []
        with patch.object(symbolic, "refute_dag", return_value=model), patch.object(proof, "evaluate", inspect):
            self.assertIsNone(proof.model_witness(*args, trace))
        self.assertIn("model: rejected", trace[-1]["reason"])
        with self.assertRaisesRegex(ValueError, "unbound"):
            worker.evaluation_purpose(row)
