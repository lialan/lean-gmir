"""Consolidation invariants at the command, statement and evidence boundaries."""
import ast
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
for p in ("tests", "integration", "region-core/python"):
    if str(ROOT / p) not in sys.path:
        sys.path.insert(0, str(ROOT / p))

import gisel
import library_check
import live_pr
import proof
import region_fixtures as fx
import region_replay
import regions
import verdict
from region_core.canon import digest
from test_regions import gmir
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

FORWARD, REVERSE = "base.after_refines_base.before", "base.before_refines_base.after"


def called(tree):
    return {ast.unparse(n.func) for n in ast.walk(tree) if isinstance(n, ast.Call)}


class Pipeline(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def run_ok(self, *args):
        result = gmir(*args)
        self.assertEqual(result.returncode, 0, result.stderr)
        return json.loads(result.stdout)

    @real_library_check
    def test_entry_points(self):
        # Trace acquisition adapters up to the shared Batch rather than matching CLI help.
        routes = {
            "cli": {"prove": "run_verification"},
            "verify": {"run_verification": "Batch"},
            "live_pr": {"run": "Batch"},
            "gisel": {"review": "region_batch", "diff": "region_batch", "validate": "region_batch",
                      "region_batch": "Batch", "finish": "batch.finish"},
            "offline": {"run": "region_batch"},
        }
        search = {"prove_batch", "prove_many", "verify_batch", "equivalences"}
        for module, functions in routes.items():
            tree = ast.parse((ROOT / "integration" / (module + ".py")).read_text())
            defs = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
            for name, target in functions.items():
                calls = called(defs[name])
                self.assertIn(target, calls, (module, name))
                self.assertFalse(calls & (search | {"checked_results"}))
        self.assertFalse(hasattr(regions.Case, "merge"))
        for name in ("verify", "compare_pass", "legacy_obligation"):
            self.assertFalse(hasattr(gisel, name), name)
        # Only the batch engine and the source export may start a proof search.
        callers = set()
        for path in (ROOT / "integration").rglob("*.py"):
            names = {n.rpartition(".")[2] for n in called(ast.parse(path.read_text()))}
            if names & search:
                callers.add(path.name)
        self.assertEqual(callers, {"cli.py", "proof.py", "regions.py", "verify.py"})

    @real_library_check
    def test_strict_scope(self):
        for states, code in [((), 7), (("PROVED",), 0), (("REFUTED",), 4), (("UNKNOWN",), 5),
                             (("REGIONS_PROVED",), 5), (("REGIONS_REFUTED",), 5),
                             (("UNSUPPORTED",), 3), (("PROVED", "SKIPPED"), 6),
                             (("PROVED", "UNKNOWN"), 6), (("INVALID_INPUT",), 2),
                             (("COMPILATION_FAILURE",), 1), (("PATCH_CONFLICT",), 1),
                             (("SKIPPED",), 7), (("NO_GMIR_CHANGE",), 7), (("NO_COMPARABLE_GMIR",), 7),
                             (("UNSUPPORTED", "SKIPPED"), 3), (("UNKNOWN", "UNSUPPORTED"), 5),
                             (("PROVED", "REFUTED"), 4), (("REFUTED", "COMPILATION_FAILURE"), 1)]:
            row = verdict.summary([dict(status=s) for s in states], "test")
            self.assertEqual(verdict.EXIT[row["verdict"]], code, states)

    @real_library_check
    def test_missing_arguments(self):
        # No request was made, so there is no report and no scope.
        for args in (("verify", "--strict-ci"), ("verify",), ("diff", "--strict-ci"), ("prove", "--strict-ci")):
            result = gmir(*args)
            self.assertEqual((result.returncode, result.stdout), (2, ""), args)
            self.assertIn("required", result.stderr)

    def test_empty_scope(self):
        # A valid request without a changed function proves nothing.
        path = self.root / "same.mir"
        path.write_text(fx.module({"f": fx.pairs()["two_adjacent"][0]}))
        for k, flags in enumerate(((), ("--forward",))):
            args = ("diff", path, path, *flags)
            self.run_ok(*args, "--output", self.root / f"plain{k}")
            result = gmir(*args, "--strict-ci", "--output", self.root / f"strict{k}")
            self.assertEqual(result.returncode, 7, result.stderr)
            report = json.loads(result.stdout)
            self.assertEqual(report["counts"], {"NO_GMIR_CHANGE": 1})
            total = report["summary"]
            self.assertEqual((total["verdict"], total["attempted"], total["proven"], total["coverage"]),
                             ("EMPTY", 0, 0, 0))

    def test_scope_of_adapters(self):
        # A patch without CodeGen tests requests no proof.
        report = dict(runs=[], skipped=["llvm/lib/A.cpp"])
        self.assertEqual(live_pr.collect(report), [])
        self.assertEqual(report["counts"], {"UNSUPPORTED": 1})
        # A translation check that could not start stays visible next to a proof.
        batch = SimpleNamespace(finish=lambda: None, answers={}, totals=lambda rows: {})
        report = dict(runs=[dict(functions={"f": dict(status="PROVED")}, validationError="targets")])
        gisel.finish(batch, report, {})
        self.assertEqual((report["summary"]["verdict"], report["summary"]["unsupported"]), ("PARTIAL", 1))

    @real_library_check
    def test_guarded_division_batch(self):
        source = (ROOT / "examples/narrow-udivrem.mir").read_text()
        broken = self.root / "unguarded.mir"
        broken.write_text("".join(s for s in source.splitlines(True) if not s.startswith("pre ")))
        out = self.root / "out"
        paths = [ROOT / "examples" / (n + ".mir") for n in ("narrow-sdivrem", "narrow-udivrem", "add-zero")]
        answer = self.run_ok("verify", *paths, broken, "--equiv", "--explain", "--output", out)
        signed, unsigned, simple, bad = answer["results"]
        for row in (signed, unsigned):
            self.assertEqual((row["status"], row["forward"]["status"], row["forward"]["replay"]),
                             ("UNKNOWN", "PROVED", "ACCEPTED"))
            self.assertEqual(row["reverse"]["status"], "UNKNOWN")
            self.assertNotIn("proof", row["reverse"])
            self.assertIn("weaker guard cannot decode this DAG", [e["reason"] for e in row["reverse"]["explain"]])
        self.assertEqual([simple[k]["status"] for k in ("forward", "reverse")], ["PROVED", "PROVED"])
        # The same division without its guard is an error of the input, not a search miss.
        self.assertEqual((bad["status"], bad["reason"]), ("UNSUPPORTED", "unsupported divisor"))
        self.assertNotIn("certificate", bad)
        replay = self.run_ok("replay", "--evidence", out, "--strict")
        self.assertEqual([x["claim"]["status"] for x in replay["manifests"]],
                         ["UNKNOWN", "UNKNOWN", "PROVED", "UNSUPPORTED"])
        self.assertEqual([x["status"] for x in replay["manifests"]], ["ACCEPTED"] * 3 + ["NO_EVIDENCE"])
        self.assertEqual(replay["summary"]["verdict"], "PARTIAL")

    def test_guarded_division_alone(self):
        for name in ("narrow-sdivrem", "narrow-udivrem"):
            path = ROOT / "examples" / (name + ".mir")
            row = self.run_ok("prove", path, "--equiv")
            self.assertEqual([row[k]["status"] for k in ("forward", "reverse")], ["PROVED", "UNKNOWN"])

    def test_original_rule_errors_stay_fatal(self):
        with patch.object(proof, "bounded_cases", return_value=[([], "invalid GMIR DAG")]):
            with self.assertRaisesRegex(RuntimeError, "Lean specialization failed: invalid GMIR DAG"):
                proof.specialize([(0, 0, "")], {}, [[]])
            hits, trace = {}, []
            proof.specialize([(0, 1, "")], hits, [trace])
        self.assertEqual((hits, trace[0]["outcome"]), ({}, "ineligible"))
        # Any other error on a weaker guard is still a defect of the generated source.
        with patch.object(proof, "bounded_cases", return_value=[([], "unknown identifier")]):
            with self.assertRaises(RuntimeError):
                proof.specialize([(0, 1, "")], {}, [[]])

    @real_library_check
    def test_replay_time_limit_splits(self):
        sources = []
        for name in ("add-zero", "xor"):
            names, dag, layout = proof.read_rewrite((ROOT / "examples" / (name + ".mir")).read_text())
            sources.append(proof.proof_source(names, dag, proof.direct(names, dag), layout))
        run, sizes = proof.run_tree, []

        def slow(command, **kw):
            sizes.append(Path(command[-1]).read_text().count("collectAxioms"))
            if sizes[-1] > 1:
                raise subprocess.TimeoutExpired("lean", 90)
            return run(command, **kw)

        broken = sources[1].replace(proof.AUDIT, "\nexample : False := by decide\n" + proof.AUDIT)
        with patch.object(proof, "run_tree", side_effect=slow), patch.object(proof, "check_library") as library:
            self.assertEqual(len(proof.check_sources(sources, replaying=True)), 2)
            self.assertEqual((sizes, library.call_count), ([2, 1, 1], 1))
            # The split accepts no proof that a single check rejects.
            with self.assertRaises(proof.Rejected):
                proof.check_sources([sources[0], broken], replaying=True)

    @real_library_check
    def test_library_time_limit_gives_no_verdict(self):
        """A library recheck that does not finish is an error. No proof is elaborated or accepted after it."""
        names, dag, layout = proof.read_rewrite((ROOT / "examples/xor.mir").read_text())
        source, calls = proof.proof_source(names, dag, proof.direct(names, dag), layout), []

        def slow(command, *, timeout, **kw):
            calls.append((command[2], timeout))
            raise subprocess.TimeoutExpired(command, timeout)

        adapter, checks = region_replay.Adapter(), proof.STATS["library_check_count"]
        with patch.object(library_check, "run_tree", side_effect=slow):
            for attempt in (lambda: proof.kernel(source), lambda: proof.kernel(source, replaying=True), adapter.audit):
                with self.assertRaises(subprocess.TimeoutExpired):
                    attempt()
        self.assertEqual(calls, [("leanchecker", library_check.LIBRARY_LIMIT)] * 3)
        self.assertEqual((adapter.audited, proof.STATS["library_check_count"]), (False, checks))
        # The process that replays certificates has time for a complete library check.
        self.assertGreater(proof.replay_limit(0), library_check.LIBRARY_LIMIT)

    @real_library_check
    def test_directions_and_adapters(self):
        old, new = fx.pairs()["two_adjacent"]
        wrong = fx.pairs()["two_consumers_wrong"]
        # A function may carry the name of a report field.
        texts = {k: fx.module({"status": (old, new)[i], "wrong": wrong[i], "same": old})
                 for i, k in enumerate(("before", "after"))}
        for k, text in texts.items():
            (self.root / (k + ".mir")).write_text(text)
        files = [self.root / (k + ".mir") for k in texts]
        both, one, saved = (self.root / k for k in ("both", "one", "saved"))
        self.run_ok("diff", *files, "--output", both)
        self.run_ok("diff", *files, "--forward", "--output", one)
        self.run_ok("offline", fx.offline(self.root / "capture", dict(base=texts)), "--output", saved)
        rows = json.loads((both / "report.json").read_text())["functions"]
        self.assertEqual({k: r["status"] for k, r in rows.items()},
                         {"status": "PROVED", "wrong": "REFUTED", "same": "NO_GMIR_CHANGE"})

        def claims(path):
            run = json.loads((path / "run.json").read_text())
            return {(x["function"], x["comparison"]): x for x in run["manifests"]}
        table = claims(both)
        self.assertEqual(set(table), {(n, c) for n in rows for c in (FORWARD, REVERSE)})
        fields = ("semanticKey", "status", "basis", "conclusion", "direction")
        for name in rows:
            for path in (one, saved):
                other = claims(path)[name, FORWARD]
                self.assertEqual([table[name, FORWARD][f] for f in fields], [other[f] for f in fields], (name, path))
        for name in ("status", "wrong"):
            self.assertNotEqual(table[name, FORWARD]["semanticKey"], table[name, REVERSE]["semanticKey"])
        self.assertEqual(region_replay.strict(both)["summary"]["verdict"], "REFUTED")

        # A proof cannot change its direction, and no decided or changed function can be hidden.
        for name, change in (("status", dict(comparison=REVERSE)),
                             ("wrong", dict(status="NO_GMIR_CHANGE", basis=None)),
                             ("wrong", dict(status="UNKNOWN", basis="regions")),
                             ("wrong", dict(status="PROVED", basis="function-theorem")),
                             ("same", dict(status="REGIONS_PROVED")), ("same", dict(status="UNKNOWN"))):
            with self.subTest(name=name, change=change):
                path = self.root / "forged"
                shutil.rmtree(path, ignore_errors=True)
                shutil.copytree(both, path)
                run = json.loads((path / "run.json").read_text())
                next(x for x in run["manifests"] if (x["function"], x["comparison"]) == (name, FORWARD)).update(change)
                (path / "run.json").write_text(json.dumps(run))
                with self.assertRaisesRegex(proof.Rejected, "run.json manifests"):
                    region_replay.strict(path)

    @real_library_check
    def test_unchanged_with_hidden_effect_and_capture_gap(self):
        body = fx.special()["unknown_implicit_write"][0]
        text = fx.module({"f": body}, features="+wavefrontsize32,+wavefrontsize64")
        source = fx.offline(self.root / "in", dict(base=dict(before=text, after=text)),
                            paths=["llvm/lib/CodeGen/MIRPrinter.cpp"])
        out = self.root / "out"
        self.run_ok("offline", source, "--output", out)
        report = json.loads((out / "report.json").read_text())
        self.assertEqual(report["sensitivePaths"], ["llvm/lib/CodeGen/MIRPrinter.cpp"])
        row = report["runs"][0]["functions"]["f"]
        replay, = self.run_ok("replay", "--strict", "--evidence", out)["manifests"]
        self.assertEqual((row["status"], row["reason"]), ("UNSUPPORTED", "contradictory-target"))
        self.assertEqual((replay["status"], replay["claim"]["status"]), ("ACCEPTED", "UNSUPPORTED"))

    @real_library_check
    def test_untrusted_capture_cannot_decide(self):
        path = "llvm/lib/CodeGen/MIRPrinter.cpp"
        source = fx.offline(self.root / "in", dict(base=fx.saved("chain-n10")),
                            patch=f"--- a/{path}\n+++ b/{path}\n@@ -1 +1 @@\n-a\n+b\n")
        out = self.root / "out"
        self.run_ok("offline", source, "--output", out)
        run = json.loads((out / "run.json").read_text())
        row, = run["manifests"]
        self.assertEqual((row["status"], row["basis"]), ("UNKNOWN", None))
        # The capture may not print what the compiler did, so no function theorem or refutation is made.
        self.assertFalse({"function.json", "refutation.json"} & {p.name for p in (out / row["path"]).iterdir()})
        self.assertEqual(region_replay.strict(out)["summary"]["verdict"], "UNKNOWN")
        row.update(status="PROVED", basis="function-theorem")
        (out / "run.json").write_text(json.dumps(run))
        with self.assertRaisesRegex(proof.Rejected, "status"):
            region_replay.strict(out)

    def test_register_names_have_no_identity(self):
        text = (ROOT / "examples/scalable-gep.mir").read_text()
        keys = []
        for source in (text, text.replace("%", "%renamed")):
            _, dag, layout = proof.read_rewrite(source)
            keys.append(proof.semantic_key(dag, layout, "rewrite_refinement"))
        self.assertIsNotNone(layout)
        self.assertEqual(*keys)

    @real_library_check
    def test_forward_statement_and_reverse_diagnostics(self):
        text = (ROOT / "examples/add-zero.mir").read_text()
        source = self.root / "a.mir"
        source.write_text(text)
        first = self.root / "standalone"
        standalone, = self.run_ok("verify", source, "--strict-ci", "--output", first)["results"]
        second = self.root / "extracted"
        second.mkdir()
        batch = regions.Batch(second, "verify", reverse_diagnostics=True)
        batch.local(text, "renamed", "different/location", lambda row: None)
        run = batch.finish()
        claim, = run["manifests"]
        for field in ("semanticKey", "status", "conclusion", "basis", "direction"):
            self.assertEqual(standalone[field], claim[field])
        with patch.object(proof, "prove_batch", side_effect=AssertionError):
            for folder in (first, second):
                row, = region_replay.strict(folder)["manifests"]
                self.assertEqual(row["claim"]["status"], "PROVED")
        path = second / claim["path"] / "manifest.json"
        original = json.loads(path.read_bytes())
        for field, value in (("basis", "function-theorem"), ("direction", "old_refines_new"),
                             ("conclusion", "equivalence"), ("status", "REFUTED"),
                             ("semanticKey", "0" * 64), ("certificateHash", "1" * 64)):
            with self.subTest(field=field):
                obj = dict(original, claim=original["claim"].copy())
                (obj if field == "certificateHash" else obj["claim"])[field] = value
                path.write_text(json.dumps(obj))
                run["manifests"] = [dict(obj["claim"], sha256=digest(obj))]
                (second / "run.json").write_text(json.dumps(run))
                with self.assertRaises(proof.Rejected):
                    region_replay.strict(second)


if __name__ == "__main__":
    unittest.main()
