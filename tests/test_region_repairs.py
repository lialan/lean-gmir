"""Regressions for capture, interface wiring, deferred instances and batch size."""
from pathlib import Path
import json
import tempfile
import unittest
from unittest.mock import patch

import native_report
import region_fixtures as fx
import gisel
import proof
import region_capture as cap
import region_replay
import regions
from region_core import evidence, proofplan
from region_core.canon import sha256
from test_region_replay import edit, reseal
from test_regions import chain, gmir
from worker import BIN
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


def case_of(texts, name="f", **limits):
    capture = cap.document(
        pairing=regions.pairing(name, source="fixture"), source="supplied", pair=dict(status="not-run", checks={}),
        snapshots={k: dict(sha256=sha256(t.encode())) for k, t in zip(("base.before", "base.after"), texts)})
    return regions.Case(texts, name, capture, "base.after_refines_base.before",
                        evidence.budget(limits=limits), regions.Clock())


class Capture(unittest.TestCase):
    def test_extra_operands(self):
        for fixture, name, op in (
            ("chain-n10", "long_chain", "G_CONSTANT i32 15"),
            ("chain-n10", "long_chain", "G_AND %11, %13"),
            ("count-mask", "count_mask", "G_BR %bb.1"),
            ("count-mask", "count_mask", "G_PHI %0(s32), %bb.0, %6(s32), %bb.2"),
            ("count-mask", "count_mask", "COPY %7(s32)"),
            ("count-mask", "count_mask", "S_ENDPGM 0, implicit $sgpr0"),
            ("count-mask", "count_mask", "G_BRCOND %9(s1), %bb.3"),
        ):
            s = fx.saved(fixture)
            for suffix in (", implicit-def $scc", ", implicit-def $exec", ", 42", " :: (load (s32))"):
                with self.subTest(op=op, suffix=suffix):
                    changed = s["after"].replace(op + "\n", op + suffix + "\n", 1)
                    self.assertNotEqual(changed, s["after"])
                    c = case_of([s["after"], changed], name)
                    self.assertFalse(c.unchanged)
                    self.assertTrue(c.reason or c.files["coverage.json"]["status"] != "complete")
                    self.assertEqual(cap.pair_check(s["before"], changed, s["log"], name,
                                                    passes=[fx.PASS])["status"], "fail")

    def test_missing_operands(self):
        for fixture, name, op in (("chain-n10", "long_chain", "G_CONSTANT i32 15"),
                                  ("count-mask", "count_mask", "G_BR %bb.1"),
            ("count-mask", "count_mask", "G_PHI %0(s32), %bb.0, %6(s32), %bb.2"),
            ("count-mask", "count_mask", "COPY %7(s32)"),
            ("count-mask", "count_mask", "S_ENDPGM 0, implicit $sgpr0"),
                                  ("count-mask", "count_mask", "G_BRCOND %9(s1), %bb.3")):
            text = fx.saved(fixture)["after"]
            changed = text.replace(op + "\n", op.split()[0] + "\n", 1)
            self.assertTrue(case_of([text, changed], name).reason)

    def test_ordered_pipelines(self):
        s = fx.saved("chain-n10")
        a = s["log"] + "\n"
        b = a.replace(fx.PASS, "end-pass")
        ab = [fx.PASS, "end-pass"]

        def test(log, passes=ab, occ=0, expected="fail"):
            row = cap.pair_check(s["before"], s["after"], log, "long_chain", passes=passes, occurrence=occ)
            self.assertEqual(row["status"], expected, row)
            return row["checks"]

        self.assertEqual(test((a + b) * 2, occ=1, expected="pass")["indices"], [4, 5, 6, 7])
        test(a + b + a, ab + [fx.PASS], expected="pass")
        test(a + a, [fx.PASS] * 2, expected="pass")
        test(a + b, occ=1)
        test(a + b, occ=-1)
        test(b + a)
        test(a, ab + [fx.PASS])
        test(a + b.replace("long_chain", "other") + b)
        begin = a.partition("# *** IR Dump After")[0]
        end = b[b.index("# *** IR Dump After"):]
        for log, occ, status in ((begin + end, 0, "pass"), (end + begin, 0, "fail"), (begin + end, 3, "fail")):
            row = cap.pair_check(s["before"], s["after"], log, "long_chain", first=ab[0], last=ab[1],
                                 occurrence=occ)
            self.assertEqual(row["status"], status)

    def test_predicates(self):
        def cmp(pred):
            return fx.module({"f": fx.block("%c:_(i1) = G_ICMP " + pred + "\n%r = G_ZEXT %c(i1)", "%r")})
        for p, q in (("ult", "ugt"), ("eq", "eq")):
            c = case_of([cmp(f"intpred({p}), %x, %y"), cmp(f"intpred({q}), %y, %x")])
            self.assertEqual(len(c.goals()), 1)
        self.assertEqual(case_of([cmp("intpred(ult), %x, %y"), cmp("intpred(bad), %y, %x")]).goals(), [])

    @real_library_check
    def test_no_whole_rewrite(self):
        s = fx.saved("chain-n100")
        texts = [s["before"], s["after"]]
        a, b = [gisel.functions(t, "dump", forward=True)["long_chain"] for t in texts]
        with patch.object(regions.Batch, "add") as add:
            batch = object.__new__(regions.Batch)
            gisel.forward_row(batch, "long_chain", a, b, {}, {}, texts, {}, source="test", diff_only=False, capture={})
            self.assertEqual(len(add.call_args.args), 6)
            self.assertIsNone(add.call_args.args[-1])
        c = case_of([fx.module({"f": b}) for b in fx.pairs()["suffix_mask"]])
        self.assertEqual(c.clock.retries, 0)
        with tempfile.TemporaryDirectory() as tmp:
            batch = regions.Batch(Path(tmp), "diff", cache=False)
            c = batch.add(c.texts, c.name, c.capture, c.comparison, lambda row: None)
            batch.finish()
            self.assertEqual(c.summary()[0], "PROVED")
        self.assertGreater(c.clock.row("test")["retry_count"], 0)
        self.assertGreater(c.clock.retry_seconds, 0)


class Evidence(unittest.TestCase):
    def save(self, case, directory):
        for text in case.texts:
            cap.store(directory, text.encode())
        if case.goals():
            # The first cut can have smaller obligations. Run the real rounds
            # before checking the limit of the released cut.
            batch = regions.Batch(directory, "diff", cache=False)
            batch.cases.append((case, lambda row: None, None))
            batch.finish()
            return next((directory / "evidence").glob("*"))
        case.settle({})
        case.write(directory / "result", directory)
        return directory / "result"

    @real_library_check
    def test_skipped_replay(self):
        unstable = [fx.module(dict(f=fx.block("%r = " + op, "%r"))) for op in
                    ("G_ABDU %x, %x", "G_SUB %x, %x")]
        small = [fx.module({"f": b}) for b in fx.pairs()["two_sequential"]]
        for texts, limits, reason in ((unstable, {}, "opcode-not-revision-stable"),
                                      (small, {"bytes": 1}, "verifier-limit")):
            with self.subTest(reason=reason), tempfile.TemporaryDirectory() as tmp:
                c = case_of(texts, **limits)
                self.assertFalse(c.goals())
                path = self.save(c, Path(tmp))
                report = region_replay.strict(path)["manifests"][0]
                self.assertEqual(report["uniqueCertificates"], 0)
                self.assertEqual({x["reason"] for x in report["skipped"]}, {reason})
                self.assertEqual(report["bindingChecks"], len(c.regions))
                for change in (lambda d: d["instances"][0]["failure"].update(reason="other"),
                               lambda d: d["instances"][0].update(status="PROVED"),
                               lambda d: d["instances"].pop()):
                    evidence.write(path, "instances.json", c.files["instances.json"])
                    edit(path, "instances.json", change)
                    reseal(path)
                    with self.assertRaises(proof.Rejected):
                        region_replay.strict(path)

    @real_library_check
    def test_structural_limit_replay(self):
        for name in ("changed_70", "seventeen_live_ins"):
            c = case_of([fx.module({"f": b}) for b in fx.pairs()[name]])
            with tempfile.TemporaryDirectory() as tmp:
                path = self.save(c, Path(tmp))
                self.assertIn("verifier-limit", region_replay.strict(path)["manifests"][0]["gaps"])

    def test_wiring(self):
        for label in ("two_sequential", "two_independent"):
            c, _ = fx.extract(fx.pairs()[label])
            plan = c.files["proof-plan.json"]
            proofplan.validate(plan, c.regions, c.files["coverage.json"], c.records)
            apps = [n for n in plan["nodes"] if n["kind"] == "apply"]
            self.assertEqual(len(apps), 2)
            ancestors = {}
            for n in plan["nodes"]:
                deps = n["dependencies"]
                ancestors[n["id"]] = set(deps).union(*(ancestors[d] for d in deps))
            a, b = apps
            self.assertEqual(a["id"] in ancestors[b["id"]], label == "two_sequential")
            if label == "two_sequential":
                self.assertTrue(any(n["kind"] == "context" and a["id"] in n["dependencies"]
                                    and n["id"] in b["dependencies"] and set(b["requires"]) <= set(n["ensures"])
                                    and len(n["requires"]) == 2 for n in plan["nodes"]))
                self.assertEqual(len([n for n in plan["nodes"] if n["kind"] == "local"]), 1)
            self.assertEqual(plan["nodes"][-1]["status"], "unresolved")

    @real_library_check
    def test_dropped_context_output(self):
        c = case_of([fx.module({"f": b}) for b in fx.pairs()["two_sequential"]], bytes=1)
        with tempfile.TemporaryDirectory() as tmp:
            path = self.save(c, Path(tmp))

            def drop(doc):
                x = next(n for n in doc["nodes"] if n["kind"] == "context" and len(n["ensures"]) == 1)
                x["ensures"].clear()
            edit(path, "proof-plan.json", drop)
            reseal(path)
            with self.assertRaisesRegex(proof.Rejected, "proof-plan"):
                region_replay.strict(path)

    def test_batch_metrics(self):
        import verify
        texts = [fx.module(dict(f=b)) for b in fx.pairs()["two_sequential"]]
        case = case_of(texts)
        with tempfile.TemporaryDirectory() as tmp, patch.object(verify, "prove_batch", return_value=[(None, None)]) as run:
            batch = regions.Batch(Path(tmp), "diff", cache=False)
            batch.add(texts, "f", case.capture, case.comparison, lambda row: None)
            with patch("mir.evaluate", return_value=[]):
                batch.prove()
            self.assertEqual(len(run.call_args.args[0]), 1)
            stats = batch.rewrites["local"]
            self.assertEqual((stats["requests"], stats["distinct"], stats["submitted"]), (2, 1, 1))
            self.assertEqual(stats["bytes"], 2 * stats["maxBytes"])
            self.assertNotIn("legacy", batch.rewrites)

    @real_library_check
    @unittest.skipUnless(BIN.is_file(), "requires a built GMIR worker and Lean")
    def test_mixed_strict_cli(self):
        # A real checked certificate is required in the first directory.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pair = fx.pairs()["two_sequential"]
            paths = [root / f"{i}.mir" for i in range(2)]
            for path, body in zip(paths, pair):
                path.write_text(fx.module(dict(f=body)))
            out = root / "out"
            cmd = gmir("diff", *paths, "--forward", "--output", out)
            native_report.completed(cmd)
            unknown = case_of([p.read_text() for p in paths], bytes=1)
            unstable = case_of([fx.module(dict(f=fx.block("%r = " + op, "%r"))) for op in
                                ("G_ABDU %x, %x", "G_SUB %x, %x")])
            for i, case in enumerate((unknown, unstable)):
                for text in case.texts:
                    cap.store(out, text.encode())
                fx.prove_local(case, out)
                case.write(out / "evidence" / f"extra-{i}", out)
            rejected = gmir("replay", "--evidence", out, "--strict")
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("incomplete index", rejected.stderr)
            # Build a complete index for this deliberately mixed run.
            run_index = json.loads((out / "run.json").read_text())
            for i, case in enumerate((unknown, unstable)):
                path = f"evidence/extra-{i}"
                from region_core.canon import digest
                manifest = json.loads((out / path / "manifest.json").read_text())
                row = case.report()
                run_index["manifests"].append(dict(path=path, sha256=digest(manifest),
                    input="fixture", function="f", occurrence=0, **{"pass": None},
                    **{k: row.get(k) for k in ("comparison", "direction", "status", "reason",
                                              "semanticKey", "basis", "conclusion")}))
            (out / "run.json").write_text(json.dumps(run_index))
            run = gmir("replay", "--evidence", out, "--strict")
            self.assertEqual(run.returncode, 0, run.stderr)
            checks = json.loads(run.stdout)["manifests"]
            self.assertEqual(sum(r["proved"] for r in checks), 2)
            self.assertEqual({s["status"] for r in checks for s in r["skipped"]}, {"UNKNOWN", "UNSUPPORTED"})

    def test_template_counts(self):
        for count, masks, unique in ((256, lambda k: 15, 1), (32, lambda k: 2*k + 1, 32)):
            case, row = fx.extract(chain(count, masks))
            nodes = case.files["proof-plan.json"]["nodes"]
            self.assertEqual(row["bindingChecks"], count)
            self.assertEqual(len({n["instanceKey"] for n in nodes if n["kind"] == "apply"}), count)
            self.assertEqual(sum(n["kind"] == "local" for n in nodes), unique)
