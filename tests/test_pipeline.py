"""The commands at their boundaries: the arguments, the scope, the directions and the evidence of `diff`, `offline` and `verify`."""
import json
from pathlib import Path
import tempfile
import unittest

import native_report
import region_fixtures as fx
from test_region_report import replay
from test_regions import gmir
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

ROOT = Path(__file__).resolve().parents[1]
# A direction without a verdict. The driver names a time limit with its own word.
OPEN = ("UNKNOWN", "TIMEOUT")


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
    def test_missing_arguments(self):
        # No request was made, so there is no report and no scope.
        rewrite, files = "expected a rewrite or certificate", "one local pass input or two MIR files"
        for args, reason in ((("verify", "--strict-ci"), rewrite), (("verify",), "expected a command and arguments"), (("prove", "--strict-ci"), rewrite),
                             (("diff", "--strict-ci"), files)):
            result = gmir(*args)
            self.assertEqual((result.returncode, result.stdout), (2, ""), args)
            self.assertIn(reason, result.stderr)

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
            self.assertEqual((total["verdict"], total["attempted"], total["proven"]), ("EMPTY", 0, 0))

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
            self.assertEqual((row["forward"]["status"], row["forward"]["replay"]), ("PROVED", "ACCEPTED"))
            self.assertIn(row["reverse"]["status"], OPEN)
            self.assertEqual(row["status"], row["reverse"]["status"])
            self.assertTrue(row["reverse"]["reason"])
            self.assertNotIn("replay", row["reverse"])
        self.assertEqual([simple[k]["status"] for k in ("forward", "reverse")], ["PROVED", "PROVED"])
        # Without the facts, a divisor of 2^32 becomes 0 on the narrow side, so the new side has undefined behavior.
        self.assertEqual([bad[k]["status"] for k in ("forward", "reverse")], ["REFUTED", "REFUTED"])
        self.assertEqual([bad[k]["replay"] for k in ("forward", "reverse")], ["ACCEPTED", "ACCEPTED"])
        self.assertEqual(bad["forward"]["ends"], {"old": "returns", "new": "undefined"})
        code, again, error = replay(out)
        self.assertEqual(code, 0, error)
        self.assertEqual((again["status"], again["summary"]), ("ACCEPTED", answer["summary"]))
        self.assertEqual(again["summary"]["verdict"], "REFUTED")

    def test_guarded_division_alone(self):
        for name in ("narrow-sdivrem", "narrow-udivrem"):
            path = ROOT / "examples" / (name + ".mir")
            row = self.run_ok("prove", path, "--equiv")
            self.assertEqual(row["forward"]["status"], "PROVED")
            self.assertIn(row["reverse"]["status"], OPEN)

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
        native_report.completed(gmir("diff", *files, "--output", both))
        native_report.completed(gmir("diff", *files, "--forward", "--output", one))
        native_report.completed(gmir("offline", fx.offline(self.root / "capture", dict(base=texts)), "--output", saved))
        rows = native_report.functions(both)
        self.assertEqual({k: r["status"] for k, r in rows.items()},
                         {"status": "PROVED", "wrong": "REFUTED", "same": "NO_GMIR_CHANGE"})

        table = native_report.claims(both)
        self.assertEqual(set(table), {(n, d) for n in ("status", "wrong") for d in ("new_refines_old", "old_refines_new")})
        fields = ("semanticKey", "status", "digest", "direction", "binding")
        for name in ("status", "wrong"):
            forward = table[name, "new_refines_old"]
            for path in (one, saved):
                other = native_report.claims(path)[name, "new_refines_old"]
                self.assertEqual([forward[f] for f in fields], [other[f] for f in fields], (name, path))
            self.assertNotEqual(forward["digest"], table[name, "old_refines_new"]["digest"])
        native_report.accepted(both, replay(both))

        # A proof cannot change its direction, and no decided or changed function can be hidden.
        def hidden(run):
            del run["functions"]["wrong"]
            run["unchangedFunctions"].append("wrong")

        def dropped(run):
            run["unchangedFunctions"].remove("same")
        changes = {
            "direction": lambda run: run["functions"]["status"].update(direction="old_refines_new"),
            "hidden": hidden, "dropped": dropped,
            "undecided": lambda run: run["functions"]["wrong"].update(status="UNKNOWN"),
            "proved": lambda run: run["functions"]["wrong"].update(status="PROVED", basis="two-function-theorems")}
        for name, change in changes.items():
            with self.subTest(name):
                copy = native_report.forged(both, self.root / name, "report.json", lambda d: change(d["runs"][0]))
                native_report.rejected(gmir("replay", "--strict", "--evidence", copy))

    @real_library_check
    def test_untrusted_capture_cannot_decide(self):
        """A patch of the compiler or of the capture can change what the snapshots say. The command gives no report."""
        path = "llvm/lib/CodeGen/MIRPrinter.cpp"
        patch = f"--- a/{path}\n+++ b/{path}\n@@ -1 +1 @@\n-a\n+b\n"
        for name, options, reason in (("patch", dict(patch=patch), "patched capture"),
                                      ("trust", dict(untrusted=[path]), "untrusted offline schema or pin")):
            with self.subTest(name):
                source = fx.offline(self.root / name, dict(base=fx.saved("chain-n10")), **options)
                out = self.root / (name + "-out")
                run = gmir("offline", source, "--output", out)
                self.assertEqual((run.returncode, run.stdout), (2, ""), run.stderr)
                self.assertIn(reason, run.stderr)
                self.assertFalse((out / "report.json").exists())


if __name__ == "__main__":
    unittest.main()
