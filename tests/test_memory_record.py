"""docs/phase28/record.py finds each difference between the acceptance record and a run, and each citation without a passed test.

The run of this test is synthetic: it has exactly the numbers of the record. It starts no product command.
"""
import json
from pathlib import Path
import re
import sys
import tempfile
import unittest

if __package__:
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "docs/phase28"))
sys.path.insert(0, str(ROOT / "docs/phase26"))
import record  # noqa: E402
import report  # noqa: E402
import workloads  # noqa: E402

TEXT = (ROOT / "docs/phase28/acceptance.md").read_text()


def markdown(rows):
    return "\n".join("| " + " | ".join(r) + " |" for r in [rows[0], ["---"] * len(rows[0]), *rows[1:]]) + "\n\n"


def write(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)


class Run(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        history, changes = record.tables(record.section(TEXT, "Historical verdicts"))[:2]
        moved = [["Old", "New", "Functions", "Class"]]
        for text, count, _ in changes[1:]:
            old, new = (re.findall(r"`(\w+)`", x) for x in text.split(" to "))
            moved.append([old[0], new[0], count, ""])
        cls.corpus = markdown([["Metric", "Old", "New"], *([record.HISTORY[r[0]], *r[1:]] for r in history[1:])]) + markdown(moved)
        performance, additional = record.tables(record.section(TEXT, "Performance"))
        column = performance[0].index("CPU ratio")
        cls.perf = markdown([["Workload", *map(str, range(12))], *(
            [record.WORKLOADS[r[0]], *["1"] * 7, r[column], "1", "1", "{PROVED: 1}", "{PROVED: 1}"] for r in performance[1:]),
            *([r[0], *["1"] * 10, *r[-2:]] for r in additional[1:])])
        digest = re.search(r"\| Checker digest \| `(\w+)`", TEXT)[1]
        conditions = record.tables(record.section(TEXT, "Claims with a condition"))[0][1:]
        for column, folder in ((1, "corpus/x"), (2, "workloads/out/x/out")):
            total = next(int(n[1]) for r in conditions if len(n := re.findall(r"\d+", r[column])) == 2)
            rows = {f"f{k}": dict(status="PROVED", assumptions=[]) for k in range(total)}
            for r in conditions:
                names = re.findall(r"`([^`]+)`", r[0]) or ["memory-interference:no-other-agent", "memory-bytes:defined-or-poison"]
                for k in range(int(re.search(r"\d+", r[column])[0])):
                    rows[f"f{k}"]["assumptions"] += names
            if column == 2:
                names = iter(rows)
                for status, n in record.tables(record.section(TEXT, "Legalizer workloads"))[0][1:]:
                    for i in range(int(n)):
                        if status.strip("`") in record.CLAIMS:
                            rows[next(names)]["status"] = status.strip("`")
                        else:
                            rows[status + str(i)] = dict(status=status.strip("`"))
            write(cls.root / folder / "report.json", json.dumps(dict(functions=rows)))
            write(cls.root / folder / "manifest.json", json.dumps(dict(checkerDeps=digest)))

    def differences(self, text=TEXT, corpus=None, perf=None):
        return self.compared(text, corpus, perf)[0]

    def compared(self, text=TEXT, corpus=None, perf=None):
        return record.compare(text, self.root / "corpus", corpus or self.corpus, perf or self.perf, self.root / "workloads")

    def test_equal_numbers(self):
        self.assertEqual(self.compared(), ([], []))

    def test_each_number_of_the_record_counts(self):
        def next_number(m):
            return m[1] + str(int(m[2]) + 1)
        for name, pattern in (("Function-level `PROVED`", r"(\| Function-level `PROVED` \| \d+ \| )(\d+)"),
                              ("`UNSUPPORTED` to `PROVED`", r"(\| `UNSUPPORTED` to `PROVED` \| )(\d+)"),
                              ("memory-interference (corpus)", r"(\| No other agent changes the memory[^|]*\| )(\d+)"),
                              ("range of the CPU ratios", r"(between )(\d)")):
            with self.subTest(name):
                text, count = re.subn(pattern, next_number, TEXT, count=1)
                self.assertEqual(count, 1)
                self.assertTrue(any(x.startswith(name) for x in self.differences(text)), self.differences(text))
        text = re.sub(r"(\| Checker digest \| `)\w{4}", r"\g<1>0000", TEXT)
        self.assertTrue(any(x.startswith("checker digest") for x in self.differences(text)))

    def test_a_run_with_another_answer(self):
        more = self.corpus.rstrip("\n") + "\n| PROVED | UNKNOWN | 1 |  |\n\n"
        self.assertTrue(any("changes without a row" in x for x in self.differences(corpus=more)))
        for old, new in (("{PROVED: 1} | {PROVED: 1}", "{PROVED: 1} | {UNKNOWN: 1}"), ("| small |", "| other |")):
            self.assertTrue(self.differences(perf=self.perf.replace(old, new, 1)), new)
        slow = re.sub(r"(\| large \|(?: 1 \|){7} )[\d.]+", r"\g<1>1.90", self.perf)
        self.assertTrue(any(x.startswith("512 instructions") for x in self.differences(perf=slow)))

    def test_a_busy_host_gives_a_note(self):
        busy = re.sub(r"(\| large \|(?: 1 \|){7} )[\d.]+", r"\g<1>1.40", self.perf)
        bad, (note,) = self.compared(perf=busy)
        self.assertEqual((bad, note.partition(":")[0]), ([], "512 instructions"))


class Readers(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    @real_library_check
    def test_replay_must_carry_the_reported_theorem(self):
        row = dict(status="PROVED", function=dict(theorem="T"))
        path = self.root / "report.json"
        write(path, json.dumps(dict(functions=dict(f=row))))
        m = dict(evidence="0000-f", status="ACCEPTED", claim=dict(status="PROVED"), function=dict(status="PROVED", theorem="T"))
        log = self.root / "stdout"
        write(log, json.dumps(dict(status="ACCEPTED", manifests=[m])))
        self.assertFalse(list(record.check_claims([(path, log)])))
        m["function"]["theorem"] = "another"
        write(log, json.dumps(dict(status="ACCEPTED", manifests=[m])))
        self.assertTrue(list(record.check_claims([(path, log)])))

    def test_opaque_results_need_equal_inputs_and_both_identities(self):
        row = dict(function="f", path="evidence")
        write(self.root / "run.json", json.dumps(dict(manifests=[row])))
        for side in ("old", "new"):
            write(self.root / f"evidence/graph.{side}.json", json.dumps(dict(instrs=[dict(opKey=f"FP_REWRITE:f32:afn:?{side}/bb.0/1")])))
        a = dict(status="NO_GMIR_CHANGE")
        b = dict(status="UNSUPPORTED", reason="nondeterministic-value", basis="regions", function=dict(status="UNKNOWN"))
        self.assertFalse(report.opaque_afn(self.root, "f"))
        row["reason"] = "no precision contract at FP_REWRITE:f32:afn:?old/bb.0/1, FP_REWRITE:f32:afn:?new/bb.0/1"
        write(self.root / "run.json", json.dumps(dict(manifests=[row])))
        self.assertNotIn("investigate", report.classify(a, b, True, report.opaque_afn(self.root, "f")))
        self.assertIn("investigate", report.classify(a, b, False, True))
        self.assertIn("investigate", report.classify(dict(status="PROVED"), b, True, True))
        write(self.root / "evidence/graph.new.json", '{"instrs":[]}')
        self.assertIn("investigate", report.classify(a, b, True, report.opaque_afn(self.root, "f")))

    def test_saved_results_are_required_and_reasons_come_from_each_report(self):
        old, new = self.root / "old", self.root / "new"
        index = dict(files=dict(load=dict(parts=[dict(name="part", functions=["f", "g"])])))
        write(new / "index.json", json.dumps(index))
        with self.assertRaises(FileNotFoundError):
            list(workloads.changes(old, new))
        write(old / "index.json", json.dumps(index))
        path = "out/part/out/report.json"
        write(old / path, json.dumps(dict(functions={n: dict(status="REGIONS_REFUTED") for n in ("f", "g")})))
        with self.assertRaises(FileNotFoundError):
            list(workloads.changes(old, new))
        write(new / path, json.dumps(dict(functions={
            "f": dict(status="UNSUPPORTED", reason="nondeterministic-value", function=dict(reason="unmodeled-memory-width")),
            "g": dict(status="UNKNOWN", reason="verifier-timeout")})))
        self.assertEqual([(x["case"], x["reason"], x["functionReason"]) for x in workloads.changes(old, new)],
                         [("f", "nondeterministic-value", "unmodeled-memory-width"), ("g", "verifier-timeout", None)])

    def test_a_packed_store_must_lose_an_observed_defined_byte(self):
        lanes = [dict(loc=x) for x in "abcd"]
        addr = dict(loc="p")
        vector = dict(opKey="G_STORE vector", reads=[*lanes, addr])
        word = dict(opKey="G_STORE word", reads=[{"def": "pack#0"}, addr])
        pack = dict(id="pack", opKey="G_OR", reads=lanes)
        write(self.root / "graph.old.json", json.dumps(dict(instrs=[vector])))
        write(self.root / "graph.new.json", json.dumps(dict(instrs=[pack, word])))
        claim = dict(theorem="T", inputs=dict(a=0, p=16), ends=dict(old="returns", new="returns"))
        proof = dict(claim, ends=dict.fromkeys(("old", "new"), dict(kind="returns")), memory=dict(probes=[[0, 16]]))
        write(self.root / "refutation.json", json.dumps(proof))
        self.assertTrue(workloads.packed_difference(self.root, claim, claim))
        self.assertFalse(workloads.packed_difference(self.root, claim, dict(claim, inputs={})))
        write(self.root / "refutation.json", json.dumps(dict(proof, memory=dict(probes=[[0, 17]]))))
        self.assertFalse(workloads.packed_difference(self.root, claim, claim))
        write(self.root / "refutation.json", json.dumps(proof))
        pack["reads"] = lanes[:1]
        write(self.root / "graph.new.json", json.dumps(dict(instrs=[pack, word])))
        self.assertFalse(workloads.packed_difference(self.root, claim, claim))


class Ledger(unittest.TestCase):
    PASSED = "test_a (test_x.X.test_a) ... ok\ntest_b (test_x.X.test_b)\nA text. ... note\nok\n\nRan 2 tests in 1.000s\n\nOK\n"

    def faults(self, log, *evidence, name="g12-test_x-0", status="PASS"):
        with tempfile.TemporaryDirectory() as tmp:
            write(Path(tmp) / "main" / f"{name}.log", log)
            memory = dict(acceptance=dict(X=dict(subcases=[dict(id="X.1", status=status, evidence=[*evidence])])))
            return record.ledger(memory, Path(tmp))

    def test_a_passed_test(self):
        self.assertEqual(self.faults(self.PASSED, "tests/test_x.py:X.test_a", "tests/test_x.py:X.test_b"), ([], 2))
        self.assertEqual(self.faults(self.PASSED, "tests/test_x.py:X", "tests/test_x.py", "GMIR/Pointer.lean:x"), ([], 2))
        self.assertEqual(self.faults("", "tests/X.lean", name="g12-lean-X"), ([], 0))

    def test_no_evidence(self):
        skipped = self.PASSED.replace("test_a) ... ok", "test_a) ... skipped 'no llc'").replace("\nOK\n", "\nOK (skipped=1)\n")
        failed = self.PASSED.replace("\nOK\n", "\nFAILED (failures=1)\n")
        for log, cited in ((skipped, "tests/test_x.py:X.test_a"), (failed, "tests/test_x.py:X.test_a"), (failed, "tests/test_x.py:X"),
                           (self.PASSED, "tests/test_x.py:X.test_c"), (self.PASSED, "tests/test_x.py:Y"), ("", "tests/test_x.py"),
                           (self.PASSED, "tests/X.lean")):
            with self.subTest(cited, log=log[-20:]):
                self.assertEqual(len(self.faults(log, cited)[0]), 1)
        self.assertEqual(len(self.faults(self.PASSED, "tests/test_x.py:X.test_a", status="NOT RUN")[0]), 1)

    def test_one_failed_log_of_a_class(self):
        """The parts of a class have several logs. One passed test is not sufficient if another part failed."""
        other = "test_c (test_x.X.test_c) ... {}\n\nRan 1 test in 1.000s\n\n{}\n"
        for end, summary, count in (("ok", "OK", 0), ("skipped 'no llc'", "OK (skipped=1)", 0), ("FAIL", "FAILED (failures=1)", 1),
                                    ("ok", "FAILED (errors=1)", 1)):
            for cited in ("tests/test_x.py:X", "tests/test_x.py"):
                with self.subTest(cited, end=end, summary=summary), tempfile.TemporaryDirectory() as tmp:
                    for k, log in enumerate((self.PASSED, other.format(end, summary))):
                        write(Path(tmp) / "main" / f"g12-test_x-{k}.log", log)
                    memory = dict(acceptance=dict(X=dict(subcases=[dict(id="X.1", status="PASS", evidence=[cited])])))
                    self.assertEqual(len(record.ledger(memory, Path(tmp))[0]), count)

    def test_a_subcase_without_evidence(self):
        self.assertEqual(len(self.faults(self.PASSED)[0]), 1)


if __name__ == "__main__":
    unittest.main()
