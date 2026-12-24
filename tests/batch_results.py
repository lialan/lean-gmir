"""The results of the named tests of an acceptance batch, from the logs of a gate (F27-069).

`batch_a.py`, `batch_b.py`, `batch_c.py` and `batch_d.py` decide the cases of a batch from the output of the product. An acceptance
ID can also name theorems, which Lean checks, and tests, for example of a refusal. Other jobs run these. `state` reads what those jobs said:

    PASS     each named test ran and passed, and Lean accepted each file with a named theorem
    FAIL     one of them failed or skipped itself
    NOT RUN  the logs have no result for one of them

A log has the output of `unittest -v`, or the output of Lean for one file. Its name has the job of tests/matrix.py.
"""
from pathlib import Path
import re
import unittest

RESULT = re.compile(r"^\w+ \(([\w.]+)\)(?:\n(?!\w+ \().*)?? \.\.\. (.*)$", re.M)
LAST = re.compile(r"^(FAIL|ERROR|FAILED|error:|.*: error[:(])|^Traceback", re.M)


class Results:
    def __init__(self, folders):
        self.tests, self.lean = {}, {}
        for path in (p for folder in folders for p in sorted(Path(folder).rglob("*.log"))):
            text = path.read_text(errors="replace")
            if m := re.search(r"-lean-(?:integration-)?(\w+)$", path.stem):
                if text.strip():
                    self.lean[m[1]] = not LAST.search(text)
                continue
            # A line of the test itself can stand between its name and `ok`, so the end of the log decides about the others.
            summaries = re.findall(r"^Ran \d+ tests? in .*\n\n((?:OK|FAILED)\b.*)$", text, re.M)
            if not summaries:
                continue
            for m in RESULT.finditer(text):
                if m[2] == "ok" or m[2].startswith(("skipped", "FAIL", "ERROR", "unexpected success", "expected failure")):
                    self.tests[m[1]] = m[2] == "ok"
            if summaries[-1] == "OK":
                for name in re.findall(r"^\w+ \(([\w.]+)\)", text, re.M):
                    self.tests.setdefault(name, True)

    def files(self, names):
        """The states of Lean files. test_readings.Lean runs the files that the matrix leaves out."""
        import matrix
        for name in names:
            found = self.lean.get(name)
            if found is None and name in matrix.AUDITED:
                found = self.tests.get("test_readings.Lean.test_the_theorems")
            yield "NOT RUN" if found is None else "PASS" if found else "FAIL"

    def named(self, names):
        """The states of tests, classes and modules. Each test of a class must have a result."""
        for name in names:
            for test in cases(unittest.defaultTestLoader.loadTestsFromName(name)):
                found = self.tests.get(test.id())
                yield "NOT RUN" if found is None else "PASS" if found else "FAIL"

    def state(self, tests, files):
        states = {*self.named(tests), *self.files(files)}
        return next((s for s in ("FAIL", "NOT RUN") if s in states), "PASS")


def cases(suite):
    for x in suite:
        if isinstance(x, unittest.TestSuite):
            yield from cases(x)
        else:
            yield x


def fill(doc, folders, field, files):
    """Set the state of each row of the ledger. `field` has its tests, and `files` the Lean files with its theorems."""
    found = Results(folders)
    for row in doc["ledger"].values():
        row["state"] = found.state(row[field], files if row["theorems"] else ())
    return doc


def faults(saved, now, folders):
    """The differences between a record and this run. The state of a row counts only if the logs of the tests are given."""
    wrong = []
    for part in ("ledger", "cases"):
        for name in sorted(saved[part].keys() | now.get(part, {}).keys()):
            rows = [dict(x.get(part, {}).get(name) or {}) for x in (saved, now)]
            state = [x.pop("state", None) for x in rows]
            if rows[0] != rows[1] or folders and state[0] != state[1]:
                wrong.append(f"{name}: the record has {saved[part].get(name)}, this run has {now.get(part, {}).get(name)}")
    return wrong
