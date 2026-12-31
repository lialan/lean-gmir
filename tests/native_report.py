"""The evidence of the C++ driver (NativeEvidence/v1), for the tests that check a table of functions.

`gmir diff --output DIR` writes DIR/report.json with one row for each changed function, and binding-N.json and claim-N.lean for
the row with the index N. `gmir replay --strict --evidence DIR` makes all rows again from the captured MIR and compares each file
byte by byte. Thus an accepted replay has the rows of report.json, and `manifests` gives them.

The case tables are older than this driver. Many pairs in them have no verdict here: docs/supported.md says what UNSUPPORTED and
UNKNOWN mean. native_gaps.json lists each such pair with its status and reason. `Gaps` fails if a pair is not in the list, if a
listed pair has a verdict now, or if a reason is different. A wrong verdict is never a gap.

NOW_DECIDED has the pairs that the case tables call unsupported and that this driver decides. A reviewer read each of them.
"""
import json
from pathlib import Path
import re
import unittest

DECIDED = ("PROVED", "LICENSED", "REFUTED")
UNCHANGED = "NO_GMIR_CHANGE"
NOW_DECIDED = dict(
    neg_s16="PROVED",                   # G_FNEG inverts one bit in each 16-bit format, so two of them are the identity.
    trip_to_empty_branch="PROVED",      # The conversions of `trip`, on one edge. The other edge has the value itself.
    remainder="PROVED")                 # The same G_FREM with the same operands after two G_FNEG.
LISTED = json.loads((Path(__file__).resolve().parent / "native_gaps.json").read_text())
# The driver counts the registers of the entry block from this number.
ENTRY = 1 << 20


def retired(what):
    """The decorator for a test of something that only the Python driver had. A helper with it skips each test that calls it."""
    return unittest.skip(f"retired Python driver: dd15add6 removed {what}")


# The documents of one function in the evidence of the Python driver. NativeEvidence/v1 has no such files: it has the statement
# and the proof as one Lean file. test_native.py test_strict_evidence has the changed files of the native evidence.
DOCUMENTS = "the evidence directory of each function (proof-plan, composition, instances, graph, refutation and function .json)"


def completed(run):
    """The report of a `gmir diff` that ended with an answer. Without --strict-ci the exit code is 4 for a counterexample, else 0."""
    if run.returncode not in (0, 4):
        raise AssertionError(run.stdout + run.stderr)
    report = json.loads(run.stdout)
    if (run.returncode == 4) != bool(report["summary"]["refuted"]):
        raise AssertionError(f"exit code {run.returncode} with the summary {report['summary']}")
    return report


def load(out):
    report = json.loads((Path(out) / "report.json").read_bytes())
    assert report["format"] == "NativeEvidence/v1", report["format"]
    return report


def number(x):
    """A witness value. A wide integer is a string, and null is poison."""
    return None if x in (None, "poison") else int(x)


def pairs(x):
    """Lean writes the tuple (a, b, c) as [a, [b, c]]."""
    return [x[0], *pairs(x[1])] if isinstance(x, list) and len(x) == 2 and isinstance(x[1], list) else list(x)


def registers(binding, given):
    """The entry registers of a counterexample, with the names of the MIR text. A lane has the name $reg[lane:count x type]."""
    # A control binding reads the first two registers of one bank and no other register.
    names = [n for n, *_ in binding["entry"]] if "entry" in binding else [f"{binding['registerBank']}{k}" for k in range(len(given))]
    if given and isinstance(given[0], list):
        # A machine state: [width, [location, value]]. An absent register is poison.
        given = {at - ENTRY: value for _, (at, value) in given}
        assert set(given) <= set(range(len(names))), (names, given)
    else:
        assert len(given) == len(names), (names, given)
        given = dict(enumerate(given))
    return {"$" + re.sub(r"^\w+", lambda m: m[0].lower(), names[k]): number(x) for k, x in given.items() if number(x) is not None}


def differences(after):
    """The addresses [space, address] of the bytes that differ. `after` has each byte that a side can write, after the function in
    both programs: [[space, address], [old, new]]. A poison byte of the old program permits each byte of the new one."""
    return [[space, number(at)] for (space, at), (old, new) in after if old is not None and old != new]


def counterexample(out, row):
    """The entry state of a refuted row: `inputs`, and `memory` for a statement about memory."""
    binding = json.loads((Path(out) / f"binding-{row['index']}.json").read_bytes())
    given, observed = row["witness"]
    found = {}
    if row.get("composition") == "sequential-memory" and "separateReads" not in binding:
        # A function that only stores. The counterexample needs only the bytes of the results. They are writable, and zero is one
        # of their possible values.
        found["memory"] = dict(ranges=[[space, at, 1, 2] for (space, at), _ in observed], cells=[], probes=differences(observed))
    if binding["kind"] == "Memory" and given and isinstance(given[0], list) and all(isinstance(x, list) for x in given[0]):
        # The registers, the rows of the permission map [space, first, size, level] and the bytes [space, address, value].
        given, (ranges, cells) = given
        after = []
        if cells and isinstance(cells[0], list) and (not cells[0] or isinstance(cells[0][0], list)):
            cells, after = cells
        found["memory"] = dict(ranges=[pairs(x) for x in ranges], cells=[pairs(x) for x in cells], probes=differences(after))
    elif given and isinstance(given[0], list) and (not given[0] or isinstance(given[0][0], list)):
        given, found["choices"] = given
    return dict(found, inputs=registers(binding, given))


def verdict(out, row):
    """What the kernel checked about the complete function, or None."""
    if row["status"] not in DECIDED or row["scope"] != "Function":
        return None
    claim = (Path(out) / row["claim"]).read_text()
    allowed, = set(re.findall(r"unless \[(.*?)\]\.contains ax", claim))
    statement = re.search(rf"^theorem {row['theorem']}\b(.*?):=", claim, re.M | re.S)
    assert statement and "collectAxioms" in claim, row["claim"]
    found = dict(status=row["status"], theorem=" ".join(statement[1].split()).removeprefix(": "), axioms=sorted(x.strip().lstrip("`") for x in allowed.split(",")))
    if "ends" in row:
        found["ends"] = row["ends"]
    if row["status"] == "LICENSED":
        found["licence"] = row["licence"]
    if row["status"] == "REFUTED":
        found |= counterexample(out, row)
    return found


def functions(out):
    """name -> the row of the report. `function` has the verdict about the complete function."""
    rows = {}
    for run in load(out)["runs"]:
        new = {n: dict(row, function=verdict(out, row)) for n, row in run["functions"].items()}
        new |= {n: dict(status=UNCHANGED, function=None) for n in run["unchangedFunctions"]}
        assert not rows.keys() & new.keys(), "one name in two runs"
        rows |= new
    return rows


def manifests(out, answer):
    """The answer of strict replay for each function. See the text of the module: the replay compares the rows itself."""
    assert (answer["status"], answer["summary"]) == ("ACCEPTED", load(out)["summary"]), answer
    return [dict(name=n, status="ACCEPTED", claim={k: v for k, v in row.items() if k != "function"}, function=row["function"],
                 reason=row.get("reason")) for n, row in functions(out).items()]


def gaps(name):
    """function -> (status, reason) of a list in native_gaps.json."""
    return {n: (status, reason) for status, reasons in LISTED.get(name, {}).items()
            for reason, names in reasons.items() for n in names.split()}


def listing(found):
    """The text of a list in native_gaps.json."""
    out = {}
    for n, (status, reason) in sorted(found.items()):
        out.setdefault(status, {}).setdefault(reason, []).append(n)
    return {s: {r: " ".join(names) for r, names in sorted(out[s].items())} for s in sorted(out)}


class Gaps:
    """A mixin for a class with `rows`. setUpClass calls `without_gaps` one time."""
    @classmethod
    def without_gaps(cls, expected):
        """Record the pairs that must have a verdict and have none. Return their names."""
        cls.gaps = {n: (cls.rows[n]["status"], cls.rows[n].get("reason")) for n, want in expected.items()
                    if want in DECIDED and n in cls.rows and cls.rows[n]["status"] not in (*DECIDED, UNCHANGED)}
        return set(cls.gaps)

    def function(self, name):
        """The verdict about the function. A test about a listed gap ends here."""
        if name in self.gaps:
            self.skipTest(f"{name} has no verdict, see native_gaps.json: {self.gaps[name]}")
        return self.rows[name]["function"]

    def inputs(self, name):
        """The registers of the counterexample."""
        return self.function(name)["inputs"]

    def unsupported(self, name, row):
        """The driver names the first limit that it finds (docs/supported.md), so the text is not the one of the case table."""
        self.assertIn(row["status"], ("UNSUPPORTED", "UNKNOWN"), (name, row))
        self.assertTrue(row["reason"], name)
        self.assertIsNone(row["function"], name)

    def known(self, *names):
        """The names without a listed gap. If all of them are gaps, the test ends here."""
        found = [n for n in names if n not in self.gaps]
        if names and not found:
            self.function(names[0])
        return found

    def test_each_pair_without_a_verdict_is_listed(self):
        name = f"{type(self).__module__.removeprefix('tests.')}.{type(self).__qualname__}"
        if self.gaps != gaps(name):
            self.fail(f"native_gaps.json must have\n{json.dumps({name: listing(self.gaps)}, indent=1)}")
