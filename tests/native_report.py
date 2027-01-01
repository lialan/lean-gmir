"""The evidence of the C++ driver (NativeEvidence/v1), for the tests that check a table of functions.

`gmir diff --output DIR` writes DIR/report.json with one row for each changed function, and binding-N.json and claim-N.lean for
the row with the index N. `gmir replay --strict --evidence DIR` makes all rows again from the captured MIR and compares each file
byte by byte. Thus an accepted replay has the rows of report.json, and `manifests` gives them.

The functions of this module read and compare. They do not decide a verdict, and they do not calculate a result of an opcode.

The case tables are older than this driver. Many pairs in them have no verdict here: docs/supported.md says what UNSUPPORTED and
UNKNOWN mean. native_gaps.json lists each such pair with its status and reason. `Gaps` fails if a pair is not in the list, if a
listed pair has a verdict now, or if a reason is different. A wrong verdict is never a gap.

NOW_DECIDED has the pairs that the case tables call unsupported and that this driver decides. A reviewer read each of them.
"""
import json
from pathlib import Path
import re
import shutil
from typing import NamedTuple

DECIDED = ("PROVED", "LICENSED", "REFUTED")
UNCHANGED = "NO_GMIR_CHANGE"
# A claim without an answer. A time limit depends on the computer.
OPEN = ("UNSUPPORTED", "UNKNOWN", "TIMEOUT")
NOW_DECIDED = dict(
    neg_s16="PROVED",                   # G_FNEG inverts one bit in each 16-bit format, so two of them are the identity.
    trip_to_empty_branch="PROVED",      # The conversions of `trip`, on one edge. The other edge has the value itself.
    remainder="PROVED",                 # The same G_FREM with the same operands after two G_FNEG (6f0b880b).
    double_remainder="PROVED",          # The same, with the same value in both operands (6f0b880b).
    abs_by_register="PROVED",           # A mask of the complete register clears the two sign bits (910259f7).
    # A floating-point operation of AMDGPU on s16 has the format IEEE half (LLVM getFltSemanticForLLT).
    trip_s16="PROVED", constant_half_s16="PROVED", history_s16="PROVED", type_s16="PROVED", unused_s16="PROVED",
    # The sum of a value and itself is another value. One of the results of the minimum of a value and itself is this value.
    untyped_add="REFUTED", untyped_fma="REFUTED", untyped_fmad="REFUTED", untyped_fminnum="PROVED", untyped_fmaximumnum="PROVED",
    # The new side inverts each bit of the source.
    gap_untyped_trip="REFUTED",
    # The canonical form of a canonical value is this value (tests/test_dfp.py).
    no_format="PROVED",
    # G_ADD on <2 x f16> is legal MIR, and it adds the bits of each lane as integers. The new side inverts the bits.
    gap_integer_add="REFUTED")
# The pairs that are open by time. Each is correct, and the product gives no verdict within its limits. The load of the host decides which
# of the two rows of NO_VERDICT_IN_TIME the report has, so these pairs are not in native_gaps.json. Add a pair here only by its name, with
# its entry in product-weaker.md and the time of a run that checks only this pair.
BY_TIME = {
    # W76: the search for a counterexample uses the time. UNKNOWN after 69 s alone. TIMEOUT in CI run 53184527172.
    "test_divisions.Production": ("udiv_safe_divisor",),
    # W52: three proof steps fail, and each one uses the time. UNKNOWN after 117 s alone. TIMEOUT in the same CI run.
    "test_integer_flows.Wide": ("pieces_64",)}
NO_VERDICT_IN_TIME = (("UNKNOWN", "kernel did not discharge the complete claim"),
                      ("TIMEOUT", "time limit of a Lean process: increase it with --lean-seconds"))
LISTED = json.loads((Path(__file__).resolve().parent / "native_gaps.json").read_text())
# The text of the theorem of each verdict about a function. A proof is about each entry state, or about each one that the entry
# contract permits. A counterexample is an entry state that the contract permits, and that can keep the facts of the results.
# With --total a claim is about the entry states with a value in each input that the program needs.
ON = r"(?: \((?:GMIR\.EntryContract\.Holds [^()]*|fun _ => True"\
     r"|fun z => GMIR\.EntryContract\.Holds ⟨reads⟩ z ∧ beforeP\.Keeps resultFacts z)\))"
# The entry condition of a generated rewrite.
GUARD = r" rewrite\.guard\.Entry"
TOTAL = r"beforeP\.Total afterP \(DefinedOn admissibleInputs\)"
# A wave with one selected lane.
WAVE = r"AMDGPU\.WaveRead\.Refines \d+ selector beforeP(\.machine(?:\.nondet)?) afterP{} Program\.init Program\.init ObsRefines"
# A volatile read before the other instructions.
READ = r"beforeRead\.RefinesWithOn afterRead \(GMIR\.EntryContract\.Holds entryContract\) \(beforeP\.RefinesOn afterP\)"
# A function with operations that the claim keeps as names has the statement of GMIR.Opaque.
OPAQUE = r"GMIR\.Opaque\.Refines \(GMIR\.Opaque\.code beforeCode beforeOps\) \(GMIR\.Opaque\.code afterCode afterOps\)"
# A counterexample with the object of a pointer. The second part has the conditions of its state.
OBJECT = r"\(¬beforeP\.RefinesOn contract afterP fun z => \(GMIR\.EntryContract\.Holds entryContract\) z ∧ object\.Legal z\) ∧ "\
         r"MemoryProgram\.objectState contract object afterKept (?:true|false) beforeP afterP witness = true"
STATEMENTS = dict(
    PROVED=rf"{TOTAL}|beforeP\.Refines(?: contract)? afterP|beforeP\.RefinesOn(?: contract)? afterP(?:{ON}|{GUARD})|{OPAQUE}"
           rf"|{WAVE.format(chr(92) + '1')}|beforeRead\.Refines afterRead beforeP afterP"
           r"|beforeRead\.RefinesWith afterRead \(beforeP\.RefinesOn afterP\)"
           # Each execution has operands in the range of each operation that LLVM defines on a range only.
           r"|beforeP\.RefinesInRange afterP",
    # The new program refines a program that the named flags make from the old one.
    LICENSED=r"GMIR\.Permit\.(?:Licensed \[([.\w,]+)\] \(fun _ => True\)|FlowLicensed \[([.\w,]+)\] contract) beforeP afterP",
    REFUTED=rf"¬{TOTAL}|¬beforeP\.Refines(?: contract)? afterP|¬beforeP\.RefinesOn(?: contract)? afterP(?:{ON}|{GUARD})"
            rf"|beforeP\.Refuted afterP|beforeP\.RefutedOn afterP{ON}|beforeP\.RefutedIdleOn contract afterP{ON}"
            rf"|¬{WAVE.format(chr(92) + '1')}|¬{READ}"
            rf"|beforeP\.RefutedInRangeOn afterP{ON} zbad|{OBJECT}"
            r"|beforeP\.TotalRefutedInRange afterP \(DefinedOn admissibleInputs\) zbad")
# The driver counts the registers of the entry block from this number.
ENTRY = 1 << 20
# The two registers with the bounds of an object have this number and the next one. They are not registers of the function.
OBJECT_BOUNDS = 1 << 21


def completed(run):
    """The report of a `gmir diff` that ended with an answer. Without --strict-ci the exit code is 4 for a counterexample, else 0."""
    if run.returncode not in (0, 4):
        raise AssertionError(run.stdout + run.stderr)
    report = json.loads(run.stdout)
    if (run.returncode == 4) != bool(report["summary"]["refuted"]):
        raise AssertionError(f"exit code {run.returncode} with the summary {report['summary']}")
    return report


def load(out, form="NativeEvidence/v1"):
    report = json.loads((Path(out) / "report.json").read_bytes())
    assert report["format"] == form, report["format"]
    return report


def batch(out):
    """The runs of a `gmir pass` with more than one run of a pass. Each run has its own evidence in the folder `directory`."""
    return load(out, "NativeBatch/v1")["runs"]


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
        given = {at - ENTRY: value for _, (at, value) in given if "object" not in binding or at < OBJECT_BOUNDS}
        assert set(given) <= set(range(len(names))), (names, given)
    else:
        assert len(given) == len(names), (names, given)
        given = dict(enumerate(given))
    return {"$" + re.sub(r"^\w+", lambda m: m[0].lower(), names[k]): number(x) for k, x in given.items() if number(x) is not None}


def differences(after):
    """The addresses [space, address] of the bytes that differ. `after` has each byte that a side can write, after the function in
    both programs: [[space, address], [old, new]]. A poison byte of the old program permits each byte of the new one."""
    return [[space, number(at)] for (space, at), (old, new) in after if old is not None and old != new]


def binding(out, row):
    """The statement of a row before the text of Lean: the entry registers, the programs and the regions."""
    return json.loads((Path(out) / f"binding-{row['index']}.json").read_bytes())


def claim(out, row):
    """The Lean file that the kernel checked for a claim of a function or of a region."""
    return (Path(out) / row["claim"]).read_text()


def terms(text):
    """The Lean tuple (a, (b, c), d) as ["a", ["b", "c"], "d"]. Another term stays one text."""
    text, depth, parts = text.strip(), 0, [""]
    for k, c in enumerate(text):
        depth += (c in "([") - (c in ")]")
        if c == "," and depth == 1:
            parts.append("")
        else:
            parts[-1] += c
        if not depth and k + 1 < len(text):
            return text         # The first parenthesis does not enclose the complete term.
    if not text.startswith("("):
        return text
    parts[0], parts[-1] = parts[0][1:], parts[-1][:-1]
    return terms(parts[0]) if len(parts) == 1 else [terms(x) for x in parts]


def named(term, value):
    """The value of each term. Lean writes the tuple (a, b, c) as [a, [b, c]]."""
    if isinstance(term, str):
        return {term: value}
    first, *rest = term
    if not rest:
        return named(first, value)
    return named(first, value[0]) | named(rest, value[1])


def printed(text):
    """The term of the witness that a claim prints."""
    start, = (m.end() for m in re.finditer(r"GMIR\.witnessJson ", text))
    depth = 0
    for end in range(start, len(text)):
        depth += (text[end] in "([") - (text[end] in ")]")
        if depth < 0:
            return terms(text[start:end])
    raise AssertionError("no end of the printed witness")


REGISTERS = ("witness.regs", "regs", "inputs", "nativeWitnessInputs", "laneInputs")


def counterexample(out, row):
    """The entry state of a refuted row: `inputs`, `memory` for a statement about memory, and `choices` of the new program.

    The claim prints the witness as one tuple of terms. The names of the terms say what each value is.
    """
    found, parts = {}, named(printed(claim(out, row)), row["witness"])
    given = next((parts[x] for x in REGISTERS if x in parts), None)
    if given is not None:
        found["inputs"] = registers(binding(out, row), given)
    observed = parts.get("finalBytes", [])
    if "witness.rows" in parts:
        # The rows of the permission map [space, first, size, level] and the bytes [space, address, value].
        found["memory"] = dict(ranges=[pairs(x) for x in parts["witness.rows"]], cells=[pairs(x) for x in parts["witness.cells"]],
                               probes=differences(observed))
    elif "finalBytes" in parts:
        # A function that only stores. The claim prints the bytes after the function and not the ones of the entry state, so the entry
        # value of a byte is not known here. A reader that takes zero can miss a difference in a byte that one side does not write.
        found["memory"] = dict(ranges=[[space, at, 1, 2] for (space, at), _ in observed], cells=[], probes=differences(observed))
    for name in ("witness.coins", "coins", "picks"):
        if name in parts:
            found["choices"] = parts[name]
    return found


def directions(row):
    """The direction of each claim of a row, with the claim. A row of `gmir diff` without --forward has two claims. Its own status,
    basis and conclusion are about both of them, so the first claim has only its status here."""
    if "forwardStatus" not in row:
        return {row["direction"]: row}
    first = {k: v for k, v in row.items() if k not in ("basis", "conclusion", "reverse")}
    return dict(new_refines_old=dict(first, status=row["forwardStatus"], direction="new_refines_old"),
                old_refines_new=dict(row["reverse"], index=row["index"]))


def verdict(out, row):
    """What the kernel checked about the complete function, or None. `row` has one direction."""
    if row["status"] not in DECIDED or row.get("scope") != "Function":
        return None
    text = claim(out, row)
    allowed, = set(re.findall(r"unless \[(.*?)\]\.contains ax", text))
    statement = re.search(rf"^theorem {row['theorem']}\b(.*?):=", text, re.M | re.S)
    assert statement and "collectAxioms" in text, row["claim"]
    found = dict(status=row["status"], theorem=" ".join(statement[1].split()).removeprefix(": "), axioms=sorted(x.strip().lstrip("`") for x in allowed.split(",")))
    if "ends" in row:
        found["ends"] = row["ends"]
    if row["status"] == "LICENSED":
        found["licence"] = row["licence"]
    if row["status"] == "REFUTED":
        found |= counterexample(out, row)
    return found


def stated(function):
    """The verdict about a function and its theorem agree: the theorem has the text of a proof or the text of a counterexample, and
    the theorem of a LICENSED claim names the flags of the report. In the theorem, `nsz` is a condition of `reassoc`."""
    found = re.fullmatch(STATEMENTS[function["status"]], function["theorem"])
    if found is None or function["status"] != "LICENSED":
        return found is not None
    return [x.lstrip(".") for x in (found[1] or found[2]).split(",")] == [x for x in function["licence"]["flags"] if x != "nsz"]


def decided(out, row):
    """The row with `function`, the verdict about the complete function. The claim `reverse` of the row has its own `function`.
    A row without a claim about the function has no scope and no basis."""
    first, *other = (dict(x, function=verdict(out, x)) for x in directions(row).values())
    return dict(dict(scope=None, basis=None) | row, function=first["function"], **{"reverse": x for x in other})


def functions(out):
    """name -> the row of the report, with `function` as `decided` gives it."""
    rows = {}
    for run in load(out)["runs"]:
        new = {n: decided(out, row) for n, row in run["functions"].items()}
        new |= {n: dict(status=UNCHANGED, function=None) for n in run["unchangedFunctions"]}
        assert not rows.keys() & new.keys(), "one name in two runs"
        rows |= new
    return rows


def claims(out):
    """(name, direction) -> the claim, with `function`. A run without --forward has the two directions of each function. A claim without a
    verdict can have no scope, no basis and no key, and the value of such a field is None here."""
    found = {}
    for run in load(out)["runs"]:
        for name, row in run["functions"].items():
            for direction, one in directions(row).items():
                assert (name, direction) not in found, "one name in two runs"
                found[name, direction] = dict(dict(scope=None, basis=None, semanticKey=None) | one, function=verdict(out, one))
    return found


def accepted(out, reply):
    """The manifests of a strict replay that accepts all rows. `reply` is the exit code, the answer and stderr."""
    code, answer, error = reply
    if code:
        raise AssertionError(f"exit code {code}: {error}"[:3000])
    return manifests(out, answer)


def manifests(out, answer):
    """The answer of strict replay for each function. See the text of the module: the replay compares the rows itself."""
    assert (answer["status"], answer["summary"]) == ("ACCEPTED", load(out)["summary"]), answer
    return [dict(name=n, status="ACCEPTED", claim={k: v for k, v in row.items() if k != "function"}, function=row["function"],
                 reason=row.get("reason")) for n, row in functions(out).items()]


def forged(out, copy, file, change):
    """A copy of an evidence directory with one changed file. `change` gets the text of the file, or the document of a JSON file."""
    shutil.copytree(out, copy)
    path = Path(copy) / file
    old = path.read_text()
    if path.suffix == ".json":
        doc = json.loads(old)
        new = change(doc) or doc
        # The form that the driver writes, or the form of a capture that a test wrote. Without a change the bytes are equal.
        forms = [lambda x: json.dumps(x, separators=(",", ":"), sort_keys=True, ensure_ascii=False) + "\n", json.dumps]
        same = [f for f in forms if f(json.loads(old)).rstrip() == old.rstrip()]
        assert same, file
        new = same[0](new)
    else:
        new = change(old)
    assert new != old, f"no change of {file}"
    path.write_text(new)
    return copy


def rejected(run):
    """The code and the reason of a strict replay that rejects its evidence. It prints no answer and ends with 2."""
    if (run.returncode, run.stdout) != (2, ""):
        raise AssertionError(f"exit code {run.returncode}: {run.stdout}{run.stderr}"[:3000])
    marker = "mir-diagnostic: "
    # A function without a verdict has its own diagnostic before the one that ends the replay.
    last = json.loads([x for x in run.stderr.splitlines() if x.startswith(marker)][-1].removeprefix(marker))
    return last["code"], last["reason"]


class Limit(NamedTuple):
    """A pair with a known limit of the product. `wanted` is the verdict that the pair must have without the limit."""
    wanted: str
    status: str
    reason: str


def at_limit(test, row, limit, again=None):
    """The row has exactly the recorded status and reason. A later verdict is a failure, so that a person reads it. `again` is the row of
    strict replay."""
    test.assertIn(limit.wanted, DECIDED)
    test.assertIn(limit.status, ("UNSUPPORTED", "UNKNOWN"))
    test.assertEqual((row["status"], row.get("reason"), row.get("function")), (limit.status, limit.reason, None), row)
    if again is not None:
        test.assertEqual((again["status"], again["claim"]["status"]), ("ACCEPTED", limit.status), again)
        test.assertFalse(again.get("function"), again)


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
        self.assertIn(row["status"], OPEN, (name, row))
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
        by_time = BY_TIME.get(name, ())
        for pair in by_time:
            with self.subTest(pair):
                # A pair with a verdict is not in `gaps`.
                self.assertIn(self.gaps.get(pair), NO_VERDICT_IN_TIME, self.rows[pair])
        found = {n: gap for n, gap in self.gaps.items() if n not in by_time}
        if found != gaps(name):
            self.fail(f"native_gaps.json must have\n{json.dumps({name: listing(found)}, indent=1)}")
