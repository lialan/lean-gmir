"""The F0 forms of docs/phase26/coverage.json: their shape, the pinned LLVM source, the probes and the baseline (Phase 2.7).

`Forms` and `Probes` need no tool. `Verifier` checks the mutant with llc. `Domains` starts the Lean decoder, but no proof.
`Pinned` reads the pinned revision from the llvm-project repository in LLVM_SRC (default ~/llvm-project) and skips itself
without it. `Production` runs the product.
"""
import ast
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest
from unittest import mock

import form_probes
import native_report
import region_fixtures as fx

DOC = json.loads(form_probes.INVENTORY.read_text())
FORMS = {f["id"]: f for f in DOC["forms"]}
PROBES = form_probes.build()
SOURCE = os.environ.get("LLVM_SRC") or str(Path.home() / "llvm-project")
CLASSES = list(form_probes.TITLES)
MANDATORY = ("package", "types", "widthRelations", "flags", "immediates", "arity", "lanes", "legalInputRules", "result", "preconditions",
             "acceptance")
ACCEPTANCE = {f"27{k}{n:02d}" for k, last in dict(A=18, B=18, C=20).items() for n in range(1, last + 1)}
MULTI_WAVE = "deferred to multi-wave verification"


def references():
    """(owner, citations) for each record with evidence."""
    for k, row in enumerate(DOC["outsideUniverse"]):
        yield f"outsideUniverse[{k}]", row["evidence"]
    for row in DOC["commonRules"]:
        yield row["id"], row["evidence"]
    for f in FORMS.values():
        yield f["id"], f["evidence"]
        for row in f.get("preconditions", []):
            yield f["id"], row["evidence"]


def status(answer):
    """The status in a recorded answer. The reason follows it."""
    return (answer or "").partition(" ")[0]


def has_test(name):
    """Does tests/ have this `module.Class.method`?"""
    module, cls, method = name.split(".")
    path = fx.ROOT / f"tests/{module}.py"
    return path.is_file() and any(isinstance(c, ast.ClassDef) and c.name == cls and any(getattr(m, "name", None) == method for m in c.body)
                                  for c in ast.parse(path.read_text()).body)


def strings(value):
    if isinstance(value, str):
        yield value
    elif isinstance(value, (dict, list)):
        for x in value.values() if isinstance(value, dict) else value:
            yield from strings(x)


class Forms(unittest.TestCase):
    def test_each_form_has_its_fields(self):
        self.assertEqual(len(FORMS), len(DOC["forms"]))
        effects = set(DOC["vocabulary"]["effect"])
        for f in FORMS.values():
            with self.subTest(f["id"]):
                kind = f["classification"]
                self.assertIn(kind, CLASSES)
                more = MANDATORY if kind == "mandatory" else dict(deferred=("phase",), ambiguous=("handling",)).get(kind, ())
                for k in ("reason", "evidence", *more):
                    self.assertTrue(f.get(k), k)
                self.assertEqual(len(set(f["opcodes"])), len(f["opcodes"]))
                self.assertTrue(f["opcodes"] or f.get("scope"))
                self.assertLessEqual(set(f.get("acceptance", [])), ACCEPTANCE)
                for row in f.get("preconditions", []):
                    self.assertTrue(row["rule"])
                    self.assertIn(row["effect"].partition(":")[0], effects)
                if kind == "mandatory":
                    self.assertIn("syntactic_constraint", [row["effect"] for row in f["preconditions"]])

    def test_the_forms_cover_the_pinned_opcodes(self):
        names = {x for x in (fx.ROOT / "integration/opcodes.txt").read_text().split() if x.startswith("G_")}
        self.assertEqual(len(names), 283)
        self.assertEqual({op for f in FORMS.values() for op in f["opcodes"]}, names)
        outside = [n for row in DOC["outsideUniverse"] for n in row["names"]]
        self.assertEqual(len(set(outside)), len(outside))
        self.assertFalse(set(outside) & names)

    def test_each_required_opcode_has_a_mandatory_form(self):
        """`required` has the names of the specification. A name that the pin does not have is not in the denominator."""
        absent = {op for f in FORMS.values() if f["classification"] == "version-inapplicable" for op in f.get("absentOpcodes", [])}
        self.assertEqual(absent, set(DOC["upstream"]["added"]))
        for package, names in DOC["required"].items():
            have = {op for f in FORMS.values() if f["classification"] == "mandatory" and package in f["package"].split(", ") for op in f["opcodes"]}
            self.assertEqual(set(names) - have - absent, set(), package)

    def test_concurrent_forms_are_deferred_with_the_reason(self):
        for name in ("DEF.ATOMIC", "DEF.MEMORY.ordered"):
            self.assertIn(MULTI_WAVE, FORMS[name]["reason"])
            self.assertEqual(FORMS[name]["phase"], MULTI_WAVE)
        atomic = {x for x in (fx.ROOT / "integration/opcodes.txt").read_text().split() if x.startswith(("G_ATOMIC", "G_FENCE"))}
        self.assertEqual(set(FORMS["DEF.ATOMIC"]["opcodes"]), atomic)
        for f in FORMS.values():
            if set(f["opcodes"]) & atomic:
                self.assertEqual(f["id"], "DEF.ATOMIC")

    def test_each_citation_has_a_quote_and_each_file_exists(self):
        used = {ref for _, refs in references() for ref in refs}
        self.assertEqual(used, DOC["evidence"].keys())
        self.assertEqual({ref.partition(":")[0] for ref in used} - DOC["sourceFiles"].keys(), set())
        text = "\n".join(strings({k: v for k, v in DOC.items() if k not in ("evidence", "opcodes")}))
        paths = set(re.findall(r"(?<![\w/.])((?:docs|integration|tests|examples|GMIR|region-core)/[\w./-]+\.(?:py|md|mir|lean|json))\b", text))
        self.assertTrue(paths)
        for path in paths:
            self.assertTrue((fx.ROOT / path).is_file(), path)
        named = set(re.findall(r"(?<![\w.])(?:S|V|BRIDGE|PRES|AMB|DEF|INAPP)\.[A-Z][\w.]*\w", text))
        self.assertEqual(named - FORMS.keys(), set())

    def test_each_support_path_is_complete(self):
        """`support` has each path of the baseline with its conditions. A form with a proof has at least one path."""
        fields = {"id", *DOC["vocabulary"]["support"]} - {"purpose"} | {"forms", "sources"}
        rows = {row["id"]: row for row in DOC["support"]}
        self.assertEqual(len(rows), len(DOC["support"]))
        for row in rows.values():
            with self.subTest(row["id"]):
                self.assertEqual(row.keys(), fields)
                self.assertTrue(all(row[k] for k in fields - {"models", "probes"}))
                self.assertEqual(set(row["forms"]) - FORMS.keys(), set())
                self.assertEqual(set(row["probes"]) - PROBES.keys(), set())
                self.assertEqual([p for p in row["probes"] if PROBES[p].form not in row["forms"]], [])
                self.assertEqual([t for t in row["tests"] if not has_test(t)], [])
                self.assertEqual([x for x in row["sources"] if not (fx.ROOT / x).is_file()], [])
        for f in FORMS.values():
            paths = {name for name, row in rows.items() if f["id"] in row["forms"]}
            for key, own in (("function", {"function"}), ("rewrite", paths - {"function"})):
                if any(status(row.get(key)) in ("PROVED", "REFUTED") for row in f.get("measured", {}).values()):
                    self.assertTrue(own & paths, (f["id"], key))
            if f["classification"] == "preserved" and f["id"] != "PRES.VECTOR_COMPRESS.adapter":
                self.assertTrue(paths, f["id"])

    def test_each_model_is_in_a_support_path(self):
        """The names that the matchers return, from their source. `roundToOdd` has the width in its name."""
        found = set()
        for name in ("models", "policies", "selection"):
            text = (fx.ROOT / f"integration/{name}.py").read_text()
            found |= set(re.findall(r"""(?:return|result\() ?"(\w+)", """, text)) | set(re.findall(r'rule = f"(\w+?)\{', text))
        self.assertGreater(len(found), 50)
        listed = [m for row in DOC["support"] for m in row["models"]]
        self.assertEqual((sorted(set(listed)), len(listed)), (sorted(found), len(found)))

    def test_the_table_is_the_inventory(self):
        self.assertEqual(form_probes.TABLE.read_text(), form_probes.table(DOC))


class Probes(unittest.TestCase):
    """The recorded baseline against the probes and the present reader. No Lean."""
    @classmethod
    def setUpClass(cls):
        cls.reader = {k: form_probes.reader(p) for k, p in PROBES.items() if p.body}

    def test_no_support_is_lost(self):
        """The function reader still has a model for each probe with a function proof at the baseline, and each accepted width.

        This is a test of the reader. The gate of F0 and stage D run the proofs (`form_probes.py check`)."""
        for name, p in PROBES.items():
            row = FORMS[p.form]["measured"][p.name]
            if status(row.get("function")) == "PROVED":
                with self.subTest(name):
                    self.assertIsNone(self.reader[name])
        for form, ops in DOC["widths"].items():
            for op, widths in ops.items():
                for w in widths:
                    with self.subTest(op=op, width=w):
                        self.assertIsNone(form_probes.reader(form_probes.scalar(form, op.removeprefix("G_"), w)))


class Domains(unittest.TestCase):
    """The rewrite reader. Lean decodes each graph, and no proof runs."""
    def test_no_support_of_the_rewrite_path_is_lost(self):
        found = form_probes.domains(DOC)
        self.assertEqual(list(form_probes.compare_domains(DOC, found)), [])     # The last measurement is about this reader.
        for form, row in DOC["rewriteWidths"].items():
            for op, widths in row.items():
                self.assertLessEqual(set(widths.split()), set(found["rewriteWidths"][form][op].split()), op)
        self.assertEqual(found["shapes"].keys(), DOC["shapes"].keys())
        for form, row in DOC["shapes"].items():
            for op, shapes in row.items():
                self.assertLessEqual(form_probes.unfolded(shapes), form_probes.unfolded(found["shapes"][form][op]), (form, op))
        proved = [form_probes.rewrite(p) for p in PROBES.values()
                  if status(FORMS[p.form]["measured"][p.name].get("rewrite")) in ("PROVED", "REFUTED")]
        self.assertGreater(len(proved), 100)
        self.assertEqual(set(proved) - form_probes.accepted(proved), set())

    def test_the_shapes_have_the_boundaries_of_the_support_table(self):
        for form, op, inside, outside in (
                ("PRES.VECTOR.elementwise", "G_BSWAP", (3, 16), (3, 8)), ("PRES.VECTOR.elementwise", "G_FSHL", (4, 32), (8, 32)),
                ("PRES.VECTOR.elementwise", "G_SCMP", (8, 7), (8, 1)), ("PRES.VECTOR.division", "G_SDIV", (16, 8), (2, 1)),
                ("V.SELECT.lane", "G_SELECT", (4, 32), (8, 32)), ("V.WRAP", "G_ADD", (8, 128), (16, 8))):
            shapes = form_probes.unfolded(DOC["now"]["shapes"][form][op])
            self.assertIn(inside, shapes, op)
            self.assertNotIn(outside, shapes, op)
        # With one bit, only the unsigned divisions have a divisor that no operand makes undefined.
        for op in ("G_UDIV", "G_UREM", "G_UDIVREM"):
            self.assertIn((2, 1), form_probes.unfolded(DOC["now"]["shapes"]["PRES.VECTOR.division"][op]), op)


class Verifier(unittest.TestCase):
    """`disagreements` finds each kind of failure of MachineVerifier."""
    PLACES = {"legal": dict(illegal=""), "wrong": dict(illegal="No"), "text": {}}

    @unittest.skipUnless(fx.LLC, "set LLC for MachineVerifier")
    def test_a_bad_mutant_is_not_hidden_by_a_legal_source(self):
        name = "S.WRAP/G_ADD"
        with mock.patch.dict(form_probes.SIDES, wrong="%n2:_(i32) = G_AND %n, %missing"):
            result = form_probes.verified(fx.LLC, {name: PROBES[name]})
        self.assertTrue(list(form_probes.disagreements({name: dict(illegal="")}, result)))
        self.assertTrue(result["probes"][name]["log"].startswith("wrong: "))

    def kinds(self, **changes):
        rows = {"legal": dict(code=0, errors=[], log=""), "wrong": dict(code=1, errors=["No"], log="x")}
        for name, row in changes.items():
            rows[name] = row and dict(rows.get(name, {}), **row)
        return list(form_probes.disagreements(self.PLACES, dict(probes={k: r for k, r in rows.items() if r})))

    def test_agreement(self):
        self.assertEqual(self.kinds(), [])
        self.assertEqual(self.kinds(wrong=dict(code=-6)), [])     # A compiler with assertions aborts after its report.

    def test_each_failure(self):
        for text, change in (("a legal input is rejected", dict(legal=dict(code=1, errors=["Bad"]))),
                             ("a legal input is rejected", dict(legal=dict(code=1, errors=["parser: expected a type"]))),
                             ("MachineVerifier accepts it", dict(wrong=dict(code=0, errors=[]))),
                             ("expected the error 'No'", dict(wrong=dict(errors=["Other"]))),
                             ("expected the error 'No'", dict(wrong=dict(errors=["No", "Other"]))),
                             ("the tool failed", dict(legal=dict(code=1, errors=[], log="cannot open"))),
                             ("the tool failed", dict(legal=dict(code=-11, errors=["No"]))),
                             ("the tool failed", dict(wrong=dict(code=-9, errors=["No"]))),
                             ("gave errors", dict(legal=dict(code=0, errors=["Bad"]))),
                             ("not measured", dict(wrong=None)), ("no such probe", dict(other=dict(code=0, errors=[], log="")))):
            with self.subTest(text, change=change):
                found = self.kinds(**change)
                self.assertEqual(len(found), 1)
                self.assertIn(text, found[0])

    def test_only_the_inapplicable_forms_are_rejected(self):
        for p in PROBES.values():
            row = FORMS[p.form]["measured"][p.name]
            self.assertEqual(row.get("verifier", ""), p.illegal, p.name)
            self.assertEqual(bool(p.illegal), p.form.startswith("INAPP."), p.name)


def show(path, revision):
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_OPTIONAL_LOCKS="0", GIT_TERMINAL_PROMPT="0")
    return subprocess.run(["git", "-C", SOURCE, "cat-file", "blob", f"{revision}:{path}"], env=env, capture_output=True, text=True)


@unittest.skipIf(show("llvm/include/llvm/Support/TargetOpcodes.def", DOC["modelPin"]).returncode, f"{SOURCE} does not have the model pin")
class Pinned(unittest.TestCase):
    """The inventory against the pinned LLVM source."""
    def read(self, key, revision=DOC["modelPin"]):
        done = show(DOC["sourceFiles"][key], revision)
        self.assertEqual(done.returncode, 0, done.stderr)
        return done.stdout

    def names(self, revision):
        return re.findall(r"^HANDLE_TARGET_OPCODE\((G_\w+)\)", self.read("DEF", revision), re.M)

    def test_the_opcodes_are_those_of_the_pin(self):
        names = self.names(DOC["modelPin"])
        self.assertEqual(len(names), len(set(names)))
        self.assertEqual(sorted(names), sorted(re.findall(r"^def (G_\w+)", self.read("TD"), re.M)))
        self.assertEqual(sorted(names), sorted(x for x in (fx.ROOT / "integration/opcodes.txt").read_text().split() if x.startswith("G_")))

    def test_the_upstream_difference(self):
        up = DOC["upstream"]
        old, new = set(self.names(DOC["modelPin"])), set(self.names(up["revision"]))
        self.assertEqual((len(new), sorted(new - old), sorted(old - new)), (up["count"], up["added"], up["removed"]))
        for row in DOC["outsideUniverse"]:
            self.assertEqual(row["inUpstream"], set(row["names"]) <= new, row["names"])

    def test_each_quote_is_in_the_cited_lines(self):
        files = {}
        for ref, quote in DOC["evidence"].items():
            with self.subTest(ref):
                key, _, lines = ref.partition(":")
                first, _, last = lines.partition("-")
                if key not in files:
                    files[key] = self.read(key).splitlines()
                first, last = int(first), int(last or first)
                self.assertTrue(1 <= first <= last <= len(files[key]))
                self.assertTrue(quote)
                self.assertIn(quote, [x.strip() for x in files[key][first - 1:last]])


def pair(before, after, inputs=1):
    entry = [f"%{n}:_(i32) = COPY $vgpr{k}" for k, n in enumerate("xy"[:inputs])]
    return [fx.number([*entry, *(s.strip() for s in side.splitlines()), "$vgpr0 = COPY %r(i32)", "S_ENDPGM 0, implicit $vgpr0"])
            for side in (before, after)]


FIELD = "%a:_(i32) = G_CONSTANT i32 {}\n%b:_(i32) = G_CONSTANT i32 {}\n%r:_(i32) = G_UBFX %x, %a, %b"
SHIFT = "%k:_(i32) = G_CONSTANT i32 {}\n%r:_(i32) = G_LSHR %x, %k"
COUNT = "%c:_(i{1}) = G_{0} %x\n%r:_(i32) = G_ZEXT %c"
# The boundary of the two ranges. The function path refuses the other side of it, because LLVM defines no value there.
CLAIMS = {
    "field_top": (*pair(FIELD.format(31, 1), SHIFT.format(31)), "PROVED"),
    "field_wrong": (*pair(FIELD.format(31, 1), SHIFT.format(30)), "REFUTED"),
    "count_wrong": (*pair(COUNT.format("CTPOP", 6), COUNT.format("CTLZ", 6)), "REFUTED"),
}
CHANGED = {
    "field_beyond": pair(FIELD.format(31, 2), SHIFT.format(31)),
    "field_after": pair(FIELD.format(32, 1), "%r:_(i32) = G_CONSTANT i32 0"),
    "field_empty": pair(FIELD.format(0, 0), "%r:_(i32) = G_CONSTANT i32 0"),
    "field_empty_wrong": pair(FIELD.format(0, 0), "%r:_(i32) = G_CONSTANT i32 1"),
    "count_narrow": pair(COUNT.format("CTLZ", 5), "%n:_(i32) = G_CTLZ %x\n%k:_(i32) = G_CONSTANT i32 31\n%r:_(i32) = G_AND %n, %k"),
    "count_narrow_wrong": pair(COUNT.format("CTPOP", 5), "%r:_(i32) = G_CTPOP %x"),
}
# The instruction is equal on both sides and another one changes. The baseline had function proofs for such inputs.
KEPT = {re.sub(r"\W", "_", p.name): [form_probes.function(p, side) for side in ("before", "after")]
        for p in PROBES.values() if p.form in ("AMB.BFX_RANGE", "AMB.COUNT_NARROW")}


class Production(unittest.TestCase):
    def diff(self, out, pairs):
        out.mkdir()
        for k, side in enumerate(("before", "after")):
            (out / f"{side}.mir").write_text(fx.module({n: p[k] for n, p in pairs.items()}, legalized=False))
        done = subprocess.run([fx.ROOT / ".lake/build/bin/gmir", "diff", out / "before.mir", out / "after.mir", "--forward", "--output",
                               out / "out"], capture_output=True, text=True)
        self.assertTrue((out / "out/report.json").is_file(), done.stderr[-2000:])
        rows = native_report.functions(out / "out")
        self.assertEqual(rows.keys(), pairs.keys())
        return rows

    def replay(self, out):
        done = subprocess.run([fx.ROOT / ".lake/build/bin/gmir", "replay", "--evidence", out, "--strict"], capture_output=True, text=True)
        self.assertEqual(json.loads(done.stdout)["status"], "ACCEPTED", done.stdout[-2000:] + done.stderr[-2000:])

    @fx.real_library_check
    def test_the_range_that_llvm_defines(self):
        with tempfile.TemporaryDirectory() as tmp:
            rows = self.diff(Path(tmp) / "claims", CLAIMS)
            self.assertEqual({n: r["status"] for n, r in rows.items()}, {n: p[2] for n, p in CLAIMS.items()})
            self.assertEqual(rows["count_wrong"]["basis"], "function-refutation")
            self.replay(Path(tmp) / "claims/out")

    @fx.real_library_check
    def test_an_equal_instruction_outside_the_range(self):
        self.assertEqual(len(KEPT), 10)
        with tempfile.TemporaryDirectory() as tmp:
            for name, row in self.diff(Path(tmp) / "kept", KEPT).items():
                with self.subTest(name):
                    # Only the region of the other instruction has a certificate. That is no claim about the function.
                    self.assertEqual((row["status"], row["basis"], row["function"]["reason"]),
                                     ("REGIONS_PROVED", "regions", "composition: unmodeled-opcode"), row)

    @fx.real_library_check
    def test_a_changed_instruction_outside_the_range(self):
        """The local decoder refuses the changed region, so there is no local claim too. At the baseline the status was
        REGIONS_PROVED without a certificate. Strict replay does not accept that."""
        with tempfile.TemporaryDirectory() as tmp:
            rows = self.diff(Path(tmp) / "changed", CHANGED)
            self.replay(Path(tmp) / "changed/out")
            for name, row in rows.items():
                with self.subTest(name):
                    self.assertIn(row["status"], ("UNKNOWN", "UNSUPPORTED"), row)
                    self.assertNotEqual((row["function"] or {}).get("status"), "REGIONS_PROVED", row)
                    self.assertEqual([r["reason"] for r in row["regions"]],
                                     ["bitfield range" if name.startswith("field") else "count result too narrow"], row)


if __name__ == "__main__":
    unittest.main()
