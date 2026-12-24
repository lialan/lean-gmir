"""The part `memory` of docs/phase26/coverage.json: the frozen scope of Phase 2.8 (28G01 to 28G04) and its ledger.

`Registry` needs no tool. `Pinned` reads the pinned revision from the llvm-project repository in LLVM_SRC (default
~/llvm-project) and skips itself without it. `Historical` runs `gmir diff` for the nine historical load cases.
"""
from functools import cache
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

import region_fixtures as fx
import region_memory
from region_core.canon import loads
from slots import each
from test_regions import gmir

DOC = json.loads((fx.ROOT / "docs/phase26/coverage.json").read_text())
MEMORY = DOC["memory"]
FORMS = {f["id"]: f for f in MEMORY["forms"]}
SUBCASES = [s for item in MEMORY["acceptance"].values() for s in item["subcases"]]
CASES = MEMORY["historicalCases"]
SOURCE = os.environ.get("LLVM_SRC") or str(Path.home() / "llvm-project")
FIXTURES = fx.ROOT / "tests/gmir/fixtures/historical-loads"
IDS = [f"28{k}{n:02d}" for k, last in dict(G=6, A=16, B=12, C=15, D=13).items() for n in range(1, last + 1)]
# The opcodes that section 28G of the assignment names.
OPCODES = set("""G_PTR_ADD G_PTRMASK G_PTRTOINT G_INTTOPTR G_ADDRSPACE_CAST G_FRAME_INDEX G_GLOBAL_VALUE G_CONSTANT_POOL G_LOAD G_ZEXTLOAD
    G_SEXTLOAD G_STORE G_INDEXED_LOAD G_INDEXED_ZEXTLOAD G_INDEXED_SEXTLOAD G_INDEXED_STORE G_MEMCPY G_MEMMOVE G_MEMSET G_MEMCPY_INLINE
    G_MEMSET_INLINE G_BZERO""".split())
STAGES = {"28G", "28A", "28B", "28C", "28D"}


def citations(value):
    """Each list `evidence` outside the ledger. The ledger cites tests."""
    if isinstance(value, dict):
        for k, v in value.items():
            if k == "evidence" and isinstance(v, list):
                yield from v
            elif k != "acceptance":
                yield from citations(v)
    elif isinstance(value, list):
        for v in value:
            yield from citations(v)


def fixture(case, which):
    return FIXTURES / Path(case["file"]).stem / (which + ".mir")


class Registry(unittest.TestCase):
    def test_each_citation_has_one_record(self):
        self.assertEqual(set(citations(MEMORY)), set(MEMORY["evidence"]))
        for name, x in MEMORY["evidence"].items():
            with self.subTest(name):
                self.assertIn(x["repo"], ("llvm", "this"))
                self.assertEqual(len({"text", "absent", "treeAbsent"} & x.keys()), 1)
                if x["repo"] == "this":
                    self.assertIn(x["text"], (fx.ROOT / x["path"]).read_text())

    def test_each_form_is_complete(self):
        words, need = MEMORY["vocabulary"], {"id", "opcodes", "form", "addressSpaces", "widths", "alignment", "observability", "origin",
                                            "classification", "reason", "evidence"}
        more = {"mandatory": {"owner", "expected"}, "deferred": {"handling", "phase"}, "version-inapplicable": {"handling"}, "ambiguous": {"handling"}}
        self.assertEqual(len(FORMS), len(MEMORY["forms"]))
        for name, f in FORMS.items():
            with self.subTest(name):
                self.assertEqual(f.keys(), need | more[f["classification"]])
                self.assertTrue(f["evidence"] and f["reason"] and f["observability"] and f["opcodes"])
                self.assertLessEqual(set(f["alignment"]), set(words["alignment"]))
                self.assertLessEqual(set(f["observability"]), set(words["observability"]))
                self.assertLessEqual({s for v in MEMORY["origins"][f["origin"]].values() for s in v}, set(words["source"]))
                if f["classification"] == "mandatory":
                    self.assertTrue(all(f["expected"][k] for k in ("proved", "refuted")))
                    self.assertLessEqual(set(f["owner"].split(", ")), STAGES)
                    self.assertLessEqual(set(f["addressSpaces"]), {0, *MEMORY["target"]["mandatorySpaces"]})

    def test_each_opcode_of_the_specification_has_a_form(self):
        self.assertEqual({o for f in FORMS.values() for o in f["opcodes"]}, OPCODES)
        mandatory = {o for f in FORMS.values() if f["classification"] == "mandatory" for o in f["opcodes"]}
        self.assertEqual(OPCODES - mandatory, {"G_CONSTANT_POOL", "G_BZERO", *(o for o in OPCODES if "INDEXED" in o)})
        for o in OPCODES - mandatory:
            self.assertIn("version-inapplicable", {f["classification"] for f in FORMS.values() if o in f["opcodes"]}, o)
        sizes = {w for f in FORMS.values() if f["classification"] == "mandatory" and f["origin"] == "access" for w in f["widths"]}
        self.assertEqual(sizes, {1, 2, 4, 8, 16})
        self.assertEqual(set(FORMS["bulk-copy"]["widths"]), {0, 1, 4, 8, 16})

    def test_the_contract_code_has_the_frozen_spaces(self):
        rows = {s["space"]: s for s in MEMORY["addressSpaces"]}
        for n, value in region_memory.SPACES.items():
            self.assertEqual((rows[n]["pointerBits"], rows[n]["indexBits"], rows[n]["null"]), value, n)
        self.assertEqual({n: tuple(s["mayAlias"]) for n, s in rows.items() if "mayAlias" in s}, region_memory.MAY_ALIAS)
        self.assertLessEqual(set(MEMORY["target"]["mandatorySpaces"]), set(region_memory.SPACES))
        self.assertGreater(len({rows[n]["pointerBits"] for n in MEMORY["target"]["mandatorySpaces"]}), 1)

    def test_each_component_has_one_owner(self):
        names = [x["component"] for x in MEMORY["ownership"]]
        self.assertEqual(len(names), len(set(names)))
        for x in MEMORY["ownership"]:
            with self.subTest(x["component"]):
                self.assertNotIn(",", x["owner"])
                text = "".join((fx.ROOT / f).read_text() for f in x["files"])
                for name in x["names"]:
                    self.assertIn(name, text)

    def test_the_interfaces_have_an_owner_and_a_user(self):
        items = {*MEMORY["acceptance"], *STAGES}
        # Stage D is the last formal stage of Phase 2.8, so nothing waits for a stage of this phase.
        for x in MEMORY["interfaces"]:
            with self.subTest(x["id"]):
                self.assertTrue(x["interface"] and x["withoutIt"])
                self.assertRegex(x["status"], r"^(WAITS FOR 29-D|AVAILABLE)$")
                self.assertLessEqual(set(x["neededBy"]), items)
                self.assertTrue(x["neededBy"])

    def test_the_workloads(self):
        rows = {w["name"]: w for w in MEMORY["workloads"]}
        self.assertEqual({w["kind"] for w in rows.values()}, {"combiner", "legalizer"})
        for name, w in rows.items():
            with self.subTest(name):
                self.assertTrue(w["expected"] and w["use"] and w["owner"] in STAGES)
                self.assertTrue(w["capture"].get("status") == "NOT RUN" or w["capture"]["compiler"] in MEMORY["compilers"])
                self.assertEqual("baseline" in w, w["kind"] == "combiner")
                if "baseline" in w:
                    self.assertIn(w["baseline"]["replay"], ("ACCEPTED", "NO EVIDENCE"))
                    self.assertFalse({"PROVED", "REFUTED"} & w["baseline"]["functions"].keys())
        for name in {Path(c["file"]).stem for c in CASES}:
            text = (FIXTURES / name / "before.mir").read_text()
            self.assertEqual(sum(rows[name]["baseline"]["functions"].values()), len(re.findall(r"^name:", text, re.M)))
            for which in ("before", "after"):
                data = (FIXTURES / name / (which + ".mir")).read_bytes()
                self.assertEqual(hashlib.sha256(data).hexdigest(), rows[name]["capture"][which], (name, which))
        self.assertEqual(sum(c["acceptance"] == "28B11" for c in CASES), 5)
        self.assertEqual(sum(c["acceptance"] == "28B12" for c in CASES), 4)

    def test_the_ledger(self):
        """No later stage removes an item, a subcase or a form: the numbers are those of stage G."""
        self.assertEqual(list(MEMORY["acceptance"]), IDS)
        self.assertEqual((len(IDS), len(SUBCASES), len(FORMS)), (62, 218, 62))
        self.assertEqual(sum(f["classification"] == "mandatory" for f in FORMS.values()), 30)
        self.assertEqual(len({s["id"] for s in SUBCASES}), len(SUBCASES))
        for s in SUBCASES:
            with self.subTest(s["id"]):
                self.assertTrue(s["text"] and s["expected"] and s["owner"] in STAGES)
                self.assertIn(s["status"], ("PASS", "FAIL", "BLOCKED", "NOT RUN", "VERSION-INAPPLICABLE"))
                self.assertEqual("evidence" in s, s["status"] != "NOT RUN")
                for x in s.get("evidence", ()):
                    path, _, name = x.partition(":")
                    text = (fx.ROOT / path).read_text()
                    if path.endswith(".lean") and "." in name:
                        # The complete name of the declaration. Its last part alone could be another theorem of the file.
                        self.assertRegex(text, rf"(?m)^theorem {re.escape(name)}(?![\w.'])")
                        continue
                    for word in re.findall(r"\w+", name):
                        self.assertRegex(text, rf"\b(class|def|theorem) (\w+\.)*{word}\b")
        self.assertEqual({s["text"] for s in SUBCASES if s["id"].startswith(("28B11", "28B12"))}, {c["function"] for c in CASES})
        self.assertTrue(all(s["status"] == "PASS" for s in SUBCASES if s["owner"] == "28G"))


@cache
def show(path):
    p = subprocess.run(["git", "-C", SOURCE, "show", f"{DOC['modelPin']}:{path}"], capture_output=True)
    if p.returncode:
        raise AssertionError(p.stderr.decode())
    return p.stdout.decode(errors="replace").split("\n")


def available():
    p = subprocess.run(["git", "-C", SOURCE, "cat-file", "-e", DOC["modelPin"] + "^{commit}"], capture_output=True)
    return p.returncode == 0


def canonical(lines):
    """MIR lines without the names of the registers and without the parts that a printer adds to an input."""
    ids, out = {}, []
    for s in lines:
        s = re.sub(r"\[\[(\w+):%\[0-9\]\+\]\]", r"%\1", s)
        s = re.sub(r"\[\[(\w+)\]\]", r"%\1", s)
        s = re.sub(r"(%\w+)(:_)?\((?:[ips]\d+)\)", lambda m: m[0] if m[2] else m[1], s)     # The type of a use.
        s = re.sub(r"(%\w+):_(?!\()", r"\1", s).replace(", align 1)", ")")
        s = re.sub(r"\bs(\d+)\b", r"i\1", s)
        out.append(re.sub(r"%\w+", lambda m: ids.setdefault(m[0], f"%{len(ids)}"), s.strip()))
    return out


@unittest.skipUnless(available(), "the pinned LLVM revision is not on this machine")
class Pinned(unittest.TestCase):
    def test_each_citation_is_a_text_of_the_pin(self):
        rows = {k: x for k, x in MEMORY["evidence"].items() if x["repo"] == "llvm"}
        each(show, sorted({x["path"] for x in rows.values() if "treeAbsent" not in x}))     # Fills the cache.
        for name, x in rows.items():
            with self.subTest(name):
                if "treeAbsent" in x:
                    p = subprocess.run(["git", "-C", SOURCE, "grep", "-l", "-F", x["treeAbsent"], DOC["modelPin"], "--", x["path"]], capture_output=True)
                    self.assertEqual((p.returncode, p.stdout, p.stderr), (1, b"", b""))
                    continue
                part = show(x["path"])[x["line"] - 1:x.get("end", x["line"])]
                if "absent" in x:
                    self.assertEqual(len(part), x["end"] - x["line"] + 1)
                    self.assertFalse([s for s in part if x["absent"] in s])
                else:
                    self.assertIn(x["text"], part[0])

    def test_the_layout_is_that_of_the_pin(self):
        text = "".join(re.findall(r'"([^"]*)"', "\n".join(show("llvm/lib/TargetParser/TargetDataLayout.cpp")[248:253])))
        parts = {int(m[1] or 0): m for p in text.split("-") if (m := re.fullmatch(r"p(\d*):(\d+):(\d+)(?::(\d+))?(?::(\d+))?", p))}
        other = {int(x) for p in text.split("-") if p.startswith("ni:") for x in p.split(":")[1:]}
        rows = {s["space"]: s for s in MEMORY["addressSpaces"]}
        reserved = {n for r in MEMORY["refusedSpaces"] for n in r["spaces"]}
        self.assertEqual(rows.keys() | reserved, parts.keys() | {128})
        self.assertFalse(rows.keys() & reserved)
        for n, s in rows.items():
            m = parts[n]
            self.assertEqual((s["pointerBits"], s["pointerAlignBits"], s["indexBits"], s["integral"]),
                             (int(m[2]), int(m[3]), int(m[5] or m[2]), n not in other), n)
        header = show("llvm/include/llvm/Support/AMDGPUAddrSpace.h")
        numbers = {m[1]: int(m[2]) for s in header if (m := re.match(r"\s*(\w+) = (\d+),", s))}
        body = "\n".join(header[197:209])
        ones = {numbers[x] for x in re.findall(r"case (?:\w+::)*(\w+):", body.partition("return -1;")[0])}
        self.assertIn("return 0;", body.partition("return -1;")[2])
        self.assertEqual({n for n, s in rows.items() if s["null"] == -1}, ones)
        # The historical compiler prints the same layout.
        for name in ("postlegalizercombiner-and", "combine-sext-inreg"):
            self.assertIn(f'target datalayout = "{text}"', (FIXTURES / name / "before.mir").read_text())

    def test_the_alias_table_is_that_of_the_pin(self):
        """The one difference: the pin says `false` for two constant pointers, because nothing writes through them."""
        table = [[x == "true" for x in re.findall(r"true|false", s)] for s in show("llvm/lib/Target/AMDGPU/AMDGPU.h")[678:685]]
        found = {a: tuple(b for b in region_memory.SPACES if table[a][b] or a == b == 4) for a in region_memory.SPACES}
        self.assertEqual(found, region_memory.MAY_ALIAS)
        self.assertFalse(table[4][4])

    def test_the_captures_agree_with_the_check_lines(self):
        """The older compiler and the pin: the same input and the same output for each of the nine cases."""
        for case in CASES:
            with self.subTest(case["function"]):
                first, last = case["lines"]
                text = show(case["file"])[first - 1:last]
                self.assertRegex(text[0], rf"^name: +{case['function']}$")
                body = text[next(k for k, s in enumerate(text) if s.startswith("body:")) + 1:]
                body = [s.strip() for s in body if s.strip() not in ("", "...", "bb.0:") and "liveins:" not in s and "{{" not in s and "-LABEL" not in s]
                checks = [re.sub(r"^; \w+(-NEXT)?: ", "", s) for s in body if s.startswith(";")]
                source = [s for s in body if not s.startswith(";")]
                self.assertGreater(len(checks), 2)
                self.assertGreater(len(source), len(checks))
                for which, want in (("before", source), ("after", checks)):
                    mir = fixture(case, which).read_text()
                    part = re.search(rf"^name: +{case['function']}\n(.*?)^\.\.\.$", mir, re.M | re.S)[1].partition("body:")[2].split("\n")[1:]
                    part = [s for s in part if s.strip() and "liveins:" not in s and not s.strip().startswith("bb.0")]
                    self.assertEqual(canonical(part), canonical(want), which)


class Historical(unittest.TestCase):
    """The nine cases in production, from the complete captures. Each one is PROVED (28B11, 28B12).

    The frozen baseline is the result of the first stage base. The local result of the changed operation is still REGION_REFUTED:
    the function theorem does not need it. `memory-effect` is the only gap that stays, and the contract resolves it.
    """

    def test_the_results(self):
        with tempfile.TemporaryDirectory() as d:
            files = sorted({Path(c["file"]).stem for c in CASES})

            def run(name):
                r = gmir("diff", FIXTURES / name / "before.mir", FIXTURES / name / "after.mir", "--forward", "--output", Path(d) / name)
                self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
                index = json.loads((Path(d) / name / "run.json").read_text())
                return (json.loads((Path(d) / name / "report.json").read_text())["functions"],
                        {x["function"]: Path(d) / name / x["path"] for x in index["manifests"]})
            found = dict(zip(files, each(run, files)))
            for case in CASES:
                with self.subTest(case["function"]):
                    rows, where = found[Path(case["file"]).stem]
                    row, want = rows[case["function"]], case["baseline"]
                    self.assertEqual((case["expected"]["status"], row["status"], row["scope"]), ("PROVED", "PROVED", "Function"))
                    self.assertEqual([r["status"] for r in row["regions"]], want["regions"])
                    self.assertEqual({g["name"] for g in row["gaps"]}, {"memory-effect"})
                    self.assertEqual(set(want["gaps"]), {"memory-effect", "register-alias", "unmodeled-type"})
                    made = loads((where[case["function"]] / "contract.json").read_bytes())["memory"]
                    self.assertEqual((made["model"], made["interference"], made["layout"]), ("sequential", "no-other-agent", "little-endian"))
                    self.assertEqual([s["space"] for s in made["addressSpaces"]], [0, 1, 3, 4, 5])
                    self.assertIn("observed", made)


if __name__ == "__main__":
    unittest.main()
