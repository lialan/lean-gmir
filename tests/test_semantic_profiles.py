"""Phase 2.10.1. Derivation, cache isolation and strict replay of comparison profiles."""
import copy
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from textwrap import indent
import unittest

import native_report
import region_fixtures as fx
import gisel
import proof
import region_capture
import region_replay
from region_core import profiles, schema
from region_core.canon import digest, RegionError
from test_region_capture import COMMAND
from test_region_repairs import case_of
from test_region_replay import edit, rebuild, reseal, version_two
from test_regions import RETURN, gmir

LLC = os.environ.get("GMIR_TEST_PROFILE_LLC", fx.LLC)


def setUpModule():
    fx.real_library_checks()
    if os.getenv("GMIR_LONG") or os.getenv("GITHUB_ACTIONS"):
        header = Path(LLC).resolve().parents[1] / "include/llvm/Support/VCSRevision.h"
        if not os.environ.get("GMIR_TEST_PROFILE_LLC") or "37a1706d0eac1774701a0a44d9fb4fa542f56fde" not in header.read_text():
            raise AssertionError("GMIR_TEST_PROFILE_LLC must be the pinned LLVM build")


def read(path):
    return json.loads(path.read_bytes())


def pair():
    return [fx.module(dict(f=[*fx.block("%r = " + op, "%r"), RETURN]))
            for op in ("G_SUB %x, %y", "G_SUB %y, %x")]


class Profiles(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def verify_mir(self, *paths):
        for path in paths:
            run = subprocess.run([LLC, "-mtriple=amdgcn-amd-amdhsa", "-mcpu=gfx1250", "-mattr=+wavefrontsize32",
                                  "-run-pass=none", "-verify-machineinstrs", "-o", os.devnull, path],
                                 text=True, capture_output=True)
            self.assertEqual(run.returncode, 0, run.stderr)

    def compare(self, name, *args, **kw):
        out = self.root / name
        run = gmir(*args, "--output", out, **kw)
        self.assertEqual(run.returncode, 0, run.stderr)
        report = read(out / "report.json")
        rows = report["runs"][0] if "runs" in report else report
        row, = rows["functions"].values()
        return out, row, report

    def claim(self, out, row, expected):
        self.assertEqual((row["status"], row["scope"]), (expected, "Function"), row.get("reason"))
        path, = out.glob("evidence/*/contract.json")
        contract = schema.check(read(path), "ComparisonContract/v3")
        replay, = region_replay.strict(out)["manifests"]
        self.assertEqual(replay["function"]["status"], expected)
        self.assertEqual(read(path.parent / "manifest.json")["contractHash"], digest(contract))
        self.assertEqual(contract["semanticExtensions"], [])
        self.assertEqual(contract["targetCompatibility"]["statements"], "target-independent")
        for record in read(path.parent / "instances.json")["instances"]:
            self.assertEqual(record["semanticExtensions"], [])
        for key in ("source", "target", "semanticProfile", "entryPolicy", "memoryModel", "machines",
                    "availableExtensions", "semanticExtensions",
                    "targetCompatibility", "fragment", "registerMapping", "observationPolicy",
                    "direction", "conclusion", "relation", "executionScope", "contractHash",
                    "profiles", "entry", "admissible", "observations", "events"):
            want = digest(contract) if key == "contractHash" else contract[key]
            self.assertEqual((row[key], replay[key]), (want, want), key)
        return contract

    @native_report.retired(native_report.DOCUMENTS)
    def test_all_entries_and_resealed_profiles(self):
        original = fx.FROZEN / "chain-n10/input.mir"
        out, row, _ = self.compare("pass", "pass", original, "--llc", LLC, "--run", COMMAND,
                                   "--semantic-profile", "auto")
        before, after = out / "0-base.mir", out / "0-head.mir"
        self.verify_mir(original, before, after)
        contract = self.claim(out, row, "PROVED")
        saved = fx.offline(self.root / "saved", dict(base=dict(before=before.read_text(), after=after.read_text())))
        for args in (("diff", before, after, "--forward"), ("offline", saved, "--semantic-profile", "gmir-v1")):
            other, row, _ = self.compare(args[0], *args)
            self.assertEqual(self.claim(other, row, "PROVED"), contract)

        original, = out.glob("evidence/*/contract.json")
        forged = shutil.copytree(original.parent, original.parent.parent / "forged")
        # Another reviewed representation is legal in isolation. The raw snapshot still says legalized.
        self.assertTrue(contract["target"]["representation"]["stage"]["legalized"])
        edit(forged, "contract.json", lambda d: d["target"]["representation"]["stage"].update(legalized=False))
        changed = schema.check(read(forged / "contract.json"), "ComparisonContract/v3")
        rebuild(forged)
        self.assertNotEqual(digest(changed), digest(contract))
        self.assertEqual(read(forged / "manifest.json")["contractHash"], digest(changed))
        with self.assertRaisesRegex(proof.Rejected, "contract.target"):
            region_replay.strict(forged)

        changes = {
            "version": lambda d: d["source"]["semantics"].update(version="unreviewed"),
            "origin": lambda d: d["entry"]["inputs"][0].update(origin="virtualLiveIn"),
            "admissible": lambda d: d["admissible"]["and"].clear(),
            "machines": lambda d: d["machines"]["old"].update(abi="other"),
            "exit": lambda d: d["observations"][0].update(exit=99),
        }
        for key in ("semanticProfile", "entryPolicy", "registerMapping", "observationPolicy", "memoryModel"):
            changes[key] = lambda d, k=key: d.update({k: "unreviewed"})
        for key, change in changes.items():
            with self.subTest(field=key):
                path = shutil.copytree(original.parent, original.parent.parent / key)
                edit(path, "contract.json", change)
                rebuild(path)
                self.assertNotEqual(digest(contract), read(path / "manifest.json")["contractHash"])
                with self.assertRaises(proof.Rejected):
                    region_replay.strict(path)

        legacy = shutil.copytree(original.parent, original.parent.parent / "legacy")

        def downgrade(doc):
            revision = schema.load("ComparisonContract/v1")[0]
            doc.update(schema="ComparisonContract/v1", revision=revision, target=doc["targetCompatibility"],
                       semanticProfile="gmir-pure-int-v1")
            for key in ("source", "machines", "entryPolicy", "executionScope", "fragment", "memoryModel",
                        "availableExtensions", "semanticExtensions",
                        "observationPolicy", "registerMapping", "relation", "targetCompatibility"):
                del doc[key]
            for item in doc["entry"]["inputs"]:
                del item["origin"]
            doc["admissible"] = {"and": []}
            schema.check(doc, "ComparisonContract/v1")

        edit(legacy, "contract.json", downgrade)
        reseal(legacy)
        with self.assertRaisesRegex(proof.Rejected, "ComparisonContract/v1"):
            region_replay.strict(legacy)

        old = shutil.copytree(original.parent, original.parent.parent / "version-two")
        edit(old, "contract.json", version_two)
        reseal(old, checker="0" * 64)
        with self.assertRaisesRegex(proof.Rejected, "ComparisonContract/v2.*regenerate.*original MIR"):
            region_replay.strict(old)

    @native_report.retired(native_report.DOCUMENTS)
    def test_refutation_and_budget(self):
        texts = pair()
        paths = [self.root / side for side in ("before.mir", "after.mir")]
        for path, text in zip(paths, texts):
            path.write_text(text)
        self.verify_mir(*paths)
        out, row, _ = self.compare("result", "diff", *paths, "--forward", "--semantic-profile", "gmir-v1")
        contract = self.claim(out, row, "REFUTED")
        self.assertEqual(contract["admissible"], {"and": [dict(defined=0), dict(defined=1)]})
        self.assertEqual(contract["entryPolicy"], "gmir-entry-v2")
        self.assertEqual(contract["source"]["semantics"]["values"], "bits-or-poison")
        self.assertEqual(case_of(texts, bytes=1).contract, contract)
        loop = fx.saved("count-mask")
        other = case_of([loop["before"], loop["after"]], "count_mask").contract
        self.assertNotEqual(contract["fragment"], other["fragment"])
        for key in ("semanticProfile", "entryPolicy", "observationPolicy", "memoryModel"):
            self.assertEqual(contract[key], other[key])
        for key in ("entryPolicy", "semanticProfile", "registerMapping", "memoryModel", "observationPolicy"):
            with self.assertRaisesRegex(RegionError, key):
                schema.check(dict(contract, **{key: "unreviewed"}), "ComparisonContract/v3")

    def check_ambiguous_dump(self, before, conflict, *names):
        with self.assertRaisesRegex(ValueError, "ambiguous machine dump"):
            gisel.dump_functions(conflict)
        for text in (before, conflict):
            region_capture.store(self.root, text.encode())
        for name in names:
            case = case_of([before, conflict], name)
            self.assertEqual((case.problem, case.reason), ("INVALID_INPUT", "ambiguous machine dump"))
            with self.assertRaisesRegex(region_replay.BindingError, r"graph\.new\.json: ambiguous machine dump"):
                region_replay.Adapter().rebuild(self.root, case.capture, case.identity, "new")

    def test_implicit_yaml_in_swapped_debug_frames(self):
        before = fx.module(dict(f=[*fx.block("%r = G_SUB %x, %y", "%r"), RETURN],
                                g=[*fx.block("%r = G_SUB %y, %x", "%r"), RETURN]))
        module, f, g = before.split("---\n")

        def frame(name, doc):
            return (f"# Machine code for function {name}: IsSSA, TracksLiveness\n"
                    + indent(doc.removesuffix("...\n"), "  ")
                    + f"# End machine code for function {name}.\n...\n")

        # LLVM binds each unchanged body by its YAML name even without a document start.
        after = module + frame("g", f) + frame("f", g)
        left, right = self.root / "before.mir", self.root / "after.mir"
        left.write_text(before)
        right.write_text(after)
        self.verify_mir(left, right)
        self.check_ambiguous_dump(before, after, "f", "g")

    def test_yaml_inside_debug_frame(self):
        before, after = pair()
        first = after.replace("---\n", "---\n# Machine code for function f: IsSSA\n").removesuffix("...\n")
        second = "--- # second\n" + indent(before.split("---\n")[1].removesuffix("...\n"), "  ")
        end = "# End machine code for function f.\n"
        # The first document computes y - x. The second defines f again as x - y.
        for conflict in (first + "...\n" + second + "...\n" + end,
                         first + second + end,
                         first + end + "...\n" + second + "...\n"):
            with self.subTest(conflict=conflict):
                self.check_ambiguous_dump(before, conflict, "f")

    @native_report.retired(native_report.DOCUMENTS)
    def test_continued_yaml_keys_in_debug_frame(self):
        before, after = pair()
        module, doc = after.split("---\n")
        body = doc.split("body:")[1].split("\n", 1)[1].removesuffix("...\n")
        # LLVM decodes the continued key as failedISel despite the IsSSA comment.
        mixed = (module + "--- # machine\n# Machine code for function f: IsSSA\n"
                 '  "na\\\n    me": f\n  "failed\\\n    ISel": true\n  "bo\\\n    dy": |\n'
                 + indent(body, "  ") + "# End machine code for function f.\n")
        path = self.root / "continued.mir"
        path.write_text(mixed)
        self.verify_mir(path)
        self.check_ambiguous_dump(before, mixed, "f")

        # A valid refutation must not survive replacement of its after snapshot.
        left, right = self.root / "before.mir", self.root / "after.mir"
        left.write_text(before)
        right.write_text(after)
        out, row, _ = self.compare("result", "diff", left, right, "--forward")
        self.claim(out, row, "REFUTED")
        evidence, = out.glob("evidence/*")
        sha = region_capture.store(out, mixed.encode())
        edit(evidence, "capture.json", lambda doc: doc["snapshots"]["base.after"].update(sha256=sha))
        reseal(evidence)
        with self.assertRaisesRegex(proof.Rejected, "ambiguous machine dump"):
            region_replay.strict(evidence)

    @native_report.retired(native_report.DOCUMENTS)
    def test_indented_yaml_comment_preserves_proof(self):
        left, right = self.root / "before.mir", self.root / "after.mir"
        for path, body in zip((left, right), fx.pairs()["two_adjacent"], strict=True):
            text = fx.module(dict(f=body))
            path.write_text(text.replace("---\n", "---\n  # Machine code for function f follows: see below\n"))
        self.verify_mir(left, right)
        out, row, _ = self.compare("comment", "diff", left, right, "--forward", "--semantic-profile", "gmir-v1")
        self.claim(out, row, "PROVED")

    def test_debug_frame_in_ir_comment_has_no_machine_function(self):
        before, after = pair()
        module = after.split("...\n")[0]
        body = after[after.index("  bb.0:"):].removesuffix("...\n")
        commented = (module + "  /*\n  # Machine code for function f: IsSSA, TracksLiveness\n"
                     + body + "  # End machine code for function f.\n  */\n...\n")
        path = self.root / "comment.mir"
        path.write_text(commented)
        self.verify_mir(path)
        self.assertEqual(gisel.dump_functions(commented), {})
        region_capture.store(self.root, commented.encode())
        case = case_of([before, commented])
        self.assertEqual((case.problem, case.reason), ("UNSUPPORTED", "function missing from snapshot: f"))
        with self.assertRaisesRegex(region_replay.BindingError, "function missing from snapshot: f"):
            region_replay.Adapter().rebuild(self.root, case.capture, case.identity, "new")

    @native_report.retired(native_report.DOCUMENTS)
    def test_footer_in_ir_comment_preserves_refutation(self):
        before, after = pair()
        left, right = self.root / "before.mir", self.root / "after.mir"
        left.write_text(before)
        right.write_text(after.replace("...\n", "  /*\n  # End machine code for function f.\n  */\n...\n", 1))
        self.verify_mir(left, right)
        out, row, _ = self.compare("footer", "diff", left, right, "--forward", "--semantic-profile", "gmir-v1")
        self.claim(out, row, "REFUTED")

    def test_new_pm_incomplete_footer(self):
        old, new = fx.pairs()["two_adjacent"]
        before, after = (fx.module(dict(f=lines)) for lines in (old, new))
        module = after.split("---\n")[0]
        body = after[after.index("  bb.0:"):].removesuffix("...\n")
        start = ("; *** IR Dump After Legalizer on f ***\n"
                 "# Machine code for function f: IsSSA, TracksLiveness\n")
        end = "# End machine code for function f.\n"
        frame = module + start + body
        self.assertEqual(gisel.dump_functions(frame + end), {"f": (new, 0)})
        # Stopping at the first marker would hide the overwrite of the result.
        conflict = frame + end.replace(".\n", "\n") + "  $vgpr0 = COPY %0(i32)\n" + end
        self.check_ambiguous_dump(before, conflict, "f")

    @native_report.retired(native_report.DOCUMENTS)
    def test_footer_in_yaml_header_preserves_refutation(self):
        before, after = pair()
        left, right = self.root / "before.mir", self.root / "after.mir"
        left.write_text(before)
        # A pass marker in the header must not redirect the body to a different function.
        commented = after.replace("name:", "# End machine code for function f.\nname:")
        notes = ("# End machine code for function f.\n"
                 "# *** IR Dump After Legalizer (legalizer) ***:\n"
                 "# Machine code for function g: IsSSA, TracksLiveness\n")
        footer = "# End machine code for function f.\n"
        commented = commented.replace("body:", notes + "body:").replace("...\n", "...\n" + footer, 1)
        right.write_text(footer + commented.removesuffix("...\n") + footer + "...\n" + footer)
        self.verify_mir(left, right)
        out, row, _ = self.compare("header", "diff", left, right, "--forward", "--semantic-profile", "gmir-v1")
        self.claim(out, row, "REFUTED")

    @native_report.retired(native_report.DOCUMENTS)
    def test_machine_codegen_comment(self):
        before, after = pair()
        left, right = self.root / "before.mir", self.root / "after.mir"
        left.write_text(before)
        right.write_text(after.replace("---\n", "---\n# End machine codegen notes\n"))
        self.verify_mir(left, right)
        out, row, _ = self.compare("comment", "diff", left, right, "--forward", "--semantic-profile", "gmir-v1")
        self.claim(out, row, "REFUTED")

    def test_invalid_stages(self):
        before, after = pair()
        left, right = self.root / "before.mir", self.root / "after.mir"
        left.write_text(before)
        for name, field, new in (("missing", "isSSA:           true\n", ""),
                                 ("conflicting", "regBankSelected: false", "regBankSelected: true"),
                                 ("unsupported", "selected:        false", "selected:        true")):
            right.write_text(after.replace(field, new))
            _, row, _ = self.compare(name, "diff", left, right, "--forward", "--semantic-profile", "gmir-v1")
            self.assertEqual(row["status"], "NO_COMPARABLE_GMIR")
            self.assertIn(name, row["reason"])
        for name, changed in (
            ("failed", after.replace("failedISel:      false", "failedISel:      true")),
            ("nonssa", after.replace("isSSA:           true", "isSSA:           false")),
            ("selected", after.replace("legalized:       false", "legalized:       true")
                              .replace("regBankSelected: false", "regBankSelected: true")
                              .replace("selected:        false", "selected:        true")),
        ):
            right.write_text(changed)
            _, row, report = self.compare(name, "diff", left, right, "--forward", "--semantic-profile", "gmir-v1")
            self.assertEqual(row["status"], "UNSUPPORTED")
            self.assertTrue(row["reason"])
            self.assertEqual(report["summary"]["discovered"], 1)
            self.assertEqual(report["summary"]["unsupported"], 1)
            self.assertEqual(report["summary"]["attempted"], 0)
        with self.assertRaisesRegex(RegionError, "expected two representations"):
            profiles.resolve([], False, "machine")

    @native_report.retired(native_report.DOCUMENTS)
    def test_cache_across_stages(self):
        env = dict(os.environ, GMIR_CACHE=str(self.root / "proofs"))
        paths = [self.root / side for side in ("before.mir", "after.mir")]
        for path, text in zip(paths, pair()):
            path.write_text(text)
        self.verify_mir(*paths)
        cold, row, first = self.compare("cold", "diff", *paths, "--forward", env=env)
        _, warm, second = self.compare("warm", "diff", *paths, "--forward", env=env)
        self.assertEqual(row["contractHash"], warm["contractHash"])
        self.assertGreater(first["cache"]["misses"], 0)
        self.assertEqual(second["cache"]["hits"], first["cache"]["misses"])
        # The same generic subtraction after legalization has a different representation.
        for path in paths:
            path.write_text(path.read_text().replace("legalized:       false", "legalized:       true"))
        self.verify_mir(*paths)
        out, changed, third = self.compare("legal", "diff", *paths, "--forward", env=env)
        self.assertNotEqual(row["contractHash"], changed["contractHash"])
        self.assertEqual(third["cache"]["hits"], 0)
        self.assertEqual(third["cache"]["misses"], first["cache"]["misses"])
        self.assertEqual(self.claim(cold, row, "REFUTED")["semanticProfile"],
                         self.claim(out, changed, "REFUTED")["semanticProfile"])

    def test_cache_dependencies(self):
        import region_memory
        self.assertEqual(profiles.MEMORY, region_memory.PROFILE[1:])
        contract = case_of(pair()).contract
        for field in ("source", "admissible", "observations", "machines", "registerMapping", "memoryModel"):
            changed = copy.deepcopy(contract)
            if field == "machines":
                changed[field]["old"]["abi"] = "other"
            elif field == "source":
                changed[field]["semantics"]["version"] = "other"
            else:
                changed[field] = None
            self.assertNotEqual(digest(contract), digest(changed), field)
            self.assertNotEqual(profiles.cache_domain(contract), profiles.cache_domain(changed), field)
