"""The final acceptance of Phase 2.7 that no other module has (27D03, 27D05, 27D06, 27D08).

* `Entries`: `diff`, `diff --forward` and `offline` make one claim about a pair of each package. Other names and another place of the
  files change nothing. The reverse direction and `--total` are other requests.
* `Tampering`: the proof of one pair in the evidence of a pair with one change. Strict replay refuses it.
* `Layout`: a conversion of a vector in the other byte order, which the target does not have.
* `StrictCI`: the exit code of a scope that is empty, unsupported, open, refuted or only partly proved.
* `PullRequest`: a stored capture of an LLVM pull request goes through the real `verify --pr` again.
"""
from collections import Counter
from pathlib import Path
import tempfile
import unittest
from unittest import mock

# This import gives the path of the product modules.
import region_fixtures as fx
import acceptance_cases_27 as cases
import legal_pairs
import live_repo
import native_report
import pr_capture
from flag_cases import PROVED, REFUTED
from slots import each
from test_entry_parity import FIELDS, FORWARD, REVERSE, claims, replayed, statements
from gmir_cli import gmir



def folder(test):
    tmp = tempfile.TemporaryDirectory()
    test.addClassCleanup(tmp.cleanup)
    return Path(tmp.name).resolve()


def write(where, pairs):
    """before.mir and after.mir with one function for each pair."""
    where.mkdir()
    out = []
    for k, side in enumerate(("before", "after")):
        out.append(where / f"{side}.mir")
        out[-1].write_text(legal_pairs.text({n: p[k] for n, p in pairs.items()}))
    return out


def run(*args, env=None):
    native_report.completed(gmir(*args, env=env))
    return args[-1]


class Legal(unittest.TestCase):
    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_machine_verifier_accepts_each_input(self):
        tables = {"entries": {n: x[:2] for n, x in cases.entries().items()}, "original": {n: x[0] for n, x in cases.tampered().items()},
                  "changed": {n: x[1] for n, x in cases.tampered().items()}}
        texts = [(name, k, legal_pairs.text({n: p[k] for n, p in t.items()})) for name, t in tables.items() for k in (0, 1)]
        for (name, k, _), said in zip(texts, each(lambda x: legal_pairs.rejected(x[2]), texts), strict=True):
            with self.subTest(f"{name}, side {k}"):
                self.assertEqual(said, [])


@fx.real_library_check
class Entries(unittest.TestCase):
    """27D03 and 27D04: one proof and one refutation of each package."""

    @classmethod
    def setUpClass(cls):
        cls.root, cls.cases = folder(cls), cases.entries()
        pairs = {n: x[:2] for n, x in cls.cases.items()}
        files = write(cls.root / "in", pairs)
        texts = dict(zip(("before", "after"), (p.read_text() for p in files)))
        # Other register numbers in both files, another file name and another directory.
        renamed = cls.root / "another place"
        renamed.mkdir()
        for path, text in zip(files, texts.values()):
            (renamed / f"x-{path.name}").write_text(fx.renumber(text, lambda n: 3 * n + 40))
        commands = dict(forward=["diff", *files, "--forward"], both=["diff", *files],
                        offline=["offline", fx.offline(cls.root / "saved", dict(base=texts))],
                        renamed=["diff", renamed / "x-before.mir", renamed / "x-after.mir", "--forward"],
                        total=["diff", *files, "--forward", "--total"])
        cls.out = {k: cls.root / k for k in commands}
        each(lambda k: run(*commands[k], "--output", cls.out[k]), commands)

    def test_the_commands_make_one_claim(self):
        tables = {k: claims(self.out[k]) for k in ("forward", "both", "offline")}
        for name, (_, _, want) in self.cases.items():
            with self.subTest(name):
                rows = {k: t[name, FORWARD] for k, t in tables.items()}
                first = rows["forward"]
                self.assertEqual((first["status"], first["scope"]), (want, "Function"))
                for k, row in rows.items():
                    self.assertEqual([row[f] for f in FIELDS], [first[f] for f in FIELDS], k)
                    self.assertEqual(statements(self.out[k], row), statements(self.out["forward"], first), k)

    def test_names_and_places_have_no_meaning(self):
        first, other = claims(self.out["forward"]), claims(self.out["renamed"])
        self.assertEqual(first.keys(), other.keys())
        for key, row in first.items():
            with self.subTest(key[0]):
                self.assertEqual([other[key][f] for f in FIELDS], [row[f] for f in FIELDS])
                self.assertEqual(statements(self.out["renamed"], other[key]), statements(self.out["forward"], row))

    def test_another_request_is_another_claim(self):
        forward, both, total = (claims(self.out[k]) for k in ("forward", "both", "total"))
        for name in self.cases:
            with self.subTest(name):
                self.assertNotEqual(forward[name, FORWARD]["semanticKey"], total[name, FORWARD]["semanticKey"])
                back = statements(self.out["both"], both[name, REVERSE])
                self.assertTrue(back is None or back != statements(self.out["forward"], forward[name, FORWARD]))
        # The assertion makes the old side poison for a value above 8 bits. So the old side does not refine the new one.
        self.assertEqual(both["a_assertion", REVERSE]["status"], REFUTED)

    def test_strict_replay_accepts_each_command(self):
        for (name, out), answer in zip(self.out.items(), each(replayed, self.out.values())):
            with self.subTest(name):
                self.assertEqual(answer, Counter(x["status"] for x in native_report.functions(out).values()))


@fx.real_library_check
class Tampering(unittest.TestCase):
    """27D05. The forger has a correct proof of one pair and wants a proof of a pair with one change.

    The forged directory is the evidence of the changed pair, with the Lean file and the row of the proof.
    """

    @classmethod
    def setUpClass(cls):
        cls.root, cls.cases = folder(cls), cases.tampered()
        original = write(cls.root / "in-original", {n: x[0] for n, x in cls.cases.items()})
        changed = write(cls.root / "in-changed", {n: x[1] for n, x in cls.cases.items()})
        commands = dict(original=["diff", *original], changed=["diff", *changed, "--forward"], total=["diff", *original, "--forward", "--total"])
        each(lambda k: run(*commands[k], "--output", cls.root / k), commands)
        cls.rows = {k: claims(cls.root / k) for k in commands}

    def places(self, item):
        """The claim with the proof, and the claim that gets it."""
        where, key = dict(direction=("original", REVERSE), conclusion=("total", FORWARD)).get(item, ("changed", FORWARD))
        return ("original", self.rows["original"][item, FORWARD]), (where, self.rows[where][item, key])

    def test_the_pairs_have_their_verdicts(self):
        for item in self.cases:
            with self.subTest(item):
                (_, good), (_, bad) = self.places(item)
                self.assertEqual((good["status"], bad["status"]), (PROVED, REFUTED))
                self.assertNotEqual(good["semanticKey"], bad["semanticKey"])

    def test_no_altered_claim_inherits_the_proof(self):
        def attempt(item):
            (source, good), (target, bad) = self.places(item)
            if "claim" not in good:
                return None
            root = Path(tempfile.mkdtemp(dir=self.root))
            here = root / "row"

            text = native_report.claim(self.root / source, good)

            def claim_it(report):
                rows, = [run["functions"] for run in report["runs"] if item in run["functions"]]
                if item != "direction":
                    rows[item] = {k: v for k, v in good.items() if k != "function"}
                    return
                # The claim of the other direction is a part of the row, with a file of its own.
                back = rows[item]["reverse"]
                rows[item]["reverse"] = dict({k: good[k] for k in ("digest", "scope", "status", "theorem")}, claim=back["claim"],
                                             direction=REVERSE, basis="function-theorem", conclusion="behavioral_refinement")
                rows[item].update(status=PROVED, basis="two-function-theorems", conclusion="behavioral_equivalence")
            native_report.forged(self.root / target, here, "report.json", claim_it)
            (here / (bad if item == "direction" else good)["claim"]).write_text(text)
            return gmir("replay", "--strict", "--evidence", here)
        for item, answer in zip(self.cases, each(attempt, self.cases), strict=True):
            with self.subTest(item):
                self.assertIsNotNone(answer, "the original pair has no proof")
                self.assertEqual(native_report.rejected(answer), ("LEAN_REPLAY_REJECTED", "claim rejected"))


class Layout(unittest.TestCase):
    @fx.real_library_check
    def test_the_layout_of_another_target_has_no_claim(self):
        """A conversion of a vector needs the byte order, and LLVM has only one layout for the triple."""
        old = cases.body("%c:_(<8 x i16>) = G_BITCAST %a(<4 x i32>)\n%d:_(<4 x i32>) = G_BITCAST %c(<8 x i16>)\n"
                         "%r:_(<4 x i32>) = G_XOR %d, %b", "<4 x i32>")
        new = cases.body("%r:_(<4 x i32>) = G_XOR %b, %a", "<4 x i32>")
        root = folder(type(self))
        files = write(root / "in-little", dict(f=(old, new)))
        (root / "in-big").mkdir()
        big = []
        for path in files:
            text = path.read_text()
            self.assertEqual(text.count('datalayout = "e-'), 1)
            big.append(root / "in-big" / path.name)
            big[-1].write_text(text.replace('datalayout = "e-', 'datalayout = "E-'))
        for name, pair in (("little", files), ("big", big)):
            run("diff", *pair, "--forward", "--output", root / name)
        rows = [native_report.functions(root / name)["f"] for name in ("little", "big")]
        self.assertEqual(rows[0]["status"], PROVED)
        self.assertEqual((rows[1]["status"], rows[1]["reason"]), ("UNSUPPORTED", fx.BIG_ENDIAN))


@fx.real_library_check
class StrictCI(unittest.TestCase):
    """27D06: only a scope in which each unit is proved exits with 0."""

    def test_the_exit_codes(self):
        root = folder(type(self))
        table = cases.entries()
        good, bad = table["b_field"][:2], table["b_field_wrong"][:2]
        opaque = [[*x[:-2], "INLINEASM &nop, 1 /* sideeffect attdialect */", *x[-2:]] for x in good]
        scopes = dict(proved=(dict(f=good), 0), empty=(dict(f=(good[0], good[0])), 7), refuted=(dict(f=good, g=bad), 4),
                      partial=(dict(f=good, g=opaque), 6), unsupported=(dict(g=opaque), 3))
        files = {k: write(root / f"in-{k}", x) for k, (x, _) in scopes.items()}
        answers = each(lambda k: gmir("diff", *files[k], "--forward", "--strict-ci", "--output", root / k), scopes)
        for (name, (_, code)), done in zip(scopes.items(), answers, strict=True):
            with self.subTest(name):
                self.assertEqual(done.returncode, code, done.stdout[-1500:] + done.stderr[-1500:])


@fx.real_library_check
class PullRequest(unittest.TestCase):
    """27D08: the capture of LLVM pull request 253730. See pr_capture.py for what it shows and what it does not show."""

    def test_the_stored_capture_gives_the_same_statements(self):
        root = folder(type(self))
        before, after = pr_capture.sides()
        for name, text in before.items():
            self.assertNotEqual(text, after[name])
        data = live_repo.verify(fx.BIN, root, [after], initial=before, main=dict(README="A later commit of the main branch."))
        # `live_repo.verify` makes the strict replay.
        rows = {n: x for r in data["runs"] if r["comparison"] == "expected_mir_refines_input" for n, x in r["functions"].items()}
        for name in pr_capture.PROVED:
            with self.subTest(name):
                if name in pr_capture.LIMITS:
                    native_report.at_limit(self, rows[name], pr_capture.LIMITS[name])
                    continue
                self.assertEqual((rows[name]["status"], rows[name].get("scope")), (PROVED, "Function"), rows[name])

    def test_a_changed_record_is_found(self):
        name = "select-unmerge.mir"
        with mock.patch.dict(pr_capture.FILES, {name: "0" * 64}), self.assertRaisesRegex(ValueError, "not the file of the record"):
            pr_capture.sides()
        with self.assertRaisesRegex(ValueError, "does not have the hunk"):
            pr_capture.backwards("a\n", "@@ -1 +1,1 @@\n-x\n+y\n")


if __name__ == "__main__":
    unittest.main()
