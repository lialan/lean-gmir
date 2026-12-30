"""The final acceptance of Phase 2.7 that no other module has (27D03, 27D05, 27D06, 27D08).

* `Entries`: `diff`, `diff --forward` and `offline` make one claim about a pair of each package. Other names and another place of the
  files change nothing. The reverse direction and `--total` are other requests.
* `Tampering`: the proof of one pair in the evidence of a pair with one change. All digests are correct, and strict replay refuses it.
* `Cache`: a cold and a warm cache give one result, and a changed fact, layout or checker does not use an old proof.
* `StrictCI`: the exit code of a scope that is empty, unsupported, open, refuted or only partly proved.
* `PullRequest`: a stored capture of an LLVM pull request goes through the real `verify --pr` again.
"""
from collections import Counter
import json
import os
from pathlib import Path
import re
import shutil
import tempfile
import unittest
from unittest import mock

# This import gives the path of the product modules.
import native_report
import region_fixtures as fx
import acceptance_cases_27 as cases
import legal_pairs
import live_repo
import pr_capture
import proof
import region_replay
import regions
from flag_cases import PROVED, REFUTED
from region_core.canon import RegionError, loads
from slots import each, slot
from test_entry_parity import FIELDS, FORWARD, claims, replayed, statements
from test_region_replay import edit, rebuild, reseal
from test_regions import gmir

BASIS = dict(PROVED="function-theorem", REFUTED="function-refutation")
REVERSE = "base.before_refines_base.after"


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
    done = gmir(*args, env=env)
    if done.returncode:
        raise AssertionError(done.stdout[-3000:] + done.stderr[-3000:])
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
                self.assertEqual((first["status"], first["basis"]), (want, BASIS[want]))
                for k, row in rows.items():
                    self.assertEqual([row[f] for f in FIELDS], [first[f] for f in FIELDS], k)
                    self.assertEqual(statements(self.out[k], row), statements(self.out["forward"], first), k)

    def test_names_and_places_have_no_meaning(self):
        first, other = claims(self.out["forward"]), claims(self.out["renamed"])
        self.assertEqual(first.keys(), other.keys())
        for key, row in first.items():
            with self.subTest(key[0]):
                self.assertEqual([other[key][f] for f in ("status", "basis", "conclusion", "direction")],
                                 [row[f] for f in ("status", "basis", "conclusion", "direction")])
                # The two theorems are about equal programs.
                self.assertEqual(statements(self.out["renamed"], other[key])["theorem"], statements(self.out["forward"], row)["theorem"])

    def test_another_request_is_another_claim(self):
        forward, both, total = (claims(self.out[k]) for k in ("forward", "both", "total"))
        for name in self.cases:
            with self.subTest(name):
                rows = [forward[name, FORWARD], both[name, REVERSE], total[name, FORWARD]]
                self.assertEqual(len({x["semanticKey"] for x in rows}), 3)
                self.assertEqual([x["conclusion"] for x in rows], ["behavioral_refinement"] * 2 + ["total_on_admissible_inputs"])
                self.assertNotEqual(rows[0]["comparison"], rows[1]["comparison"])
        # The assertion makes the old side poison for a value above 8 bits. So the old side does not refine the new one.
        self.assertEqual(both["a_assertion", REVERSE]["status"], REFUTED)

    def test_strict_replay_accepts_each_command(self):
        for name, answer in zip(self.out, each(region_replay.strict, self.out.values())):
            with self.subTest(name):
                self.assertEqual(replayed(self, answer), Counter(x["status"] for x in claims(self.out[name]).values()))


@fx.real_library_check
class Tampering(unittest.TestCase):
    """27D05. The forger has a correct proof of one pair and wants a proof of a pair with one change.

    The forged directory has the MIR, graphs, contract and regions of the changed pair, and the composition, the theorem record and the
    certificates of the proof. Each digest is computed again, also those of the changed programs. So no digest protects the claim.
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
                self.assertEqual((good["status"], bad["status"]), (PROVED, "REGIONS_PROVED" if item == "conclusion" else REFUTED))
                self.assertNotEqual(good["semanticKey"], bad["semanticKey"])

    def graft(self, item):
        (source, good), (target, bad) = self.places(item)
        out = Path(tempfile.mkdtemp(dir=self.root)) / "out"
        shutil.copytree(self.root / target, out)
        here, there = out / bad["path"], self.root / source / good["path"]
        refutation = here / "refutation.json"
        # The programs of the changed pair have their digests in its refutation. The total request has the programs of the proof.
        known = loads((refutation if refutation.is_file() else there / "function.json").read_bytes())
        refutation.unlink(missing_ok=True)
        for path in there.iterdir():
            if path.name in ("composition.json", "function.json") or path.suffix in (".gmir", ".mir"):
                shutil.copy(path, here / path.name)
        contract = loads((here / "contract.json").read_bytes())
        edit(here, "composition.json", lambda d: d.update(graphs=known["graphs"], conclusion=contract["conclusion"]))
        # `reseal` sees another composition and makes the plan.
        edit(here, "function.json", lambda d: d.update({k: known[k] for k in ("graphs", "programs", "contractHash")}, composition="0" * 64,
                                                       conclusion=contract["conclusion"]))
        rebuild(here)
        return here

    def test_no_altered_claim_inherits_the_proof(self):
        def attempt(item):
            here = self.graft(item)
            try:
                return region_replay.strict(here)["status"]
            except (RegionError, proof.Rejected) as exc:
                return f"REJECTED: {exc}"
        for item, answer in zip(self.cases, each(attempt, self.cases), strict=True):
            with self.subTest(item):
                self.assertRegex(answer, "^REJECTED: ")
                self.assertNotRegex(answer, r"(?i)digest|stale|sha256|\w+Hash\b")

    def test_the_same_steps_keep_a_correct_claim(self):
        """The graft itself is no fault: the proof in its own claim is accepted after the same steps."""
        def attempt(item):
            row = self.rows["original"][item, FORWARD]
            out = Path(tempfile.mkdtemp(dir=self.root)) / "out"
            shutil.copytree(self.root / "original", out)
            here = out / row["path"]
            edit(here, "function.json", lambda d: d.update(composition="0" * 64))
            rebuild(here)
            return region_replay.strict(here)["status"]
        self.assertEqual(set(each(attempt, self.cases)), {"ACCEPTED"})

    @native_report.retired(native_report.DOCUMENTS)
    def test_another_semantic_version_is_refused(self):
        """The version of the checker, of the model and of the instruction table. The verdict and the proof are correct."""
        row = self.rows["original"]["source", FORWARD]

        def profile(change):
            def apply(here):
                for side in ("old", "new"):
                    edit(here, f"profile.{side}.json", change)
                rebuild(here)
            return apply
        changes = dict(checker=lambda here: reseal(here, checker="0" * 64),
                       model=profile(lambda d: d["semantics"].update(llvm="0" * 40)), pin=profile(lambda d: d.update(modelPin="0" * 40)),
                       table=profile(lambda d: d["provenance"].update(opcodeTable="0" * 64)),
                       semantic_profile=lambda here: rebuild(here, profile="gmir-pure-int-v2"))
        for name, change in changes.items():
            with self.subTest(name):
                out = Path(tempfile.mkdtemp(dir=self.root)) / "out"
                shutil.copytree(self.root / "original", out)
                with self.assertRaises((RegionError, proof.Rejected)):
                    change(out / row["path"])
                    region_replay.strict(out / row["path"])


@fx.real_library_check
class Cache(unittest.TestCase):
    """27D06. One cache for all runs. A stored proof changes no verdict and no statement."""

    @classmethod
    def setUpClass(cls):
        cls.root = folder(cls)
        table, changed = cases.entries(), cases.tampered()
        pairs = {n: table[n][:2] for n in ("a_assertion", "a_branch", "b_field", "c_lanes")}
        wrong = {n: table[n + "_wrong"][:2] for n in pairs}
        # Only a function that no other one uses.
        far = dict(pairs, unrelated=changed["target"][0])
        cls.inputs = {k: write(cls.root / f"in-{k}", x) for k, x in dict(first=pairs, wrong=wrong, far=far).items()}
        cls.env = {k: v for k, v in os.environ.items() if k not in ("GMIR_CACHE", "GMIR_CHUNK_CACHE")}
        cls.warm = dict(cls.env, GMIR_CACHE=str(cls.root / "proofs"), GMIR_CHUNK_CACHE=str(cls.root / "chunks"))
        each(lambda x: cls.diff(*x), (("alone", "first", cls.env), ("alone-wrong", "wrong", cls.env)))
        # The order is a part of the test: the changed facts come after the correct ones.
        for name, which in (("cold", "first"), ("warm", "first"), ("changed", "wrong"), ("extended", "far")):
            cls.diff(name, which, cls.warm)

    @classmethod
    def diff(cls, name, which, env):
        with slot():
            return run("diff", *cls.inputs[which], "--forward", "--output", cls.root / name, env=env)

    def report(self, name):
        return json.loads((self.root / name / "report.json").read_text())

    def test_cold_and_warm_runs_agree(self):
        first = claims(self.root / "alone")
        self.assertEqual({x["status"] for x in first.values()}, {PROVED})
        for name in ("cold", "warm", "extended"):
            rows = claims(self.root / name)
            for key, row in first.items():
                with self.subTest(f"{name}, {key[0]}"):
                    self.assertEqual([rows[key][f] for f in FIELDS], [row[f] for f in FIELDS])
                    # The graphs in the contract have the positions in the file, and `extended` has one more function there.
                    parts = ("theorem", "regions") if name == "extended" else ("theorem", "regions", "contract")
                    found, want = statements(self.root / name, rows[key]), statements(self.root / "alone", row)
                    self.assertEqual([found[k] for k in parts], [want[k] for k in parts])
        self.assertEqual(self.report("cold")["cache"]["hits"], 0)
        self.assertGreater(self.report("cold")["cache"]["misses"], 0)
        self.assertEqual((self.report("warm")["cache"]["hits"], self.report("warm")["cache"]["misses"]),
                         (self.report("cold")["cache"]["misses"], 0))
        self.assertGreaterEqual(self.report("extended")["cache"]["hits"], self.report("warm")["cache"]["hits"])

    def test_a_changed_fact_does_not_use_the_old_proof(self):
        """The regions below the assertion and the branch have an equal text. Their facts are different."""
        rows, alone = claims(self.root / "changed"), claims(self.root / "alone-wrong")
        self.assertEqual({k[0]: x["status"] for k, x in rows.items()}, dict.fromkeys(("a_assertion", "a_branch", "b_field", "c_lanes"), REFUTED))
        for key, row in rows.items():
            self.assertEqual([row[f] for f in FIELDS], [alone[key][f] for f in FIELDS])

    def test_another_layout_does_not_use_the_old_proof(self):
        """A conversion of a vector needs the byte order. The warm cache has its proof for little-endian."""
        old = cases.body("%c:_(<8 x i16>) = G_BITCAST %a(<4 x i32>)\n%d:_(<4 x i32>) = G_BITCAST %c(<8 x i16>)\n"
                         "%r:_(<4 x i32>) = G_XOR %d, %b", "<4 x i32>")
        new = cases.body("%r:_(<4 x i32>) = G_XOR %b, %a", "<4 x i32>")
        files = write(self.root / "in-little", dict(f=(old, new)))
        with slot():
            run("diff", *files, "--forward", "--output", self.root / "little", env=self.warm)
        self.assertEqual(claims(self.root / "little")["f", FORWARD]["status"], PROVED)
        (self.root / "in-big").mkdir()
        big = []
        for path in files:
            text = path.read_text()
            self.assertEqual(text.count('datalayout = "e-'), 1)
            big.append(self.root / "in-big" / path.name)
            big[-1].write_text(text.replace('datalayout = "e-', 'datalayout = "E-'))
        with slot():
            run("diff", *big, "--forward", "--output", self.root / "big", env=self.warm)
        row = self.report("big")["functions"]["f"]
        self.assertEqual(row["status"], PROVED)
        self.assertNotEqual(claims(self.root / "big")["f", FORWARD]["semanticKey"],
                            claims(self.root / "little")["f", FORWARD]["semanticKey"])

    def test_another_checker_does_not_read_the_cache(self):
        found, dag = {}, dict(rewrite="x")
        with mock.patch.dict(os.environ, GMIR_CACHE=str(self.root / "store")):
            for name, checker in (("first", "1"), ("other", "2"), ("again", "1")):
                with mock.patch.object(proof, "checker_digest", return_value=checker * 64):
                    batch = regions.Batch(self.root, "diff")
                found[name] = batch.store.get("a" * 64, dag)
                if name == "first":
                    batch.store.put("a" * 64, dag, PROVED, "c")
                batch.store.release()
        self.assertEqual((found["first"], found["other"], found["again"]["certificate"]), (None, None, "c"))

    def test_strict_replay_accepts_each_run(self):
        names = "cold", "warm", "changed", "extended"
        for name, answer in zip(names, each(region_replay.strict, [self.root / n for n in names])):
            self.assertEqual(replayed(self, answer), Counter(x["status"] for x in claims(self.root / name).values()), name)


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
        data = live_repo.verify(fx.ROOT / ".lake/build/bin/gmir", root, [after], initial=before, main=dict(README="A later commit of the main branch."))
        out = Path(data["output"])
        report = json.loads((out / "report.json").read_text())
        rows = {n: x for r in report["runs"] for n, x in r["functions"].items()}
        self.assertEqual({n: x["status"] for n, x in rows.items()}, dict.fromkeys(pr_capture.REWRITES, "SLICE_PROVED"))
        self.assertEqual({r["source"] for r in report["runs"]}, {"MIR input vs patched FileCheck expectation"})
        self.assertEqual({x["scope"] for x in rows.values()} & {"Function"}, set())
        self.assertEqual({n: x["forward"]["rewriteSHA256"] for n, x in rows.items()}, pr_capture.REWRITES)
        answer = region_replay.strict(out)
        self.assertEqual(replayed(self, answer), Counter(PROVED=len(rows)))

    def test_a_changed_record_is_found(self):
        name = "select-unmerge.mir"
        with mock.patch.dict(pr_capture.FILES, {name: "0" * 64}), self.assertRaisesRegex(ValueError, "not the file of the record"):
            pr_capture.sides()
        with self.assertRaisesRegex(ValueError, "does not have the hunk"):
            pr_capture.backwards("a\n", "@@ -1 +1,1 @@\n-x\n+y\n")


if __name__ == "__main__":
    unittest.main()
