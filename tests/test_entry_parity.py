"""One meaning for each production entry point (Phase 2.6, section 12).

`Examples` gives the same pairs to `diff`, `diff --forward`, `offline`, `verify --pr` and `verify FILE`. The pairs
use flags, shifts, divisions, choices, instructions with two results and bit fields. `Compiler` gives the output of
a real pass in `pass` to `diff` and `offline`.

The function commands must make the same claim: the same semantic key, theorem and verdict. The commands for local
statements must make the same statement for one example, and their verdict must agree with the function verdict.
"""
from collections import Counter
from functools import partial
import json
from pathlib import Path
import re
import shutil
import tempfile
import unittest

import live_repo
import native_report
import region_fixtures as fx
import gisel
import proof
import region_memory
import region_program
import region_replay
import region_unread
from region_core.canon import digest
from slots import each, slot
from test_region_replay import edit
from test_regions import gmir

FORWARD = "base.after_refines_base.before"
REVERSE = "base.before_refines_base.after"
FIELDS = ("semanticKey", "status", "basis", "conclusion", "direction")
SUM = "%s:_(i32), %c:_(i1) = G_UADDO %x, %y\n%e:_(i32) = G_ZEXT %c(i1)\n%r:_(i32) = G_XOR %s, %e"
HALVES = "%l:_(i16), %h:_(i16) = G_UNMERGE_VALUES %x(i32)\n%r:_(i32) = G_MERGE_VALUES {}"
# Name to (old code, new code, verdict). The result is %r.
EXAMPLES = dict(
    flag_removed=("%r = nuw G_ADD %x, %y", "%r = G_ADD %y, %x", "PROVED"),
    flag_added=("%r = G_ADD %x, %y", "%r = nsw G_ADD %x, %y", "REFUTED"),
    shift_masked=("%r = G_SHL %x, %y(i32)", "%m = G_AND %y, #31\n%r = G_SHL %x, %m(i32)", "PROVED"),
    shift_unmasked=("%m = G_AND %y, #31\n%r = G_LSHR %x, %m(i32)", "%r = G_LSHR %x, %y(i32)", "REFUTED"),
    division_masked=("%r = G_UREM %x, #8", "%r = G_AND %x, #7", "PROVED"),
    division_rounded=("%r = G_SDIV %x, #2", "%o = COPY #1\n%r = G_ASHR %x, %o(i32)", "REFUTED"),
    choice_shared=("%f = G_FREEZE %x\n%r = G_ADD %f, %f", "%f = G_FREEZE %x\n%o = COPY #1\n%r = G_SHL %f, %o(i32)", "PROVED"),
    results=(SUM, "%s = G_ADD %x, %y\n%c:_(i1) = G_ICMP intpred(ult), %s(i32), %x\n%e:_(i32) = G_ZEXT %c(i1)\n"
                  "%r = G_XOR %s, %e", "PROVED"),
    results_wrong=(SUM, "%s = G_ADD %x, %y\n%c:_(i1) = G_ICMP intpred(ule), %s(i32), %x\n%e:_(i32) = G_ZEXT %c(i1)\n"
                        "%r = G_XOR %s, %e", "REFUTED"),
    carry=("%s:_(i32), %c:_(i1) = G_UADDO %x, %y\n%r:_(i32) = G_ZEXT %c(i1)",
           "%s = G_ADD %x, %y\n%c:_(i1) = G_ICMP intpred(ult), %s(i32), %y\n%r:_(i32) = G_ZEXT %c(i1)", "PROVED"),
    field=("%h:_(i16) = G_EXTRACT %x(i32), 16\n%r:_(i32) = G_ZEXT %h(i16)", "%o = COPY #16\n%r = G_LSHR %x, %o(i32)", "PROVED"),
    bits=(HALVES.format("%l(i16), %h(i16)"), "%r = G_OR %x, #0", "PROVED"),
    bits_swapped=(HALVES.format("%h(i16), %l(i16)"), "%r = G_OR %x, #0", "REFUTED"))
# GenericOpcodes.td orders both unmerge results and merge operands from low to high.
# The local reader still lacks this freeze form and the search cannot prove the two results in one word.
NO_LOCAL = dict(choice_shared="UNSUPPORTED", results="UNKNOWN")


def setUpModule():
    # The subject is the evidence of each command and its strict replay.
    fx.real_library_checks()


def expectation(lines):
    """FileCheck lines for a body, as update_mir_test_checks.py writes them."""
    def defined(m):
        return re.sub(r"%(\d+):", r"[[V\1:%[0-9]+]]:", m[0])
    out = []
    for line in lines:
        left, sep, right = line.partition(" = ")
        if left.startswith("%"):
            line = re.sub(r"%\d+:", defined, left) + sep + re.sub(r"%(\d+)", r"[[V\1]]", right)
        else:
            line = re.sub(r"%(\d+)", r"[[V\1]]", line)
        out.append(line)
    return out


def live_test(pairs):
    """A MIR test of LLVM with one function for each pair: the input, and the expected output in comments."""
    text = "# RUN: llc -mtriple=amdgcn -mcpu=gfx1250 -run-pass=amdgpu-prelegalizer-combiner %s -o - | FileCheck %s\n"
    for name, (old, new) in pairs.items():
        first, *rest = ["liveins: $vgpr0, $vgpr1", "{{  $}}", *expectation(new)]
        text += (f"---\nname: {name}\nbody: |\n  bb.0:\n    liveins: $vgpr0, $vgpr1\n"
                 f"    ; CHECK-LABEL: name: {name}\n    ; CHECK: {first}\n"
                 + "".join(f"    ; CHECK-NEXT: {x}\n" for x in rest) + "".join(f"    {x}\n" for x in old) + "...\n")
    return text


def claims(out, name=None):
    """The claims of one evidence directory by function and comparison."""
    rows = json.loads((out / "run.json").read_text())["manifests"]
    return {(x["function"], x["comparison"]): x for x in rows if name in (None, x["function"])}


def statements(out, claim):
    """The theorem of a function claim and the typed statements of its regions."""
    here = out / claim["path"]
    records = json.loads((here / "instances.json").read_text())["instances"]
    # A claim has exactly one of these files, and an open function has none.
    found = [json.loads((here / name).read_text()) for name in ("function.json", "refutation.json") if (here / name).is_file()]
    assert len(found) == (claim["status"] in ("PROVED", "REFUTED")), (claim, len(found))
    return dict(theorem=[(x["theorem"], x["programs"]) for x in found],
                contract=json.loads((here / "contract.json").read_text()),
                regions=[(x["statementKey"], x["dag"], x["status"]) for x in records])


def replayed(test, answer):
    """Strict replay accepts the output and each verdict in it. Return the number of claims of each status.

    A local statement without a verdict has no certificate, so its row is NO_EVIDENCE.
    """
    test.assertEqual(answer["status"], "ACCEPTED")
    for x in answer["manifests"]:
        want = {"ACCEPTED"} if x["claim"]["status"] in ("PROVED", "REFUTED") else {"ACCEPTED", "NO_EVIDENCE"}
        test.assertIn(x["status"], want, x)
    return Counter(x["claim"]["status"] for x in answer["manifests"])


class Examples(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        cls.pairs = {n: tuple(fx.block(code, "%r") for code in case[:2]) for n, case in EXAMPLES.items()}
        texts = {k: fx.module({n: p[i] for n, p in cls.pairs.items()}) for i, k in enumerate(("before", "after"))}
        for k, text in texts.items():
            (cls.root / (k + ".mir")).write_text(text)
        files = [cls.root / (k + ".mir") for k in texts]
        commands = dict(both=["diff", *files], forward=["diff", *files, "--forward"],
                        offline=["offline", fx.offline(cls.root / "saved", dict(base=texts))])

        def run(item):
            name, args = item
            result = gmir(*args, "--output", cls.root / name)
            assert result.returncode == 0, result.stderr
            return cls.root / name

        def live():
            (cls.root / "live").mkdir()
            data = live_repo.verify(gisel.BIN, cls.root / "live", [
                {"llvm/test/CodeGen/AMDGPU/GlobalISel/parity.mir": live_test(cls.pairs)}], target="AMDGPU")
            return Path(data["output"])
        cls.out = dict(zip((*commands, "pr"), each(lambda f: f(), (*(partial(run, x) for x in commands.items()), live))))
        cls.live = json.loads((cls.out["pr"] / "report.json").read_text())["runs"][0]["functions"]
        # `verify FILE` gets the statements that `verify --pr` made.
        cls.files = {}
        for name in EXAMPLES.keys() - NO_LOCAL.keys():
            cls.files[name] = cls.root / f"{name}.mir"
            shutil.copy(cls.out["pr"] / cls.live[name]["forward"]["rewrite"], cls.files[name])
        cls.out["local"] = cls.root / "local"
        with slot():
            cls.local = gmir("verify", *cls.files.values(), "--output", cls.out["local"])
        assert cls.local.returncode == 0, cls.local.stderr

    def test_the_function_commands_make_one_claim(self):
        tables = {k: claims(self.out[k]) for k in ("both", "forward", "offline")}
        for name, (_, _, want) in EXAMPLES.items():
            with self.subTest(name):
                rows = {k: t[name, FORWARD] for k, t in tables.items()}
                first = rows["forward"]
                self.assertEqual((first["status"], first["basis"]),
                                 (want, dict(PROVED="function-theorem", REFUTED="function-refutation")[want]))
                for k, row in rows.items():
                    self.assertEqual([row[f] for f in FIELDS], [first[f] for f in FIELDS], k)
                    self.assertEqual(statements(self.out[k], row), statements(self.out["forward"], first), k)

    def test_the_local_commands_make_one_statement(self):
        """`verify --pr` extracts a statement from the test file. `verify FILE` and the project reader get its text."""
        for name, (_, _, want) in EXAMPLES.items():
            with self.subTest(name):
                row = self.live[name]
                if name in NO_LOCAL:
                    self.assertEqual(row["status"], NO_LOCAL[name])
                else:
                    self.assertEqual((row["status"], row["forward"]["replay"]), (want, "ACCEPTED"), row)
        results = json.loads(self.local.stdout)["results"]
        self.assertEqual(len(results), len(EXAMPLES) - len(NO_LOCAL))
        for name, row in zip(self.files, results, strict=True):
            with self.subTest(name):
                self.assertEqual((row["status"], row["semanticKey"]), (EXAMPLES[name][2], self.live[name]["semanticKey"]))
                # The statement of the live path is the one that the slice reader makes from the two bodies.
                _, dag, layout = proof.read_rewrite(self.files[name].read_text())
                self.assertEqual(proof.semantic_key(dag, layout, "rewrite_refinement"), row["semanticKey"])

    def test_strict_replay_accepts_each_command(self):
        answers = dict(zip(self.out, each(region_replay.strict, self.out.values())))
        self.assertEqual(answers.keys(), {"both", "forward", "offline", "pr", "local"})
        for name, answer in answers.items():
            with self.subTest(name):
                # One claim for each function and comparison, or one for each local statement.
                self.assertEqual(replayed(self, answer), Counter(x["status"] for x in claims(self.out[name]).values()) if name != "local" else
                                 Counter(EXAMPLES[n][2] for n in self.files))

        # Check bit order in each direction independently of the aggregate counts.
        out = self.out["both"]
        index = claims(out)
        checked = {row["evidence"]: row for row in answers["both"]["manifests"]}
        for name, want, basis in (("bits", "PROVED", "function-theorem"),
                                  ("bits_swapped", "REFUTED", "function-refutation")):
            for comparison in (FORWARD, REVERSE):
                with self.subTest(name, comparison=comparison):
                    claim = index[name, comparison]
                    self.assertEqual((claim["status"], claim["basis"]), (want, basis))
                    row = checked[str(out / claim["path"])]
                    self.assertEqual((row["status"], row["function"]["scope"], row["function"]["status"]),
                                     ("ACCEPTED", "Function", want))


class UnreadChoices(unittest.TestCase):
    def run_diff(self, texts, *options):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        files = [root / "before.mir", root / "after.mir"]
        for path, text in zip(files, texts, strict=True):
            path.write_text(text)
        out = root / "out"
        run = gmir("diff", *files, *options, "--output", out)
        native_report.completed(run)
        return out

    def test_float_with_wide_unread_vector(self):
        import float_pairs
        from test_float_joined import ARITHMETIC, JOINT, SHARED_FMAD

        pad = "%pad:_(<2 x i256>) = G_IMPLICIT_DEF"
        cases = {}
        for name, table in (("fadd_wrong", ARITHMETIC), ("nnan_wrong_store", JOINT)):
            old, new, *mode = table[name]
            cases[name] = old, [pad, *new], *mode
        square, literal, want = SHARED_FMAD
        cases["shared_fmad"] = [pad, *square], literal, want
        out = self.run_diff(float_pairs.snapshots(cases))
        index = claims(out)
        self.assertEqual(set(index), {(name, d) for name in cases for d in (FORWARD, REVERSE)})
        replay = region_replay.strict(out)
        self.assertEqual(replayed(self, replay), Counter(REFUTED=2 * len(cases)))
        checked = {Path(row["evidence"]): row for row in replay["manifests"]}
        for (name, direction), claim in index.items():
            with self.subTest(name, direction=direction):
                folder = out / claim["path"]
                row = checked[folder]
                self.assertEqual((claim["status"], claim["basis"]), ("REFUTED", "function-refutation"))
                self.assertEqual((row["status"], row["function"]["scope"], row["function"]["status"]),
                                 ("ACCEPTED", "Function", "REFUTED"))
                doc = json.loads((folder / "refutation.json").read_bytes())
                graphs = {s: json.loads((folder / f"graph.{s}.json").read_bytes()) for s in ("old", "new")}
                if name == "nnan_wrong_store":
                    request = json.loads((folder / "contract.json").read_bytes())
                    programs, _ = region_memory.programs(graphs, request, refute=True)
                    self.assertTrue(doc["theorem"].startswith("GMIR.FPMemoryProgram.RefutedIdleOn "))
                    coins, = doc["memory"]["coins"]
                else:
                    programs = region_program.programs(graphs)
                    self.assertTrue(doc["theorem"].startswith("GMIR.FPProgram.RefutedOn "))
                    self.assertTrue(doc["ends"]["old"]["every"])
                    coins, = doc["ends"]["new"]["coins"]
                self.assertEqual(doc["programs"], {s: digest(p.echo()) for s, p in programs.items()})
                # The shared FMAD still reads its own pick after the two unused lanes.
                padded = "new" if direction == (REVERSE if name == "shared_fmad" else FORWARD) else "old"
                body = programs[padded].blocks[0][0]
                self.assertEqual([i[1] for i in body if i[0] == "pick"],
                                 [256, 256, 32] if name == "shared_fmad" else [256, 256])
                self.assertEqual(region_unread.unread(programs[padded].blocks), sorted(i[2] for i in body[:2]))
                if padded == "new":
                    self.assertEqual(len(coins), len(body))
                    self.assertEqual(coins[:2], [0, 0])


@unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
class Compiler(unittest.TestCase):
    """The before and after output of a real pass, first through `pass`, then as files."""
    PASS = "amdgpu-prelegalizer-combiner"
    OPEN = {"division_rounded"}     # The search has no proof for the signed division by a power of two.

    def test_the_output_of_a_pass(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            functions = {n: fx.block(case[0], "%r") for n, case in EXAMPLES.items()}
            functions = {n: [*lines, "SI_RETURN implicit $vgpr0"] for n, lines in functions.items()}
            (root / "input.mir").write_text(fx.module(functions, legalized=False))
            command = f"llc -mtriple=amdgcn-amd-amdhsa -mcpu=gfx1250 -mattr=+wavefrontsize32 -run-pass={self.PASS} %s"
            run = gmir("pass", root / "input.mir", "--llc", fx.LLC, "--run", command, "--output", root / "pass")
            self.assertEqual(run.returncode, 0, run.stderr)
            sides = {k: (root / f"pass/0-{side}.mir").read_text() for k, side in (("before", "base"), ("after", "head"))}
            for k, side in sides.items():
                (root / f"{k}.mir").write_text(side)
            commands = dict(diff=["diff", root / "before.mir", root / "after.mir", "--forward"],
                            offline=["offline", fx.offline(root / "saved", dict(base=sides), name=self.PASS)])
            for result in each(lambda x: gmir(*x[1], "--output", root / x[0]), commands.items()):
                self.assertEqual(result.returncode, 0, result.stderr)
            tables = {k: claims(root / k) for k in ("pass", "diff", "offline")}
            changed = {k for k, row in tables["pass"].items() if row["status"] != "NO_GMIR_CHANGE"}
            self.assertGreaterEqual(len(changed), 2, tables["pass"])
            for key in changed:
                with self.subTest(key[0]):
                    rows = {k: t[key] for k, t in tables.items()}
                    self.assertEqual(rows["pass"]["status"], "UNKNOWN" if key[0] in self.OPEN else "PROVED")
                    for k, row in rows.items():
                        self.assertEqual([row[f] for f in FIELDS], [rows["pass"][f] for f in FIELDS], k)
                        self.assertEqual(statements(root / k, row), statements(root / "pass", rows["pass"]), k)
            answers = dict(zip(tables, each(lambda k: region_replay.strict(root / k), tables)))
            for k, answer in answers.items():
                with self.subTest(k):
                    self.assertEqual(replayed(self, answer), Counter(x["status"] for x in tables[k].values()))


if __name__ == "__main__":
    unittest.main()
