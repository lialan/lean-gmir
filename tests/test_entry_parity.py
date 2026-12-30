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
from unittest.mock import patch

import field_cases
import live_repo
import native_report
import object_cases
import refinement_cases
import region_fixtures as fx
import gisel
import proof
import region_memory
import region_program
import region_replay
import region_unread
from region_core.canon import digest
from slots import each, slot
from test_region_replay import edit, reseal
from test_regions import RETURN, gmir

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
            # The unsupported freeze has no diagnostic compiler in this test-only repository.
            data = live_repo.verify(gisel.BIN, cls.root / "live", [
                {"llvm/test/CodeGen/AMDGPU/GlobalISel/parity.mir": live_test(cls.pairs)}], tools={})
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
    def check_pair(self, name, old, new, expected, *options, after=2, module=fx.module, width=16):
        # Keep existing register names and frame references intact.
        padded = type(old)([*old[:after], f"%pad:_(<2 x i{width}>) = G_IMPLICIT_DEF", *old[after:]])
        return self.check_texts(name, [module({name: body}) for body in (padded, new)], expected, width, *options)

    def run_diff(self, texts, *options):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        files = [root / "before.mir", root / "after.mir"]
        for path, text in zip(files, texts, strict=True):
            path.write_text(text)
        out = root / "out"
        run = gmir("diff", *files, *options, "--output", out)
        native_report.completed(run)
        return out

    def checked_directions(self, texts, expected, *options):
        """Check each function and its replay against the same two original programs."""
        out = self.run_diff(texts, *options)
        index = claims(out)
        rows = native_report.functions(out)
        replay = region_replay.strict(out)
        self.assertEqual(replayed(self, replay), Counter(w for pair in expected.values() for w in pair))
        checked = {Path(row["evidence"]): row for row in replay["manifests"]}
        self.assertEqual(set(index), {(n, d) for n in expected for d in (FORWARD, REVERSE)})
        for name, pair in expected.items():
            for direction, want in zip((FORWARD, REVERSE), pair, strict=True):
                claim = index[name, direction]
                folder = out / claim["path"]
                row = checked[folder]
                record, basis = ("function", "function-theorem") if want == "PROVED" else ("refutation", "function-refutation")
                self.assertEqual((claim["status"], claim["basis"]), (want, basis), claim)
                result = rows[name]["forward" if direction == FORWARD else "reverse"]
                self.assertEqual((result["scope"], result["status"], result["basis"]), ("Function", want, basis), result)
                self.assertEqual((row["status"], row["function"]["scope"], row["function"]["status"]),
                                 ("ACCEPTED", "Function", want), row)
                doc = json.loads((folder / f"{record}.json").read_bytes())
                self.assertEqual(row["function"]["theorem"], doc["theorem"])
                graphs = {s: json.loads((folder / f"graph.{s}.json").read_bytes()) for s in ("old", "new")}
                programs = region_program.programs(graphs)
                self.assertEqual(doc["programs"], {s: digest(p.echo()) for s, p in programs.items()})
                yield name, direction, folder, programs, doc

    def check_texts(self, name, texts, expected, width, *options, padded=("old", "new")):
        records = list(self.checked_directions(texts, {name: (expected, expected)}, *options))
        pair = []
        for (_, _, folder, programs, doc), side in zip(records, padded, strict=True):
            picks = [i[:2] for i in programs[side].blocks[0][0] if i[0] == "pick"]
            self.assertEqual(picks, [("pick", width)] * 2)
            if expected == "REFUTED":
                self.assertTrue(doc["ends"]["old"]["every"])
            pair.append((folder, programs[side], doc))
        return tuple(pair)

    def cycle_directions(self, name, old, new):
        for options in ((), ("--total",)):
            pair = self.check_pair(name, old, new, "REFUTED", *options, after=3)
            for (folder, program, doc), loop, ret in zip(pair, ("new", "old"), ("old", "new"), strict=True):
                if options:
                    self.assertEqual(doc["conclusion"], "total_on_admissible_inputs")
                self.assertEqual(doc["ends"][ret]["kind"], "returns")
                cycle = doc["ends"][loop]
                self.assertEqual(cycle["kind"], "diverges")
                self.assertGreater(cycle["period"], 0)
                self.assertTrue(cycle["keep"])
                yield folder, program, doc, loop, bool(options)

    @native_report.retired(native_report.DOCUMENTS)
    def test_target_cycle_with_unread_vector(self):
        old, new = refinement_cases.build()["a08_forever"]
        for folder, _, doc, loop, total in self.cycle_directions("padded_forever", old, new):
            claim = "Total" if total else "RefinesOn"
            self.assertTrue(doc["theorem"].startswith(f"¬ GMIR.ChoiceProgram.{claim} "))
            # A repeated block without its branch condition does not certify divergence.
            edit(folder, "refutation.json", lambda d: d["ends"][loop].update(keep=[]))
            reseal(folder)
            with self.assertRaisesRegex(proof.Rejected, "Lean did not confirm"):
                region_replay.strict(folder)

    @native_report.retired(native_report.DOCUMENTS)
    def test_dynamic_field_with_cycle_and_unread_vector(self):
        old, new = refinement_cases.build()["a08_forever"]
        at = old.index("%1:_(i32) = G_CONSTANT i32 0")
        old[at:at + 1] = ["%3:_(i32) = G_CONSTANT i32 15", "%4:_(i32) = G_AND %0, %3",
                          "%5:_(i32) = G_CONSTANT i32 4", "%1:_(i32) = G_UBFX %0, %4(i32), %5"]
        for folder, program, doc, _, total in self.cycle_directions("padded_extract", old, new):
            claim = "TotalRefutedInRangeAt" if total else "RefutedInRangeAt"
            self.assertTrue(doc["theorem"].startswith(f"GMIR.ChoiceProgram.{claim} "))
            self.reject_missing_offset(folder, program)

    @native_report.retired(native_report.DOCUMENTS)
    def test_frame_offsets_with_unread_vector(self):
        case = object_cases.build()["frame_offsets"]
        for folder, _, doc in self.check_pair("padded_frame", *case, module=object_cases.module):
            frame, = doc["inputs"]
            self.assertTrue(frame.startswith("$object.frame."))
            edit(folder, "refutation.json", lambda d: d["inputs"].update({frame: 0}))
            reseal(folder)
            with self.assertRaisesRegex(proof.Rejected, "object layout: address"):
                region_replay.strict(folder)

    @native_report.retired(native_report.DOCUMENTS)
    def test_shared_fmad_with_unread_vector(self):
        import float_pairs
        from test_float_joined import SHARED_FMAD

        square, literal, _ = SHARED_FMAD
        padded = ["%pad:_(<2 x i16>) = G_IMPLICIT_DEF", *literal]
        texts = float_pairs.snapshots({"padded_fmad": (square, padded, False)})
        forward, reverse = self.check_texts("padded_fmad", texts, "REFUTED", 16, padded=("new", "old"))
        for _, _, doc in (forward, reverse):
            self.assertTrue(doc["theorem"].startswith("GMIR.FPProgram.RefutedOn "))
        self.assertEqual(forward[2]["ends"]["new"]["coins"], [[]])

    @native_report.retired(native_report.DOCUMENTS)
    def test_shared_fmad_proof_with_unread_vector(self):
        import float_pairs
        from test_float_joined import EXPANDED

        old, new, want, mode = EXPANDED["fmad_same"]
        padded = ["%pad:_(<2 x i16>) = G_IMPLICIT_DEF", *old]
        texts = float_pairs.snapshots({"fmad_same": (padded, new, want, mode)})
        for _, direction, _, programs, doc in self.checked_directions(texts, {"fmad_same": ("PROVED", "PROVED")}):
            self.assertTrue(doc["theorem"].startswith("GMIR.FPProgram.RefinesOn "))
            for side, program in programs.items():
                body, _ = program.blocks[0]
                offset = 2 if side == ("old" if direction == FORWARD else "new") else 0
                self.assertEqual([i[1] for i in body if i[0] == "pick"], [16] * offset + [32])
                self.assertEqual(region_unread.unread(program.blocks), sorted(i[2] for i in body[:offset]))
                pick, mul, add = body[offset:offset + 3]
                self.assertEqual((mul[1:4], add[1:4]), ((mode, mode, "mul"), (mode, mode, "add")))
                self.assertEqual(mul[7:], (pick[2],) * 3)
                self.assertEqual(add[7:], (mul[6], pick[2], pick[2]))

    @native_report.retired(native_report.DOCUMENTS)
    def test_total_with_unread_vectors(self):
        import fact_cases
        import flag_cases

        pad = "%99:_(<2 x i32>) = G_IMPLICIT_DEF"
        pairs = {"add_nuw_drop": flag_cases.build()["add_nuw_drop"][:2],
                 "a04_disjoint": refinement_cases.build()["a04_disjoint"]}
        fields = field_cases.build()
        for name in ("dynamic_field_sign", "ubfx_dynamic_offset_wrong_size"):
            pairs[name] = fields[name][:2]
        for name, (old, new) in pairs.items():
            old.insert(len(old) if name == "add_nuw_drop" else -1, pad)
            old.append(RETURN)
            new.append(RETURN)
        adjacent = fx.pairs()
        for name, outputs in (("two_adjacent", 1), ("two_consumers_wrong", 2)):
            pairs[name] = adjacent[name]
            pairs[name][0].insert(-outputs, pad)
        pairs["extend_ult_128"] = fact_cases.build()["extend_ult_128"][:2]
        for body in pairs["extend_ult_128"]:
            body.insert(-1, pad)
        texts = [fx.module({n: p[k] for n, p in pairs.items()}) for k in (0, 1)]
        expected = dict.fromkeys(pairs, ("REFUTED", "REFUTED"))
        expected.update(add_nuw_drop=("PROVED", "REFUTED"), extend_ult_128=("PROVED", "PROVED"),
                        two_adjacent=("PROVED", "PROVED"))
        for name, direction, folder, programs, doc in self.checked_directions(texts, expected, "--total"):
            self.assertEqual(doc["conclusion"], "total_on_admissible_inputs")
            self.assertIn("GMIR.ChoiceProgram.Total", doc["theorem"])
            padded = programs["old" if direction == FORWARD else "new"]
            self.assertEqual(len(region_unread.unread(padded.blocks)), 2)
            if "composition" in doc:
                composition = json.loads((folder / "composition.json").read_bytes())
                self.assertEqual(len(composition["termination"]["facts"]), len(programs["old"].blocks))
                if name == "extend_ult_128":
                    self.assertTrue(composition["contexts"])
                    edit(folder, "composition.json", lambda d: d["termination"]["facts"][0].update(stage=0))
                    reseal(folder)
                    with self.assertRaisesRegex(proof.Rejected, "Lean rejected the composition"):
                        region_replay.strict(folder)
            else:
                self.assertTrue(doc["ends"]["old"]["every"])
                if name in fields:
                    self.assertIn("TotalRefutedInRange", doc["theorem"])
                    if direction == FORWARD:
                        self.reject_missing_offset(folder, padded)

    @native_report.retired(native_report.DOCUMENTS)
    def test_total_smin_with_unread_vectors(self):
        pad = "%pad:_(<2 x i32>) = G_IMPLICIT_DEF"
        texts = [fx.module({"padded_smin": [*fx.block(f"{pad}\n{code}", "%r", entry=1), RETURN]})
                 for code in ("%r = G_SMIN %x, #0", "%r = G_SMIN %x, #1")]
        expected = {"padded_smin": ("REFUTED", "REFUTED")}
        for _, _, _, programs, doc in self.checked_directions(texts, expected, "--total"):
            self.assertEqual(doc["conclusion"], "total_on_admissible_inputs")
            self.assertTrue(doc["theorem"].startswith("¬ GMIR.ChoiceProgram.Total "))
            self.assertTrue(doc["ends"]["old"]["every"])
            self.assertTrue(0 < doc["inputs"]["$vgpr0"] < 1 << 31)
            for program in programs.values():
                picks = [i for i in program.blocks[0][0] if i[0] == "pick"]
                self.assertEqual([i[1] for i in picks], [32, 32])
                self.assertEqual(region_unread.unread(program.blocks), sorted(i[2] for i in picks))

    @native_report.retired(native_report.DOCUMENTS)
    def test_partly_read_and_mixed_choices(self):
        import choice_cases
        import legal_mir
        import vector_cases

        mixed = fx.block("""%v:_(<8 x i1>) = G_IMPLICIT_DEF
%x:_(i1) = G_CONSTANT i1 true
%a:_(i2) = G_ANYEXT %x(i1)
%r = G_ZEXT %a(i2)""", "%r", entry=0)
        lane = fx.block("""%v:_(<2 x i8>) = G_IMPLICIT_DEF
%i = G_CONSTANT i32 1
%a:_(i8) = G_EXTRACT_VECTOR_ELT %v(<2 x i8>), %i(i32)
%b = G_ZEXT %a(i8)
%r = G_ADD %b, %i""", "%r", entry=0)

        def branch(body):
            # The other PHI edge reads a wide choice even though the guard is true.
            return ["bb.0:", "successors: %bb.1, %bb.2", "%5:_(i1) = G_CONSTANT i1 true",
                    "G_BRCOND %5(i1), %bb.1", "G_BR %bb.2", "bb.1:", "successors: %bb.3", *body, "G_BR %bb.3",
                    "bb.2:", "successors: %bb.3", "%6:_(i32) = G_IMPLICIT_DEF", "G_BR %bb.3",
                    "bb.3:", "%7:_(i32) = G_PHI %4(i32), %bb.1, %6(i32), %bb.2", "$vgpr0 = COPY %7(i32)"]

        pairs = dict(mixed=(mixed, fx.block("%r = G_CONSTANT i32 2", "%r", entry=0)),
                     lane=(lane, fx.block("%r = G_CONSTANT i32 0", "%r", entry=0)),
                     branch=(branch(lane[:-1]), branch(["%4:_(i32) = G_CONSTANT i32 0"])),
                     carry=choice_cases.production(choice_cases.build())["d03_other_carry"][:2],
                     freeze=vector_cases.choices()["c03_splat_to_two_freezes"][:2])
        pairs["carry"][0].insert(-1, "%99:_(<2 x i32>) = G_IMPLICIT_DEF")
        pairs["freeze"][0].insert(-1, "%99:_(<4 x i2>) = G_IMPLICIT_DEF")
        texts = [legal_mir.module({n: p[k] for n, p in pairs.items()}) for k in (0, 1)]
        expected = {n: ("REFUTED", "PROVED" if n in ("carry", "freeze") else "REFUTED") for n in pairs}
        for name, direction, _, programs, _ in self.checked_directions(texts, expected):
            self.assertFalse(region_unread.only_unread_picks(programs))
            program = programs["old" if direction == FORWARD else "new"]
            picks = [i for body, _ in program.blocks for i in body if i[0] == "pick"]
            count = dict(mixed=8, lane=2, branch=3, carry=2, freeze=4)[name]
            self.assertEqual(len(picks), count)
            idle = picks[:1] if name in ("lane", "branch") else picks
            self.assertEqual(region_unread.unread(program.blocks), sorted(i[2] for i in idle))

    @native_report.retired(native_report.DOCUMENTS)
    def test_layout_with_unread_vectors(self):
        cases = object_cases.build()
        pairs = {n: cases[n] for n in ("frame_offsets", "global_offsets", "flat_local_flat")}
        pairs["frame_offsets"][1].insert(-2, "%unused:_(<2 x i16>) = G_IMPLICIT_DEF")
        pairs["frame_wide"] = object_cases.build()["frame_offsets"]
        pairs["frame_wide"][1].insert(-1, "%99:_(<2 x i32>) = G_IMPLICIT_DEF")
        for name in ("global_offsets", "flat_local_flat"):
            pairs[name][0].insert(-1, "%99:_(<2 x i32>) = G_IMPLICIT_DEF")
        texts = [object_cases.module({n: p[k] for n, p in pairs.items()}) for k in (0, 1)]
        expected = dict.fromkeys(pairs, ("REFUTED", "REFUTED"))
        for name, direction, folder, programs, doc in self.checked_directions(texts, expected):
            padded_target = name.startswith("frame_")
            side = "new" if padded_target == (direction == FORWARD) else "old"
            self.assertEqual(len(region_unread.unread(programs[side].blocks)), 2)
            key, = doc["inputs"]
            if name == "flat_local_flat":
                self.assertEqual(key, object_cases.PLACE[0])
            else:
                self.assertTrue(key.startswith("$object." + name.split("_")[0] + "."))
                self.assertGreater(doc["inputs"][key], 0)
                edit(folder, "refutation.json", lambda d: d["inputs"].update({key: 0}))
                reseal(folder)
                with self.assertRaisesRegex(proof.Rejected, "object layout: address"):
                    region_replay.strict(folder)

    @native_report.retired(native_report.DOCUMENTS)
    def test_samesign_with_wide_unread_vector(self):
        import flag_cases

        old, new, _ = flag_cases.build()["icmp_samesign_add"]
        new.insert(-1, "%unused:_(<2 x i256>) = G_IMPLICIT_DEF")
        texts = [fx.module({"compare": [*body, RETURN]}) for body in (old, new)]
        for _, direction, _, programs, doc in self.checked_directions(texts, {"compare": ("REFUTED", "PROVED")}):
            body = programs["new" if direction == FORWARD else "old"].blocks[0][0]
            self.assertEqual([i[1] for i in body if i[0] == "pick"], [256, 256])
            if direction == FORWARD:
                self.assertNotEqual(doc["inputs"]["$vgpr0"] >> 31, doc["inputs"]["$vgpr1"] >> 31)
                coins, = doc["ends"]["new"]["coins"]
                self.assertEqual(len(coins), len(body))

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

    @native_report.retired(native_report.DOCUMENTS)
    def test_aperture_with_unread_vector(self):
        self.check_aperture("padded_flat", 16)

    @native_report.retired(native_report.DOCUMENTS)
    def test_aperture_with_wide_unread_vector(self):
        self.check_aperture("padded_flat_wide", 256)

    def check_aperture(self, name, width):
        case = object_cases.build()["flat_local_flat"]
        pair = self.check_pair(name, *case, after=1, module=object_cases.module, width=width)
        pointer = object_cases.PLACE[0]
        for folder, _, doc in pair:
            self.assertTrue(doc["theorem"].startswith("¬ GMIR.ChoiceProgram.RefinesOn "))
            self.assertIn("fuel", doc["ends"]["new"])
            self.assertEqual(doc["inputs"].keys(), {pointer})
            self.assertEqual(doc["inputs"][pointer] & 0xffffffff, 0xffffffff)
            edit(folder, "refutation.json", lambda d: d["inputs"].update({"$src_shared_base": 1 << 40}))
            reseal(folder)
            with self.assertRaisesRegex(proof.Rejected, "cannot select an aperture"):
                region_replay.strict(folder)
            # This round trip differs with a zero aperture but agrees when the high word is one.
            edit(folder, "refutation.json", lambda d: d.update(inputs={pointer: 0x100000005}))
            reseal(folder)
            with self.assertRaisesRegex(proof.Rejected, "Lean did not confirm"):
                region_replay.strict(folder)

    @native_report.retired(native_report.DOCUMENTS)
    def test_swapped_halves_with_unread_vector(self):
        old, new, expected = EXAMPLES["bits_swapped"]
        pair = self.check_pair("padded_swap", fx.block(old, "%r"), fx.block(new, "%r"), expected)
        for _, _, doc in pair:
            x = doc["inputs"]["$vgpr0"]
            self.assertNotEqual(x & 0xffff, x >> 16)
        folder, source, _ = pair[0]
        # The unmerge reads the first COPY. Forgetting its register must fail the simulation.
        idle = region_unread.unread(source.blocks)
        copied = source.blocks[0][0][0][1]
        with patch.object(region_unread, "unread", return_value=[*idle, copied]), self.assertRaisesRegex(
                proof.Rejected, "Lean did not confirm"):
            region_replay.strict(folder)

    @native_report.retired(native_report.DOCUMENTS)
    def test_dynamic_field_with_unread_vector(self):
        pair = self.check_pair("padded_sign", *field_cases.build()["dynamic_field_sign"])
        for _, _, doc in pair:
            self.assertTrue(doc["theorem"].startswith("GMIR.ChoiceProgram.RefutedInRangeOn "))
            x, y = (doc["inputs"][k] for k in ("$vgpr0", "$vgpr1"))
            self.assertTrue((x >> (y & 15)) & 8)
        folder, source, _ = pair[0]
        self.reject_missing_offset(folder, source)

    def reject_missing_offset(self, folder, program):
        # Remove the offset from the range certificate while keeping the unread set intact.
        field, = (i for i in program.blocks[0][0] if not region_program.is_site(i)
                  and region_program.opcode(i[2]) == "G_UBFX")
        offset = region_unread.reads(field)[1]
        reads = region_unread.range_reads

        def incomplete(blocks):
            tracked = reads(blocks)
            if blocks == program.blocks:
                tracked.remove(offset)
            return tracked

        with patch.object(region_unread, "range_reads", incomplete), self.assertRaisesRegex(
                proof.Rejected, "Lean did not confirm"):
            region_replay.strict(folder)

    @native_report.retired(native_report.DOCUMENTS)
    def test_high_half_with_unread_vector(self):
        old, new, expected = EXAMPLES["field"]
        pair = self.check_pair("padded_field", fx.block(old, "%r"), fx.block(new, "%r"), expected)
        # The shift constant is on the other side. Source-only steps come first.
        for (folder, _, _), kinds in zip(pair, (["oldOnly", "oldOnly", "newOnly"],
                                               ["oldOnly", "newOnly", "newOnly"]), strict=True):
            steps = json.loads((folder / "composition.json").read_bytes())["blocks"][0]["steps"]
            self.assertEqual([s["kind"] for s in steps[1:4]], kinds)
            self.assertTrue(any(s["kind"] == "region" and s["certificate"] for s in steps))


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
