"""One meaning for each production entry point (Phase 2.6, section 12).

`Examples` gives the same pairs to `diff`, `diff --forward`, `offline` and `verify --pr`. The pairs use flags, shifts,
divisions, choices, instructions with two results and bit fields. `Compiler` gives the output of a real pass in `pass` to
`diff` and `offline`.

The function commands must make the same claim: the same Lean file and the same verdict. `verify --pr` reads the new side from
FileCheck lines, and its verdict must agree with the function verdict.
"""
from collections import Counter
from functools import partial
import json
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

import live_repo
import native_report
import region_fixtures as fx
from slots import each
from test_region_report import replay
from test_regions import BIN, gmir

FORWARD, REVERSE = "new_refines_old", "old_refines_new"
FIELDS = ("semanticKey", "status", "direction")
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


def printed(bodies):
    """The body of each function as LLVM prints it, because FileCheck compares complete lines."""
    text = "".join(f"---\nname: {name}\nbody: |\n  bb.0:\n    liveins: $vgpr0, $vgpr1\n" + "".join(f"    {x}\n" for x in body) + "...\n"
                   for name, body in bodies.items())
    out = subprocess.run([live_repo.LLC, "-x", "mir", "-mtriple=amdgcn", "-mcpu=gfx1250", "-run-pass=none", "-", "-o", "-"],
                         input=text, capture_output=True, text=True, check=True).stdout
    found = {}
    for part in out.split("\n---\n")[1:]:
        lines = part[part.index("\nbody:"):part.index("\n...")].splitlines()
        found[re.search(r"^name: +(\S+)$", part, re.M)[1]] = [x.strip() for x in lines[lines.index("    liveins: $vgpr0, $vgpr1") + 1:] if x.strip()]
    return found


def live_test(pairs):
    """A MIR test of LLVM with one function for each pair: the input, and the expected output in comments."""
    text = "# RUN: llc -mtriple=amdgcn -mcpu=gfx1250 -run-pass=amdgpu-prelegalizer-combiner %s -o - | FileCheck %s\n"
    end = "SI_RETURN implicit $vgpr0"
    results = printed({name: [*new, end] for name, (_, new) in pairs.items()})
    for name, (old, _) in pairs.items():
        first, *rest = ["liveins: $vgpr0, $vgpr1", "{{  $}}", *expectation(results[name])]
        text += (f"---\nname: {name}\nbody: |\n  bb.0:\n    liveins: $vgpr0, $vgpr1\n"
                 f"    ; CHECK-LABEL: name: {name}\n    ; CHECK: {first}\n"
                 + "".join(f"    ; CHECK-NEXT: {x}\n" for x in rest) + "".join(f"    {x}\n" for x in [*old, end]) + "...\n")
    return text


def claims(out):
    """The claims of one evidence directory by function and direction."""
    return native_report.claims(out)


def statements(out, claim):
    """The Lean file of a claim: the two programs, the theorem and its proof. None for a function without a claim."""
    return native_report.claim(out, claim) if "claim" in claim else None


def replayed(out):
    """Strict replay accepts the output. Return the number of functions of each status."""
    return Counter(x["claim"]["status"] for x in native_report.accepted(out, replay(out)))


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
            native_report.completed(gmir(*args, "--output", cls.root / name))
            return cls.root / name

        def live():
            (cls.root / "live").mkdir()
            data = live_repo.verify(BIN, cls.root / "live", [
                {"llvm/test/CodeGen/AMDGPU/GlobalISel/parity.mir": live_test(cls.pairs)}], target="AMDGPU")
            return Path(data["output"])
        cls.out = dict(zip((*commands, "pr"), each(lambda f: f(), (*(partial(run, x) for x in commands.items()), live))))
        # The runs of the pull request that compare the input of each test with its FileCheck lines.
        report = json.loads((cls.out["pr"] / "report.json").read_text())
        cls.live = {n: x for run in report["runs"] if run["comparison"] == "expected_mir_refines_input" for n, x in run["functions"].items()}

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

    def test_the_expectations_of_a_pull_request(self):
        """`verify --pr` compares the input of a test with its FileCheck lines."""
        self.assertEqual(self.live.keys(), EXAMPLES.keys())
        for name, (_, _, want) in EXAMPLES.items():
            with self.subTest(name):
                row = self.live[name]
                self.assertEqual((row["status"], row.get("scope")), (want, "Function"), row)

    def test_strict_replay_accepts_each_command(self):
        # `live_repo.verify` makes the replay of the pull request.
        names = "both", "forward", "offline"
        for name, answer in zip(names, each(lambda k: replayed(self.out[k]), names)):
            with self.subTest(name):
                self.assertEqual(answer, Counter(x["status"] for x in native_report.functions(self.out[name]).values()))

        # Check bit order in each direction independently of the aggregate counts.
        index = claims(self.out["both"])
        for name, want in (("bits", "PROVED"), ("bits_swapped", "REFUTED")):
            for direction in (FORWARD, REVERSE):
                with self.subTest(name, direction=direction):
                    claim = index[name, direction]
                    self.assertEqual((claim["status"], claim["function"]["status"]), (want, want))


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
        self.assertEqual(replayed(out), Counter(REFUTED=len(cases)))
        for (name, direction), claim in index.items():
            with self.subTest(name, direction=direction):
                self.assertEqual((claim["status"], claim["scope"]), ("REFUTED", "Function"))
                self.assertTrue(native_report.stated(claim["function"]), claim["function"]["theorem"])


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
            run = gmir("pass", root / "input.mir", "--run", command, "--output", root / "pass")
            self.assertEqual(run.returncode, 0, run.stderr)
            sides = {k: (root / f"pass/{side}.mir").read_text() for k, side in (("before", "old"), ("after", "new"))}
            for k, side in sides.items():
                (root / f"{k}.mir").write_text(side)
            commands = dict(diff=["diff", root / "before.mir", root / "after.mir", "--forward"],
                            offline=["offline", fx.offline(root / "saved", dict(base=sides), name=self.PASS)])
            for result in each(lambda x: gmir(*x[1], "--output", root / x[0]), commands.items()):
                self.assertEqual(result.returncode, 0, result.stderr)
            tables = {k: claims(root / k) for k in ("pass", "diff", "offline")}
            changed = tables["pass"].keys()
            self.assertGreaterEqual(len(changed), 2, tables["pass"])
            for key in changed:
                with self.subTest(key[0]):
                    rows = {k: t[key] for k, t in tables.items()}
                    self.assertEqual(rows["pass"]["status"], "UNKNOWN" if key[0] in self.OPEN else "PROVED")
                    for k, row in rows.items():
                        self.assertEqual([row[f] for f in FIELDS], [rows["pass"][f] for f in FIELDS], k)
                        self.assertEqual(statements(root / k, row), statements(root / "pass", rows["pass"]), k)
            for k, answer in zip(tables, each(lambda k: replayed(root / k), tables)):
                with self.subTest(k):
                    self.assertEqual(answer, Counter(x["status"] for x in native_report.functions(root / k).values()))


if __name__ == "__main__":
    unittest.main()
