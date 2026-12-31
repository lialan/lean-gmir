"""The theorem about a whole function: Lean decides it, and strict replay decides it again."""
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import unittest

import legal_pairs
import native_report
import region_fixtures as fx
from test_region_report import compared
from test_regions import gmir
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

AXIOMS = ["Classical.choice", "Quot.sound", "propext"]


def diamonds(n, new):
    """`n` diamonds in a row. Each taken branch holds one changed fragment."""
    lines = ["bb.0:", "liveins: $sgpr0, $sgpr1", "%0:_(i32) = COPY $sgpr0", "%1:_(i32) = COPY $sgpr1",
             "%2:_(i32) = G_CONSTANT i32 0", "%3:_(i32) = G_CONSTANT i32 255", "%4:_(i32) = G_CONSTANT i32 15"]
    count, cur = 5, "%0"

    def fresh():
        nonlocal count
        count += 1
        return f"%{count - 1}"
    for k in range(n):
        t, f, j = 3 * k + 1, 3 * k + 2, 3 * k + 3
        c = fresh()
        lines += [f"{c}:_(i1) = G_ICMP intpred(eq), {cur}(i32), %2", f"G_BRCOND {c}(i1), %bb.{f}", f"G_BR %bb.{t}",
                  f"bb.{t}:"]
        if new:
            a = fresh()
            lines.append(f"{a}:_(i32) = G_AND {cur}, %4")
        else:
            m, a = fresh(), fresh()
            lines += [f"{m}:_(i32) = G_AND {cur}, %3", f"{a}:_(i32) = G_AND {m}, %4"]
        s, x, p, after = fresh(), fresh(), fresh(), fresh()
        lines += [f"{s}:_(i32) = G_ADD {a}, %1", f"G_BR %bb.{j}", f"bb.{f}:", f"{x}:_(i32) = G_XOR {cur}, %3",
                  f"G_BR %bb.{j}", f"bb.{j}:", f"{p}:_(i32) = G_PHI {s}(i32), %bb.{t}, {x}(i32), %bb.{f}",
                  f"{after}:_(i32) = G_ADD {p}, %1"]
        cur = after
    return [*lines, f"$sgpr0 = COPY {cur}(i32)", "S_ENDPGM 0, implicit $sgpr0"]


def spin(new, down):
    """A loop that leaves when its counter is zero. Without `down` the counter never changes."""
    body = ["%9:_(i32) = G_AND %5, %3"] if new else ["%8:_(i32) = G_AND %5, %2", "%9:_(i32) = G_AND %8, %3"]
    step, latch = (["%10:_(i32) = G_SUB %5, %4"], "%10") if down else ([], "%5")
    return ["bb.0:", "liveins: $sgpr0", "%0:_(i32) = COPY $sgpr0", "%1:_(i32) = G_CONSTANT i32 0",
            "%2:_(i32) = G_CONSTANT i32 255", "%3:_(i32) = G_CONSTANT i32 15", "%4:_(i32) = G_CONSTANT i32 1",
            "G_BR %bb.1", "bb.1:", f"%5:_(i32) = G_PHI %0(i32), %bb.0, {latch}(i32), %bb.2",
            "%6:_(i32) = G_PHI %1(i32), %bb.0, %9(i32), %bb.2", "%7:_(i1) = G_ICMP intpred(eq), %5(i32), %1",
            "G_BRCOND %7(i1), %bb.3", "G_BR %bb.2", "bb.2:", *body, *step, "G_BR %bb.1",
            "bb.3:", "$sgpr0 = COPY %6(i32)", "S_ENDPGM 0, implicit $sgpr0"]


TOTAL = "total_on_admissible_inputs"


@real_library_check
class Composition(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        cls.outputs = {}
        for name in ("chain-n10", "diamond", "count-mask"):
            source = fx.offline(cls.root / ("in-" + name), dict(base=fx.saved(name)), head="1" * 40)
            cls.outputs[name] = cls.root / name
            run = gmir("offline", source, "--output", cls.root / name)
            if run.returncode:
                raise AssertionError(run.stdout + run.stderr)

    @staticmethod
    def child_cpu():
        used = resource.getrusage(resource.RUSAGE_CHILDREN)
        return used.ru_utime + used.ru_stime

    def test_straight_line_branch_and_loop_are_proved(self):
        for name, path in self.outputs.items():
            with self.subTest(name):
                report = json.loads((path / "report.json").read_bytes())
                self.assertEqual(report["engine"], "llvm-cpp")
                row, = report["runs"][0]["functions"].values()
                self.assertEqual((row["status"], row["scope"], row["theorem"]),
                                 ("PROVED", "Function", "programVerified"))
                claim = (path / row["claim"]).read_text()
                self.assertIn("beforeP.Refines afterP", claim)
                if name != "chain-n10":
                    self.assertEqual((row["composition"], row["blocks"]), ("block-lockstep", 4))
                    self.assertEqual(claim.count("theorem link"), 4)
                    self.assertIn("Program.refines_of_blocks", claim)
                    self.assertIn("invariantAt", claim)
        graph = json.loads((self.outputs["count-mask"] / "machine.json").read_bytes())
        cfg = graph["pairs"][0]["analysis"]["old"]["cfg"]
        self.assertEqual((cfg["loops"], cfg["phiReads"]), (1, 4))

    def test_strict_replay_checks_the_theorem_again(self):
        for name in self.outputs:
            with self.subTest(name):
                replay = gmir("replay", "--strict", "--evidence", self.outputs[name], timeout=fx.COMMAND_LIMIT)
                self.assertEqual(replay.returncode, 0, replay.stderr)
                checked = json.loads(replay.stdout)
                self.assertEqual((checked["status"], checked["summary"]["proven"]), ("ACCEPTED", 1))
                self.assertGreater(checked["libraryChecks"], 0)

    @staticmethod
    def kernel(source):
        return subprocess.run([sys.executable, "-I", "-S", fx.ROOT / "integration/lean_bridge.py", "kernel"],
                              input=source, capture_output=True, timeout=fx.COMMAND_LIMIT)

    def reject_control_proposal(self, old, replacement, diagnostic):
        # Construct the mutant in memory from the freshly generated test claim.
        source = (self.outputs["count-mask"] / "claim-0.lean").read_bytes()
        self.assertIn(old, source)
        result = self.kernel(source.replace(old, replacement, 1))
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn(diagnostic, result.stdout)

    def test_the_composer_is_not_trusted(self):
        """A wrong proposal fails in Lean, whatever the search claims."""
        faults = dict(
            weak_invariant=(b"def pre := invariant ins", b"def pre := invariant []", b"regionOK"),
            no_kill=(b"2^4096-1", b"0", b"regionOK"),
            invented_pair=(b"def pre := invariant ins", b"def pre := invariant ((32,500,501)::ins)", b"termOK"),
            dropped_step=(b"(.cons (.mk B3.body (by decide +kernel))\n      (.nil 4))",
                          b"(.nil 3)", b"type mismatch"))
        for name, fault in faults.items():
            with self.subTest(name):
                self.reject_control_proposal(*fault)

    def test_a_certificate_of_another_region_is_rejected(self):
        self.reject_control_proposal(b"link verified (by decide +kernel)\nend B1",
                                     b"link B0.verified (by decide +kernel)\nend B1", b"B0.rewrite.Valid")

    def diff(self, pairs, *flags, legal=False):
        """The directory, the rows and the replayed rows of some function pairs. `legal` gives the text of legal_pairs.py."""
        if legal and fx.LLC:
            for k in (0, 1):
                self.assertEqual(legal_pairs.rejected(legal_pairs.text({n: p[k] for n, p in pairs.items()})), [])
        return compared(self.root, pairs, *flags, module=legal_pairs.text if legal else fx.module)

    def decided(self, row, again, status):
        self.assertEqual((row["status"], row["scope"]), (status, "Function"), row.get("reason"))
        self.assertTrue(native_report.stated(row["function"]), row["function"]["theorem"])
        self.assertEqual(row["function"]["axioms"], AXIOMS)
        self.assertEqual((again["status"], again["function"]), ("ACCEPTED", row["function"]))

    def test_a_refuted_region_is_never_a_function_proof(self):
        """The kernel confirms the difference on one entry state. That is a refutation, never a proof."""
        old = "%a = G_AND %x, #255\n%b = G_AND %a, #15\n%r = G_XOR %b, %y"
        new = "%b = G_AND %x, #14\n%r = G_XOR %b, %y"
        _, rows, again = self.diff(dict(f=[fx.block(x, "%r") for x in (old, new)]))
        self.assertEqual([r["status"] for r in rows["f"]["regions"]], ["REGION_REFUTED"])
        self.decided(rows["f"], again["f"], "REFUTED")

    def test_the_kernel_confirms_a_function_counterexample(self):
        """The kernel checks the model on the original functions. Strict replay uses the same entry."""
        import test_regions
        name = "count_mask_bad_backedge"
        out, rows, again = self.diff({name: test_regions.cases()[name]})
        self.decided(rows[name], again[name], "REFUTED")
        self.assertNotEqual(rows[name]["function"]["inputs"]["$sgpr0"], 0)

        def forge(change):
            copy = Path(tempfile.mkdtemp(dir=self.root)) / "forged"
            native_report.forged(out, copy, "report.json", lambda d: change(d["runs"][0]["functions"][name]))
            return native_report.rejected(gmir("replay", "--strict", "--evidence", copy, timeout=fx.COMMAND_LIMIT))
        # The loop runs zero times on input 0, so both sides agree there: no counterexample.
        for field, change in dict(witness=lambda row: row["witness"][0].__setitem__(0, 0),
                                  ends=lambda row: row["ends"].update(new="diverges")).items():
            with self.subTest(field):
                self.assertEqual(forge(change), ("REPLAY_FAILED", "mismatched report.json"))

    def test_flagged_shifts_are_part_of_the_theorem(self):
        """`exact`, `nuw`, `nsw` on a shift give poison. The driver reads the flag: it is not dropped."""
        head = ["bb.0:", "liveins: $sgpr0", "%0:_(i32) = COPY $sgpr0", "%1:_(i32) = G_CONSTANT i32 8"]
        tail = ["$sgpr0 = COPY %9(i32)", "S_ENDPGM 0, implicit $sgpr0"]
        low = ["%2:_(i32) = G_CONSTANT i32 -256", "%3:_(i32) = G_AND %0, %2"]
        high = ["%2:_(i32) = G_CONSTANT i32 16777215", "%3:_(i32) = G_AND %0, %2"]
        less = ["%5:_(i1) = samesign G_ICMP intpred(ult), %4(i32), %1", "%9:_(i32) = G_ZEXT %5(i1)"]
        copy = "%4:_(i32) = COPY %0"

        def fast(flag, value):
            return [f"%5:_(f32) = G_BITCAST {value}(i32)", f"%6:_(f32) = {flag} G_FADD %5, %5", "%9:_(i32) = G_BITCAST %6(f32)"]
        pairs = dict(
            # The masked value has no low bits, so the old shift is exact for every input.
            exact_lshr=([*low, "%9:_(i32) = exact G_LSHR %3, %1"], ["%9:_(i32) = G_LSHR %0, %1"], "PROVED"),
            both_shl=([*high, "%9:_(i32) = nuw nsw G_SHL %3, %1"], ["%9:_(i32) = G_SHL %0, %1"], "PROVED"),
            # The new side gains a flag: it gives poison where the old side gives a value.
            gains_exact=(["%9:_(i32) = G_LSHR %0, %1"], ["%9:_(i32) = exact G_LSHR %0, %1"], "REFUTED"),
            # The flag of a comparison is a part of the theorem too.
            samesign=([*low, copy, *less], [*low, copy, *[x.replace("%4(i32)", "%0(i32)") for x in less]], "PROVED"),
            # `nnan` is a part of the theorem: the sum is poison for a NaN. Both sides keep it, and one of them has a needless COPY.
            nnan=([copy, *fast("nnan", "%4")], fast("nnan", "%0"), "PROVED"),
            # The new side cannot add the flag.
            gains_nnan=(fast("nsz", "%0"), fast("nsz nnan", "%0"), "REFUTED"))
        _, rows, again = self.diff({n: [[*head, *x, *tail] for x in p[:2]] for n, p in pairs.items()}, legal=True)
        for name, (*_, expected) in pairs.items():
            with self.subTest(name):
                self.decided(rows[name], again[name], expected)
        # A flag without a meaning in the model gives no verdict, also if both sides have it.
        _, rows, _ = self.diff(dict(nofpexcept=[[*head, copy, *fast("nofpexcept", "%4"), *tail], [*head, *fast("nofpexcept", "%0"), *tail]]),
                               legal=True)
        self.assertEqual((rows["nofpexcept"]["status"], rows["nofpexcept"]["function"]), ("UNSUPPORTED", None))
        self.assertTrue(rows["nofpexcept"]["reason"])

    def test_past_the_budget_the_kernel_mode_reports_timeout(self):
        pair = [diamonds(40, new) for new in (False, True)]
        files = [self.root / name for name in ("budget-old.mir", "budget-new.mir")]
        for path, body in zip(files, pair):
            path.write_text(fx.module(dict(diamonds=body)))
        out = self.root / "timeout"
        run = gmir("diff", *files, "--forward", "--strict-ci", "--output", out,
                   env={**os.environ, "GMIR_LEAN_SECONDS": "1"}, timeout=fx.COMMAND_LIMIT)
        self.assertEqual(run.returncode, 9, run.stderr)
        self.assertIn('"code":"LEAN_TIMEOUT"', run.stderr)
        row = json.loads(run.stdout)["runs"][0]["functions"]["diamonds"]
        self.assertEqual((row["status"], row["reason"]), ("TIMEOUT", "time limit of a Lean process: increase it with --lean-seconds"))
        self.assertEqual(len(row["regions"]), 40)
        self.assertEqual({r["status"] for r in row["regions"]}, {"REGION_PROVED"})
        self.assertNotIn("theorem", row)
        self.assertFalse(list(out.glob("claim-*.lean")))
        req = json.loads((out / "request.json").read_bytes())
        self.assertEqual((req["format"], req["leanSeconds"]), ("CaptureRequest/v3", 1))

        def replay():
            return gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)

        checked = replay()
        self.assertEqual(checked.returncode, 0, checked.stderr)
        self.assertEqual(json.loads(checked.stdout)["summary"]["verdict"], "TIMEOUT")
        local = out / row["regions"][0]["claim"]
        original = local.read_bytes()
        local.write_bytes(b"theorem verified : True := trivial\n")
        self.assertIn("claim rejected", replay().stderr)
        local.write_bytes(original)
        for k, limit in enumerate((0, 91)):
            copy = native_report.forged(out, self.root / f"limit-{k}", "request.json", lambda d: d.update(leanSeconds=limit))
            rejected = gmir("replay", "--strict", "--evidence", copy, timeout=fx.COMMAND_LIMIT)
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("invalid Lean budget", rejected.stderr)

    def test_the_total_conclusion_needs_old_side_termination(self):
        """S22: `--total` is another theorem. The old function must end for each entry state that is permitted.

        test_region_loop_mutants.py changes the rank of a proof, and the kernel rejects it.
        """
        down, forever = ([spin(new, x) for new in (False, True)] for x in (True, False))
        pairs = dict(down=down, spin=forever, same_down=[down[0]] * 2, same_spin=[forever[0]] * 2)
        out, rows, again = self.diff(pairs, "--total")
        self.decided(rows["down"], again["down"], "PROVED")
        self.assertIn("beforeP.Total afterP", rows["down"]["function"]["theorem"])
        self.assertIn("ctr := some", native_report.claim(out, rows["down"]))
        # Both sides can run forever. The default conclusion holds and says what it is. The total one is false.
        self.decided(rows["spin"], again["spin"], "REFUTED")
        self.assertEqual(rows["spin"]["function"]["ends"], dict(old="diverges", new="diverges"))
        self.assertEqual({rows[n]["conclusion"] for n in ("down", "spin")}, {TOTAL})
        # Equal code on both sides is not a total result either: no theorem is stated for it.
        for name in ("same_down", "same_spin"):
            self.assertEqual((rows[name]["status"], rows[name]["function"]), (native_report.UNCHANGED, None))
        out, rows, again = self.diff(dict(spin=forever))
        self.decided(rows["spin"], again["spin"], "PROVED")
        self.assertEqual(rows["spin"]["conclusion"], "behavioral_refinement")
        # F8: evidence of the default conclusion relabelled as total.
        copy = native_report.forged(out, self.root / "relabelled", "report.json",
                                    lambda d: d["runs"][0]["functions"]["spin"].update(conclusion=TOTAL))
        self.assertEqual(native_report.rejected(gmir("replay", "--strict", "--evidence", copy, timeout=fx.COMMAND_LIMIT)),
                         ("REPLAY_FAILED", "mismatched report.json"))

    def test_live_across_diamonds(self):
        files = [self.root / name for name in ("old.mir", "new.mir")]
        for side, path in enumerate(files):
            good = diamonds(2, side)
            bad = [line.replace("G_CONSTANT i32 15", "G_CONSTANT i32 14") for line in good] if side else good
            path.write_text(fx.module(dict(good=good, bad=bad)))
        out = self.root / "cross-block"
        done = gmir("diff", *files, "--forward", "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
        self.assertEqual(done.returncode, 4, done.stderr)
        results = json.loads(done.stdout)["runs"][0]["functions"]
        good, bad = results["good"], results["bad"]
        self.assertEqual((good["status"], good["scope"], good["blocks"]), ("PROVED", "Function", 7))
        self.assertEqual((bad["status"], bad["scope"]), ("REFUTED", "Function"))
        self.assertEqual(bad["ends"], dict(old="returns", new="returns"))
        self.assertEqual(bad["witness"], [[0, 0], [[15, 14]]])
        path = out / f"binding-{good['index']}.json"
        binding = json.loads(path.read_bytes())
        self.assertEqual(binding["profile"], "gfx1250-scalar-cfg/v5")
        blocks = binding["blocks"]
        # The first join's sum reaches both arms and dies before the second join.
        value, = [pair for pair in blocks[3]["outputs"] if pair[0] == 32]
        self.assertNotEqual(value[1], value[2])
        for arm in (4, 5):
            self.assertIn(value, blocks[arm]["inputs"])
        self.assertNotIn(value, blocks[6]["inputs"])
        replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
        self.assertEqual(replay.returncode, 0, replay.stderr)
        self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
        blocks[4]["inputs"].remove(value)
        path.write_text(json.dumps(binding, sort_keys=True, separators=(",", ":")) + "\n")
        rejected = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
        self.assertNotEqual(rejected.returncode, 0)
        self.assertIn(f"mismatched {path.name}", rejected.stderr)

    @unittest.skipUnless(os.environ.get("GMIR_LONG"), "set GMIR_LONG=1 for the scale test")
    def test_a_hundred_diamonds_scale_linearly(self):
        """The proof has one step per instruction and one relation per join. No path is listed.

        The cost is the CPU time of the Lean process. The wall time (`leanMs`) also depends on the other jobs of the host.
        """
        size, work = {}, {}
        for n in (50, 100):
            for k, which in enumerate(("before", "after")):
                (self.root / (which + ".mir")).write_text(fx.module(dict(diamonds=diamonds(n, bool(k)))))
            out = self.root / f"diamonds{n}"
            run = gmir("diff", self.root / "before.mir", self.root / "after.mir", "--forward", "--output", out)
            native_report.completed(run)
            row = json.loads(run.stdout)["runs"][0]["functions"]["diamonds"]
            self.assertEqual((row["status"], row["scope"], len(row["regions"])), ("PROVED", "Function", n))
            self.assertEqual(row["blocks"], 3 * n + 1)
            work[n] = (out / row["claim"]).read_bytes()
            self.assertEqual(work[n].count(b"theorem link"), 3 * n + 1)
            self.assertLess(work[n].count(b"theorem verified"), n)
            size[n] = (out / f"binding-{row['index']}.json").stat().st_size
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
        cost = {n: [] for n in work}
        for n in (50, 100, 50, 100):     # In turn, so a change of the load meets both sizes.
            start = self.child_cpu()
            # Time just the freshly generated kernel task, outside the library audit and strict replay.
            run = self.kernel(work[n])
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            self.assertTrue(run.stdout.endswith(b"KERNEL_CHECKED\n"))
            cost[n].append(self.child_cpu() - start)
        print("CPU seconds", cost, "bytes", size, file=sys.stderr)
        self.assertGreater(min(cost[50]), 0)
        self.assertLessEqual(min(cost[100]), 3 * min(cost[50]), cost)
        self.assertLessEqual(size[100], 3 * size[50], size)


if __name__ == "__main__":
    unittest.main()
