"""The theorem about a whole function: Lean decides it, and strict replay decides it again."""
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tempfile
import unittest

import legal_pairs
import region_fixtures as fx
import proof
import region_compose
import region_program
import region_replay
from region_core.canon import canonical, digest, loads
from test_region_replay import edit, reseal
from test_regions import gmir
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

AXIOMS = ["Classical.choice", "Quot.sound", "propext"]


def rows(doc):
    """Every function row of a report."""
    if isinstance(doc, dict):
        if "regions" in doc and "function" in doc:
            yield doc
        for value in doc.values():
            yield from rows(value)
    elif isinstance(doc, list):
        for value in doc:
            yield from rows(value)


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

    def copy(self, name):
        target = Path(tempfile.mkdtemp(dir=self.root)) / "run"
        shutil.copytree(self.outputs[name], target)
        path, = target.glob("evidence/*")
        return path

    def clone(self, path):
        """Copy one evidence directory with the raw snapshots next to it."""
        target = Path(tempfile.mkdtemp(dir=self.root)) / "run"
        shutil.copytree(path.parents[1], target)
        return target / "evidence" / path.name

    def load(self, path):
        graphs = {s: loads((path / f"graph.{s}.json").read_bytes()) for s in ("old", "new")}
        records = loads((path / "instances.json").read_bytes())["instances"]
        jobs = {x["certificate"]: ((path / x["certificate"]).read_bytes(), (path / x["rewrite"]).read_bytes())
                for x in records}
        return graphs, loads((path / "coverage.json").read_bytes()), records, jobs

    @staticmethod
    def child_cpu():
        used = resource.getrusage(resource.RUSAGE_CHILDREN)
        return used.ru_utime + used.ru_stime

    def rejected(self, path, field):
        with self.assertRaises(proof.Rejected) as caught:
            region_replay.strict(path)
        self.assertIn(field, str(caught.exception))

    def test_straight_line_branch_and_loop_are_proved(self):
        for name, path in self.outputs.items():
            with self.subTest(name):
                if os.environ.get("GMIR_MIR_ENGINE") != "paired":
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
                    continue
                row = next(r for r in rows(json.loads((path / "report.json").read_bytes())) if r["regions"])
                self.assertEqual((row["status"], row["scope"]), ("PROVED", "Function"))
                self.assertEqual(row["function"]["axioms"], AXIOMS)
                evidence, = path.glob("evidence/*")
                manifest = loads((evidence / "manifest.json").read_bytes())
                self.assertEqual(manifest["trust"]["binding"], "lean-checked")
                function = loads((evidence / "function.json").read_bytes())
                self.assertEqual(function["graphs"], manifest["graphs"])
                self.assertEqual(function["contractHash"], manifest["contractHash"])
        if os.environ.get("GMIR_MIR_ENGINE") != "paired":
            graph = json.loads((self.outputs["count-mask"] / "machine.json").read_bytes())
            cfg = graph["pairs"][0]["analysis"]["old"]["cfg"]
            self.assertEqual((cfg["loops"], cfg["phiReads"]), (1, 4))
            return
        row = next(r for r in rows(json.loads((self.outputs["count-mask"] / "report.json").read_bytes())) if r["regions"])
        # The kernel-checked theorem covers the loop. The Phase 1 gap is listed as closed, not hidden.
        self.assertEqual(row["function"]["closes"], ["loop-induction", "loop-induction"])

    def test_strict_replay_checks_the_theorem_again(self):
        for name in self.outputs:
            with self.subTest(name):
                if os.environ.get("GMIR_MIR_ENGINE") != "paired":
                    replay = gmir("replay", "--strict", "--evidence", self.outputs[name], timeout=fx.COMMAND_LIMIT)
                    self.assertEqual(replay.returncode, 0, replay.stderr)
                    checked = json.loads(replay.stdout)
                    self.assertEqual((checked["status"], checked["summary"]["proven"]), ("ACCEPTED", 1))
                    self.assertGreater(checked["libraryChecks"], 0)
                    continue
                answer, = region_replay.strict(self.copy(name))["manifests"]
                self.assertEqual(answer["status"], "ACCEPTED")
                self.assertEqual((answer["function"]["status"], answer["function"]["scope"]), ("PROVED", "Function"))
                self.assertIn("composition", answer["rechecked"])
                self.assertIn("GMIR program renderer", answer["trusted"])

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
        if os.environ.get("GMIR_MIR_ENGINE") != "paired":
            faults = dict(
                weak_invariant=(b"def pre := invariant ins", b"def pre := invariant []", b"regionOK"),
                no_kill=(b"2^4096-1", b"0", b"regionOK"),
                invented_pair=(b"def pre := invariant ins", b"def pre := invariant ((32,500,501)::ins)", b"termOK"),
                dropped_step=(b"(.cons (.mk B3.body (by decide +kernel))\n      (.nil 4))",
                              b"(.nil 3)", b"type mismatch"))
            for name, fault in faults.items():
                with self.subTest(name):
                    self.reject_control_proposal(*fault)
            return
        graphs, coverage, records, jobs = self.load(self.copy("count-mask"))
        good = region_compose.compose(graphs, coverage, records)
        self.assertEqual(region_program.check(good, graphs, jobs)["axioms"], AXIOMS)
        pair = next(r["pairs"][0] for r in good["relations"] if r["pairs"])
        faults = dict(
            # The loop header keeps no relation: the exit cannot relate the results.
            weak_invariant=lambda d: d["gamma"].__setitem__(1, good["gamma"][0]),
            # A register that a region defines is taken out of the kill set.
            no_kill=lambda d: d["kill"].clear(),
            # A relation claims a pair that nothing establishes.
            invented_pair=lambda d: d["relations"][d["gamma"][0]]["pairs"].append(
pair),
            # A step is dropped, so the steps no longer cover the block.
            dropped_step=lambda d: d["blocks"][2]["steps"].pop())
        for name, change in faults.items():
            with self.subTest(name):
                doc = loads(canonical(good))
                change(doc)
                with self.assertRaises((region_program.Rejected, region_program.Unsupported, ValueError)):
                    region_program.check(doc, graphs, jobs)

    def test_a_certificate_of_another_region_is_rejected(self):
        if os.environ.get("GMIR_MIR_ENGINE") != "paired":
            self.reject_control_proposal(b"link verified (by decide +kernel)\nend B1",
                                         b"link B0.verified (by decide +kernel)\nend B1", b"B0.rewrite.Valid")
            return
        graphs, coverage, records, jobs = self.load(self.copy("count-mask"))
        doc = region_compose.compose(graphs, coverage, records)
        names = sorted(jobs)
        self.assertGreater(len(names), 1)
        swapped = dict(zip(names, [jobs[n] for n in names[1:] + names[:1]]))
        with self.assertRaises((region_program.Rejected, region_program.Unsupported, ValueError)):
            region_program.check(doc, graphs, swapped)

    def test_replay_rejects_a_forged_function_proof(self):
        path = self.copy("count-mask")
        edit(path, "composition.json", lambda d: d["gamma"].__setitem__(1, d["gamma"][0]))
        composition = loads((path / "composition.json").read_bytes())
        edit(path, "function.json", lambda d: d.update(composition=digest(composition)))
        reseal(path)
        self.rejected(path, "function.json")

        for field, value in dict(theorem="True", axioms=[], lean="0" * 64, conclusion="total_on_admissible_inputs",
                                 contractHash="0" * 64).items():
            with self.subTest(field):
                path = self.copy("chain-n10")
                edit(path, "function.json", lambda d: d.update({field: value}))
                if field == "theorem":
                    # The plan names the theorem too. A full forgery changes both.
                    edit(path, "proof-plan.json", lambda d: d.update(theorem=value))
                reseal(path)
                self.rejected(path, "function." + field)

    def test_trust_note_and_files_go_together(self):
        path = self.copy("chain-n10")
        old = loads((path / "manifest.json").read_bytes())
        reseal(path, trust=dict(old["trust"], binding="python-checked"))
        self.rejected(path, "manifest.trust.binding")

        path = self.copy("chain-n10")
        for name in ("function.json", "composition.json"):
            (path / name).unlink()
        self.rejected(path, "manifest.")
        reseal(path)
        # The plan still names the theorem that no file holds.
        self.rejected(path, "proof-plan.nodes")

        path = self.copy("chain-n10")
        (path / "composition.json").unlink()
        reseal(path)
        self.rejected(path, "function.json")

        path = self.copy("chain-n10")
        reseal(path, trust=dict(old["trust"], transport="compiled-checker"))
        self.rejected(path, "manifest.trust.transport")

    def test_a_refuted_region_is_never_a_function_proof(self):
        old = "%a = G_AND %x, #255\n%b = G_AND %a, #15\n%r = G_XOR %b, %y"
        new = "%b = G_AND %x, #14\n%r = G_XOR %b, %y"
        for k, which in enumerate(("before", "after")):
            (self.root / (which + ".mir")).write_text(fx.module(dict(f=fx.block((old, new)[k], "%r"))))
        out = self.root / "mask14"
        run = gmir("diff", self.root / "before.mir", self.root / "after.mir", "--forward", "--output", out)
        row = next(r for r in rows(json.loads((out / "report.json").read_bytes())) if r["regions"])
        # The kernel confirms the difference on one entry state. That is a refutation, never a proof.
        self.assertEqual((row["status"], row["function"]["status"]), ("REFUTED", "REFUTED"))
        self.assertTrue(row["function"]["theorem"].startswith("¬ "))
        evidence, = out.glob("evidence/*")
        self.assertFalse((evidence / "function.json").exists())
        self.assertTrue((evidence / "refutation.json").exists())

    def diff(self, name, pair, *flags, env=None, legal=False):
        """Run `gmir diff` on one function pair. Return its row and its evidence directory. `legal` gives the text of legal_pairs.py."""
        for k, which in enumerate(("before", "after")):
            text = (legal_pairs.text if legal else fx.module)({name: pair[k]})
            if legal and fx.LLC:
                self.assertEqual(legal_pairs.rejected(text), [])
            (self.root / (which + ".mir")).write_text(text)
        out = Path(tempfile.mkdtemp(dir=self.root)) / "out"
        run = gmir("diff", self.root / "before.mir", self.root / "after.mir", "--forward", *flags, "--output", out,
                   env=env and {**os.environ, **env})
        self.assertEqual(run.returncode, 0, run.stderr)
        evidence, = out.glob("evidence/*")
        return json.loads((out / "report.json").read_bytes())["functions"][name], evidence

    def test_the_kernel_confirms_a_function_counterexample(self):
        """The kernel checks the model on the original functions. Strict replay uses the same entry."""
        import test_regions
        row, path = self.diff("count_mask_bad_backedge", test_regions.cases()["count_mask_bad_backedge"])
        self.assertEqual((row["status"], row["scope"]), ("REFUTED", "Function"))
        given = row["function"]["inputs"]
        self.assertNotEqual(given["$sgpr0"], 0)
        self.assertEqual(row["function"]["axioms"], AXIOMS)
        self.assertEqual(loads((path / "manifest.json").read_bytes())["trust"]["binding"], "lean-checked")
        answer, = region_replay.strict(path)["manifests"]
        self.assertEqual((answer["function"]["status"], answer["function"]["inputs"]), ("REFUTED", given))
        self.assertIn("refutation", answer["rechecked"])

        # The loop runs zero times on input 0, so both sides agree there: no counterexample.
        forged = self.clone(path)
        edit(forged, "refutation.json", lambda d: d["inputs"].update({"$sgpr0": 0}))
        reseal(forged)
        self.rejected(forged, "refutation.json")
        short = dict(old=dict(kind="returns", fuel=1), new=dict(kind="returns", fuel=1))
        for field, value in dict(theorem="True", ends=short, contractHash="0" * 64).items():
            with self.subTest(field):
                forged = self.clone(path)
                edit(forged, "refutation.json", lambda d: d.update({field: value}))
                reseal(forged)
                self.rejected(forged, "refutation")
        forged = self.clone(path)
        (forged / "refutation.json").unlink()
        reseal(forged)
        self.rejected(forged, "manifest.trust.binding")

    def test_flagged_shifts_are_part_of_the_theorem(self):
        """`exact`, `nuw`, `nsw` on a shift give poison. Lean reads the flag: it is not dropped."""
        head = ["bb.0:", "liveins: $sgpr0", "%0:_(i32) = COPY $sgpr0", "%1:_(i32) = G_CONSTANT i32 8"]
        tail = ["$sgpr0 = COPY %9(i32)", "S_ENDPGM 0, implicit $sgpr0"]
        low = ["%2:_(i32) = G_CONSTANT i32 -256", "%3:_(i32) = G_AND %0, %2"]
        high = ["%2:_(i32) = G_CONSTANT i32 16777215", "%3:_(i32) = G_AND %0, %2"]
        proved = dict(
            # The masked value has no low bits, so the old shift is exact for every input.
            exact_lshr=([*head, *low, "%9:_(i32) = exact G_LSHR %3, %1", *tail],
                        [*head, "%9:_(i32) = G_LSHR %0, %1", *tail]),
            both_shl=([*head, *high, "%9:_(i32) = nuw nsw G_SHL %3, %1", *tail],
                      [*head, "%9:_(i32) = G_SHL %0, %1", *tail]))
        for name, pair in proved.items():
            with self.subTest(name):
                row, path = self.diff(name, pair)
                self.assertEqual((row["status"], row["scope"], row["function"]["status"]),
                                 ("PROVED", "Function", "PROVED"), row["function"])
                self.assertEqual(row["function"]["axioms"], AXIOMS)
                self.assertIn("requireBit", self.source(path))
                answer, = region_replay.strict(path)["manifests"]
                self.assertEqual(answer["function"]["status"], "PROVED")
        # The new side gains a flag: it gives poison where the old side gives a value.
        row, _ = self.diff("gains_exact", ([*head, "%9:_(i32) = G_LSHR %0, %1", *tail],
                                           [*head, "%9:_(i32) = exact G_LSHR %0, %1", *tail]))
        self.assertNotEqual(row["status"], "PROVED")
        self.assertNotEqual((row.get("function") or {}).get("status"), "PROVED")
        # The flag of a comparison is a part of the theorem too.
        less = ["%5:_(i1) = samesign G_ICMP intpred(ult), %4(i32), %1", "%9:_(i32) = G_ZEXT %5(i1)"]
        row, path = self.diff("samesign", ([*head, *low, "%4:_(i32) = COPY %0", *less, *tail],
                                           [*head, *low, "%4:_(i32) = COPY %0", *[x.replace("%4(i32)", "%0(i32)") for x in less],
                                            *tail]), legal=True)
        self.assertEqual((row["status"], (row.get("function") or {}).get("status")), ("PROVED", "PROVED"), row)
        self.assertIn("requireBit", self.source(path))
        # `nnan` is a part of the theorem: the sum is poison for a NaN. Both sides keep it, and one of them has a needless COPY.
        def fast(flag, value):
            return [f"%5:_(f32) = G_BITCAST {value}(i32)", f"%6:_(f32) = {flag} G_FADD %5, %5", "%9:_(i32) = G_BITCAST %6(f32)"]
        row, path = self.diff("nnan", ([*head, "%4:_(i32) = COPY %0", *fast("nnan", "%4"), *tail], [*head, *fast("nnan", "%0"), *tail]), legal=True)
        self.assertEqual((row["status"], row["scope"], (row.get("function") or {}).get("status")), ("PROVED", "Function", "PROVED"), row)
        self.assertEqual(row["function"]["axioms"], AXIOMS)
        for side in ("old", "new"):
            graph = loads((path / f"graph.{side}.json").read_bytes())
            keys = [i["opKey"] for i in graph["instrs"]]
            # The class test of the operand and of the sum, and the poison that a forbidden class gives.
            self.assertEqual(sum(k == "G_IS_FPCLASS:3" for k in keys), 2, keys)
            self.assertTrue(any(i["opKey"] == "G_ADD" and i["flags"] == ["nuw"] for i in graph["instrs"]), keys)
        answer, = region_replay.strict(path)["manifests"]
        self.assertEqual((answer["status"], answer["function"]["status"]), ("ACCEPTED", "PROVED"))
        # The new side cannot add the flag.
        row, path = self.diff("gains_nnan", ([*head, *fast("nsz", "%0"), *tail], [*head, *fast("nsz nnan", "%0"), *tail]), legal=True)
        self.assertEqual((row["status"], row["scope"], (row.get("function") or {}).get("status")), ("REFUTED", "Function", "REFUTED"), row)
        self.assertEqual((row["function"]["theorem"], row["function"]["axioms"]), ("GMIR.FPProgram.RefutedOn Refutation.old Refutation.new (GMIR.EntryContract.Holds Refutation.inputs)", AXIOMS))
        answer, = region_replay.strict(path)["manifests"]
        self.assertEqual((answer["status"], answer["function"]["status"], answer["function"]["inputs"]),
                         ("ACCEPTED", "REFUTED", row["function"]["inputs"]))
        self.assertIn("refutation", answer["rechecked"])
        # A flag without a meaning in the model stops the composition, also if both sides have it.
        row, _ = self.diff("nofpexcept", ([*head, "%4:_(i32) = COPY %0", *fast("nofpexcept", "%4"), *tail],
                                          [*head, *fast("nofpexcept", "%0"), *tail]), legal=True)
        self.assertEqual((row["status"], row["reason"]), ("UNSUPPORTED", "fp-flags: nofpexcept on G_FADD"), row)
        self.assertFalse(row.get("function"))

    def source(self, path):
        """The Lean text that strict replay checks for this evidence."""
        graphs = {s: loads((path / f"graph.{s}.json").read_bytes()) for s in ("old", "new")}
        return "".join(map(region_program.lean_inst, region_program.program(graphs["old"]).blocks[0][0]))

    def test_only_the_theorem_resolves_the_plan(self):
        """S18: the root, the loop duties and the trust note follow the kernel-checked theorem."""
        path = self.copy("count-mask")
        plan = loads((path / "proof-plan.json").read_bytes())
        self.assertEqual(plan["theorem"], loads((path / "function.json").read_bytes())["theorem"])
        self.assertEqual({x["status"] for x in plan["nodes"]}, {"checked"})
        duties = loads((path / "relations.json").read_bytes())["obligations"]
        self.assertEqual(({x["status"] for x in duties}, len(duties)), ({"checked"}, 7))

        # A function without the theorem: a refuted region. Its root may not be promoted.
        old = "%a = G_AND %x, #255\n%b = G_AND %a, #15\n%r = G_XOR %b, %y"
        new = "%b = G_AND %x, #14\n%r = G_XOR %b, %y"
        row, open_path = self.diff("f", [fx.block(text, "%r") for text in (old, new)])
        self.assertNotEqual(row["status"], "PROVED")
        plan = loads((open_path / "proof-plan.json").read_bytes())
        self.assertIsNone(plan["theorem"])
        self.assertEqual([x["status"] for x in plan["nodes"] if x["kind"] == "root"], ["unresolved"])
        faults = dict(
            root=lambda d: [x.update(status="checked") for x in d["nodes"] if x["kind"] == "root"],
            theorem=lambda d: d.update(theorem="GMIR.Program.Refines Composition.old Composition.new"),
            every_node=lambda d: (d.update(theorem="T"), [x.update(status="checked") for x in d["nodes"]]))
        for name, change in faults.items():
            with self.subTest(name):
                forged = self.clone(open_path)
                edit(forged, "proof-plan.json", change)
                reseal(forged)
                self.rejected(forged, "proof-plan")

        # With the theorem: a duty or a node may not go back, and the plan may not name another theorem.
        for name, file, change in (
                ("duty", "relations.json", lambda d: d["obligations"][0].update(status="unresolved")),
                ("node", "proof-plan.json", lambda d: d["nodes"][-1].update(status="unresolved")),
                ("name", "proof-plan.json", lambda d: d.update(theorem="True"))):
            with self.subTest(name):
                forged = self.copy("count-mask")
                edit(forged, file, change)
                reseal(forged)
                self.rejected(forged, "relations.obligations" if name == "duty" else "proof-plan")

    def test_compiled_mode_never_proves(self):
        """S21: the development mode screens with compiled code. Its row stays below PROVED."""
        pair = [diamonds(3, new) for new in (False, True)]
        row, path = self.diff("diamonds", pair, "--compiled")
        self.assertEqual((row["status"], row["function"]["reason"], row["function"]["compiledCheck"]),
                         ("REGIONS_PROVED", "compiled-transport", "pass"))
        self.assertGreater(row["function"]["nativeAxioms"], 0)
        manifest = loads((path / "manifest.json").read_bytes())
        self.assertEqual((manifest["trust"]["transport"], manifest["trust"]["binding"]),
                         ("compiled-checker", "python-checked"))
        self.assertFalse((path / "function.json").exists())
        answer, = region_replay.strict(path)["manifests"]
        self.assertIsNone(answer["function"])

        # The default needs no switch and is the kernel alone.
        proved, kernel = self.diff("diamonds", pair)
        self.assertEqual((proved["status"], proved["function"]["axioms"]), ("PROVED", AXIOMS))
        self.assertEqual(loads((kernel / "manifest.json").read_bytes())["trust"]["transport"], "kernel-chunks")
        self.assertEqual(self.diff("diamonds", pair, "--kernel-only")[0]["status"], "PROVED")

        # A proof of the kernel mode moved under a compiled manifest is not accepted.
        for name in ("function.json", "composition.json", "proof-plan.json", "relations.json"):
            shutil.copy(kernel / name, path / name)
        reseal(path, trust=dict(manifest["trust"], binding="lean-checked"))
        self.rejected(path, "manifest.trust.transport")

        # `native_decide` in a formal theorem: the axiom audit rejects it.
        graphs, coverage, records, jobs = self.load(kernel)
        doc = region_compose.compose(graphs, coverage, records)
        source, sides, _ = region_program.render(doc, graphs, jobs, compiled=True)
        source = source.replace(region_program.COMPILED_TRAILER, region_program.TRAILER)
        with self.assertRaises(region_program.Rejected) as caught:
            region_program.audited(source, sides, 300, region_program.THEOREM, "")
        self.assertIn("unexpected axiom", str(caught.exception))

    def test_past_the_budget_the_kernel_mode_reports_unknown(self):
        pair = [diamonds(40, new) for new in (False, True)]
        if os.environ.get("GMIR_MIR_ENGINE") != "paired":
            files = [self.root / name for name in ("budget-old.mir", "budget-new.mir")]
            for path, body in zip(files, pair):
                path.write_text(fx.module(dict(diamonds=body)))
            out = self.root / "timeout"
            run = gmir("diff", *files, "--forward", "--strict-ci", "--output", out,
                       env={**os.environ, "GMIR_LEAN_SECONDS": "1"}, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(run.returncode, 5, run.stderr)
            self.assertIn('"code":"LEAN_TIMEOUT"', run.stderr)
            row = json.loads(run.stdout)["runs"][0]["functions"]["diamonds"]
            self.assertEqual((row["status"], row["reason"]), ("UNKNOWN", "verifier-timeout"))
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
            self.assertEqual(json.loads(checked.stdout)["summary"]["verdict"], "UNKNOWN")
            local = out / row["regions"][0]["claim"]
            original = local.read_bytes()
            local.write_bytes(b"theorem verified : True := trivial\n")
            self.assertIn("claim rejected", replay().stderr)
            local.write_bytes(original)
            for limit in (0, 91):
                edit(out, "request.json", lambda d: d.update(leanSeconds=limit))
                rejected = replay()
                self.assertNotEqual(rejected.returncode, 0)
                self.assertIn("invalid Lean budget", rejected.stderr)
            return
        row, path = self.diff("diamonds", pair, env=dict(GMIR_LEAN_SECONDS="1"))
        self.assertEqual((row["status"], row["reason"]), ("UNKNOWN", "verifier-timeout"))
        self.assertEqual({r["status"] for r in row["regions"]}, {"REGION_PROVED"})
        self.assertFalse((path / "function.json").exists())
        self.assertEqual(loads((path / "manifest.json").read_bytes())["trust"]["binding"], "python-checked")

    def test_a_block_map_is_checked_by_lean(self):
        """Review 2.2: the new side lists its blocks in another order. Lean checks the block map."""
        from test_region_discovery import count_mask_variants, swap_exit_and_latch
        old, new = count_mask_variants()["cm"]
        row, path = self.diff("cm", [old, swap_exit_and_latch(new)], "--total")
        self.assertEqual((row["status"], row["basis"]), ("PROVED", "function-theorem"))
        composition = loads((path / "composition.json").read_bytes())
        self.assertEqual(composition["blockOrder"], [0, 1, 3, 2])
        graphs, _, _, jobs = self.load(path)
        source, sides, _ = region_program.render(composition, graphs, jobs,
                                                 contract=loads((path / "contract.json").read_bytes()))
        self.assertIn("def newPlaced : Program := newAligned.relabel [0, 1, 3, 2] [0, 1, 3, 2]", source)
        self.assertRegex(source, r"def new : Program := newPlaced\.rename \(tableMap \d+ numbers\)")
        self.assertIn("Program.Refines.relabel topAligned (by decide +kernel)", source)
        # The program that Lean echoes is the new side in the block order and with the numbers of its snapshot.
        self.assertEqual(sides["new"].echo(), region_program.program(graphs["new"]).echo())
        answer, = region_replay.strict(self.clone(path))["manifests"]
        self.assertEqual((answer["function"]["status"], answer["function"]["conclusion"]), ("PROVED", TOTAL))
        faults = dict(
            dropped=lambda d: d.pop("blockOrder"),
            other=lambda d: d.update(blockOrder=[0, 2, 1, 3]),
            entry=lambda d: d.update(blockOrder=[1, 0, 3, 2]),
            repeated=lambda d: d.update(blockOrder=[0, 1, 3, 3]),
            identity=lambda d: d.update(blockOrder=[0, 1, 2, 3]))
        for name, change in faults.items():
            with self.subTest(name):
                forged = self.clone(path)
                edit(forged, "composition.json", change)
                edit(forged, "function.json",
                     lambda d: d.update(composition=digest(loads((forged / "composition.json").read_bytes()))))
                reseal(forged)
                self.rejected(forged, "")

    def test_each_loop_duty_names_the_evidence_that_resolves_it(self):
        """Review 2.3: a checked duty points to the part of the composition that the theorem used."""
        down = [spin(new, True) for new in (False, True)]
        sources = dict(init="composition.edgeProofs", guard="composition.blocks", body="composition.blocks",
                       backedge="composition.edgeProofs", exit="composition.edgeProofs", frame="composition.kill")
        paths = {}
        for flags, progress, closed in (((), "composition.synchronous-steps", []),
                                        (("--total",), "composition.termination", ["missing-rank"])):
            row, path = self.diff("down", down, *flags)
            self.assertEqual(row["status"], "PROVED")
            paths[flags] = self.clone(path)
            duties = {d["kind"]: d for d in loads((path / "relations.json").read_bytes())["obligations"]}
            self.assertEqual({k: d["evidence"]["source"] for k, d in duties.items()}, dict(sources, progress=progress))
            # No final gap is left. A gap of the search stays visible as a closed gap.
            self.assertEqual(({k for k, d in duties.items() if d["gaps"]}, duties["progress"]["closedGaps"]),
                             (set(), closed))
            composition = loads((path / "composition.json").read_bytes())
            if flags:
                self.assertEqual(duties["progress"]["evidence"]["digest"], digest([composition["termination"]]))
            self.assertEqual(region_replay.strict(paths[flags])["manifests"][0]["function"]["status"], "PROVED")
        other = loads((paths[()] / "relations.json").read_bytes())["obligations"]

        def duty(kind, change):
            return lambda d: [change(x) for x in d["obligations"] if x["kind"] == kind]
        faults = dict(
            digest=duty("progress", lambda x: x["evidence"].update(digest="0" * 64)),
            source=duty("progress", lambda x: x["evidence"].update(source="composition.synchronous-steps")),
            blocks=duty("body", lambda x: x["evidence"].update(blocks=[0])),
            dropped=duty("frame", lambda x: x.update(evidence=None)),
            reopened=duty("progress", lambda x: x.update(gaps=["missing-rank"], closedGaps=[])),
            hidden=duty("progress", lambda x: x.update(closedGaps=[])),
            # The duties of the default conclusion do not resolve the duties of the total one.
            moved=lambda d: d.update(obligations=other))
        for name, change in faults.items():
            with self.subTest(name):
                forged = self.clone(paths[("--total",)])
                edit(forged, "relations.json", change)
                reseal(forged)
                # The ids of the duties differ between the conclusions, so the regions refuse them first.
                self.rejected(forged, "regions[].obligationIds" if name == "moved" else "relations.obligations")

        # Without the theorem no duty has evidence.
        forever = [spin(new, False) for new in (False, True)]
        row, path = self.diff("spin", forever, "--total")
        self.assertNotEqual(row["status"], "PROVED")
        duties = loads((path / "relations.json").read_bytes())["obligations"]
        self.assertEqual(({d["status"] for d in duties}, {d["evidence"] for d in duties}), ({"unresolved"}, {None}))
        self.assertEqual([d["gaps"] for d in duties if d["kind"] == "progress"], [["missing-rank"]])

    def test_the_total_conclusion_needs_old_side_termination(self):
        """S22: `--total` is another theorem. It needs a rank for the old function, and Lean decides the rank."""
        down = [spin(new, True) for new in (False, True)]
        row, path = self.diff("down", down, "--total")
        self.assertEqual((row["status"], row["conclusion"], row["function"]["axioms"]), ("PROVED", TOTAL, AXIOMS))
        self.assertTrue(row["function"]["theorem"].startswith(
            "GMIR.Program.Total Composition.old Composition.new (GMIR.DefinedOn [(32, "))
        term = loads((path / "composition.json").read_bytes())["termination"]
        self.assertEqual(([f["stage"] for f in term["facts"]], term["facts"][1]["ctr"] is not None), ([2, 1, 1, 0], True))
        answer, = region_replay.strict(path)["manifests"]
        self.assertEqual((answer["function"]["status"], answer["function"]["conclusion"]), ("PROVED", TOTAL))

        # Forged evidence, sealed again in full. (Later runs replace the input files of `path`.)
        def facts(change):
            return lambda d: change(d["termination"]["facts"])
        faults = dict(
            counter=("composition.json", facts(lambda f: f[1].update(ctr=None)), "function.json"),
            nonzero=("composition.json", facts(lambda f: f[2].update(nz=[])), "function.json"),
            stage=("composition.json", facts(lambda f: f[3].update(stage=5)), "function.json"),
            inputs=("composition.json", lambda d: d["termination"].update(inputs=[]), "termination.inputs"),
            dropped=("composition.json", lambda d: d.pop("termination"), "termination"),
            weaker=("function.json", lambda d: d.update(theorem=region_program.THEOREM), "function"),
            domain=("contract.json", lambda d: d.update(admissible={"and": []}), "contract.admissible"))
        for name, (file, change, field) in faults.items():
            with self.subTest(name):
                forged = self.clone(path)
                edit(forged, file, change)
                if name == "weaker":
                    edit(forged, "proof-plan.json", lambda d: d.update(theorem=region_program.THEOREM))
                if file == "composition.json":
                    edit(forged, "function.json",
                         lambda d: d.update(composition=digest(loads((forged / "composition.json").read_bytes()))))
                reseal(forged)
                self.rejected(forged, field)

        # 1. Both sides can run forever. The default conclusion holds and says what it is. The total one has no rank.
        forever = [spin(new, False) for new in (False, True)]
        plain, _ = self.diff("spin", forever)
        self.assertEqual((plain["status"], plain["conclusion"], plain["function"]["theorem"]),
                         ("PROVED", region_program.CONCLUSION, region_program.RESTRICTED))
        open_row, open_path = self.diff("spin", forever, "--total")
        self.assertEqual((open_row["status"], open_row["conclusion"]), ("REGIONS_PROVED", TOTAL))
        self.assertIn("missing-rank", open_row["function"]["reason"])
        self.assertFalse((open_path / "function.json").exists())

        # 2. Equal code on both sides is not a total result either: no theorem is stated for it.
        for pair in ([forever[0]] * 2, [down[0]] * 2):
            same, _ = self.diff("same", pair, "--total")
            self.assertEqual((same["status"], same["function"]), ("NO_GMIR_CHANGE", None))

        # 3. A rank that does not decrease, for the loop that runs forever: the kernel rejects it.
        graphs, coverage, records, jobs = self.load(open_path)
        contract = loads((open_path / "contract.json").read_bytes())
        doc = region_compose.compose(graphs, coverage, records)
        doc.update(conclusion=TOTAL, termination=dict(term, facts=[dict(f) for f in term["facts"]]))
        with self.assertRaises(region_program.Rejected) as caught:
            region_program.check(doc, graphs, jobs, contract=contract)
        self.assertIn("Lean rejected", str(caught.exception))

        # F8: evidence of the default conclusion relabelled as total.
        forged = self.copy("count-mask")
        edit(forged, "contract.json", lambda d: d.update(conclusion=TOTAL, admissible={"and": [dict(defined=0)]}))
        for name in ("function.json", "composition.json"):
            edit(forged, name, lambda d: d.update(conclusion=TOTAL))
        reseal(forged)
        self.rejected(forged, "")

    @unittest.skipIf(os.environ.get("GMIR_MIR_ENGINE") == "paired", "native control bindings")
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
        self.assertEqual(bad["witness"], [[1, 2], [[9, 8]]])
        path = out / f"binding-{good['index']}.json"
        binding = json.loads(path.read_bytes())
        self.assertEqual(binding["profile"], "gfx1250-scalar-cfg/v3")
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
        native = os.environ.get("GMIR_MIR_ENGINE") != "paired"
        size, work = {}, {}
        for n in (50, 100):
            for k, which in enumerate(("before", "after")):
                (self.root / (which + ".mir")).write_text(fx.module(dict(diamonds=diamonds(n, bool(k)))))
            out = self.root / f"diamonds{n}"
            run = gmir("diff", self.root / "before.mir", self.root / "after.mir", "--forward", "--output", out)
            self.assertEqual(run.returncode, 0, run.stderr)
            if native:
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
                continue
            row = next(r for r in rows(json.loads((out / "report.json").read_bytes())) if r["regions"])
            self.assertEqual((row["status"], row["scope"], len(row["regions"])), ("PROVED", "Function", n))
            evidence, = out.glob("evidence/*")
            doc = (evidence / "composition.json").read_bytes()
            graphs, _, _, jobs = self.load(evidence)
            size[n], work[n] = len(doc), (loads(doc), graphs, jobs, loads((evidence / "contract.json").read_bytes()))
        cost = {n: [] for n in work}
        for n in (50, 100, 50, 100):     # In turn, so a change of the load meets both sizes.
            start = self.child_cpu()
            if native:
                # Time just the freshly generated kernel task, outside the library audit and strict replay.
                run = self.kernel(work[n])
                self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
                self.assertTrue(run.stdout.endswith(b"KERNEL_CHECKED\n"))
            else:
                region_program.check(*work[n][:3], contract=work[n][3])
            cost[n].append(self.child_cpu() - start)
        print("CPU seconds", cost, "bytes", size, file=sys.stderr)
        self.assertGreater(min(cost[50]), 0)
        self.assertLessEqual(min(cost[100]), 3 * min(cost[50]), cost)
        self.assertLessEqual(size[100], 3 * size[50], size)


if __name__ == "__main__":
    unittest.main()
