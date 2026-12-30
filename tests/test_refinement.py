"""The refinement contract in production: acceptance cases A01 to A10 through the commands.

`gmir diff` decides each pair of refinement_cases.py, and `gmir replay --strict`
decides it again from the evidence alone. The forged evidence below has correct
digests, so only the checker and Lean can reject it.
"""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile
import unittest
from unittest import mock

import native_report
import region_fixtures as fx
import gisel
import refinement_cases
import region_choice
import region_cycle
import region_program
import regions
import region_replay
from region_core import contract, proofplan, schema
from region_core.canon import RegionError, canonical, digest, loads
from region_core.graph.model import Graph
from slots import each
from test_region_compose import AXIOMS
from test_region_replay import edit, rebuild, reseal
from test_region_repairs import case_of
from test_region_report import environment, replay
from test_regions import gmir


def setUpModule():
    # The subject is strict replay, tampering or the library audit.
    fx.real_library_checks()


RETIRED = "source_returns_implies_target_returns"
PROVED = ("PROVED", "function-theorem")
REFUTED = ("REFUTED", "function-refutation")
# Forms of a function header that the pinned llvm-as accepts. Each one names the CPU of the function.
HEADERS = ("#0", '#0 section "a) #1 {"', "unnamed_addr #0 align 4", "#0 prefalign(16)", "#0 prefix { i32 } { i32 1 }",
           "#1 #0", '"target-cpu" = "CPU" "target-features"="FEATURES" nounwind', '#0 prefalign(16) gc "statepoint-example"',
           "addrspace(0) #0 prefalign(32)")
# Name to (status, basis) and, for a refutation, the endings of the source and the target.
EXPECTED = dict(
    a01_narrowing=PROVED, a02_expansion=(*REFUTED, "returns", "returns"),
    a03_identical=PROVED, a03_identical_back=PROVED,
    a04_disjoint=(*REFUTED, "returns", "returns"), a04_disjoint_back=(*REFUTED, "returns", "returns"),
    a05_correlated=(*REFUTED, "returns", "returns"),
    a05_joint_narrowing=PROVED, a05_joint_expansion=(*REFUTED, "returns", "returns"),
    dead_proved=PROVED, dead_proved_back=PROVED, dead_changed=PROVED, dead_physical=PROVED,
    dead_refuted=(*REFUTED, "returns", "returns"), dead_constant=PROVED,
    a06_division=(*REFUTED, "returns", "undefined"), a06_branch=(*REFUTED, "returns", "undefined"),
    a07_diverges=(*REFUTED, "returns", "diverges"), a07_removed=(*REFUTED, "diverges", "returns"),
    a08_undefined=(*REFUTED, "returns", "undefined"), a08_forever=(*REFUTED, "returns", "diverges"),
    a09_source_ub=PROVED, a09_dead_poison=PROVED, a09_dead_poison_back=PROVED,
    a09_poison_is_not_ub=(*REFUTED, "returns", "undefined"),
    kept_proved=PROVED, kept_refuted=(*REFUTED, "returns", "returns"),
    kept_undefined=(*REFUTED, "returns", "undefined"), kept_diverges=(*REFUTED, "returns", "diverges"),
    # The local rule is wrong, but the source has UB on each input. The function stays open.
    a09_any_result=("REGIONS_REFUTED", "regions"),
    open_slow=("REGIONS_REFUTED", "regions"), open_choice=("UNSUPPORTED", "regions"),
    **dict.fromkeys(("invalid_block", "invalid_order", "invalid_order_in_block", "invalid_order_in_target",
                     "invalid_entry_phi", "invalid_path"), ("INVALID_INPUT", None)))
MODES = dict(default=[], total=["--total"], compiled=["--compiled"])


BINARY = dict(G_ADD=lambda a, b: a + b, G_AND=lambda a, b: a & b, G_OR=lambda a, b: a | b, G_XOR=lambda a, b: a ^ b,
              G_SHL=lambda a, b: a << b if b < 32 else None, G_UDIV=lambda a, b: a // b,
              G_ICMP=lambda a, b: a == b)


def reference(lines, inputs, limit=400):
    """Run MIR text. Return ("returns", values), ("undefined",), ("diverges",) or ("open",).

    This interpreter uses nothing of the pipeline: not its reader, its graphs or its executor.
    It is written from LangRef.md at the model pin. None is poison.
    """
    blocks, name = {}, "entry"
    for line in lines:
        if line.startswith("bb."):
            name = line.rstrip(":")
        elif not line.startswith(("successors", "liveins")):
            blocks.setdefault(name, []).append(line)
    # Repetition of control and trap operands suffices for divergence.
    # A write on an exit path must not introduce a loop-carried dependency.
    live = {b: set() for b in blocks}
    changed = True
    while changed:
        changed = False
        for b, block in blocks.items():
            needed = set()
            for line in reversed(block):
                target, _, code = line.rpartition(" = ")
                if code.startswith("G_BR"):
                    needed.update(live[code.split()[-1][1:]])
                place = target.split(":")[0]
                if place in needed or code.startswith(("G_BRCOND", "G_UDIV")):
                    needed.discard(place)
                    needed.update(re.findall(r"%\d+|\$\w+", code))
            if needed - live[b]:
                live[b].update(needed)
                changed = True
    regs, here, came, seen, out = dict(inputs), next(iter(blocks)), None, set(), {}
    for _ in range(limit):
        state = (here, came, *sorted((k, v) for k, v in regs.items() if k in live[here]))
        if state in seen:
            return ("diverges",)
        seen.add(state)
        phis, jump = {}, None
        for line in blocks[here]:
            target, _, code = line.rpartition(" = ")
            names = re.findall(r"%bb\.\d+|%\d+|\$\w+", code)
            if not code.startswith("G_PHI"):
                regs.update(phis)
                phis = {}
            if code.startswith("S_ENDPGM"):
                # A virtual register has no name for the caller, only its place in the list.
                return ("returns", tuple((x if x[0] == "$" else k, regs[x]) for k, x in enumerate(names)))
            if code.startswith("G_BRCOND"):
                if regs[names[0]] is None:
                    return ("undefined",)
                if regs[names[0]]:
                    jump = names[1]
                    break
                continue
            if code.startswith("G_BR "):
                jump = names[0]
                break
            place = target.split(":")[0]
            if code.startswith("G_PHI"):
                phis[place] = regs[names[names.index("%" + came) - 1]]
                continue
            if code.startswith("G_CONSTANT"):
                value = code.split()[-1]
                value = int(value == "true") if value in ("true", "false") else int(value) % (1 << 32)
            elif code.startswith("COPY"):
                value = regs[names[0]]
            else:
                a, b = (regs[x] for x in names)
                op = code.split()[0]
                if op == "G_UDIV" and not b:
                    return ("undefined",)
                value = None if None in (a, b) else BINARY[op](a, b)
                value = value if value is None else int(value) % (1 << 32)
            regs[place] = value
            if place.startswith("$"):
                out[place] = value
        if jump is None:
            return ("returns", tuple(sorted(out.items())))
        came, here = here, jump[1:]
    return ("open",)


def allowed(source, target):
    """None if the run of one side has no known end."""
    if "open" in (source[0], target[0]):
        return None
    if source[0] == "undefined":
        return True
    if source[0] != target[0]:
        return False
    return source[0] == "diverges" or all(
        a[0] == b[0] and a[1] in (None, b[1]) for a, b in zip(source[1], target[1], strict=True))


def wrong_relations():
    """Relations that a wrong contract could use. Each one takes the results of one run of each side."""
    def outputs(source, target, test):
        return test(a[1] in (None, b[1]) for a, b in zip(source[1], target[1], strict=True))

    def values(source):
        return {a[1] for a in source[1]}
    return dict(
        exchanged=lambda s, t: allowed(t, s),
        any_output=lambda s, t: outputs(s, t, any) if s[0] == t[0] == "returns" else allowed(s, t),
        target_returns_only=lambda s, t: True if t[0] in ("undefined", "diverges") else allowed(s, t),
        source_returns_only=lambda s, t: True if s[0] == "diverges" else allowed(s, t),
        source_ub_is_a_value=lambda s, t: s[0] == t[0] if s[0] == "undefined" else allowed(s, t),
        poison_is_ub=lambda s, t: True if s[0] == "returns" and None in values(s) else allowed(s, t))


def with_theorem(path):
    """Make the proof plan and the duties that go with the function files of the directory."""
    plan_again(path, loads((path / "function.json").read_bytes())["theorem"])


def without_theorem(path):
    plan_again(path, None)


def plan_again(path, theorem):
    files = {n: loads((path / n).read_bytes()) for n in (
        "alignment.json", "contract.json", "coverage.json", "regions.json", "relations.json", "instances.json")}
    plan = proofplan.build(files["alignment.json"], files["contract.json"], files["coverage.json"],
                           files["regions.json"]["regions"], files["relations.json"],
                           files["instances.json"]["instances"], theorem=theorem)
    (path / "proof-plan.json").write_bytes(canonical(plan) + b"\n")


def stop(kind):
    """More steps than each run of a pair that stops, and few enough to evaluate a run that does not."""
    return dict(kind=kind, fuel=200)


class Refinement(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        cls.cases = refinement_cases.build()
        for k, which in enumerate(("before", "after")):
            (cls.root / (which + ".mir")).write_text(fx.module({n: p[k] for n, p in cls.cases.items()}))

        def diff(mode):
            run = gmir("diff", cls.root / "before.mir", cls.root / "after.mir", "--forward", *MODES[mode],
                       "--output", cls.root / mode, env=environment({}))
            if run.returncode:
                raise AssertionError(f"{mode}: {run.stdout}{run.stderr}")
            return native_report.functions(cls.root / mode), replay(cls.root / mode)
        cls.runs = dict(zip(MODES, each(diff, MODES)))

    def evidence(self, name, mode="default"):
        path, = (self.root / mode / "evidence").glob("*-" + name)
        return path

    def clone(self, path):
        """Copy one evidence directory with the raw snapshots next to it."""
        target = Path(tempfile.mkdtemp(dir=self.root)) / "run"
        shutil.copytree(path.parents[1] / "snapshots", target / "snapshots")
        shutil.copytree(path, target / "evidence" / path.name)
        return target / "evidence" / path.name

    def contract(self, name):
        return loads((self.evidence(name) / "contract.json").read_bytes())

    def graphs(self, name):
        return {s: loads((self.evidence(name) / f"graph.{s}.json").read_bytes()) for s in ("old", "new")}

    def rejected(self, path, *words):
        """Strict replay rejects the directory for one of the named reasons."""
        with self.assertRaises((RegionError, region_replay.proof.Rejected)) as caught:
            region_replay.strict(path)
        self.assertTrue(any(w in str(caught.exception) for w in words), str(caught.exception))

    def test_each_case_has_the_expected_verdict(self):
        self.assertEqual(set(EXPECTED), set(self.cases))
        rows, (code, answer, err) = self.runs["default"]
        self.assertEqual(code, 0, err)
        replayed = {x["name"]: x for x in answer["manifests"]}
        for name, (status, basis, *ends) in EXPECTED.items():
            with self.subTest(name):
                row, again = rows[name], replayed[name]
                self.assertEqual((row["status"], row["basis"]), (status, basis), row)
                self.assertEqual((row["conclusion"], again["claim"]),
                                 (contract.REFINES, dict(status=status, basis=basis, conclusion=contract.REFINES)))
                if status not in ("PROVED", "REFUTED"):
                    self.assertNotIn((row["function"] or {}).get("status"), ("PROVED", "REFUTED"))
                    self.assertFalse(again.get("function"))
                    continue
                for view in (row["function"], again["function"]):
                    self.assertEqual(view["status"], status)
                    self.assertEqual(view["theorem"], ("¬ GMIR.Program.RefinesOn Refutation.old Refutation.new (GMIR.EntryContract.Holds Refutation.inputs)"
                                                       if ends else "GMIR.Program.RefinesOn Composition.old Composition.new (GMIR.EntryContract.Holds Composition.inputs)"))
                    if ends:
                        self.assertEqual(view["ends"], dict(old=ends[0], new=ends[1]))
                        self.assertEqual(view["assumptions"],
                                         (["entry:gmir-entry-v2"] if row["admissible"]["and"] else []) +
                                         (["source-divergence-is-defined"] if ends[0] == "diverges" else []))
                self.assertEqual(row["function"]["axioms"], AXIOMS)

    def observations(self, name):
        """Use the certified input, or a defined input that exercises the return path."""
        row = self.runs["default"][0][name]
        entry = {f"${r}gpr{k}": None for r in "sv" for k in (0, 1)}
        if row["status"] == "REFUTED":
            entry.update(row["function"]["inputs"])
        else:
            entry.update({"$vgpr0": 1, "$vgpr1": 1, "$sgpr0": 0})
        return tuple(reference(lines, entry) for lines in self.cases[name])

    def test_an_independent_interpreter_agrees(self):
        """Check the odd low bit, a zero divisor and a nonzero counter."""
        rows, _ = self.runs["default"]
        for name, (status, _, *ends) in EXPECTED.items():
            if name == "open_choice" or status == "INVALID_INPUT":
                continue
            with self.subTest(name):
                source, target = self.fixed_run(name)
                self.assertIs(allowed(source, target), status != "REFUTED")
                if status == "REFUTED":
                    self.assertEqual((source[0], target[0]), tuple(ends))
                    if "diverges" not in ends:
                        given = rows[name]["function"]["inputs"]
                        self.assertIs(allowed(*(reference(x, {f"${r}gpr{k}": None for r in "sv" for k in (0, 1)} | given)
                                                for x in self.cases[name])), False)

    def fixed_run(self, name):
        entry = {"$sgpr0": 16, "$sgpr1": 0, "$vgpr0": 1, "$vgpr1": 0}
        if name == "open_slow":
            entry["$sgpr0"] = 0  # Both versions exit immediately.
        return tuple(reference(x, entry) for x in self.cases[name])

    def test_the_cases_detect_a_wrong_relation(self):
        runs = {name: self.fixed_run(name) for name, (status, *_) in EXPECTED.items() if status in ("PROVED", "REFUTED")}

        def misses(relation):
            return {name for name, pair in runs.items() if relation(*pair) != (EXPECTED[name][0] == "PROVED")}
        self.assertEqual(misses(allowed), set())
        found = {name: misses(relation) for name, relation in wrong_relations().items()}
        for name, cases in dict(
                exchanged={"a01_narrowing", "a02_expansion", "a05_joint_narrowing"},
                any_output={"a05_joint_expansion"},
                target_returns_only={"a06_division", "a07_diverges", "a08_undefined", "a08_forever"},
                source_returns_only={"a07_removed"}, source_ub_is_a_value={"a09_source_ub"},
                poison_is_ub={"a05_joint_expansion", "a09_poison_is_not_ub"}).items():
            with self.subTest(name):
                self.assertLessEqual(cases, found[name], found[name])

    def test_the_outputs_are_compared_for_one_entry_state(self):
        """A05: over all inputs each output has the same values on both sides, and only the pair differs.

        This is the limit of the MIR cases. For one entry state a deterministic source permits each
        combination of the values of its outputs, so the joint relation and the relation for each output
        alone agree there. tests/RegionSets.lean has the sets in which they differ.
        """
        rows, _ = self.runs["default"]
        runs = [[reference(x, {"$vgpr0": a, "$vgpr1": 0})[1] for x in self.cases["a05_correlated"]]
                for a in (0, 1)]
        for k in (0, 1):
            source, target = ({run[side][k] for run in runs} for side in (0, 1))
            self.assertEqual((source, target), ({(f"$vgpr{k}", 0), (f"$vgpr{k}", 1)},) * 2)
        self.assertFalse({run[0] for run in runs} & {run[1] for run in runs})
        self.assertEqual(rows["a05_correlated"]["status"], "REFUTED")

    def test_a_proof_and_a_refutation_name_the_same_programs(self):
        """One MIR pair under one contract has one proposition. Thus the kernel accepts one answer only."""
        rows, _ = self.runs["default"]
        for name, (status, _, *ends) in EXPECTED.items():
            if status not in ("PROVED", "REFUTED"):
                continue
            with self.subTest(name):
                graphs = self.graphs(name)
                claim = {s: digest(region_program.Program(graphs[s]).echo()) for s in ("old", "new")}
                path = self.evidence(name) / ("function.json" if status == "PROVED" else "refutation.json")
                self.assertEqual(loads(path.read_bytes())["programs"], claim)
        # The numbers of the composed proof are not the numbers of the claim in these pairs.
        for name in ("dead_proved", "dead_proved_back", "dead_changed", "dead_physical"):
            graphs, path = self.graphs(name), self.evidence(name)
            names = loads((path / "composition.json").read_bytes())["names"]["new"]
            self.assertNotEqual(names, region_program.Program(graphs["new"]).names)
            request = loads((path / "contract.json").read_bytes())
            # Reject forged counterexamples for a low bit and a full byte.
            for purpose, value in (("low bit", 1), ("full byte", 255)):
                with self.subTest(name, purpose=purpose), self.assertRaises(region_program.Rejected) as caught:
                    region_program.check_refutation(graphs, {"$vgpr0": value}, dict(
                        old=stop("returns"), new=stop("returns")), request)
                self.assertIn("did not confirm", str(caught.exception))
        # The control: the same check accepts a real difference behind the dead instruction.
        self.assertEqual(rows["dead_refuted"]["function"]["status"], "REFUTED")

    @native_report.retired(native_report.DOCUMENTS)
    def test_replay_rejects_a_refutation_of_a_proved_pair(self):
        """The evidence of the review finding: a refutation in place of the proof, with correct digests."""
        forged = self.clone(self.evidence("dead_proved"))
        proof = loads((forged / "function.json").read_bytes())
        request = loads((forged / "contract.json").read_bytes())
        ends = dict(old=stop("returns"), new=stop("returns"))
        source, sides, theorem = region_program.render_refutation(
            self.graphs("dead_proved"), {"$vgpr0": 1}, ends, request)
        programs = {s: digest(p.echo()) for s, p in sides.items()}
        self.assertEqual(programs, proof["programs"])
        record = schema.stamp(
            "FunctionRefutation/v1", theorem=theorem, axioms=AXIOMS, lean=digest(source), programs=programs,
            inputs={"$vgpr0": 1}, ends=ends, graphs=proof["graphs"], contractHash=proof["contractHash"],
            conclusion=proof["conclusion"])
        (forged / "refutation.json").write_bytes(canonical(schema.check(record, "FunctionRefutation/v1")) + b"\n")
        with_both = self.clone(forged)
        reseal(with_both)
        self.rejected(with_both, "a function is not proved and refuted")
        for name in ("function.json", "composition.json"):
            (forged / name).unlink()
        without_theorem(forged)
        reseal(forged)
        self.rejected(forged, "did not confirm the counterexample")

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_wrong_register_table_is_rejected(self):
        """The table that goes from the numbers of the proof to the numbers of the claim is not trusted."""
        path = self.evidence("dead_changed")
        graphs, doc = self.graphs("dead_changed"), loads((path / "composition.json").read_bytes())
        jobs = {x["certificate"]: ((path / x["certificate"]).read_bytes(), (path / x["rewrite"]).read_bytes())
                for x in loads((path / "instances.json").read_bytes())["instances"]}
        source, sides, theorem = region_program.render(doc, graphs, jobs)
        tree = re.search(r"^def numbers : Shifts := (.*)$", source, re.M)[1]
        leaf, start, image = re.search(r"\(\.leaf (\d+) (\d+)\)", tree).group(0, 1, 2)
        moved = tree.replace(leaf, f"(.leaf {start} {int(image) + 1})", 1)
        self.assertIn(region_program.PLACES, source.splitlines())
        layout = re.search(r"^def written : Layout := (.*)$", source, re.M)[1]
        # The width of a register (33 is 32 + 1), and the blocks that ran before the entry block.
        home = re.search(r"\.leaf ⟨0x0, 0, 0, \d+, 0x0⟩", layout)[0]
        for old, new in ((f"Shifts := {tree}", f"Shifts := {moved}"), (region_program.PLACES, "example : firstLocation = 1099511627776 := rfl"),
                         ("(.leaf (33, 0))", "(.leaf (32, 0))"),
                         (home, home.replace("⟨0x0,", "⟨0x1,"))):
            with self.subTest(new[:20]), self.assertRaises(region_program.Rejected):
                self.assertIn(old, source)
                region_program.audited(source.replace(old, new), sides, 300, theorem, "")

    def machines(self, label, sides, field, modes=("default", "total"), flags=("", ""), attrs=("", ""),
                 triple="amdgcn-amd-amdhsa"):
        """Run the commands on two machines and check that no function claim is made.

        `sides` gives the CPU and the features of the old and the new snapshot, `flags` module text
        and `attrs` more function attributes of each side. Each pair has another form of the function
        header. The pinned llvm-dis prints each form in one way, and the complete printed machine
        (`provenance.machine`) differs. Replay applies the rule itself: forged claims that are correct
        for one machine are rejected.
        """
        names = ("a01_narrowing", "a02_expansion", "a06_division", "a08_undefined", "a08_forever", "a09_source_ub",
                 "dead_proved", "dead_constant", "dead_refuted")
        root = self.root / label
        root.mkdir()
        for k, (which, (cpu, features), extra, attr) in enumerate(zip(("before", "after"), sides, flags, attrs,
                                                                      strict=True)):
            text = fx.module({n: self.cases[n][k] for n in names}, cpu=cpu, features=features, triple=triple)
            text = text.replace(f'"target-features"="{features}" }}', f'"target-features"="{features}" {attr} }}')
            for name, form in zip(names, HEADERS, strict=True):
                form = form.replace("CPU", cpu).replace("FEATURES", features).replace("nounwind", "nounwind " + attr)
                text = text.replace(f"@{name}() #0 " + "{", f"@{name}() {form} " + "{")
            (root / (which + ".mir")).write_text(
                text.replace("  attributes #0", "  attributes #1 = { cold }\n" + extra + "  attributes #0"))
        for mode in modes:
            run = gmir("diff", root / "before.mir", root / "after.mir", "--forward", *MODES[mode], "--output",
                       root / mode, env=environment({}))
            native_report.completed(run)
            rows = native_report.functions(root / mode)
            code, answer, err = replay(root / mode)
            self.assertEqual(code, 0, err)
            for name in names:
                with self.subTest(name, mode=mode):
                    row = rows[name]
                    self.assertEqual(row["targetCompatibility"]["status"], "different")
                    self.assertEqual(row["targetCompatibility"]["differs"], list(dict.fromkeys([field, "provenance.machine"])))
                    self.assertIsNone(row["function"])
                    # A local statement has no machine, so its certificate can still refute the rule.
                    self.assertIn((row["status"], row.get("reason")), [
                        ("UNSUPPORTED", "target-mismatch"), ("REGIONS_REFUTED", None)], row["status"])
                    self.assertIn("target-mismatch", [g["name"] for g in row["gaps"]])
            self.assertFalse([x for x in native_report.manifests(root / mode, answer) if x.get("function")])
        for name, files in (("a01_narrowing", ("function.json", "composition.json")), ("a08_undefined", ("refutation.json",))):
            with self.subTest("forged", name=name):
                path, = (root / "default" / "evidence").glob("*-" + name)
                forged = self.clone(path)
                request = loads((forged / "contract.json").read_bytes())
                graphs = {s: digest(loads((forged / f"graph.{s}.json").read_bytes())) for s in ("old", "new")}
                for part in files:
                    doc = loads((self.evidence(name) / part).read_bytes())
                    doc.update(graphs=graphs)
                    if "contractHash" in doc:
                        doc.update(contractHash=digest(request))
                    if "composition" in doc:
                        doc.update(composition=digest(dict(loads((self.evidence(name) / "composition.json").read_bytes()),
                                                           graphs=graphs)))
                    (forged / part).write_bytes(canonical(doc) + b"\n")
                if "function.json" in files:
                    with_theorem(forged)
                reseal(forged, trust=dict(loads((forged / "manifest.json").read_bytes())["trust"], binding="lean-checked"))
                self.rejected(forged, "a function claim needs one machine and one entry state: target-mismatch")

    @native_report.retired(native_report.DOCUMENTS)
    def test_two_machines_have_no_function_claim(self):
        """The contract compares two functions on one machine. This holds for a proof and for a refutation."""
        self.machines("machines", [("gfx1250", "+wavefrontsize32"), ("gfx1200", "+wavefrontsize32")], "targetId")

    def test_the_order_of_the_features_is_part_of_the_machine(self):
        """LLVM applies the features in order (MCSubtargetInfo ApplyFeatureFlag).

        `+flat-global-insts` implies `flat-address-space`, and `-flat-address-space` also clears each feature
        that implies it. So the first list keeps neither feature and the second list keeps both. One CPU and
        one set of entries in two orders are two machines.
        """
        first, second = "+wavefrontsize32,+flat-global-insts,-flat-address-space", \
            "+wavefrontsize32,-flat-address-space,+flat-global-insts"
        self.assertEqual(sorted(first.split(",")), sorted(second.split(",")))
        self.machines("feature-order", [("gfx1250", first), ("gfx1250", second)], "features", modes=("default",))
        # The control: one ordered list on both sides is one machine, and nothing blocks a function claim.
        texts = [fx.module({"a01_narrowing": self.cases["a01_narrowing"][k]}, features=second) for k in (0, 1)]
        case = case_of(texts, "a01_narrowing")
        self.assertEqual((case.contract["targetCompatibility"]["status"], case.profiles[0]["features"]),
                         ("same", second.split(",")))
        self.assertEqual(contract.target_gaps(case.contract), [])

    def test_the_module_flags_are_part_of_the_machine(self):
        """GCNTargetMachine::getSubtargetImpl selects the subtarget also by the module flags.

        `amdgpu.xnack` and `amdgpu.sramecc` go into its subtarget key. One CPU and one feature list
        with xnack off and xnack on are two machines, for a proof and for a refutation. LLLexer decodes
        an escaped metadata name, so `!llvm.module.\\66lags` is the flag list too: the pinned llvm-dis
        prints it as `!llvm.module.flags`.
        """
        def flags(value, ref="!0", name="flags"):
            return f'  !llvm.module.{name} = !{{{ref}}}\n  !0 = !{{i32 1, !"amdgpu.xnack", i32 {value}}}\n'
        self.machines("module-flags", [("gfx900", "+wavefrontsize64")] * 2, "provenance.machine",
                      modes=("default",), flags=(flags(0), flags(1)))
        self.machines("module-flags-escaped", [("gfx900", "+wavefrontsize64")] * 2, "provenance.machine",
                      modes=("default",), flags=(flags(0, name="\\66lags"), flags(1, name="\\66lags")))

        def case(extra):
            texts = [fx.module({"a01_narrowing": self.cases["a01_narrowing"][k]}).replace(
                "  attributes #0", extra + "  attributes #0") for k in (0, 1)]
            return case_of(texts, "a01_narrowing")
        # The control: one flag value on both sides is one machine, and nothing blocks a function claim.
        same = case(flags(1))
        self.assertEqual((same.contract["targetCompatibility"]["status"], same.profiles[0]["provenance"]["machine"]["moduleFlags"]),
                         ("same", ['!{i32 1, !"amdgpu.xnack", i32 1}']))
        self.assertEqual(contract.target_gaps(same.contract), [])
        # The escaped name and another numbering of the nodes print as the same flag list.
        self.assertEqual(case(flags(1, "!3", name="\\66lags").replace("!0 = ", "!3 = ")).profiles, same.profiles)
        # A module that the pinned tools do not accept hides the machine. No profile, so no claim.
        for extra in (flags(1, "!7"), '  !llvm.module.flags = !{!0}\n  !0 = !{!"amdgpu.xnack"}\n',
                      flags(1) + '  !0 = !{i32 1, !"amdgpu.xnack", i32 0}\n',
                      '  !llvm.module.flags = !{\n  !0 = !{i32 1, !"amdgpu.xnack", i32 0}\n'):
            with self.subTest(extra):
                hidden = case(extra)
                self.assertIsNone(hidden.planner)
                self.assertTrue(hidden.reason.startswith("target-unknown: llvm-as: "), hidden.reason)

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_streaming_mode_is_part_of_the_machine(self):
        """AArch64TargetMachine::getSubtargetImpl selects the subtarget also by the streaming mode.

        `aarch64_pstate_sm_enabled` on one side only, with one CPU and one feature list, gives two
        machines. No list of attribute names is involved: each printed attribute is part of the machine.
        """
        self.machines("streaming", [("generic", "+sme")] * 2, "provenance.machine", modes=("default",),
                      attrs=("", '"aarch64_pstate_sm_enabled"'), triple="aarch64-unknown-linux-gnu")
        for name in ("aarch64_pstate_sm_body", "aarch64_pstate_sm_compatible"):
            with self.subTest(name):
                texts = [fx.module({"a01_narrowing": self.cases["a01_narrowing"][k]}, cpu="generic", features="+sme",
                                   triple="aarch64-unknown-linux-gnu") for k in (0, 1)]
                texts[1] = texts[1].replace('"target-features"="+sme"', f'"target-features"="+sme" "{name}"')
                case = case_of(texts, "a01_narrowing")
                self.assertEqual(case.contract["targetCompatibility"]["differs"], ["provenance.machine"])
                self.assertEqual([g["name"] for g in contract.target_gaps(case.contract)], ["target-mismatch"])

    def test_a_header_that_the_tools_do_not_accept_has_no_function_claim(self):
        """A module that the pinned llvm-as does not accept has no machine: `target-unknown`.

        The commands make no claim for any function of it, and strict replay accepts that result.
        Replay builds the machine itself: evidence of a proof or a refutation whose snapshot the
        tools no longer accept is rejected.
        """
        import region_graph
        import target
        names = ("dead_constant", "a08_undefined")
        sides = {k: fx.module({n: self.cases[n][i] for n in names}) for i, k in enumerate(("before", "after"))}
        # The patched run has one header that LLVM does not accept, so its whole module has no machine.
        broken = dict(sides, after=sides["after"].replace("@a08_undefined() #0 {", "@a08_undefined() #0 ; {"))
        self.assertNotEqual(broken["after"], sides["after"])
        source = fx.offline(self.root / "unparsed", dict(base=sides, patched=broken))
        out = self.root / "unparsed-out"
        run = gmir("offline", source, "--output", out, env=environment({}))
        self.assertEqual(run.returncode, 0, run.stderr)
        base, patched = (r["functions"] for r in json.loads((out / "report.json").read_text())["runs"])
        self.assertEqual({n: base[n]["status"] for n in names}, dict(dead_constant="PROVED", a08_undefined="REFUTED"))
        for name in names:
            with self.subTest(name):
                self.assertEqual(patched[name]["status"], "UNSUPPORTED")
                self.assertTrue(patched[name]["reason"].startswith("target-unknown: llvm-as: "), patched[name]["reason"])
        code, answer, err = replay(out)
        self.assertEqual(code, 0, err)
        # The base run keeps its refutation. The patched run has no contract and stays UNSUPPORTED.
        found = sorted((x["evidence"], x["claim"]["status"]) for x in native_report.manifests(out, answer)
                       if x["evidence"].endswith("-a08_undefined"))
        self.assertEqual([s for _, s in found], ["REFUTED", "UNSUPPORTED"], found)
        for name in names:
            with self.subTest("replay", name=name):
                forged = self.clone(self.evidence(name))

                def unknown(ir):
                    raise target.Unknown("llvm-as: not accepted")
                for f in (target.describe, region_graph.embedded_target):
                    f.cache_clear()
                try:
                    with mock.patch.object(target, "canonical", unknown):
                        self.rejected(forged, "target-unknown: llvm-as: not accepted")
                finally:
                    for f in (target.describe, region_graph.embedded_target):
                        f.cache_clear()
                region_replay.strict(forged)

    def test_a_target_override_of_the_command_has_no_function_claim(self):
        """`-amdgpu-xnack` and `-amdgpu-sramecc` win over the module flags (getTargetIDSettingFromModuleFlag).

        A capture whose recorded command has one of them shows a machine that the IR does not state.
        `gmir offline` gives no function claim for it, and replay rejects a forged one.
        """
        names = ("dead_constant", "a08_undefined")
        sides = {k: fx.module({n: self.cases[n][i] for n in names}) for i, k in enumerate(("before", "after"))}
        for option in ("-amdgpu-xnack=1", "--amdgpu-sramecc"):
            with self.subTest(option):
                self.assertEqual(contract.capture_gaps(dict(trust=dict(capture="local-files"),
                                                            argv=[["llc", option, "in.ll"]])), ["target-override"])
        self.assertEqual(contract.capture_gaps(dict(trust=dict(capture="local-files"),
                                                    argv=[["llc", "-mcpu=gfx900", "in.ll"]])), [])
        source = fx.offline(self.root / "override", dict(base=sides))
        capture = json.loads((source / "capture.json").read_text())
        capture["argv"] = [["llc", "-amdgpu-xnack=0", "in.ll"]]
        (source / "capture.json").write_text(json.dumps(capture))
        out = self.root / "override-out"
        run = gmir("offline", source, "--output", out, env=environment({}))
        self.assertEqual(run.returncode, 0, run.stderr)
        rows = json.loads((out / "report.json").read_text())["runs"][0]["functions"]
        for name in names:
            with self.subTest(name):
                self.assertEqual((rows[name]["status"], rows[name]["reason"]), ("UNKNOWN", "target-override"))
        code, answer, err = replay(out)
        self.assertEqual(code, 0, err)
        self.assertEqual({x["claim"]["status"] for x in native_report.manifests(out, answer)}, {"UNKNOWN"})
        for name in names:
            with self.subTest("forged", name=name):
                forged = self.clone(self.evidence(name))
                edit(forged, "capture.json", lambda d: d.update(argv=[["llc", "-amdgpu-xnack=0", "in.ll"]]))
                reseal(forged)
                self.rejected(forged, "a function claim needs a trusted capture: target-override")

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_manifest_and_the_capture_state_one_trust(self):
        """The manifest repeats the trust of capture.json. A change of one of them is rejected.

        Strict replay reads the rule from capture.json, and a reader can read the manifest. So both
        must say the same, in one evidence directory and in a run with its index.
        """
        import region_capture
        for name in ("dead_constant", "a08_undefined"):
            with self.subTest(name, side="manifest"):
                forged = self.clone(self.evidence(name))
                reseal(forged, trust=dict(loads((forged / "manifest.json").read_bytes())["trust"],
                                          capture=region_capture.UNTRUSTED))
                self.rejected(forged, "manifest.trust.capture")
            with self.subTest(name, side="capture"):
                forged = self.clone(self.evidence(name))
                trust = loads((forged / "capture.json").read_bytes())["trust"]["capture"]
                edit(forged, "capture.json", lambda d: d["trust"].update(capture=trust + "-other"))
                reseal(forged)
                self.rejected(forged, "capture.json.trust")
        # The same change below a run index. The index binds the changed manifest by its digest.
        run = Path(tempfile.mkdtemp(dir=self.root)) / "run"
        shutil.copytree(self.root / "default", run)
        path, = (run / "evidence").glob("*-dead_constant")
        reseal(path, trust=dict(loads((path / "manifest.json").read_bytes())["trust"], capture=region_capture.UNTRUSTED))
        index = json.loads((run / "run.json").read_text())
        entry, = [x for x in index["manifests"] if x["path"].endswith("-dead_constant")]
        entry["sha256"] = digest(loads((path / "manifest.json").read_bytes()))
        (run / "run.json").write_text(json.dumps(index))
        self.rejected(run, "manifest.trust.capture")

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_trust_of_a_capture_follows_from_its_paths(self):
        """Strict replay computes the trust of a capture again from its recorded sensitive paths.

        A capture that records a sensitive path and still states a trusted capture is rejected, with
        the proof or the refutation that it carries. So is an untrusted capture without such a path.
        """
        import region_capture
        path = "llvm/lib/CodeGen/MIRPrinter.cpp"
        self.assertEqual(contract.capture_trust([path, "llvm/lib/Other.cpp"]),
                         dict(capture=region_capture.UNTRUSTED, paths=[path]))
        self.assertEqual(contract.capture_trust(["llvm/lib/Other.cpp"]), dict(capture="local-files"))
        for name in ("dead_constant", "a08_undefined"):
            for change in (dict(paths=[path]), dict(capture=region_capture.UNTRUSTED),
                           dict(paths=["llvm/lib/Other.cpp"]), dict(paths=[])):
                with self.subTest(name, change=change):
                    forged = self.clone(self.evidence(name))
                    edit(forged, "capture.json", lambda d: d["trust"].update(change))
                    reseal(forged)
                    self.rejected(forged, "capture.json.trust")
            with self.subTest(name, change="consistent"):
                forged = self.clone(self.evidence(name))
                edit(forged, "capture.json", lambda d: d["trust"].update(contract.capture_trust([path])))
                reseal(forged, trust=dict(loads((forged / "manifest.json").read_bytes())["trust"],
                                          capture=region_capture.UNTRUSTED))
                self.rejected(forged, "a function claim needs a trusted capture: untrusted-capture")
        # `gmir offline` takes the paths of capture.json and of patch.diff together. An input whose
        # trust does not follow from its paths is refused.
        names = ("dead_constant", "a08_undefined")
        sides = {k: fx.module({n: self.cases[n][i] for n in names}) for i, k in enumerate(("before", "after"))}
        source = fx.offline(self.root / "trust-input", dict(base=sides))
        capture = json.loads((source / "capture.json").read_text())
        capture["trust"]["paths"] = [path]
        (source / "capture.json").write_text(json.dumps(capture))
        run = gmir("offline", source, "--output", self.root / "trust-input-out", env=environment({}))
        self.assertNotEqual(run.returncode, 0)
        self.assertIn("capture.json: trust", run.stderr + run.stdout)

    def test_the_total_conclusion_keeps_the_refutations(self):
        """`Total` is the contract and source termination: a counterexample to the first part refutes it."""
        rows, (code, _, err) = self.runs["total"]
        self.assertEqual(code, 0, err)
        for name, (status, _, *ends) in EXPECTED.items():
            with self.subTest(name):
                # The source of this pair has UB on each input, so it is not total.
                self.assertEqual(rows[name]["status"] == "PROVED", status == "PROVED" and name != "a09_source_ub",
                                 rows[name]["function"])
                self.assertEqual(rows[name]["status"] == "REFUTED", status == "REFUTED", rows[name]["function"])
                if ends:
                    self.assertIn("Program.Total", rows[name]["function"]["theorem"])

    def test_an_untrusted_capture_has_no_function_claim(self):
        """`gmir offline` restricts the verdict by the trust of the capture, also without patch.diff.

        Its strict replay accepts the result. Replay applies the rule itself: a correct claim in the
        evidence of an untrusted capture is rejected.
        """
        import region_capture
        names = ("dead_constant", "a08_undefined")
        sides = {k: fx.module({n: self.cases[n][i] for n in names}) for i, k in enumerate(("before", "after"))}
        rows = {}
        paths = {"local-files": (), region_capture.UNTRUSTED: ["llvm/lib/CodeGen/MIRPrinter.cpp"]}
        for trust in ("local-files", region_capture.UNTRUSTED):
            source = fx.offline(self.root / ("offline-" + trust), dict(base=sides), paths=paths[trust])
            self.assertFalse((source / "patch.diff").exists())
            out = self.root / ("offline-out-" + trust)
            run = gmir("offline", source, "--output", out, env=environment({}))
            self.assertEqual(run.returncode, 0, run.stderr)
            rows[trust] = json.loads((out / "report.json").read_text())["runs"][0]["functions"]
            code, answer, err = replay(out)
            self.assertEqual(code, 0, err)
            self.assertEqual({x["name"]: x["claim"]["status"]
                              for x in native_report.manifests(out, answer)}, {n: rows[trust][n]["status"] for n in names})
        self.assertEqual({n: rows["local-files"][n]["status"] for n in names},
                         dict(dead_constant="PROVED", a08_undefined="REFUTED"))
        for name in names:
            with self.subTest(name):
                row = rows[region_capture.UNTRUSTED][name]
                self.assertEqual((row["status"], row["reason"], row["basis"]),
                                 ("UNKNOWN", region_capture.UNTRUSTED, None))
                path, = (self.root / ("offline-out-" + region_capture.UNTRUSTED) / "evidence").glob("*-" + name)
                self.assertFalse({"function.json", "refutation.json"} & {p.name for p in path.iterdir()})
                # The claim of the trusted capture, with the trust of the capture changed.
                trusted, = (self.root / "offline-out-local-files" / "evidence").glob("*-" + name)
                forged = self.clone(trusted)
                edit(forged, "capture.json", lambda d: d["trust"].update(
                    contract.capture_trust(paths[region_capture.UNTRUSTED])))
                reseal(forged, trust=dict(loads((forged / "manifest.json").read_bytes())["trust"],
                                          capture=region_capture.UNTRUSTED))
                self.rejected(forged, "a function claim needs a trusted capture: untrusted-capture (trust "
                              + region_capture.UNTRUSTED)

    def test_the_prefix_of_a_patch_does_not_change_the_trust(self):
        """`gmir offline` reads the paths of patch.diff with each prefix that Git can write, or none.

        A sensitive or unreadable patch gives no proof and no refutation, and strict replay accepts that
        result. Another patch keeps both.
        """
        import region_capture
        names = ("dead_constant", "a08_undefined")
        sides = {k: fx.module({n: self.cases[n][i] for n in names}) for i, k in enumerate(("before", "after"))}

        def patch(path, old, new):
            return (f"diff --git {old}{path} {new}{path}\nindex 1111111..2222222 100644\n--- {old}{path}\n+++ {new}{path}\n"
                    "@@ -1 +1 @@\n-a\n+b\n")
        printer, other = "llvm/lib/CodeGen/MIRPrinter.cpp", "llvm/lib/CodeGen/Other.cpp"
        combined = f"diff --cc {other}\nindex 1,2..3\n--- a/{other}\n+++ b/{other}\n@@@ -1,1 -1,1 +1,1 @@@\n- a\n -b\n++c\n"
        for label, text, paths in (("no-prefix", patch(printer, "", ""), [printer]),
                                   ("mnemonic", patch(printer, "i/", "w/"), [printer]),
                                   ("combined", combined, [contract.UNREADABLE_PATCH]),
                                   ("other", patch(other, "", ""), None)):
            with self.subTest(label):
                source, out = self.root / ("patch-" + label), self.root / ("patch-out-" + label)
                fx.offline(source, dict(base=sides), patch=text)
                run = gmir("offline", source, "--output", out, env=environment({}))
                self.assertEqual(run.returncode, 0, run.stderr)
                report = json.loads((out / "report.json").read_text())
                self.assertEqual(report.get("sensitivePaths"), paths)
                rows = report["runs"][0]["functions"]
                expected = [("UNKNOWN", region_capture.UNTRUSTED)] * 2 if paths else [("PROVED", None), ("REFUTED", None)]
                self.assertEqual([(rows[n]["status"], rows[n]["reason"] if paths else None) for n in names], expected)
                claims = {p.name for p in out.glob("evidence/*/*")} & {"function.json", "refutation.json"}
                self.assertEqual(claims, set() if paths else {"function.json", "refutation.json"})
                code, answer, err = replay(out)
                self.assertEqual(code, 0, err)
                self.assertEqual({x["claim"]["status"] for x in native_report.manifests(out, answer)}, {s for s, _ in expected})

    def test_the_compiled_mode_decides_nothing(self):
        rows, (code, _, err) = self.runs["compiled"]
        self.assertEqual(code, 0, err)
        self.assertFalse([n for n, r in rows.items() if r["status"] in ("PROVED", "REFUTED")])

    def test_verifier_outcomes_are_not_behaviors(self):
        rows, _ = self.runs["default"]
        self.assertIn("missing block bb.9", rows["invalid_block"]["reason"])
        for name, reason in dict(invalid_order="definition after its use bb.0/1#0",
                                 invalid_order_in_block="definition after its use bb.1/1#0",
                                 invalid_order_in_target="definition after its use bb.0/1#0",
                                 invalid_entry_phi="phi without a value at the function entry bb.0/0#0",
                                 invalid_path="definition does not dominate its use bb.1/0#0").items():
            self.assertEqual(rows[name]["reason"], reason)
        for name, (status, *_) in EXPECTED.items():
            if status == "INVALID_INPUT":
                self.assertIsNone(rows[name]["semanticKey"])
        self.assertEqual(rows["open_choice"]["reason"], "nondeterministic-value")
        self.assertNotIn("witnesses", rows["open_slow"])

    def test_replay_rejects_a_use_before_its_definition(self):
        """Evidence of a checker without the order check. Lean accepts it, and strict replay does not.

        The Lean model gives a register that no instruction wrote its entry value. Thus only the
        graph check keeps such a program out. The entry phi is in a loop without a preheader, which
        no version could prove, so it has only region evidence. Replay rejects its graph too.
        """
        case, unused = refinement_cases.constant, refinement_cases.UNUSED
        pairs = dict(proved=(case(False, unused), case(False)), refuted=(case(), case(False, value=2)),
                     blocks=(case(False, unused, blocks=2), case(False, blocks=2)),
                     phi=self.cases["invalid_entry_phi"])
        root = self.root / "order"
        root.mkdir()
        for k, which in enumerate(("before", "after")):
            (root / (which + ".mir")).write_text(fx.module({n: p[k] for n, p in pairs.items()}))
        args = argparse.Namespace(command="diff", before=root / "before.mir", after=root / "after.mir",
                                  output=root / "out", diff_only=False, forward=True, no_cache=True)
        # The two constant programs require no entry registers. Supply the empty
        # assignment to exercise the refutation binding even without a solver.
        with mock.patch.object(Graph, "check_dominance", lambda graph: None), \
                mock.patch.object(regions, "symbolic") as solver:
            solver.refute.return_value = dict(status="candidate", inputs={},
                                              ends={s: region_program.stop("returns") for s in ("old", "new")})
            gisel.diff(args)
            rows = native_report.functions(root / "out")
            self.assertEqual({n: r["status"] for n, r in rows.items()},
                             dict(proved="PROVED", refuted="REFUTED", blocks="PROVED", phi="UNSUPPORTED"))
            self.assertEqual(region_replay.strict(root / "out")["status"], "ACCEPTED")
        for name in pairs:
            with self.subTest(name):
                path, = (root / "out/evidence").glob("*-" + name)
                self.rejected(path, "phi without a value" if name == "phi" else "definition after its use")

    def test_each_function_claim_has_a_library_audit(self):
        """A claim without a local certificate uses the library too, so replay checks the library for it."""
        rows, (_, answer, _) = self.runs["default"]
        self.assertEqual(answer["libraryChecks"], 1)
        table = {x["name"]: x for x in answer["manifests"] if "regions" in x}

        def names(status, certified):
            return sorted(n for n, x in table.items() if rows[n]["status"] == status
                          and bool(x["uniqueCertificates"]) == certified)
        self.assertIn("dead_constant", names("PROVED", False))
        picked = {"dead_constant": False, names("REFUTED", False)[0]: False, names("PROVED", True)[0]: True}
        # This `lake` fails for the library check only. It records the modules of each library check.
        tools = self.root / "tools"
        tools.mkdir()
        fake, calls = tools / "lake", tools / "leanchecker.calls"
        fake.write_text("\n".join([
            "#!/bin/sh", 'for x in "$@"; do', '  if [ "$x" = leanchecker ]; then', f'    echo "$@" >> "{calls}"',
            '    echo "wrong declaration" >&2', "    exit 1", "  fi", "done", f'exec "{shutil.which("lake")}" "$@"', ""]))
        fake.chmod(0o755)
        broken = environment({"PATH": f"{tools}:{os.environ['PATH']}"})
        for name, certified in picked.items():
            with self.subTest(name):
                code, answer, err = replay(self.evidence(name))
                self.assertEqual(code, 0, err)
                self.assertEqual(answer["libraryChecks"], 1)
                row, = answer["manifests"]
                self.assertIn("library", row["rechecked"])
                self.assertEqual("certificates" in row["rechecked"], certified)
                run = gmir("replay", "--evidence", self.evidence(name), "--strict", env=broken)
                self.assertEqual((run.returncode, run.stdout), (1, ""))
                self.assertIn("REPLAY_REJECTED", run.stderr)
                self.assertIn("library: the kernel recheck returned 1: wrong declaration", run.stderr)
                # GMIR imports the behavior semantics from the separate library RegionCore. `leanchecker`
                # checks only the module prefixes that it gets, so the audit must name both.
                *_, last = calls.read_text().splitlines()
                self.assertEqual(last.split()[last.split().index("leanchecker") + 1:][:2], ["GMIR", "RegionCore"])
        # Two replays in one process: each answer counts the library checks of its own replay.
        for _ in range(2):
            self.assertEqual(region_replay.strict(self.evidence("dead_constant"))["libraryChecks"], 1)
        self.assertEqual(region_replay.strict(self.evidence("dead_constant", "compiled"))["libraryChecks"], 0)
        # The compiled mode makes no function claim. Without a certificate too, nothing uses the library,
        # and the answer says so.
        code, answer, err = replay(self.evidence("dead_constant", "compiled"))
        self.assertEqual(code, 0, err)
        self.assertEqual(answer["libraryChecks"], 0)
        self.assertFalse({"library", "certificates"} & set(answer["manifests"][0]["rechecked"]))

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_sparse_register_number_is_rejected(self):
        """The tables of the rename step are as long as the largest number, so replay bounds it first."""
        path = self.evidence("dead_changed")
        graphs, doc = self.graphs("dead_changed"), loads((path / "composition.json").read_bytes())
        names, size = doc["names"]["new"], sum(len(g["instrs"]) for g in graphs.values())
        self.assertLess(max(names.values()), size)
        name = max(names, key=names.get)
        with mock.patch.object(region_program, "table", side_effect=AssertionError("a table was built")):
            for number in (size, 10000, (1 << 40) - 1, 1 << 40, -1, True, "1", None):
                with self.subTest(number=number):
                    forged = self.clone(path)
                    edit(forged, "composition.json", lambda d: d["names"]["new"].update({name: number}))
                    changed = digest(loads((forged / "composition.json").read_bytes()))
                    edit(forged, "function.json", lambda d: d.update(composition=changed))
                    reseal(forged)
                    self.rejected(forged, "composition.names range")

    def test_an_input_that_only_the_return_reads(self):
        """The contract gives the type of each input of the entry state, and an input outside it is rejected."""
        for mode in ("default", "total"):
            rows, (_, answer, _) = self.runs[mode]
            replayed = {x["name"]: x for x in answer["manifests"]}
            for name in ("kept_refuted", "kept_undefined", "kept_diverges"):
                with self.subTest(name, mode=mode):
                    self.assertEqual(rows[name]["status"], "REFUTED", rows[name]["function"])
                    self.assertEqual(replayed[name]["function"]["status"], "REFUTED")
                    inputs = rows[name]["function"]["inputs"]
                    # Both modes include the physical register read only on return.
                    self.assertEqual(inputs.keys(), {"$sgpr0", "$vgpr0"})
        self.assertEqual({x["location"]: x["type"] for x in self.contract("kept_refuted")["entry"]["inputs"]},
                         {"$sgpr0": "i32", "$vgpr0": "i32"})
        for graph in self.graphs("kept_refuted").values():
            self.assertNotIn("$vgpr0", [r.get("loc") for i in graph["instrs"] for r in i["reads"]])
        path = self.evidence("kept_refuted")
        for change, reason in (({"$vgpr0": 1 << 32}, "refutation input value"),
                               ({"$vgpr1": 0}, "refutation input $vgpr1")):
            with self.subTest(reason):
                forged = self.clone(path)
                edit(forged, "refutation.json", lambda d: d["inputs"].update(change))
                reseal(forged)
                self.rejected(forged, reason)

    @native_report.retired(native_report.DOCUMENTS)
    def test_forged_divergence_is_rejected(self):
        path = self.evidence("a07_diverges")
        end = loads((path / "refutation.json").read_bytes())["ends"]["new"]
        self.assertEqual(end["kind"], "diverges")
        self.assertTrue(end["keep"])
        forgeries = dict(
            lead=dict(end, lead=0), keep=dict(end, keep=[]), period=dict(end, period=end["period"] + 1),
            none=dict(end, period=0), stops=stop("returns"), undefined=stop("undefined"),
            renamed=dict(stop("returns"), kind="diverges"), short=dict(kind="returns", fuel=1))
        for name, value in forgeries.items():
            with self.subTest(name):
                forged = self.clone(path)
                edit(forged, "refutation.json", lambda d: d["ends"].update(new=value))
                reseal(forged)
                self.rejected(forged, "refutation")

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_long_run_is_not_a_divergence(self):
        """The search finds no cycle, and the kernel accepts none, also if the search is wrong."""
        graphs = self.graphs("open_slow")
        with self.assertRaises(region_choice.Exhausted):
            region_cycle.refute(graphs, self.contract("open_slow"))
        given, ends = region_cycle.refute(self.graphs("a07_diverges"), self.contract("a07_diverges"))
        cycle = ends["new"]
        for end in (cycle, stop("returns"), stop("undefined")):
            with self.subTest(end["kind"]), self.assertRaises(region_program.Rejected):
                region_program.check_refutation(graphs, given, dict(old=stop("returns"), new=end),
                                                self.contract("open_slow"))

    @native_report.retired(native_report.DOCUMENTS)
    def test_both_sides_diverge_is_no_refutation(self):
        graphs = self.graphs("a07_diverges")
        graphs = dict(old=graphs["new"], new=graphs["new"])
        given, ends = region_cycle.refute(self.graphs("a07_diverges"), self.contract("a07_diverges"))
        cycle = ends["new"]
        with self.assertRaises(region_program.Rejected):
            region_program.check_refutation(graphs, given, dict(old=cycle, new=cycle),
                                            self.contract("a07_diverges"))

    @native_report.retired(native_report.DOCUMENTS)
    def test_source_ub_refutes_nothing(self):
        graphs = self.graphs("a09_any_result")
        with self.assertRaises(region_program.Rejected):
            region_program.check_refutation(graphs, {"$vgpr0": 0, "$vgpr1": 0}, dict(
                old=stop("undefined"), new=stop("returns")), self.contract("a09_any_result"))

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_retired_conclusion_is_rejected(self):
        """Evidence of the old label states a weaker claim. Its identity differs and replay rejects it."""
        for name, files in (("a01_narrowing", ("function.json", "composition.json")), ("a02_expansion", ("refutation.json",))):
            for target in ("contract.json", *files):
                with self.subTest(name=name, target=target):
                    forged = self.clone(self.evidence(name))
                    edit(forged, target, lambda d: d.update(conclusion=RETIRED))
                    reseal(forged)
                    self.rejected(forged, "conclusion")
        request = loads((self.evidence("a01_narrowing") / "contract.json").read_bytes())
        graphs = self.graphs("a01_narrowing")
        keys = {region_replay.function_key(dict(request, conclusion=c), graphs)
                for c in (contract.REFINES, contract.TOTAL, RETIRED)}
        self.assertEqual(len(keys), 3)

    def test_a_target_trap_is_not_dead_code(self):
        """A source trap can be deleted. The same claim for a target trap is rejected before Lean."""
        path = self.evidence("a09_source_ub")
        coverage = loads((path / "coverage.json").read_bytes())
        self.assertIn(("dead", "old"), {(x["kind"], x["side"]) for x in coverage["deletions"]})
        coverage = loads((self.evidence("a06_division") / "coverage.json").read_bytes())
        self.assertEqual([g["name"] for g in coverage["gaps"]], ["may-trap"])
        forged = self.clone(self.evidence("a06_division"))

        def claim(doc):
            gap, = doc["gaps"]
            side, node = gap["nodes"]
            doc["gaps"] = []
            doc["status"] = "complete"
            doc["deletions"].append(dict(kind="dead", side="new" if side else "old", nodes=[[node, node + 1]]))
        edit(forged, "coverage.json", claim)
        reseal(forged)
        self.rejected(forged, "coverage.deletions[].dead")

    @native_report.retired(native_report.DOCUMENTS)
    def test_evidence_of_another_contract_is_not_reused(self):
        """The default theorem does not stand in for the total one, and the digests show the difference."""
        forged = self.clone(self.evidence("a01_narrowing"))
        rebuild(forged, conclusion=contract.TOTAL)
        self.rejected(forged, "function", "composition", "conclusion", "contract")
        proofs = [loads((self.evidence("a01_narrowing", m) / "function.json").read_bytes()) for m in ("default", "total")]
        self.assertNotEqual(*(digest(p) for p in proofs))
        self.assertNotEqual(*(p["contractHash"] for p in proofs))


if __name__ == "__main__":
    unittest.main()
