"""The refinement contract in production: acceptance cases A01 to A10 through the commands.

`gmir diff` decides each pair of refinement_cases.py, and `gmir replay --strict` makes each claim again from the evidence.
"""
from pathlib import Path
import re
import tempfile
import unittest

import native_report
import region_fixtures as fx
import refinement_cases
from slots import each
from test_region_compose import AXIOMS
from test_region_report import compared, environment, replay
from test_regions import gmir


def setUpModule():
    # The subject is strict replay, tampering or the library audit.
    fx.real_library_checks()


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
    # The local rule is wrong, but the source has UB on each input, so each target refines it.
    a09_any_result=PROVED,
    # The local rule is wrong, and no verdict about the function follows from this.
    open_slow=("UNKNOWN", None), open_choice=("UNSUPPORTED", None))
MODES = dict(default=[], total=["--total"])
# A proof and a refutation without a region of their own.
CAPTURED = ("dead_proved", "a08_undefined")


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


class Refinement(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        cls.cases = refinement_cases.build()
        pairs = {n: p for n, p in cls.cases.items() if not n.startswith("invalid")}
        cls.runs = dict(zip(MODES, each(lambda mode: compared(cls.root, pairs, *MODES[mode]), MODES)))

    def test_each_case_has_the_expected_verdict(self):
        _, rows, replayed = self.runs["default"]
        self.assertEqual(EXPECTED.keys(), rows.keys())
        for name, (status, basis, *ends) in EXPECTED.items():
            with self.subTest(name):
                row, again = rows[name], replayed[name]
                self.assertEqual((row["status"], row["basis"]), (status, basis), row.get("reason"))
                self.assertEqual((again["status"], again["claim"]["status"]), ("ACCEPTED", status))
                if not basis:
                    self.assertIsNone(row["function"])
                    self.assertIsNone(again["function"])
                    continue
                self.assertEqual(row["conclusion"], "counterexample" if ends else "behavioral_refinement")
                self.assertTrue(native_report.stated(row["function"]), row["function"]["theorem"])
                self.assertEqual(again["function"], row["function"])
                self.assertEqual(row["function"]["axioms"], AXIOMS)
                if ends and ends != ["returns", "returns"]:
                    self.assertEqual(row["function"]["ends"], dict(old=ends[0], new=ends[1]))

    def test_an_independent_interpreter_agrees(self):
        """Check the odd low bit, a zero divisor and a nonzero counter."""
        _, rows, _ = self.runs["default"]
        for name, (status, _, *ends) in EXPECTED.items():
            if name == "open_choice":
                continue
            with self.subTest(name):
                source, target = self.fixed_run(name)
                self.assertIs(allowed(source, target), status != "REFUTED")
                if status == "REFUTED":
                    self.assertEqual((source[0], target[0]), tuple(ends))
                    if "diverges" not in ends and rows[name]["function"]:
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
        _, rows, _ = self.runs["default"]
        runs = [[reference(x, {"$vgpr0": a, "$vgpr1": 0})[1] for x in self.cases["a05_correlated"]]
                for a in (0, 1)]
        for k in (0, 1):
            source, target = ({run[side][k] for run in runs} for side in (0, 1))
            self.assertEqual((source, target), ({(f"$vgpr{k}", 0), (f"$vgpr{k}", 1)},) * 2)
        self.assertFalse({run[0] for run in runs} & {run[1] for run in runs})
        self.assertEqual(rows["a05_correlated"]["status"], "REFUTED")

    def machines(self, **sides):
        """The rows of some pairs whose two sides name different machines: keyword of `region_fixtures.module` -> two values."""
        names = ("a01_narrowing", "a02_expansion", "a06_division", "a08_undefined", "a08_forever", "a09_source_ub",
                 "dead_proved", "dead_constant", "dead_refuted")
        root = Path(tempfile.mkdtemp(dir=self.root))
        for k, which in enumerate(("before", "after")):
            form = {n: values[k] for n, values in sides.items()}
            extra, (cpu, features) = form.pop("flags", ""), (form["cpu"], form["features"])
            text = fx.module({n: self.cases[n][k] for n in names}, **form)
            # Each pair has another form of the function header.
            for name, header in zip(names, HEADERS, strict=True):
                header = header.replace("CPU", cpu).replace("FEATURES", features)
                text = text.replace(f"@{name}() #0 " + "{", f"@{name}() {header} " + "{")
            (root / (which + ".mir")).write_text(text.replace("  attributes #0", "  attributes #1 = { cold }\n" + extra + "  attributes #0"))
        out = root / "out"
        native_report.completed(gmir("diff", root / "before.mir", root / "after.mir", "--forward", "--output", out, env=environment({})))
        again = {x["name"]: x for x in native_report.accepted(out, replay(out))}
        rows = native_report.functions(out)
        self.assertEqual(rows.keys(), set(names))
        self.assertEqual({n: x["claim"]["status"] for n, x in again.items()}, {n: r["status"] for n, r in rows.items()})
        return rows

    def without_a_claim(self, rows):
        for name, row in rows.items():
            with self.subTest(name):
                self.assertEqual((row["status"], row["function"]), ("UNSUPPORTED", None))
                self.assertEqual(row["reason"], "target or SSA transition")

    def test_the_order_of_the_features_is_part_of_the_machine(self):
        """LLVM applies the features in order (MCSubtargetInfo ApplyFeatureFlag).

        `+flat-global-insts` implies `flat-address-space`, and `-flat-address-space` also clears each feature
        that implies it. So the first list keeps neither feature and the second list keeps both. One CPU and
        one set of entries in two orders are two machines.
        """
        first, second = "+wavefrontsize32,+flat-global-insts,-flat-address-space", \
            "+wavefrontsize32,-flat-address-space,+flat-global-insts"
        self.assertEqual(sorted(first.split(",")), sorted(second.split(",")))
        self.without_a_claim(self.machines(cpu=("gfx1250",) * 2, features=(first, second)))
        # The control: one ordered list on both sides is one machine, and nothing blocks a function claim.
        rows = self.machines(cpu=("gfx1250",) * 2, features=(second,) * 2)
        self.assertEqual([rows[n]["status"] for n in ("a01_narrowing", "a08_undefined")], ["PROVED", "REFUTED"])

    def test_another_cpu_is_another_machine(self):
        self.without_a_claim(self.machines(cpu=("gfx1250", "gfx1200"), features=("+wavefrontsize32",) * 2))

    def test_the_module_flags_are_part_of_the_machine(self):
        """One CPU and one feature list with xnack off and xnack on are two machines, for a proof and for a refutation."""
        def flags(value):
            return f'  !llvm.module.flags = !{{!0}}\n  !0 = !{{i32 1, !"amdgpu.xnack", i32 {value}}}\n'
        machine = dict(cpu=("gfx900",) * 2, features=("+wavefrontsize64",) * 2)
        # The control: one flag value on both sides is one machine, and nothing blocks a function claim.
        same = self.machines(**machine, flags=(flags(1),) * 2)
        self.assertEqual([same[n]["status"] for n in ("a01_narrowing", "a08_undefined")], ["PROVED", "REFUTED"])
        rows = self.machines(**machine, flags=(flags(0), flags(1)))
        for name, row in rows.items():
            with self.subTest(name):
                self.assertIn(row["status"], native_report.OPEN)
                self.assertEqual((row["function"], row["machineFacts"]), (None, ["module flag amdgpu.xnack (0 and 1)"]))
        for name in ("a01_narrowing", "a08_undefined"):
            self.assertEqual(rows[name]["status"], "UNKNOWN")
            self.assertIn("the two sides do not have the same machine", rows[name]["reason"])

    def captured(self, label, **kw):
        """`gmir offline` for one proved pair and one refuted pair."""
        sides = {k: fx.module({n: self.cases[n][i] for n in CAPTURED}) for i, k in enumerate(("before", "after"))}
        source = fx.offline(self.root / label, kw.pop("sides", lambda x: dict(base=x))(sides), **kw)
        out = self.root / (label + "-out")
        return out, gmir("offline", source, "--output", out, env=environment({}))

    def test_a_target_option_of_the_recorded_command(self):
        """One command makes both snapshots, so its option selects one machine. Two commands can select two machines."""
        one, other = ["llc", "-amdgpu-xnack=0", "in.ll"], ["llc", "in.ll"]
        fact = "option -amdgpu-xnack=0 of only some of the recorded commands"
        for label, argv, expected in (("one-command", [one], ("PROVED", "REFUTED")), ("two-commands", [one, other], ("UNKNOWN",) * 2)):
            with self.subTest(label):
                out, run = self.captured(label, argv=argv)
                native_report.completed(run)
                rows = native_report.functions(out)
                self.assertEqual({n: r["status"] for n, r in rows.items()}, dict(zip(CAPTURED, expected)))
                self.assertEqual([r.get("machineFacts") for r in rows.values()], [[fact] if len(argv) == 2 else None] * 2)
                native_report.accepted(out, replay(out))

    def test_a_capture_without_trust_has_no_claim(self):
        """A patch can change the printer or an opcode, so the snapshots of a patched compiler prove nothing.

        The driver refuses each such capture. The control is the same capture without a patch.
        """
        out, run = self.captured("trusted")
        native_report.completed(run)
        self.assertEqual({n: r["status"] for n, r in native_report.functions(out).items()}, dict(zip(CAPTURED, ("PROVED", "REFUTED"))))
        native_report.accepted(out, replay(out))
        printer = "llvm/lib/CodeGen/MIRPrinter.cpp"
        patch = f"diff --git a/{printer} b/{printer}\nindex 1111111..2222222 100644\n--- a/{printer}\n+++ b/{printer}\n@@ -1 +1 @@\n-a\n+b\n"
        for label, kw, reason in (("untrusted", dict(untrusted=[printer]), "untrusted offline schema or pin"),
                                  ("patched", dict(patch=patch), "patched capture requires separate format and opcode review")):
            with self.subTest(label):
                out, run = self.captured(label, **kw)
                self.assertEqual((run.returncode, run.stdout), (2, ""))
                self.assertIn(reason, run.stderr)
                self.assertFalse((out / "report.json").exists())

    def test_a_module_that_llvm_does_not_accept_has_no_claim(self):
        """One header that LLVM does not accept hides the machine of its module, so the command makes no claim."""
        def sides(good):
            broken = dict(good, after=good["after"].replace("@a08_undefined() #0 {", "@a08_undefined() #0 ; {"))
            self.assertNotEqual(broken, good)
            return dict(base=good, patched=broken)
        out, run = self.captured("unparsed", sides=sides)
        self.assertEqual((run.returncode, run.stdout), (2, ""))
        self.assertIn("LLVM_MIR_INPUT", run.stderr)
        self.assertFalse((out / "report.json").exists())

    def test_the_total_conclusion_keeps_the_refutations(self):
        """`Total` is the contract, and the old function must return: a counterexample to one part refutes it."""
        _, rows, _ = self.runs["total"]
        for name, (status, _, *ends) in EXPECTED.items():
            with self.subTest(name):
                row = rows[name]
                if name in ("a09_source_ub", "a09_any_result"):
                    # The contract holds, but the source has UB on each input, so it does not return.
                    self.assertEqual((row["status"], row["function"]["ends"]["old"]), ("REFUTED", "undefined"))
                else:
                    self.assertEqual(row["status"], status, row.get("reason"))
                if row["function"]:
                    self.assertIn(".Total ", row["function"]["theorem"])

    def test_verifier_outcomes_are_not_behaviors(self):
        """An input that is no program gets no verdict. LLVM and the native analysis read each input before a claim exists."""
        for name, reason in dict(invalid_block="use of undefined machine basic block #9", invalid_order="native analysis",
                                 invalid_order_in_block="Virtual register defs don't dominate all uses", invalid_order_in_target="native analysis",
                                 invalid_path=None).items():
            with self.subTest(name):
                paths = [self.root / f"{name}.{side}.mir" for side in ("before", "after")]
                for path, lines in zip(paths, self.cases[name], strict=True):
                    path.write_text(fx.module({name: lines}))
                run = gmir("diff", *paths, "--forward")
                self.assertEqual((run.returncode, run.stdout), (2, ""))
                if reason:
                    self.assertIn(reason, run.stderr)
        _, rows, _ = compared(self.root, dict(invalid_entry_phi=self.cases["invalid_entry_phi"]))
        self.assertEqual((rows["invalid_entry_phi"]["status"], rows["invalid_entry_phi"]["function"]), ("UNSUPPORTED", None))

    def test_an_input_that_only_the_return_reads(self):
        """A physical register that only the return reads is an input too."""
        for mode in MODES:
            _, rows, replayed = self.runs[mode]
            for name in ("kept_refuted", "kept_undefined", "kept_diverges"):
                with self.subTest(name, mode=mode):
                    self.assertEqual((rows[name]["status"], replayed[name]["claim"]["status"]), ("REFUTED",) * 2, rows[name].get("reason"))
                    self.assertEqual(rows[name]["function"]["inputs"].keys(), {"$sgpr0", "$vgpr0"})


if __name__ == "__main__":
    unittest.main()
