"""Single-direction constraints and kernel verification on the original programs."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import region_fixtures as fx
import frozen
import mir
import proof
import region_capture
import region_memory
import region_pointer
import region_program
from region_core import alignment, closure, contract, evidence, statement
from region_core.canon import digest
from region_core.graph.model import Graph
from region_graph import Syntax
from region_replay import project, semantic_profile
import symbolic
import symbolic_encoding
from symbolic_bits import Circuit, Limit

FIXTURE = Path(__file__).parent / "gmir/fixtures/pr-241191"
BUDGET = 50000


def pair(texts, name="f", conclusion=contract.REFINES):
    sides = ("old", "new")
    projections = [project(text, name, side, other=lambda: other)
                   for text, other, side in zip(texts, texts[::-1], sides)]
    profiles = [p for _, p, _ in projections]
    old, new = [g for _, _, g in projections]
    rules = contract.build(old, new, profiles, semantic_profile(old, new), conclusion=conclusion,
                           memory=region_memory.contract(old.doc, new.doc, profiles),
                           placement=region_pointer.placement(old, new))
    return dict(old=old.doc, new=new.doc), rules


def programs(*bodies, **kw):
    return pair([fx.module({"f": body}) for body in bodies], **kw)


class Functions(unittest.TestCase):
    def test_hash_order(self):
        # Vary the Python hash order only. The SAT options and the MIR stay fixed.
        script = """from test_symbolic import BUDGET, FIXTURE, pair, symbolic
import json
texts = [(FIXTURE / f"{s}.mir").read_text() for s in ("before", "after")]
result = symbolic.refute(*pair(texts, "ushlsat_and_2"), budget=BUDGET)
result["facts"].pop("leanMs", None)
print(json.dumps(result, sort_keys=True))
"""
        def run(order):
            env = dict(os.environ, PYTHONPATH="tests", PYTHONHASHSEED=order)
            output = subprocess.check_output([sys.executable, "-B", "-S", "-c", script],
                                             env=env, cwd=fx.ROOT, text=True, timeout=300)
            return json.loads(output)

        first = run("1")
        self.assertEqual(first["status"], "candidate", first)
        self.assertEqual(first, run("77"))

    def test_unfinished_source_cannot_refute(self):
        import control_cases

        source = control_cases.build()["loop_wrong_step"][0]
        answer = symbolic.refute(*programs(source, source), budget=BUDGET)
        self.assertEqual(answer["status"], "limit", answer)
        self.assertIn("block bound", answer["reason"])

    def test_large_source_product_does_not_start_lean(self):
        import region_cycle
        import test_scalar_pairs

        suite = test_scalar_pairs.Production
        name = "implicit_def"
        texts = [suite.MODULE({name: body}) for body in suite.CASES.build()[name][:2]]
        args = pair(texts, name)
        with patch.object(region_program, "check_refutation") as sat, patch.object(region_cycle, "check_refutation") as bdd:
            result = region_cycle.refute_integer(*args, budget=BUDGET)
            self.assertEqual(result["status"], "limit", result)
            self.assertIn("source choice enumeration limit", result["reason"])
            sat.assert_not_called()
            bdd.assert_not_called()

    def test_fixed_point_choice(self):
        import test_fixed_point

        suite = test_fixed_point.Production
        name = "smulfix_1"
        texts = [suite.MODULE({name: body}) for body in suite.CASES.build()[name][:2]]
        result = symbolic.refute(*pair(texts, name), budget=BUDGET)
        self.assertEqual(result["status"], "candidate", result)
        self.assertIn("ChoiceProgram.RefutedInRange", result["facts"]["theorem"])

    def test_shift(self):
        texts = [(FIXTURE / f"{s}.mir").read_text() for s in ("before", "after")]
        graphs, rules = pair(texts, "ushlsat_and_2")
        result = symbolic.refute(graphs, rules, budget=BUDGET)
        self.assertEqual(result["status"], "candidate", result)
        self.assertEqual(set(result["inputs"]), {"$vgpr0"})
        self.assertIn("¬ GMIR.Program.Refines", result["facts"]["theorem"])
        self.assertLessEqual(set(result["facts"]["axioms"]), set(region_program.AXIOMS))


class Statements(unittest.TestCase):
    def test_freeze(self):
        # One source read must supply both outputs even when %x is poison.
        shared = "%a:_(i8) = G_FREEZE %x\nret %a, %a"
        split = "%b:_(i8) = G_FREEZE %x\n%c:_(i8) = G_FREEZE %x\nret %b, %c"
        other = "%b:_(i8) = G_FREEZE %y\nret %b, %b"
        for old, new, rule in ((shared, split, "splitChoice"), (split, shared, "matchChoices"),
                               (shared, other, "wrongInput")):
            with self.subTest(rule=rule):
                text = f"inputs %x:_(i8), %y:_(i8)\n{old}\n=>\n{new}\n"
                names, dag, layout = mir.read_rewrite(text)
                answer = symbolic.refute_dag(names, dag, layout, budget=BUDGET)
                if rule == "matchChoices":
                    self.assertEqual(answer["status"], "none", answer)
                    answer = frozen.search(dag["outputs"])
                else:
                    self.assertEqual(answer.pop("status"), "candidate", answer)
                source = proof.proof_source(names, dag, answer, layout)
                self.assertIn(rule, source)
                self.assertLessEqual(set(proof.kernel(source)), set(region_program.AXIOMS))

    def test_width_limit(self):
        # x * 3 and x + x + x agree modulo the full width.
        for w, status in ((128, "none"), (129, "unsupported")):
            text = f"""inputs %x:_(i{w})
%p:_(i{w}) = G_MUL %x, i{w} 3
ret %p
=>
%t:_(i{w}) = G_ADD %x, %x
%r:_(i{w}) = G_ADD %t, %x
ret %r
"""
            item = mir.read_rewrite(text)
            answer = symbolic.refute_dag(*item, budget=BUDGET)
            self.assertEqual(answer["status"], status, answer)

    def test_guard(self):
        for name, status in (("weak", "candidate"), ("xor", "none")):
            item = mir.read_rewrite((fx.ROOT / f"examples/{name}.mir").read_text())
            answer = symbolic.refute_dag(*item, budget=BUDGET)
            self.assertEqual(answer.pop("status"), status, answer)
            if status == "candidate":
                names, dag, layout = item
                axioms = proof.kernel(proof.proof_source(names, dag, answer, layout))
                self.assertLessEqual(set(axioms), set(region_program.AXIOMS))


def shift_variant(w, first, second, mask, transformed):
    reg = "$vgpr5_vgpr6" if w == 64 else "$vgpr5"
    dest = "$vgpr7_vgpr8" if w == 64 else "$vgpr7"
    start = ["%arg:_(i32) = COPY $vgpr5", "%a:_(i16) = G_TRUNC %arg(i32)"] if w == 16 else [
        f"%a:_(i{w}) = COPY {reg}"]
    end = ["%out:_(i32) = G_ZEXT %r(i16)", "$vgpr7 = COPY %out(i32)"] if w == 16 else [
        f"{dest} = COPY %r(i{w})"]
    ty = f":_(i{w})"
    code = [f"%k{ty} = G_CONSTANT i{w} {first + second if transformed else first}",
            f"%n{ty} = G_CONSTANT i{w} {second}",
            f"%m{ty} = G_CONSTANT i{w} {mask}",
            f"%u{ty} = G_USHLSAT %a, %k"]
    code += ([f"%v{ty} = G_USHLSAT %m, %n", f"%r{ty} = G_AND %u, %v"] if transformed else
             [f"%v{ty} = G_AND %u, %m", f"%r{ty} = G_USHLSAT %v, %n"])
    return fx.module({"renamed": [*start, *code, *end, f"S_ENDPGM 0, implicit {dest}"]})


def scalar(code):
    return code + """
$vgpr1 = COPY %r(i32)
S_ENDPGM 0, implicit $vgpr1"""


class Variants(unittest.TestCase):
    def test_widths(self):
        # At x = 2^(w-a-b), the first shift fits. Clearing bit w-b
        # leaves zero, while the combined shift saturates and keeps M<<b.
        for w, a, b in ((16, 2, 4), (32, 6, 1), (64, 9, 13)):
            with self.subTest(width=w):
                mask = (1 << (w-b)) - (1 << a)
                graphs, rules = pair([shift_variant(w, a, b, mask, t) for t in (False, True)], "renamed")
                result = symbolic.refute(graphs, rules, budget=BUDGET)
                self.assertEqual(result["status"], "candidate", result)
                self.assertEqual(rules["entry"]["inputs"][0]["type"], f"i{max(w, 32)}")
                self.assertIn("$vgpr5_vgpr6" if w == 64 else "$vgpr5", result["inputs"])

    def test_equal_shifts(self):
        # An all-ones mask preserves both shifts. A zero mask annihilates both.
        for mask in (-1, 0):
            texts = [shift_variant(32, 4, 7, mask, t) for t in (False, True)]
            result = symbolic.refute(*pair(texts, "renamed"), budget=BUDGET)
            self.assertEqual(result["status"], "none", result)

    def test_shift_controls(self):
        head = """%x:_(i32) = COPY $vgpr0
%a:_(i32) = G_CONSTANT i32 5
%b:_(i32) = G_CONSTANT i32 3
%sum:_(i32) = G_CONSTANT i32 8
%m:_(i32) = G_CONSTANT i32 536870880
"""
        before = """%u:_(i32) = G_USHLSAT %x, %a
%v:_(i32) = G_AND %u, %m
%left:_(i32) = G_USHLSAT %v, %b
"""
        after = """%s:_(i32) = G_USHLSAT %x, %sum
%t:_(i32) = G_USHLSAT %m, %b
%right:_(i32) = G_AND %s, %t
"""
        old = head + before + scalar("%r:_(i32) = COPY %left")
        new = head + after + scalar("%r:_(i32) = COPY %right")
        # A count of 32 makes the source result poison for every input.
        poison = old.replace("i32 5\n", "i32 32\n")
        self.assertEqual(symbolic.refute(*programs(poison, new), budget=BUDGET)["status"], "none")
        answer = symbolic.refute(*programs(new, poison), budget=BUDGET)
        self.assertEqual(answer["status"], "candidate", answer)
        self.assertIn("$vgpr0", answer["inputs"])

        # The source can always choose the target expression.
        choice = head + before + after + scalar("""%c:_(i1) = G_IMPLICIT_DEF
%r:_(i32) = G_SELECT %c(i1), %left, %right""")
        answer = symbolic.refute(*programs(choice, new), budget=BUDGET)
        self.assertEqual(answer["status"], "none", answer)
        answer = symbolic.refute(*programs(new, choice), budget=BUDGET)
        self.assertEqual(answer["status"], "candidate", answer)

        # If x < 2^24, both shifts fit and the mask keeps every shifted bit.
        branch = """bb.0:
successors: %bb.1, %bb.2
""" + head + """%bound:_(i32) = G_CONSTANT i32 16777216
%fits:_(i1) = G_ICMP intpred(ult), %x(i32), %bound
G_BRCOND %fits(i1), %bb.2
G_BR %bb.1
bb.1:
$vgpr1 = COPY %x(i32)
S_ENDPGM 0, implicit $vgpr1
bb.2:
"""
        args = programs(branch + old.removeprefix(head), branch + new.removeprefix(head))
        answer = symbolic.refute(*args, budget=BUDGET)
        self.assertEqual(answer["status"], "none", answer)

    def test_float_class(self):
        # Unordered self-comparison detects either NaN class. A mask
        # with only the quiet bit misses all signaling NaNs.
        code = scalar("""%x:_(f32) = COPY $vgpr0
%p:_(i1) = G_FCMP floatpred(uno), %x(f32), %x
%r:_(i32) = G_ZEXT %p(i1)""")
        test = code.replace("G_FCMP floatpred(uno), %x(f32), %x", "G_IS_FPCLASS %x(f32), 3")
        same = symbolic.refute(*programs(code, test), budget=BUDGET)
        self.assertEqual(same["status"], "none", same)
        changed = symbolic.refute(*programs(code, test.replace(", 3", ", 2")), budget=BUDGET)
        self.assertEqual(changed["status"], "candidate", changed)

    def test_poison_direction(self):
        plain = scalar("%x:_(i32) = COPY $vgpr0\n%r:_(i32) = G_ADD %x, %x")
        flagged = plain.replace("G_ADD", "nsw G_ADD")
        self.assertEqual(symbolic.refute(*programs(flagged, plain), budget=BUDGET)["status"], "none")
        answer = symbolic.refute(*programs(plain, flagged, conclusion=contract.TOTAL), budget=BUDGET)
        self.assertEqual(answer["status"], "candidate", answer)
        self.assertIn("Program.Total", answer["facts"]["theorem"])

    def test_poison_entry(self):
        flag = scalar("%x:_(i32) = COPY $vgpr0\n%r:_(i32) = G_AND %x, %z").replace(
            "%x:_", "%z:_(i32) = G_CONSTANT i32 0\n%x:_")
        constant = scalar("%r:_(i32) = G_CONSTANT i32 0")
        answer = symbolic.refute(*programs(constant, flag), budget=BUDGET)
        self.assertEqual(answer["status"], "none", answer)
        internal = flag.replace("%r:_", "%p:_(i32) = nsw G_ADD %x, %x\n%r:_").replace("G_AND %x", "G_AND %p")
        answer = symbolic.refute(*programs(constant, internal), budget=BUDGET)
        self.assertEqual(answer["status"], "candidate", answer)
        self.assertIn("$vgpr0", answer["inputs"])
        defined = programs(constant, flag, conclusion=contract.TOTAL)
        self.assertEqual(symbolic.refute(*defined, budget=BUDGET)["status"], "none")

    def test_dead_trap(self):
        plain = scalar("%r:_(i32) = G_CONSTANT i32 3")
        bad = "%d:_(i32) = G_CONSTANT i32 0\n%x:_(i32) = G_UDIV %d, %d\n" + plain
        answer = symbolic.refute(*programs(plain, bad), budget=BUDGET)
        self.assertEqual(answer["status"], "candidate", answer)
        self.assertEqual(answer["ends"]["new"]["kind"], "undefined")
        self.assertEqual(symbolic.refute(*programs(bad, plain), budget=BUDGET)["status"], "none")

    def test_choices(self):
        choice = scalar("%u:_(i2) = G_IMPLICIT_DEF\n%r:_(i32) = G_ZEXT %u(i2)")
        constant = scalar("%r:_(i32) = G_CONSTANT i32 2")
        self.assertEqual(symbolic.refute(*programs(choice, constant), budget=BUDGET)["status"], "none")
        outside = constant.replace("i32 2", "i32 4")
        for sides in ((choice, outside), (constant, choice)):
            result = symbolic.refute(*programs(*sides), budget=BUDGET)
            self.assertEqual(result["status"], "candidate", result)
            self.assertIn("ChoiceProgram.Refines", result["facts"]["theorem"])
        wide = scalar("%r:_(i32) = G_IMPLICIT_DEF")
        answer = symbolic.refute(*programs(wide, constant), budget=BUDGET)
        self.assertEqual(answer["status"], "unsupported", answer)

    def test_anyext(self):
        # The low bit is fixed even though the high bit is arbitrary.
        ext = scalar("""%x:_(i1) = G_CONSTANT i1 true
%a:_(i2) = G_ANYEXT %x(i1)
%r:_(i32) = G_ZEXT %a(i2)""")
        odd = scalar("%r:_(i32) = G_CONSTANT i32 3")
        even = scalar("%r:_(i32) = G_CONSTANT i32 2")
        wide = scalar("%x:_(i1) = G_CONSTANT i1 true\n%r:_(i32) = G_ANYEXT %x(i1)")
        for sides, status in (((ext, odd), "none"), ((ext, even), "candidate"), ((odd, ext), "candidate"),
                              ((wide, odd), "none"), ((wide, even), "candidate")):
            result = symbolic.refute(*programs(*sides), budget=BUDGET)
            self.assertEqual(result["status"], status, result)

    @fx.real_library_check
    def test_inactive_wide_anyext(self):
        from region_replay import strict
        from test_regions import gmir

        # The frozen byte is shared, so the sum is even. Extending poison adds no choices.
        old = scalar("""%one:_(i8) = G_CONSTANT i8 1
%nine:_(i8) = G_CONSTANT i8 9
%q:_(i8) = G_SHL %one, %nine
%u:_(i8) = G_FREEZE %q
%s:_(i8) = G_ADD %u, %u
%base:_(i16) = G_CONSTANT i16 1
%amount:_(i16) = G_CONSTANT i16 40
%p:_(i16) = G_SHL %base, %amount
%g:_(i32) = G_ANYEXT %p(i16)
%r:_(i32) = G_ZEXT %s(i8)""")
        new = scalar("%r:_(i32) = G_CONSTANT i32 1")
        with tempfile.TemporaryDirectory() as tmp:
            paths = [Path(tmp) / name for name in ("old.mir", "new.mir")]
            for path, body in zip(paths, (old, new), strict=True):
                path.write_text(fx.module({"f": body}))
            out = Path(tmp) / "out"
            run = gmir("diff", *paths, "--forward", "--output", out)
            self.assertEqual(run.returncode, 0, run.stderr)
            row = json.loads((out / "report.json").read_bytes())["functions"]["f"]
            self.assertEqual((row["status"], row["scope"]), ("REFUTED", "Function"), row)
            self.assertEqual(row["function"]["inputs"], {})
            replay = strict(out)
            self.assertEqual(replay["status"], "ACCEPTED")
            self.assertEqual(replay["manifests"][0]["function"]["status"], "REFUTED")

    def test_freeze_sharing(self):
        shared = scalar("""%raw:_(i32) = COPY $vgpr0
%a:_(i32) = nsw G_ADD %raw, %raw
%x:_(i1) = G_TRUNC %a(i32)
%p:_(i1) = G_FREEZE %x
%d:_(i1) = G_XOR %p, %p
%r:_(i32) = G_ZEXT %d(i1)""")
        independent = shared.replace("%d:_", "%q:_(i1) = G_FREEZE %x\n%d:_").replace("%p, %p", "%p, %q")
        answer = symbolic.refute(*programs(shared, independent), budget=BUDGET)
        self.assertEqual(answer["status"], "candidate", answer)
        self.assertIn("$vgpr0", answer["inputs"])
        self.assertEqual(symbolic.refute(*programs(independent, shared), budget=BUDGET)["status"], "none")


class Historical(unittest.TestCase):
    def capture(self, build, revision):
        meta = json.loads((FIXTURE / f"{build}.json").read_text())
        self.assertEqual(meta["revision"], revision)
        self.assertEqual(meta["inputRevision"], "1d35b66c0787bd424819a5f2bbb00eb9ab7d149a")
        self.assertEqual(meta["files"]["input.mir"], "f40074c732c2e5cad61f7bd963a2232b137d9576612762533cfd4dab0069b721")
        self.assertIn("-mtriple=amdgpu6.00", meta["command"])
        header = (FIXTURE / "module.mir").read_text()
        log = (FIXTURE / f"{build}.log").read_text().rstrip("\n") + "\n" * meta["snapshotTrailingNewlines"]
        self.assertEqual(hashlib.sha256(log.encode()).hexdigest(), meta["files"]["snapshots.log"])
        self.assertEqual(hashlib.sha256(header.encode()).hexdigest(), meta["moduleSHA256"])
        frames = region_capture.frames(log)
        items = region_capture.instances(frames)
        self.assertEqual(len(frames), 30)
        self.assertEqual(sorted(i["function"] for i in items), meta["functions"])
        for item in items:
            name = item["function"]
            texts = [header + item[k] for k in ("before", "after")]
            checks = region_capture.pair_check(*texts, log, name, passes=["amdgpu-prelegalizer-combiner"])
            self.assertEqual(checks["status"], "pass", checks)
            yield name, pair(texts, name), item["before"].strip() != item["after"].strip()

    def test_parent(self):
        for name, args, changed in self.capture("parent", "d2de796c607c7a765acd01ae60190267dd23a427"):
            with self.subTest(function=name):
                self.assertTrue(changed)
                result = symbolic.refute(*args, budget=BUDGET)
                expected = "none" if name.startswith(("shl_", "ushlsat_or_")) else "candidate"
                self.assertEqual(result["status"], expected, result)
                if expected == "candidate":
                    self.assertIn("¬ GMIR.Program.Refines", result["facts"]["theorem"])
                    self.assertLessEqual(set(result["facts"]["axioms"]), set(region_program.AXIOMS))

    def test_fix(self):
        for name, args, changed in self.capture("fix", "1d35b66c0787bd424819a5f2bbb00eb9ab7d149a"):
            with self.subTest(function=name):
                self.assertEqual(changed, name == "shl_and_positive_control")
                answer = symbolic.refute(*args, budget=BUDGET)
                self.assertEqual(answer["status"], "none", answer)

    def test_changed_statement(self):
        # Project the observed def through the full straight-line block.
        cases = self.capture("fix", "1d35b66c0787bd424819a5f2bbb00eb9ab7d149a")
        (docs, rules), = [args for _, args, changed in cases if changed]
        parent = self.capture("parent", "d2de796c607c7a765acd01ae60190267dd23a427")
        control, = [args for name, args, _ in parent if name == "shl_and_positive_control"]
        self.assertEqual(control, (docs, rules))
        graphs = [Graph(docs[s]) for s in ("old", "new")]
        cover = [set(range(len(a.instrs))) for a in graphs]
        outs = [tuple(a.observed[0][0][1] for a in graphs)]
        names = closure.Names(*graphs, [], {}, [])
        tables, roots, types = closure.project(graphs, names, cover, outs, [False])
        local = statement.build(*tables, roots, types)
        self.assertEqual(symbolic.refute_dag([], local["dag"], budget=BUDGET)["status"], "none")
        text = statement.render(local["dag"], Syntax)
        inputs, rule, layout = mir.read_rewrite(text)
        source, body = proof.certify(text, inputs, rule, dict(bitwise=True), layout)
        body["axioms"] = proof.kernel(source)
        self.assertLessEqual(set(body["axioms"]), set(region_program.AXIOMS))
        cert = proof.canonical(dict(body=body, sha256=proof.digest(body))) + b"\n"

        # The region spans both complete instruction lists. Kill all
        # temporary definitions and relate the physical observations.
        sides = region_program.programs(docs)
        (a, end), = sides["old"].blocks
        (b, other), = sides["new"].blocks
        self.assertEqual(end, other)
        ins = []
        for key in local["inputs"]:
            self.assertEqual(key[0], "entry")
            r = region_program.location(key[1])
            ins.append([region_program.width(types[key]), r, r])
        step = dict(kind="region", certificate="local", old=len(a), new=len(b), to=0,
                    ins=ins, outs=[[w, r, r] for w, r in end[2]], oldConst=[], newConst=[])
        kill = {(w, r) for w, r, _ in a + b if r < region_program.LOCATIONS}
        doc = dict(schema="Composition/v1", revision=6, edgeProofs=[[]], conclusion=rules["conclusion"],
                   graphs={s: region_program.digest(g) for s, g in docs.items()},
                   names=dict(new=sides["new"].names), kill=[list(x) for x in sorted(kill)],
                   relations=[dict(pairs=[], oldConst=[], newConst=[])], gamma=[0], blocks=[dict(steps=[step])])
        facts = region_program.check(doc, docs, {"local": (cert, text.encode())}, contract=rules)
        self.assertEqual(facts["theorem"], "GMIR.Program.RefinesOn Composition.old Composition.new (GMIR.EntryContract.Holds Composition.inputs)")
        self.assertLessEqual(set(facts["axioms"]), set(region_program.AXIOMS))


def region_pair(graphs, rules, use="observation"):
    # These fixtures preserve block identity and the edges between blocks.
    old, new = [Graph(graphs[s]) for s in ("old", "new")]
    chains = {i: [i] for i in range(len(old.blocks))}

    def edges(g):
        return {(g.source(i), g.target(i)): i for i in range(len(g.edges))}

    right = edges(new)
    routes = [dict(start=(a, a), end=(b, b), old=[i], new=[right[a, b]])
              for (a, b), i in edges(old).items()]
    control = dict(oldChain=chains, newChain=chains, pairs={i: i for i in chains}, routes=routes, gaps=[])
    shapes = [alignment.control.Shape(g) for g in (old, new)]
    context = dict(instructions={}, phis={}, extra=[], stats={}, vetoes=[])
    plan = alignment.build(old, new, digest(rules), shapes, control, context, alternatives=[], truncated=False)
    closed = closure.close(plan, old, new, rules, evidence.budget()["limits"])
    region, = [r for r in closed.regions if r["exits"][0]["outputs"][0]["uses"][0]["kind"] == use]
    views = {p["id"]: p["view"] for cut in plan.doc["cuts"] for p in cut["ports"]}
    return region, closed.statements[region["id"]]["dag"], views


class Paths(unittest.TestCase):
    def checked_local(self, dag):
        local = symbolic.refute_dag([], dag, budget=BUDGET)
        self.assertEqual(local.pop("status"), "candidate", local)
        names, rule, layout = mir.read_rewrite(statement.render(dag, Syntax))
        source = proof.proof_source(names, rule, local, layout)
        self.assertLessEqual(set(proof.kernel(source)), set(region_program.AXIOMS))
        return local

    def test_exchanged_edges(self):
        # Both sides test the same bit. Exchanging successors requires its complement.
        old = """bb.0:
successors: %bb.1, %bb.2
%x:_(i32) = COPY $vgpr0
%t:_(i1) = G_TRUNC %x(i32)
G_BRCOND %t(i1), %bb.2
G_BR %bb.1
bb.1:
%a:_(i32) = G_CONSTANT i32 0
$vgpr1 = COPY %a(i32)
S_ENDPGM 0, implicit $vgpr1
bb.2:
%b:_(i32) = G_CONSTANT i32 1
$vgpr1 = COPY %b(i32)
S_ENDPGM 0, implicit $vgpr1"""
        new = old.replace("%bb.2\nG_BR %bb.1", "%bb.1\nG_BR %bb.2")
        graphs, rules = programs(old, new)
        region, dag, views = region_pair(graphs, rules, "guard")
        self.assertEqual(set(views.values()), {"not"})
        self.assertEqual(region["entry"]["inputs"][0]["old"], "entry/$vgpr0")
        local = self.checked_local(dag)
        bound = dict(views=views, counterexample=local)
        answer = symbolic.refute_path(graphs, rules, region, bound, budget=BUDGET)
        self.assertEqual(answer["status"], "candidate", answer)
        self.assertEqual(answer["inputs"]["$vgpr0"], int(local["witness"]["%x0"][0], 16))

    def test_merged_register(self):
        # One predecessor writes zero. The other passes an internal sum
        # through the physical register. The merge does not freeze it.
        head = """bb.0:
successors: %bb.1, %bb.2
%x:_(i32) = COPY $vgpr0
%t:_(i1) = G_TRUNC %x(i32)
G_BRCOND %t(i1), %bb.2
G_BR %bb.1
bb.1:
successors: %bb.3
%a:_(i32) = G_CONSTANT i32 0
$vgpr1 = COPY %a(i32)
G_BR %bb.3
bb.2:
successors: %bb.3
G_BR %bb.3
bb.3:
%v:_(i32) = COPY $vgpr1
%z:_(i32) = G_CONSTANT i32 0
"""
        head = head.replace("%t:_", "%y:_(i32) = COPY $vgpr1\n%p:_(i32) = nsw G_ADD %y, %y\n$vgpr1 = COPY %p(i32)\n%t:_")
        graphs, rules = programs(head + scalar("%r:_(i32) = COPY %z"), head + scalar("%r:_(i32) = G_AND %v, %z"))
        region, dag, _ = region_pair(graphs, rules)
        self.assertEqual(region["entry"]["inputs"][0]["new"], "merge/bb.3/$vgpr1")
        local = self.checked_local(dag)
        self.assertEqual(local["witness"]["%x0"][0], "poison")
        answer = symbolic.refute_path(graphs, rules, region, local, budget=BUDGET)
        self.assertEqual(answer["status"], "candidate", answer)
        self.assertEqual(answer["inputs"]["$vgpr0"] & 1, 1)
        self.assertIn("$vgpr1", answer["inputs"])

    def test_guarded_write(self):
        # RegionCore names guarded writes separately. The current Program
        # projection must decline them before constructing a path formula.
        head = """%a:_(i32) = COPY $vgpr0
%t:_(i1) = G_TRUNC %a(i32)
$vgpr2 = COPY %a(i32)
%x:_(i32) = COPY $vgpr2
%z:_(i32) = G_CONSTANT i32 0
"""
        graphs, rules = programs(head + scalar("%r:_(i32) = G_AND %x, %z"), head + scalar("%r:_(i32) = G_OR %x, %z"))
        for graph in graphs.values():
            test = graph["instrs"][1]
            write = graph["instrs"][2]["writes"][0]
            write.update(guard={"def": test["id"] + "#0", "type": "i1"}, otherwise="zero")
        region, _, _ = region_pair(graphs, rules)
        self.assertTrue(region["entry"]["inputs"][0]["old"].endswith("!0"))
        result = symbolic.refute_path(graphs, rules, region, {}, budget=BUDGET)
        self.assertEqual(result["status"], "unsupported", result)
        self.assertIn("unmodeled-write", result["reason"])

    def test_phi(self):
        # At the join the old result is x+1 only when x is zero.
        # The other edge supplies zero, so the PHI can never be 2.
        old = """bb.0:
successors: %bb.1, %bb.2
%x:_(i32) = COPY $vgpr0
%zero:_(i32) = G_CONSTANT i32 0
%one:_(i32) = G_CONSTANT i32 1
%test:_(i1) = G_ICMP intpred(eq), %x(i32), %zero
G_BRCOND %test(i1), %bb.2
G_BR %bb.1
bb.1:
successors: %bb.3
G_BR %bb.3
bb.2:
successors: %bb.3
%next:_(i32) = G_ADD %x, %one
G_BR %bb.3
bb.3:
%phi:_(i32) = G_PHI %zero(i32), %bb.1, %next(i32), %bb.2
%r:_(i32) = G_OR %phi, %zero
$vgpr1 = COPY %r(i32)
S_ENDPGM 0, implicit $vgpr1"""
        new = old.replace("G_OR %phi", "G_AND %phi")
        graphs, rules = programs(old, new)

        def port(a, b):
            return dict(slot=0, old=next(i["id"] for i in graphs["old"]["instrs"] if i["opKey"] == a) + "#0",
                        new=next(i["id"] for i in graphs["new"]["instrs"] if i["opKey"] == b) + "#0")

        region = dict(entry=dict(inputs=[port("phi", "phi")]), exits=[dict(outputs=[port("G_OR", "G_AND")])])
        local = dict(witness={"%x0": ["00000002", "00000000", "00000000"]}, output=0)
        answer = symbolic.refute_path(graphs, rules, region, local, budget=BUDGET)
        self.assertEqual(answer["status"], "none", answer)
        answer = symbolic.refute_path(graphs, rules, region, dict(output=0), budget=BUDGET)
        self.assertEqual(answer["status"], "candidate", answer)
        self.assertEqual(answer["inputs"], {"$vgpr0": 0})
        hidden = [text.replace("G_ADD %x, %one", "G_ADD %x, %zero") for text in (old, new)]
        answer = symbolic.refute_path(*programs(*hidden), region, dict(output=0), budget=BUDGET)
        self.assertEqual(answer["status"], "none", answer)

    def test_branch_poison(self):
        old = """bb.0:
successors: %bb.1, %bb.2
%x:_(i32) = COPY $vgpr0
%t:_(i1) = G_TRUNC %x(i32)
%z:_(i1) = G_CONSTANT i1 false
%r:_(i32) = G_CONSTANT i32 0
G_BRCOND %z(i1), %bb.2
G_BR %bb.1
bb.1:
$vgpr1 = COPY %r(i32)
S_ENDPGM 0, implicit $vgpr1
bb.2:
$vgpr1 = COPY %r(i32)
S_ENDPGM 0, implicit $vgpr1"""
        old = old.replace("%x:_(i32) = COPY $vgpr0", "%a:_(i32) = COPY $vgpr0\n%x:_(i32) = nsw G_ADD %a, %a")
        new = old.replace("G_BRCOND %z", "G_BRCOND %t")
        result = symbolic.refute(*programs(old, new), budget=BUDGET)
        self.assertEqual(result["status"], "candidate", result)
        self.assertEqual(result["ends"]["new"]["kind"], "undefined")
        self.assertIn("$vgpr0", result["inputs"])


class Encoding(unittest.TestCase):
    def test_kernel(self):
        source = symbolic_encoding.source()
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "Networks.lean"
            path.write_text(source)
            run = subprocess.run(["lake", "env", "lean", str(path)], cwd=fx.ROOT,
                                 text=True, capture_output=True, timeout=300)
        self.assertEqual(run.returncode, 0, run.stderr + run.stdout)
        reports = re.findall(r"'network(\w+)' depends on axioms: \[([^\]]*)\]", run.stdout)
        self.assertEqual({i for i, _ in reports}, set(re.findall(r"#print axioms network(\w+)", source)))
        for _, names in reports:
            self.assertLessEqual(set(names.split(", ")), set(region_program.AXIOMS))

    def test_preference_preserves_a_poison_only_witness(self):
        circuit = Circuit()
        defined = circuit.fresh()
        self.assertEqual(circuit.solve(-defined, BUDGET, prefer=(defined,)), {1, -defined})

    def test_defined_inputs_after_trap_miss(self):
        circuit = Circuit()
        defined, trap = circuit.fresh(), circuit.fresh()
        model = circuit.solve(-trap, BUDGET, prefer=(defined, trap), fallback=(defined,))
        self.assertEqual(model, {1, defined, -trap})
        # Only the unrestricted query would have appended the goal to the original circuit.
        self.assertEqual(circuit.clauses, [(1,)])

    def test_bad_model_and_limit(self):
        with patch("symbolic_bits.solver", return_value="cadical"), patch("subprocess.run") as solve:
            solve.return_value = subprocess.CompletedProcess([], 10, "s SATISFIABLE\nv -1 0\n")
            with self.assertRaises(Limit):
                Circuit().solve(1, BUDGET)
            self.assertNotIn("timeout", solve.call_args.kwargs)
            self.assertEqual(solve.call_args.args[0][-2:], ["-c", str(BUDGET)])
            solve.return_value = subprocess.CompletedProcess([], 0, "s UNKNOWN\n")
            with self.assertRaises(Limit):
                Circuit().solve(1, BUDGET)

    def test_time_limit(self):
        args = programs(scalar("%r:_(i32) = G_CONSTANT i32 0"), scalar("%r:_(i32) = G_CONSTANT i32 1"))
        with patch("symbolic_bits.solver", return_value="cadical"), patch("subprocess.run") as solve:
            solve.side_effect = subprocess.TimeoutExpired("cadical", 60)
            self.assertEqual(symbolic.refute(*args, budget=BUDGET)["status"], "limit")

    @fx.real_library_check
    def test_repeat_and_rejection(self):
        item = mir.read_rewrite((fx.ROOT / "examples/weak.mir").read_text())
        model = symbolic.refute_dag(*item, budget=BUDGET)
        self.assertEqual(model["status"], "candidate")
        self.assertEqual(model, symbolic.refute_dag(*item, budget=BUDGET))
        args = programs(scalar("%r:_(i32) = G_CONSTANT i32 0"), scalar("%r:_(i32) = G_CONSTANT i32 1"))
        with patch.object(region_program, "check_refutation", side_effect=region_program.Rejected("invalid")):
            result = symbolic.refute(*args, budget=BUDGET)
            self.assertEqual(result, dict(status="unsupported", reason="checker rejection: invalid"))
        with patch("symbolic.query", side_effect=KeyError("missing")):
            result = symbolic.refute(*args, budget=BUDGET)
            self.assertEqual(result["status"], "unsupported")
            self.assertIn("encoding error (KeyError)", result["reason"])


class Memory(unittest.TestCase):
    def test_permissions_and_alignment(self):
        import symbolic_memory
        load = """%p:_(p1) = COPY $vgpr2_vgpr3
%a:_(i32) = G_LOAD %p(p1) :: (load (s32), addrspace 1)
S_ENDPGM 0"""
        # Writing back the loaded bytes needs write permission. With read
        # permission alone the target traps, even though the data is unchanged.
        store = load.replace("S_ENDPGM", "G_STORE %a(i32), %p(p1) :: (store (s32), addrspace 1)\nS_ENDPGM")
        result = symbolic_memory.refute(*programs(load, store), budget=BUDGET)
        self.assertEqual(result["status"], "candidate", result)
        self.assertEqual(result["ends"]["new"]["kind"], "undefined")
        self.assertIn(1, [row[-1] for row in result["memory"]["rows"]])
        strict = load.replace(", addrspace", ", align 8, addrspace")
        result = symbolic_memory.refute(*programs(load, strict), budget=BUDGET)
        self.assertEqual(result["status"], "candidate", result)
        self.assertEqual(result["inputs"]["$vgpr2_vgpr3"] % 8, 4)
        self.assertEqual(symbolic_memory.refute(*programs(strict, load), budget=BUDGET)["status"], "none")

    def test_constant_space(self):
        import symbolic_memory
        read = """%p:_(p4) = COPY $vgpr2_vgpr3
%a:_(i32) = G_LOAD %p(p4) :: (load (s32), addrspace 4)
"""
        result = symbolic_memory.refute(*programs(read + scalar("%r:_(i32) = COPY %a"),
                                                  read + scalar("%r:_(i32) = G_CONSTANT i32 0")), budget=BUDGET)
        self.assertEqual(result["status"], "candidate", result)
        self.assertEqual({(s, level) for s, _, _, level in result["memory"]["rows"]}, {(0, 1)})

    def test_target_read_after_poison_store(self):
        import symbolic_memory
        head = """%p:_(p1) = COPY $vgpr2_vgpr3
%a0:_(i32) = COPY $vgpr0
%x:_(i32) = nsw G_ADD %a0, %a0
G_STORE %x(i32), %p(p1) :: (store (s32), addrspace 1)
"""
        # The return values can disagree only on poison. The extra target
        # load would then read poison bytes, excluded by readsDefined.
        result = scalar("%r:_(i32) = G_CONSTANT i32 0")
        mask = "%z:_(i32) = G_CONSTANT i32 0\n" + scalar("%r:_(i32) = G_AND %x, %z")
        load = "%a:_(i32) = G_LOAD %p(p1) :: (load (s32), addrspace 1)\n"
        answer = symbolic_memory.refute(*programs(head + result, head + mask), budget=BUDGET)
        self.assertEqual(answer["status"], "candidate", answer)
        self.assertIn("$vgpr0", answer["inputs"])
        answer = symbolic_memory.refute(*programs(head + result, head + load + mask), budget=BUDGET)
        self.assertEqual(answer["status"], "none", answer)

    def test_wrapping_access(self):
        import symbolic_memory
        # LangRef requires even the one-past address to fit. No object
        # contains the last byte, so neither load has a defined source.
        code = """%x:_(i64) = G_CONSTANT i64 -1
%p:_(p1) = G_INTTOPTR %x(i64)
%a:_(i8) = G_LOAD %p(p1) :: (load (s8), addrspace 1)
S_ENDPGM 0"""
        wide = code.replace("i8", "i16").replace("(s8)", "(s16), align 1")
        self.assertEqual(symbolic_memory.refute(*programs(code, wide), budget=BUDGET)["status"], "none")
        self.assertEqual(symbolic_memory.refute(*programs(wide, code), budget=BUDGET)["status"], "none")
        # At the preceding address only the wider load needs the last byte.
        narrow = code.replace("i64 -1", "i64 -2")
        answer = symbolic_memory.refute(*programs(narrow, wide.replace("i64 -1", "i64 -2")), budget=BUDGET)
        self.assertEqual(answer["status"], "candidate", answer)
        self.assertEqual(answer["ends"]["new"]["kind"], "undefined")

    def test_byte_alias(self):
        import symbolic_memory
        code = """%p:_(p1) = COPY $vgpr2_vgpr3
%q:_(p1) = COPY $vgpr4_vgpr5
%x:_(i32) = G_CONSTANT i32 7
%a:_(i32) = G_LOAD %q(p1) :: (load (s32), addrspace 1)
G_STORE %x(i32), %p(p1) :: (store (s32), addrspace 1)
%b:_(i32) = G_LOAD %q(p1) :: (load (s32), addrspace 1)
$vgpr1 = COPY %b(i32)
S_ENDPGM 0, implicit $vgpr1"""
        other = code.replace("COPY %b", "COPY %a")
        result = symbolic_memory.refute(*programs(code, other), budget=BUDGET)
        self.assertEqual(result["status"], "candidate", result)
        self.assertEqual(result["inputs"]["$vgpr2_vgpr3"], result["inputs"]["$vgpr4_vgpr5"])
        self.assertIn("MemoryProgram", result["facts"]["theorem"])
        self.assertEqual(symbolic_memory.refute(*programs(code, code), budget=BUDGET)["status"], "none")

    def test_final_store(self):
        import symbolic_memory
        code = """%p:_(p1) = COPY $vgpr2_vgpr3
%x:_(i32) = G_CONSTANT i32 1
G_STORE %x(i32), %p(p1) :: (store (s32), addrspace 1)
S_ENDPGM 0"""
        answer = symbolic_memory.refute(*programs(code, code.replace("i32 1", "i32 2")), budget=BUDGET)
        self.assertEqual(answer["status"], "candidate", answer)
        self.assertEqual(answer["ends"]["new"]["kind"], "returns")
