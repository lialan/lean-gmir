"""Search must never consult concrete trial inputs, even through old helper calls."""
import ast
from pathlib import Path
import unittest

import region_fixtures as fx


def forbidden(text, names):
    tree = ast.parse(text)
    used = {n.name for n in ast.walk(tree) if isinstance(n, (ast.FunctionDef, ast.ClassDef, ast.alias))}
    used.update(n.id for n in ast.walk(tree) if isinstance(n, ast.Name))
    used.update(n.attr for n in ast.walk(tree) if isinstance(n, ast.Attribute))
    used.update(n.module for n in ast.walk(tree) if isinstance(n, ast.ImportFrom))
    return used & (names | {"random", "getrandbits", "randrange"})


class Removed(unittest.TestCase):
    def test_injected_calls_are_detected(self):
        self.assertEqual(forbidden("from region_choice import sampled as f\nf()", {"sampled"}), {"sampled"})
        self.assertEqual(forbidden("class Extremes: pass", {"Extremes"}), {"Extremes"})
        self.assertEqual(forbidden("module.entry_states()", {"entry_states"}), {"entry_states"})
        self.assertEqual(forbidden("from random import Random as R\nR()", set()), {"random"})

    def test_no_trial_entry_points(self):
        retired = {
            "region_choice": {"sampled", "entry_states", "find_refutation", "refutation"},
            "region_plan": {"draw", "special", "random", "VECTORS"},
            "region_float_search": {"find_refutation", "special", "fusion_entries", "corner", "square", "Extremes", "exceptional"},
            "region_cycle": {"run", "stalled", "find", "witness", "SPAN", "ROWS", "scaled", "wide_product"},
            "region_memory_search": {"few", "entries", "shifted", "grant", "SAMPLES", "CLOSE", "NEAR"},
            "float_choice": {"TRIES", "SIGNS", "PICKS", "score", "distance", "profile"},
        }
        for module in ("region_facts", "region_compose", "region_rank", "region_invariants", "region_memory_facts",
                       "region_load_search", "region_free_search", "region_flow_search", "region_alias_search",
                       "region_bulk_search", "region_weave_search", "region_summary", "region_unread"):
            retired[module] = set()
        for module in ("region_float_search", "region_memory_search", "region_free_search"):
            retired[module].add("evaluate")
        for module, names in retired.items():
            path = Path(__file__).resolve().parents[1] / "integration" / (module + ".py")
            with self.subTest(module=module):
                text = path.read_text()
                self.assertFalse(forbidden(text, names))
                if module == "region_memory_search":
                    tree = ast.parse(text)
                    self.assertFalse(any(isinstance(n, ast.FunctionDef) and n.name == "kind" or
                                         isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "kind"
                                         for n in ast.walk(tree)))


def byte_effect(space, aw, addr, reg, *, big=False):
    """One byte has the same significance in either order, but every access declares its layout."""
    return dict(place=("space", space), aw=aw, addr=addr, w=8, reg=reg, size=1, align=1, big=big)


class Symbolic(unittest.TestCase):
    def test_bad_variable_order_has_a_work_limit(self):
        from region_choice import Exhausted
        from region_memory_search import World
        from region_plan import Logic

        # Select the permission of a symbolic four-bit address. A bit-first
        # order puts all sixteen permission variables before the high bits.
        def select(logic):
            logic.work_limit = 64
            address = logic.fresh(4, group=-2)[1]
            entries = [logic.fresh(1, group=-1)[1][0] for _ in range(16)]
            for bit in address:
                entries = [logic.ite(bit, one, zero)
                           for zero, one in zip(entries[::2], entries[1::2], strict=True)]
            return entries[0]

        self.assertGreater(select(World([], [], [])), 1)
        logic = Logic()
        with self.assertRaisesRegex(Exhausted, "symbolic diagram work limit"):
            select(logic)
        self.assertEqual(len(logic.cache), logic.work_limit)
        self.assertLess(len(logic.nodes), logic.limit)

    def test_memory_addresses_precede_permission_and_data(self):
        from region_memory_search import World

        world = World([], [], [])
        address = world.fresh(32, group=-2)[1]
        permission = world.fresh(1, group=-1)[1]
        data = world.fresh(8)[1]
        keys = sorted(world.support(address + permission + data))
        self.assertEqual([k.group for k in keys], [-2] * 32 + [-1] + [1] * 8)
        self.assertEqual([k.bit for k in keys[:32]], list(range(32)))

    def test_interleaved_literal_carries(self):
        from region_plan import Window

        old = [("pick", 32, 2), (32, 3, ("op", "G_ADD", 32, [("in", 2, 32), ("in", 1, 32)]))]
        window = Window(old, [], [(32, 3, 1)], lambda *args: None, lambda *args: True, 4)
        self.assertEqual(window.solve()["plans"][0]["expr"], ["lit", 32, "00000000"])

    def test_fold_needs_one_shared_nan(self):
        from region_float_search import fold_model

        # A bit operation between conversions changes the sign, preserving the payload.
        old = [(32, 0, ("lit", 32, "7fc02000")), ("cast", "f32", "f16", 16, 1, 0),
               (16, 2, ("op", "G_XOR", 16, [("in", 1, 16), ("lit", 16, "8000")])),
               ("cast", "f16", "f32", 32, 3, 2),
               (32, 4, ("op", "G_ZEXT", 32, [("in", 1, 16)]))]
        ret = ("ret", "done", [(32, 3), (32, 4)])
        new = [(32, 3, ("lit", 32, "ffc02000")), (32, 4, ("lit", 32, "00007e01"))]
        folded, _, _ = fold_model([(old, ret)], [(new, ret)])
        self.assertEqual(folded, {(16, 1): 0x7e01, (32, 3): 0xffc02000})
        new[1] = (32, 4, ("lit", 32, "00007e00"))
        self.assertIsNone(fold_model([(old, ret)], [(new, ret)]))

    def paired_fold(self, op, *operands):
        from unittest.mock import patch
        import region_float_search as search

        other = (32, 5, ("op", op, 32, [("in", r, 32) for r in operands]))
        old = [other, (32, 0, ("lit", 32, "7fc02000")), ("cast", "f32", "f16", 16, 1, 0)]
        new = [other, (16, 1, ("lit", 16, "fe01"))]
        ret = ("ret", "done", [(32, 5), (16, 1)])
        models = {}
        with patch.object(search, "fold_model", wraps=search.fold_model) as solve:
            answer = search.joint_fold([(old, ret)], [(new, ret)], {}, models)
            self.assertEqual(answer, search.joint_fold([(old.copy(), ret)], [(new.copy(), ret)], {}, models))
            solve.assert_called_once()
            folded, _, _ = answer
            self.assertEqual(folded, {(16, 1): 0xfe01})
            self.assertIsNone(search.joint_fold([(old, ret)], [], {}, models))
            self.assertEqual(solve.call_count, 2)

    def test_fold_with_opaque_operator(self):
        self.paired_fold("G_CTPOP", 2)

    def test_fold_with_paired_division(self):
        self.paired_fold("G_UDIV", 2, 3)

    def test_fold_with_large_product(self):
        self.paired_fold("G_MUL", 2, 3)

    def test_opaque_site_pairing(self):
        from region_float_search import fold_model

        ret = ("ret", "done", [(32, 1)])
        source = [("freeze", 32, 1, 0)]
        self.assertIsNotNone(fold_model([(source, ret)], [(source, ret)]))
        self.assertIsNone(fold_model([(source, ret)], [([("freeze", 32, 1, 2)], ret)]))

    def test_opaque_transfer_tracks_operands(self):
        from region_float_search import fold_model

        ret = ("ret", "done", [(32, 1)])
        left = [(32, 1, ("op", "G_CTPOP", 32, [("in", 0, 32)]))]
        right = [(32, 1, ("op", "G_CTPOP", 32, [("in", 2, 32)]))]
        self.assertIsNone(fold_model([(left, ret)], [(right, ret)]))

    def test_single_fold_without_joint_model(self):
        from types import SimpleNamespace
        from region_float_search import FloatComposer

        ret = ("ret", "done", [(16, 1), (32, 2)])
        body = [(32, 0, ("lit", 32, "3f800000")), ("cast", "f32", "f16", 16, 1, 0)]
        composer = FloatComposer.__new__(FloatComposer)
        composer.old = SimpleNamespace(blocks=[(body, ret)])
        composer.new = SimpleNamespace(blocks=[([(16, 1, ("lit", 16, "3c00")), (32, 2, ("lit", 32, "00000000"))], ret)])
        composer.models, composer.zeros, composer.live = {}, {}, {(16, 1)}
        composer.fold()
        self.assertEqual(composer.folded, {(16, 1): 0x3c00})

    def test_unknown_float_width(self):
        from region_plan import Logic, NotExecutable

        logic = Logic()
        with self.assertRaises(NotExecutable):
            logic.to_integer(32, "G_FPTOUI", logic.fresh(8))

    def test_literal_satisfies_the_whole_window(self):
        from region_plan import Window

        # The old coin must cancel the constant for every live input.
        old = [("pick", 8, 2), (8, 3, ("op", "G_XOR", 8, [("in", 1, 8), ("in", 2, 8)])),
               (8, 4, ("op", "G_XOR", 8, [("in", 3, 8), ("lit", 8, "53")]))]
        window = Window(old, [], [(8, 4, 1)], lambda *args: None, lambda *args: True, 5)
        self.assertEqual(window.solve()["plans"][0]["expr"], ["lit", 8, "53"])

    def test_limits_are_inconclusive(self):
        from types import SimpleNamespace
        from region_choice import Exhausted
        from region_cycle import Transfer
        from region_memory_search import World

        name = "$vgpr0"
        for op, reason in [("TRUTH", "TRUTH"), ("G_UBFX", "field")]:
            solver = Transfer([(name, 8)])
            args = [("in", next(iter(solver.entry))[1], 8)]
            w = 1 if op == "TRUTH" else 8
            inst = (w, 3, ("op", op, w, args if w == 1 else args * 3))
            p = SimpleNamespace(blocks=[([inst], ("ret", "done", [(w, 3)]))])
            with self.subTest(op=op), self.assertRaisesRegex(Exhausted, reason):
                solver.solve(p, p)
        inputs = [(name, 64), ("$vgpr2", 64)]
        accesses = [("access", dict(byte_effect(1, w, r, 2), kind="load"))
                    for w, r in Transfer(inputs).entry]
        p = SimpleNamespace(blocks=[(accesses, ("ret", "done", []))])
        world = World(inputs, [], [p])
        for _, bits in world.inputs.values():
            self.assertEqual(len(set(bits)), 64)
            self.assertTrue(all(bit > 1 for bit in bits))
        self.assertIsNone(world.solve(p, p))

    def test_full_multiplier_domain(self):
        from region_cycle import Transfer

        logic = Transfer([])
        regs = {(8, 0): logic.fresh(8), (8, 1): logic.fresh(8)}
        inst = (8, 2, ("op", "G_MUL", 8, [("in", 0, 8), ("in", 1, 8)]))
        (ok, bits), safe = logic.expression(inst, regs)
        self.assertEqual((ok, safe, logic.domain), (1, 1, 1))
        self.assertEqual(bits, logic.multiply(regs[8, 0][1], regs[8, 1][1]))

    def test_reciprocal_accepts_a_symbolic_numerator(self):
        from symbolic_bits import Circuit, bits
        from symbolic_float import Value, transfer

        c = Circuit()
        x = c.word(32)
        one = bits(32, 0x3f800000)
        op = ("arith", "div", "f32", 32, 2, 0, 1)

        def overflow(numerator):
            regs = {(32, 0): Value(numerator), (32, 1): Value(bits(32, 1))}
            return c.any(c.both(g, c.equal(v.word, bits(32, 0x7f800000)))
                         for g, v in transfer(c, regs, op, None) if g != -1 and type(v.word) is tuple)

        self.assertEqual(overflow(one), 1)
        self.assertIsNotNone(c.solve(c.both(c.equal(x, one), overflow(x)), 50000))

    def test_constant_store_is_undefined(self):
        from region_memory_search import World

        for big in (False, True):
            with self.subTest(big=big):
                world = World([], [], [])
                regs = {(64, 0): world.lit(64, 4), (8, 1): world.lit(8, 0)}
                effect = byte_effect(4, 64, 0, 1, big=big)
                _, safe, _ = world.access(dict(effect, kind="store"), regs, ())
                self.assertEqual(safe, 0)
                _, readable, _ = world.access(dict(effect, kind="load"), regs, ())
                self.assertIsNotNone(world.model(readable))

    def test_memory_rejects_an_unplaceable_input(self):
        from region_memory_search import Failure, World

        with self.assertRaisesRegex(Failure, "address"):
            World([("$object.global.g.digest.size4.align4.strong", 64)], [], [])

    def test_missing_extremum_operand_is_poison(self):
        from symbolic_bits import Circuit
        from symbolic_float import missing, transfer

        op = ("wide", "minnum", "f32", 32, 3, 0, 1, 1)
        self.assertEqual(list(transfer(Circuit(), {}, op, None)), [(1, missing(32))])

    def test_selectors_follow_the_dynamic_row(self):
        from types import SimpleNamespace
        from symbolic_bits import Circuit
        from symbolic_float import execute

        end = ([("pick", 1, 2)], ("ret", "done", [(1, 2)]))
        blocks = [([("pick", 1, 1)], ("brcond", 1, 1, [], 2, [])), end, end]
        c, selectors = Circuit(), []
        paths = [(g, e) for g, e in execute(c, SimpleNamespace(blocks=blocks), {}, selectors) if g != -1]
        branch, choice = selectors
        self.assertEqual({g for g, _ in paths}, {branch[0][0], -branch[0][0]})
        for _, e in paths:
            self.assertEqual(e[1][0][2].word, choice[0])

    def test_function_range_requires_both_roundings(self):
        from region_cycle import Reading, Transfer

        # The floor of 5 * 3 / 2 fits signed i4. The ceiling does not.
        for solver in (Reading([]), Transfer([])):
            args = [solver.lit(4, 5), solver.lit(4, 3), solver.lit(1, 0)]
            result, safe = solver.fixed(4, (True, False, False, 1, False), args, 1)
            self.assertEqual((result, safe), (solver.lit(4, 7), 1))
            self.assertEqual(solver.domain, int(isinstance(solver, Reading)))

    def test_fixed_point_readings(self):
        from region_cycle import Reading
        import test_fixed_point as fixed
        from test_region_choice import input_widths

        for name, (left, right, valid) in fixed.CHOICES.items():
            widths = input_widths([*left, *right])
            for edge in (False, True):
                with self.subTest(name=name, edge=edge):
                    found = Reading(widths.items()).solve(fixed.program(left, edge), fixed.program(right, edge))
                    self.assertEqual(found is None, valid)

    def test_bit_constraints_and_choice_identity(self):
        from region_plan import Terms

        terms = Terms()
        x = terms.slot(32, 1, 1)
        y = terms.slot(32, 2, 2, True)
        z = terms.slot(32, 3, 3, True)
        cancel = terms.op(32, "G_XOR", y, y)
        self.assertTrue(terms.refines(terms.lit(32, 0), cancel))
        self.assertFalse(terms.refines(cancel, terms.op(32, "G_XOR", y, z)))
        self.assertFalse(terms.refines(y, x))
        self.assertTrue(terms.refines(terms.op(32, "G_ADD", x, cancel), x))

    def test_unsupported_is_not_a_witness(self):
        from unittest.mock import patch
        from region_float_search import refute_constants
        import region_program
        from symbolic_bits import Unsupported
        from test_region_fused import CASES

        graphs, request = pair(CASES["fuse"][1:3])
        sides = region_program.programs(graphs)
        inputs = [(x["location"], region_program.width(x["type"])) for x in request["entry"]["inputs"]]
        args = sides["old"], sides["new"], inputs, region_program.admissible(request)
        with patch("symbolic_float.solve", side_effect=Unsupported("open")):
            self.assertIsNone(refute_constants(*args))
        found = refute_constants(*args)
        self.assertIsNotNone(found)
        self.assertTrue(region_program.check_refutation(graphs, *found, request)["theorem"])

    def test_freeze_mask_is_solved_jointly(self):
        from region_plan import Window

        window = Window([], [], [], None, None, 0)
        t = window.terms
        window.tracks = [(t.slot(8, k, k, True), t.slot(8, k, k)) for k in range(3)]
        a, _, b = window.tracks
        src = t.op(8, "G_XOR", a[1], b[1])
        dst = t.op(8, "G_XOR", a[0], b[0])
        mask, _, result = window.claim(src, dst)
        self.assertEqual(mask, 5)
        self.assertEqual(result, src)

    def test_no_executions_to_choose_a_plan(self):
        from unittest.mock import patch
        from region_plan import Window
        from test_region_choice import CASES, evidence

        old = [("anyext", 8, 32, 2, 1)]
        new = [(32, 2, ("op", "G_ZEXT", 32, [("in", 1, 8)]))]
        window = Window(old, new, [(32, 2, 2)], lambda *args: None, lambda *args: True, 3)
        with patch("region_choice.run_one", side_effect=AssertionError("concrete execution")):
            self.assertEqual(window.solve()["plans"][0]["expr"][1], "G_ZEXT")
            self.assertIsNotNone(evidence(*CASES["c16_joint"][:2]))


def pair(lines):
    from test_symbolic import pair as project_pair

    return project_pair([fx.module({"example": body}) for body in lines], "example")


class Kernel(unittest.TestCase):
    def test_indirect_and_phi_addresses(self):
        import region_memory_search
        from test_memory import documents
        import test_memory_forms
        import test_summary

        for suite, name in [(test_summary, "address_stale"), (test_memory_forms, "loop_indexed_pre")]:
            with self.subTest(name=name):
                graphs, request = documents(name, *suite.CASES[name][:2])
                result = region_memory_search.refute_memory(graphs, request, budget=50000)
                self.assertEqual(result["status"], "candidate", result)
                self.assertIn("MemoryProgram.", result["facts"]["theorem"])

    def test_sat_requires_the_function_range(self):
        import region_cycle
        import test_fixed_point
        from test_symbolic import BUDGET, pair as project_pair

        suite = test_fixed_point.Production
        name = "smulfix_1_back"
        graphs, request = project_pair([suite.MODULE({name: body}) for body in suite.CASES.build()[name][:2]], name)
        import region_program
        from test_worker import explicit
        from unittest.mock import patch

        def checked(graphs, inputs, ends, contract):
            with explicit(inputs):
                return region_program.check_refutation(graphs, inputs, ends, contract)

        with patch.object(region_cycle, "check_refutation", checked):
            result = region_cycle.refute_integer(graphs, request, budget=BUDGET)
        self.assertEqual(result["status"], "candidate", result)
        self.assertIn("ChoiceProgram.RefutedInRange", result["facts"]["theorem"])

    def test_repeated_control_slice(self):
        import refinement_cases
        import region_cycle
        import region_program
        from region_choice import Exhausted

        cases = refinement_cases.build()
        graphs, request = pair(cases["a07_diverges"])
        inputs, ends = region_cycle.refute(graphs, request)
        self.assertEqual(ends["new"]["kind"], "diverges")
        self.assertTrue(ends["new"]["keep"])
        self.assertTrue(region_program.check_refutation(graphs, inputs, ends, request)["theorem"])
        with self.assertRaisesRegex(Exhausted, "bound"):
            region_cycle.refute(*pair(cases["open_slow"]))

    def test_symbolic_nan_provenance(self):
        import region_float_search
        import region_program

        # Only the target can carry the signaling payload from operand three.
        constants = ["%0:_(f32) = G_FCONSTANT float f0x7FC00001", "%1:_(f32) = G_FCONSTANT float f0x3F800000",
                     "%2:_(f32) = G_FCONSTANT float f0x7F800005"]
        graphs, request = pair([[*constants, f"%3:_(f32) = G_FMA %0, %1, {last}", "$vgpr0 = COPY %3(f32)"]
                                for last in ("%1", "%2")])
        sides = region_program.programs(graphs)
        found = region_float_search.refute_constants(sides["old"], sides["new"], [])
        self.assertIsNotNone(found)
        self.assertTrue(region_program.check_refutation(graphs, *found, request)["theorem"])

    def test_shared_nan_choice(self):
        import region_float_search
        import region_program
        from test_region_fused import CASES

        graphs, request = pair(CASES["fminnum_split"][1:3])
        sides = region_program.programs(graphs)
        inputs = [(x["location"], region_program.width(x["type"])) for x in request["entry"]["inputs"]]
        found = region_float_search.refute_constants(sides["old"], sides["new"], inputs, region_program.admissible(request))
        self.assertTrue(region_program.check_refutation(graphs, *found, request)["theorem"])

    def test_open_fp_rounding_and_choices(self):
        import region_float_search
        import region_program
        import test_fastmath
        import test_region_convert

        cases = [(test_fastmath, "nsz_plus_zero_without"), (test_fastmath, "fuse_without"),
                 (test_fastmath, "reciprocal_without"), (test_fastmath, "reassociate_without"),
                 (test_fastmath, "five_thirds_f16_changed"), (test_region_convert, "round_twice_bf16"),
                 (test_region_convert, "twice_bf16"), (test_region_convert, "narrow_then_integer")]
        for suite, name in cases:
            with self.subTest(name=name):
                graphs, request = pair(suite.CASES[name][1:3])
                sides = region_program.programs(graphs)
                inputs = [(x["location"], region_program.width(x["type"])) for x in request["entry"]["inputs"]]
                given, ends = region_float_search.refute_constants(sides["old"], sides["new"], inputs, region_program.admissible(request))
                if name == "nsz_plus_zero_without":
                    self.assertEqual(given, {"$vgpr0": 0x80000000})
                self.assertTrue(region_program.check_refutation(graphs, given, ends, request)["theorem"])

    def test_overlapping_wide_accesses(self):
        import region_memory
        import region_memory_search
        from test_memory import documents
        import test_summary
        import test_widths

        for suite, name in [(test_widths, "copy_w16_p1_weak_wrong"), (test_widths, "move_w16_p1_weak_wrong"),
                            (test_summary, "region_unknown")]:
            with self.subTest(name=name):
                graphs, request = documents(name, *suite.CASES[name][:2])
                found = region_memory_search.refutation(graphs, request)
                self.assertTrue(region_memory.check_refutation(graphs, *found, request)["theorem"])

    def test_alias_and_permission_models(self):
        import region_memory
        import region_memory_search
        from test_memory import documents

        for name in ("forward_alias", "only_memory_deleted", "new_alignment", "frame_forward_wrong",
                     "choice_split", "load_twice_store"):
            with self.subTest(name=name):
                graphs, request = documents(name)
                found = region_memory_search.refutation(graphs, request)
                self.assertIsNotNone(found)
                self.assertTrue(region_memory.check_refutation(graphs, *found, request)["theorem"])
