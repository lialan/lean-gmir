"""Object identity and alignment facts in the function theorem (28A01, 28A04, 28A07, 28A08).

`Theorems` checks GMIR/Pointer.lean. The production groups run the pairs of object_cases.py through `gmir diff`
and strict replay, and compare each verdict with `run`, an interpreter of the MIR text that uses nothing of
the pipeline. `Layout` and `Import` test the trusted reader without Lean proofs.
"""
import json
import random
import re
import unittest

import object_cases
import region_fixtures as fx
import region_graph
import region_pointer
import region_program
import region_replay
import test_flags
from flag_cases import OPEN, REFUTED
from region_core.binding import BindingError
from region_core.canon import RegionError
from test_region_replay import edit, reseal

SOURCE = (fx.ROOT / "GMIR/Pointer.lean").read_text()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
WIDE = "$vgpr0_vgpr1"
# Size and alignment in bytes. The objects of one list have no common byte.
GLOBAL = {"@a": (64, 16), "@b": (8, 8), "@w": (8, 8), "@c": (32, 32)}
# Objects whose address the compiler selects. A witness can show another address if the difference does not depend on it.
LDS = {"@u": (128, 16), "@s": (8, 8)}
# `!absolute_symbol` gives the address of these objects.
FIXED = {"@u": 16, "@s": 64, "@llvm.amdgcn.module.lds": 16}


def width(ty):
    return int(ty[1:]) if ty[0] == "i" else {0: 64, 1: 64, 3: 32, 4: 64, 5: 32}[int(ty[1:])]


def frame_objects(lines):
    """The size and the alignment of each frame object, from the stack table. The index names the object."""
    rows = (re.search(r"^stack: id: (\d+), .*size: (\d+), alignment: (\d+)", x) for x in lines)
    return {"%" + m[1]: (int(m[2]), int(m[3])) for m in rows if m}


def layout(rng, frame):
    """One possible address for each object: aligned, not zero and apart from the other objects.

    The frame objects follow each other from one base, in the order of the index (PrologEpilogInserter.cpp). A
    scavenging slot of 4 bytes can be before them.
    """
    found, most = dict(FIXED), max([align for _, align in frame.values()], default=1)
    at = max(rng.randrange(256), 1) * max(most, 16) + rng.choice((0, 4))
    for name in sorted(frame, key=lambda x: int(x[1:])):
        size, align = frame[name]
        found[name] = -(-at // align) * align
        at = found[name] + size
    at = rng.randrange(1, 4096)
    for name in rng.sample(sorted(GLOBAL), len(GLOBAL)):
        size, align = GLOBAL[name]
        at = -(-at // align) * align + rng.randrange(4) * align
        found[name], at = at, at + size
    return found


def run(lines, inputs, objects):
    """The value that the function returns. None is poison. `inputs` has the registers and `objects` the addresses."""
    lines = [x for x in lines if not x.startswith("stack: ")]
    regs, at, block, came = {}, 0, "bb.0", None
    while True:
        line = lines[at]
        at += 1
        if line.endswith(":"):
            block, came = line[:-1], block
            continue
        if line.startswith("$"):
            return regs[re.search(r"%\d+", line)[0]]
        if line.startswith("G_BR"):
            if line.startswith("G_BRCOND"):
                taken = regs[re.search(r"%\d+", line)[0]]
                assert taken is not None
                if not taken:
                    continue
            at = lines.index(line.split("%")[-1] + ":")
            continue
        name, ty, text = re.fullmatch(r"(%\d+):_\((\w+)\) = (.*)", line).groups()
        size, args = 1 << width(ty), re.findall(r"%\d+", text)
        op = re.search(r"COPY|G_[A-Z_]+", text)[0]
        values = [regs[x] for x in args] if op != "G_PHI" else []
        if op == "G_PHI":
            regs[name] = regs[dict(re.findall(r"(?:, )?(%\d+)\(\w+\), %(bb\.\d+)", text) and
                                   [(b, r) for r, b in re.findall(r"(%\d+)\(\w+\), %(bb\.\d+)", text)])[came]]
        elif op == "COPY" and not args:
            regs[name] = inputs[text.split()[1]] % size
        elif op == "G_CONSTANT":
            regs[name] = int(text.split()[-1]) % size
        elif op in ("G_FRAME_INDEX", "G_GLOBAL_VALUE"):
            regs[name] = objects[re.sub(r"^%stack\.(\d+).*", r"%\1", text.split()[1])]
        elif op == "G_SELECT":
            # Poison of the other operand has no effect.
            regs[name] = None if values[0] is None else values[1] if values[0] else values[2]
        elif None in values:
            regs[name] = None
        elif op == "G_PTR_ADD":
            regs[name] = sum(values) % size
        elif op == "G_SUB":
            regs[name] = (values[0] - values[1]) % size
        elif op == "G_XOR":
            regs[name] = values[0] ^ values[1]
        elif op == "G_PTRMASK":
            regs[name] = values[0] & values[1]
        elif op == "G_ASSERT_ALIGN":
            regs[name] = None if values[0] % int(text.split()[-1]) else values[0]
        elif op == "G_ICMP":
            assert "intpred(eq)" in text or "intpred(ne)" in text
            regs[name] = int((values[0] == values[1]) == ("intpred(eq)" in text))
        elif op == "G_LSHR":
            regs[name] = values[0] >> values[1]
        elif op == "G_MERGE_VALUES":
            regs[name] = values[0] | values[1] << 32
        elif "nonnull " in text and values[0] == ((1 << 32) - 1 if f"{args[0]}:_(p3)" in " ".join(lines) else 0):
            regs[name] = None
        elif op == "G_ADDRSPACE_CAST" and ty == "p3":
            regs[name] = values[0] % size if values[0] else size - 1
        elif op == "G_ADDRSPACE_CAST" and f"{args[0]}:_(p3)" in " ".join(lines):
            regs[name] = 0 if values[0] == (1 << 32) - 1 else inputs["$src_shared_base"] >> 32 << 32 | values[0]
        else:
            assert op in ("COPY", "G_ZEXT", "G_ADDRSPACE_CAST", "G_BITCAST", "G_PTRTOINT", "G_INTTOPTR", "G_TRUNC"), op
            regs[name] = values[0] % size


class Theorems(test_flags.Comparison, unittest.TestCase):
    def test_the_theorems_use_standard_axioms(self):
        self.assertIsNone(re.search(r"\b(sorry|admit|native_decide|axiom|bv_decide)\b", SOURCE))
        names = re.findall(r"^theorem (\S+)", SOURCE, re.M)
        self.assertGreater(len(names), 25)
        output = "\n".join(self.lean("".join(f"#print axioms GMIR.Pointer.{n}\n" for n in names)))
        for name in names:
            with self.subTest(name):
                m = re.search(rf"'GMIR\.Pointer\.{re.escape(name)}' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
                              output)
                self.assertLessEqual({x.strip() for x in (m[2] or "").split(",") if x.strip()}, AXIOMS)

    def test_the_reader_writes_the_proved_forms(self):
        """Lean accepts `rfl` between the lowered instructions and the forms of Pointer.lean."""
        read = dict(loc="$vgpr0", type="i32")
        body = ["open GMIR.Pointer"]
        for k in (1, 2, 4, 12, 31):
            constant, down, up = region_pointer.assertion(str(1 << k), read, "i32")
            self.assertEqual((constant[2][0]["imm"], down, up[0], up[2]),
                             (format(k, "08x"), ("G_LSHR", ["exact"], [read, 0]), "G_SHL", [1, 0]))
            amount = ("lit", 32, format(k, "08x"))
            inner = region_program.lean_expr(("op", "G_LSHR+exact", 32, [("in", 7, 32), amount]))
            body.append(f"example (e : Env) : (Expr.shl ({inner} : Expr 32) (.lit 0x{k:08x}#32) : Expr 32).eval e = "
                        f"assertAlign {k} ((.input 7 : Expr 32).eval e) := assertAlign_shifts e (.input 7) (by decide)")
            name = f"$object.frame.a.0123456789ab.size4.align{1 << k}.strong"
            copy, mask, both = region_pointer.address(name, "i32")
            self.assertEqual((copy, both), (("COPY", [], [dict(loc=name, type="i32")]), ("G_AND", [], [0, 1])))
            body.append(f"example (x : BitVec 32) : x &&& 0x{mask[2][0]['imm']}#32 = alignDown {k} x := and_mask {k} x")
        self.lean("\n".join(body))


class Group:
    def __init__(self, pattern):
        self.pattern = pattern

    def build(self):
        return {k: v for k, v in object_cases.build().items() if re.fullmatch(self.pattern, k)}


@fx.real_library_check
class Production(test_flags.Pairs):
    # Each shard rechecks the complete library two times. Separate classes run at the same time instead.
    SHARDS = 1
    MODULE = staticmethod(object_cases.module)
    GAPS = {}

    def test_the_verdicts_agree_with_langref(self):
        rng = random.Random(28)

        def point(k, frame):
            address = rng.choice((0, 1, 4, 15, 16, 20, 4096, (1 << 64) - 1, (1 << 64) - 16, rng.getrandbits(64)))
            return {WIDE: address, "$vgpr0": address % (1 << 32), "$vgpr2": k % 2,
                    "$src_shared_base": rng.getrandbits(64)}, layout(rng, frame)

        def differs(source, target, point):
            a, b = run(source, *point), run(target, *point)
            return a is not None and a != b
        for name, (source, target, expected) in self.cases.items():
            if expected == OPEN:
                continue
            with self.subTest(name):
                frame = frame_objects(source)
                self.assertEqual(frame, frame_objects(target))
                sizes, points = {**frame, **GLOBAL, **LDS}, [point(k, frame) for k in range(300)]
                self.assertEqual(any(differs(source, target, p) for p in points), expected == REFUTED)
                if expected != REFUTED:
                    continue
                # The compiler selects the layout of the frame, so each layout must show the difference.
                self.assertTrue(not frame or all(differs(source, target, p) for p in points))
                given = self.rows[name]["function"]["inputs"]
                objects = {("%" if d[0] == "frame" else "@") + d[1]: v & -d[3]
                           for x, v in given.items() if (d := region_pointer.described(x))}
                # An aperture is no input of the witness. The difference exists for each aperture.
                self.assertNotIn("$src_shared_base", given)
                for base in (0, (1 << 64) - 1, 1 << 32, rng.getrandbits(64)):
                    state = {"$vgpr2": 0, "$src_shared_base": base, **given}
                    self.assertTrue(differs(source, target, (state, objects)), (given, base))
                # The addresses of the witness are possible.
                for x, base in objects.items():
                    size, align = sizes[x]
                    self.assertTrue(0 < base and base % align == 0, given)
                    self.assertTrue(all(y == x or v + sizes[y][0] <= base or base + size <= v
                                        for y, v in objects.items()), given)

    def test_an_open_pair_names_its_gap(self):
        self.assertEqual({k for k, v in self.cases.items() if v[2] == OPEN}, set(self.GAPS))
        for name, reason in self.GAPS.items():
            with self.subTest(name):
                self.assertIn(reason, json.dumps(self.rows[name]))


UNMATCHED = "unmatched-object"
PLACE = "can depend on the place of the objects"
# A local difference only. Each sample has the frame layout of the compiler, so no sample shows a difference.
NEAR = "REGIONS_REFUTED"


def back(*names, gap=UNMATCHED):
    """The gap of each pair in both directions."""
    return {x + end: gap for x in names for end in ("", "_back")}


@fx.real_library_check
class Frames(Production, unittest.TestCase):
    CASES = Group("frame_.*")
    # The MIR parser of LLVM rejects a frame index without its object.
    ILLEGAL = ("frame_undeclared",)
    GAPS = dict(back("frame_exchanged", "frame_exchanged_index", "frame_moved", "frame_added_before", "frame_added_after",
                     "frame_added_between"), **back("frame_distance", "frame_end", gap=NEAR),
                **back("frame_constant", gap=PLACE), frame_mask_weak=PLACE, frame_apart=NEAR, frame_declared_twice=UNMATCHED,
                frame_undeclared="unmodeled-object", frame_sgpr_spill="unmodeled-object")


@fx.real_library_check
class Printed(Production, unittest.TestCase):
    """The pairs of the reviews in the printed form of llc, a new name (P) and another index (R)."""
    CASES = type("Cases", (), dict(build=staticmethod(object_cases.llc_pairs)))
    MODULE = staticmethod(object_cases.llc_module)
    GAPS = {**back("llc_moved", "llc_local"), **back("llc_distance", gap=NEAR)}


@fx.real_library_check
class Globals(Production, unittest.TestCase):
    CASES = Group("global_.*")
    GAPS = dict(global_weak="can have one address", global_external="can have one address",
                global_mergeable="can have one address", global_alias="unmodeled-object",
                global_declared_twice=UNMATCHED, global_local_empty="unmodeled-object",
                global_local=UNMATCHED, global_local_chain=UNMATCHED, global_local_range=UNMATCHED,
                global_local_constant=PLACE, global_local_mask=PLACE,
                global_metadata=UNMATCHED, global_callee_trap="unmodeled-object", global_renamed=UNMATCHED,
                global_local_dynamic="unmodeled-object", global_unmentioned=UNMATCHED, **back("global_exchanged"),
                **back("global_distance", gap=PLACE))

    def test_forged_layouts_are_rejected(self):
        """A witness with an impossible place of the objects, or another object name, does not pass strict replay."""
        path, = self.root.glob("*/out/evidence/*-global_objects")

        def low(doc):
            for x in doc["inputs"]:
                doc["inputs"][x] = 0

        def rename(doc):
            for i in doc["instrs"]:
                for r in i["reads"]:
                    if "loc" in r:
                        r["loc"] = r["loc"].replace(".global.b.", ".global.a.")
        for file, change in (("refutation.json", low), ("graph.new.json", rename)):
            before = {p: p.read_bytes() for p in path.iterdir() if p.is_file()}
            try:
                edit(path, file, change)
                reseal(path)
                with self.subTest(change.__name__), self.assertRaises((RegionError, region_replay.proof.Rejected)):
                    region_replay.strict(path)
            finally:
                for p, data in before.items():
                    p.write_bytes(data)


@fx.real_library_check
class Alignment(Production, unittest.TestCase):
    CASES = Group("assert_.*")


@fx.real_library_check
class Casts(Production, unittest.TestCase):
    CASES = Group("legalized_.*|null_.*|bitcast_.*|private_null")
    GAPS = dict(bitcast_3_5="unmodeled-address-space-cast")


@fx.real_library_check
class Local(Production, unittest.TestCase):
    CASES = Group("local_.*|flat_.*")
    GAPS = dict.fromkeys(("local_to_flat_unchecked", "local_to_flat_nonnull_add", "local_flat_local"),
                         "a refutation cannot select an aperture")

    def test_a_counterexample_cannot_use_the_aperture(self):
        """The strict replay rejects a selected aperture, and an omitted one that decides the result."""
        adapter, end = region_replay.Adapter(), dict(kind="returns", fuel=9)
        adapter.audited = True  # The library check is not the subject.
        contract = dict(entry=dict(inputs=[dict(location=x, type="i64") for x in ("$src_shared_base", WIDE)]),
                        conclusion="behavioral_refinement")
        for name in ("flat_local_flat", "flat_local_flat_back"):
            graphs = {s: region_graph.graph_of(object_cases.module({"f": x}), "f", s).doc
                      for s, x in zip(("old", "new"), self.cases[name])}

            def check(inputs, old=end):
                return adapter.refutation_check(graphs, inputs, dict(old=old, new=end), contract)
            self.assertEqual(check({WIDE: (1 << 32) - 1})["theorem"], region_program.REFUTATION)
            for inputs, message in (({WIDE: (1 << 32) - 1, "$src_shared_base": 1 << 40}, "cannot select an aperture"),
                                    ({WIDE: 5}, "did not confirm"), ({WIDE: 0}, "did not confirm")):
                with self.subTest(name, inputs=inputs), self.assertRaisesRegex(BindingError, message):
                    check(inputs)
            with self.subTest(name), self.assertRaisesRegex(BindingError, "two functions that return"):
                check({WIDE: (1 << 32) - 1}, dict(kind="undefined", fuel=9))


PRODUCTION = (Frames, Globals, Alignment, Casts, Local, Printed)


class Import(unittest.TestCase):
    def test_each_pair_is_in_one_group(self):
        names = [n for group in PRODUCTION for n in group.CASES.build()]
        self.assertEqual(sorted(names), sorted([*object_cases.build(), *object_cases.llc_pairs()]))

    def graph(self, name, side=0):
        one, two = (object_cases.module({"f": x}) for x in object_cases.build()[name][:2])
        return region_graph.graph_of(two if side else one, "f", "old", other=lambda: one if side else two).doc

    def locations(self, doc):
        return [r["loc"] for i in doc["instrs"] for r in i["reads"] if "loc" in r]

    def test_the_input_names_state_the_declarations(self):
        for name, want in dict(frame_offsets=r"\$object\.frame\.0\.[0-9a-f]{12}\.size16\.align16\.strong",
                               global_offsets=r"\$object\.global\.a\.[0-9a-f]{12}\.size64\.align16\.strong",
                               global_weak_chain=r"\$object\.global\.w\.[0-9a-f]{12}\.size8\.align8\.weak",
                               global_mergeable=r"\$object\.global\.m\.[0-9a-f]{12}\.size8\.align8\.weak",
                               global_local_constant=r"\$object\.global\.u\.[0-9a-f]{12}\.size128\.align16\.fixed",
                               global_absolute=r"\$object\.global\.s\.[0-9a-f]{12}\.size8\.align8\.fixed").items():
            with self.subTest(name):
                found, = self.locations(self.graph(name))
                self.assertRegex(found, f"^{want}$")
        for name in ("global_metadata_same", "frame_renamed", "frame_renamed_two"):
            one, two = (self.locations(self.graph(name, k)) for k in (0, 1))
            self.assertEqual((one, len(one)), (two, 1), name)
        for name in ("frame_other_index", "frame_renamed_index"):
            self.assertNotEqual(*(self.locations(self.graph(name, k)) for k in (0, 1)), name)

    def test_an_object_without_a_partner_is_no_input(self):
        """Both graphs have the gap, and the graphs and thus the semantic keys of the pair are not equal."""
        for name in ("frame_declared_twice", "global_declared_twice", "global_metadata", "global_renamed", "frame_moved",
                     "frame_exchanged", "frame_exchanged_index", "frame_added_after", "global_exchanged"):
            with self.subTest(name):
                docs = [self.graph(name, k) for k in (0, 1)]
                for doc in docs:
                    self.assertEqual(self.locations(doc), [])
                    self.assertEqual([i["effects"]["unknowns"] for i in doc["instrs"] if i["effects"]], [[UNMATCHED]])
                self.assertNotEqual(*([i["opKey"] for i in doc["instrs"] if i["effects"]] for doc in docs))
        # A capture without its partner has no objects.
        text = object_cases.module({"f": object_cases.build()["frame_offsets"][0]})
        self.assertEqual(region_graph.graph_of(text, "f", "old").doc["instrs"][0]["effects"]["unknowns"], [UNMATCHED])

    def test_each_field_of_the_stack_table_decides(self):
        text = object_cases.llc_module({"f": object_cases.llc_pairs()["llc_index"][0]})

        def pair(change, name="f"):
            self.assertEqual(text.count(change[0]) > 0, True, change)
            sides = text, text.replace(change[0], change[1], 1)
            frames = [region_graph.pointers(a, name, b).pair[0] for a, b in (sides, sides[::-1])]
            self.assertEqual(frames[0], frames[1])
            return frames[0]
        row = "id: 1, name: b, type: default, offset: 0, size: 16, alignment: 16,\n      stack-id: default"
        self.assertTrue(pair((row, row)))
        for old, new in (("name: b", "name: c"), ("name: b", "name: ''")):
            self.assertEqual(pair((row, row.replace(old, new))), pair((row, row)), new)
        self.assertEqual(pair(("debug-info-variable: ''", "debug-info-variable: '!7'")), pair((row, row)))
        for old, new in (("name: b", "name: a"), ("id: 1", "id: 2"), ("size: 16", "size: 32"), ("alignment: 16", "alignment: 32"),
                         ("offset: 0", "offset: 16"), ("type: default", "type: spill-slot"),
                         ("stack-id: default", "stack-id: sgpr-spill")):
            with self.subTest(new):
                self.assertIsNone(pair((row, row.replace(old, new))))
        fixed = "fixedStack:\n  - { id: 0, type: default, offset: 0, size: 4, alignment: 16, stack-id: default }\n"
        for change in (("maxAlignment:    16", "maxAlignment:    32"), ("fixedStack:      []\n", fixed),
                       ("callee-saved-register: ''", "callee-saved-register: '$vgpr40'")):
            with self.subTest(change):
                self.assertIsNone(pair(change))

    @fx.real_library_check
    def test_a_replayed_refutation_needs_the_same_objects(self):
        """The strict replay renders a witness only from the inputs that both captures share."""
        adapter, end = region_replay.Adapter(), dict(kind="returns", fuel=9)
        adapter.audited = True  # The library check is not the subject.

        def graphs(name):
            old, new = (object_cases.module({"f": x}) for x in object_cases.build()[name][:2])
            return {s: region_replay.project(a, "f", s, other=lambda b=b: b)[2].doc for s, a, b in (("old", old, new), ("new", new, old))}

        def witness(found, inputs):
            rows = [dict(location=x, type=t) for x, t in inputs]
            return found, {x: 4096 * (k + 1) for k, (x, _) in enumerate(inputs)}, dict(old=end, new=end), \
                dict(entry=dict(inputs=rows), conclusion="behavioral_refinement")
        good = {}
        for name in ("frame_other_index", "frame_objects", "global_objects", "frame_last"):
            found = graphs(name)
            good[name] = [(r["loc"], r["type"]) for s in ("old", "new") for i in found[s]["instrs"] for r in i["reads"] if "loc" in r]
            with self.subTest(name):
                self.assertEqual(len(set(good[name])), 2)
                self.assertIn("Refutation.top", region_program.render_refutation(*witness(found, good[name]))[0])
        for name, like in (("frame_moved", "frame_other_index"), ("frame_exchanged_index", "frame_other_index"),
                           ("global_renamed", "global_objects"), ("global_unmentioned", "global_objects"),
                           ("frame_end", "frame_last"), ("frame_distance", "frame_last"), ("frame_mask_weak", "frame_objects")):
            with self.subTest(name), self.assertRaises((BindingError, region_program.Unsupported)):
                adapter.refutation_check(*witness(graphs(name), good[like]))

    @fx.real_library_check
    def test_the_pairs_of_the_review_have_no_verdict(self):
        """The interpreter with the addresses that llc selects, and the strict replay of a verdict on these pairs."""
        pairs = object_cases.llc_pairs()
        near, sixteen = pairs["llc_distance"][:2]
        for k in range(50):
            objects = layout(random.Random(k), frame_objects(near))
            self.assertEqual((run(near, {}, objects), run(sixteen, {}, objects)), (16, 16))
        # The legalizer visits the last instruction first: @y, then @x.
        both, single = pairs["llc_local"][:2]
        self.assertEqual((run(both, {}, {"@y": 0, "@x": 4}), run(single, {}, {"@x": 0})), (4, 0))
        adapter, end = region_replay.Adapter(), dict(kind="returns", fuel=9)
        adapter.audited = True  # The library check is not the subject.
        for name in ("llc_distance", "llc_distance_back", "llc_local", "llc_local_back"):
            old, new = (object_cases.llc_module({"f": x}) for x in pairs[name][:2])
            graphs = {s: region_replay.project(a, "f", s, other=lambda b=b: b)[2].doc for s, a, b in (("old", old, new), ("new", new, old))}
            found = sorted({r["loc"] for g in graphs.values() for i in g["instrs"] for r in i["reads"] if "loc" in r})
            self.assertEqual(len(found), 2 * name.startswith("llc_distance"))
            with self.subTest(name), self.assertRaisesRegex((BindingError, region_program.Unsupported), "place of the objects|unmodeled-effect"):
                # The witness of the review: 32 against 16.
                adapter.refutation_check(graphs, dict(zip(found, (4096, 4128))), dict(old=end, new=end), dict(
                    entry=dict(inputs=[dict(location=x, type="i32") for x in found]), conclusion="behavioral_refinement"))
            if name.startswith("llc_local"):
                # Each Lean program of a proof comes from these graphs, and they have none.
                for g in graphs.values():
                    with self.assertRaisesRegex(region_program.Unsupported, "unmodeled-effect"):
                        region_program.Program(g)

    def test_the_correspondence_ignores_debug_information(self):
        """An internal global needs one IR text of the function and equal declarations in it. Metadata does not count."""
        lines = object_cases.Side(object_cases.build()["global_objects"][1])
        lines.uses = ["@a", "@b"]
        text = object_cases.module({"f": lines})

        def shared(change, extra=""):
            self.assertIn(change[0], text)
            other = text.replace(*change, 1).replace("  attributes #0", extra + "  attributes #0", 1)
            rows, again = (region_graph.pointers(a, "f", b).pair[1] for a, b in ((text, other), (other, text)))
            self.assertEqual(rows, again)
            return {x for x in ("@a", "@b") if x in rows}
        call = "@use(ptr addrspace(1) @a)"
        self.assertEqual(shared((call, call + ", !srcloc !9"), "  !9 = !{i32 1}\n"), {"@a", "@b"})
        # `@a` is external, so its name and its declaration are sufficient.
        for change, want in (((call, "@use(ptr addrspace(1) @d)"), {"@a"}), ((call, "@use(i32 0, ptr addrspace(1) @a)"), {"@a"}),
                             (("@a = protected addrspace(1) global [16", "@a = protected addrspace(1) global [32"), set())):
            with self.subTest(change):
                self.assertEqual(shared(change), want)

    def test_a_declaration_holds_what_it_refers_to(self):
        """The number of a node, a group or a debug location is no part of the identity. The content is."""
        def digest(lines, name="@g"):
            text = f"--- |\n  target datalayout = \"{fx.LAYOUT}\"\n  target triple = \"amdgcn-amd-amdhsa\"\n" + "".join(f"  {x}\n" for x in sorted(lines)) + "...\n"
            rows, *_ = region_pointer.declarations(text)
            return rows[name]["digest"]
        plain = "@g = internal addrspace(3) global %t poison, align 8, !absolute_symbol !{}"
        base = [plain.format(0), "%t = type { %n, i32 }", "%n = type { i32 }", "!0 = !{i32 16, i32 17}"]
        want = digest(base)
        more = ["@f = internal addrspace(3) global i32 poison, align 8, !absolute_symbol !0", plain.format(1), *base[1:3],
                "!0 = !{i32 64, i32 65}", "!1 = !{i32 16, i32 17}"]
        self.assertEqual(digest(more), want)
        for k, line in ((3, "!0 = !{i32 32, i32 33}"), (2, "%n = type { i64 }"), (0, plain.format(0).replace("8,", "16,"))):
            with self.subTest(line):
                self.assertNotEqual(digest([*base[:k], line, *base[k + 1:]]), want)

    def test_local_memory_needs_a_module_entry(self):
        """AMDGPUBaseInfo.h, isModuleEntryFunctionCC."""
        for convention, known in (("amdgpu_kernel ", True), ("spir_kernel ", True), ("amdgpu_cs ", True),
                                  ("amdgpu_gfx ", True), ("", False), ("fastcc ", False), ("amdgpu_gfx_whole_wave ", False)):
            for name, want in (("u", known), ("llvm.amdgcn.module.lds", True)):
                lines = object_cases.Side([f"%0:_(p3) = G_GLOBAL_VALUE @{name}", "$vgpr0 = COPY %0(p3)",
                                           "S_ENDPGM 0, implicit $vgpr0"])
                lines.uses = ["@" + name]
                lines.convention = convention
                with self.subTest(convention=convention, name=name):
                    text = object_cases.module({"f": lines})
                    if convention == "amdgpu_gfx_whole_wave ":  # Its first argument is the original exec mask.
                        text = text.replace("@f()", "@f(i1 %x)")
                    doc = region_graph.graph_of(text, "f", "old", other=lambda text=text: text).doc
                    self.assertEqual(not doc["instrs"][0]["effects"], want)

    def test_the_legalized_casts_are_the_same_graph(self):
        """The tool reports NO_GMIR_CHANGE for these pairs, because both opcodes only keep the bits."""
        for x, y in ((0, 1), (1, 0), (0, 4), (4, 0), (1, 4), (4, 1)):
            with self.subTest(x=x, y=y):
                a, b = (region_graph.graph_of(object_cases.module({"f": lines}), "f", "old").doc
                        for lines in object_cases.legalized(x, y))
                self.assertEqual((a["instrs"], a["unknowns"]), (b["instrs"], []))

    def test_forms_without_a_model(self):
        for line, gap in (("%0:_(p5) = G_FRAME_INDEX %fixed-stack.0", "unmodeled-object"),
                          ("%0:_(p5) = G_FRAME_INDEX %stack.7.a", "unmodeled-object"),
                          ("%0:_(p1) = G_GLOBAL_VALUE @a + 4", "unmodeled-opcode"),
                          ("%0:_(p1) = G_GLOBAL_VALUE @none", "unmodeled-object"),
                          ("%0:_(p4) = G_GLOBAL_VALUE @a", "unmodeled-object"),
                          ("%0:_(p4) = G_CONSTANT_POOL %const.0", "unmodeled-opcode")):
            ty = re.search(r"\((p\d)\)", line)[1]
            place = "$vgpr0" if ty == "p5" else WIDE
            lines = object_cases.Side([line, f"{place} = COPY %0({ty})", f"S_ENDPGM 0, implicit {place}"])
            with self.subTest(line):
                text = object_cases.module({"f": lines})
                doc = region_graph.graph_of(text, "f", "old", other=lambda text=text: text).doc
                self.assertEqual(doc["instrs"][0]["effects"]["unknowns"], [gap])

    def test_an_assertion_needs_a_power_of_two(self):
        read = dict(loc="$vgpr0", type="i32")
        for imm in ("0", "3", "-4", "12"):
            with self.subTest(imm), self.assertRaises(region_pointer.Invalid):
                region_pointer.assertion(imm, read, "i32")
        self.assertIsNone(region_pointer.assertion(str(1 << 32), read, "i32"))

    def test_the_types_of_a_global(self):
        for text, want in (("i32 0", 4), ("[3 x [2 x i16]] zeroinitializer", 12), ("double 1.0", 8), ("i24 0", None), ("[0 x %t]", 0),
                           ("{ i32, i32 } zeroinitializer", None), ("[2 x ptr] zeroinitializer", None)):
            self.assertEqual(region_pointer.size_of(text)[0], want, text)


class Layout(unittest.TestCase):
    """`require_layout` decides which places of the objects a refutation can use."""

    def check(self, inputs, extra=()):
        names = [x for x in (*inputs, *extra) if x.startswith(("$object", "$src"))]
        graph = dict(instrs=[dict(reads=[dict(loc=x, type="i64")]) for x in names])
        region_pointer.require_layout(dict(old=graph, new=dict(instrs=[])), inputs)

    def test_possible_places(self):
        a, b = "$object.frame.a.0123456789ab.size16.align16.strong", "$object.frame.b.0123456789ab.size8.align4.strong"
        g, w = "$object.global.g.0123456789ab.size8.align8.strong", "$object.global.w.0123456789ab.size8.align8.weak"
        other = "$object.global.g.ba9876543210.size8.align8.strong"
        fixed = "$object.global.l.0123456789ab.size4.align4.fixed"
        # The low bits of the input are not part of the address. Two spaces have separate memories.
        for good in ({a: 4096, b: 4112}, {a: 4111}, {a: 4096, g: 4096}, {w: 64}, {a: 4096, "$vgpr0": 4200}, {"$vgpr0": 0},
                     {fixed: 64}):    # `require_each_place` decides about one object that the compiler places.
            with self.subTest(good):
                self.check(good)
        for bad, reason in (({a: 0}, "address"), ({a: 15}, "address"), ({a: (1 << 32) - 16}, "address"),
                            ({a: 65528}, None), ({a: 65536}, "address"), ({a: 4096, b: 4104}, "overlap"),
                            ({g: 64, w: 128}, "one address"), ({g: 64, other: 128}, "two declarations"),
                            ({fixed: 64, g: 128}, "can know"), ({"$src_shared_base": 1 << 32}, "aperture"), ({a: 4096, "$vgpr0": 4100}, "address of an object")):
            with self.subTest(bad):
                if reason is None:
                    self.check(bad)
                    continue
                with self.assertRaisesRegex(RegionError, reason):
                    self.check(bad)
        with self.assertRaisesRegex(RegionError, "no address"):
            self.check({a: 4096}, [b])

    def test_the_samples_are_possible_places(self):
        names = ["$object.frame.2.0123456789ab.size12.align16.strong", "$object.frame.10.0123456789ab.size8.align8.strong",
                 "$object.global.g.0123456789ab.size64.align32.strong", "$object.global.h.0123456789ab.size4.align4.strong"]
        rng, seen = random.Random(1), set()
        for _ in range(100):
            row = region_pointer.place({x: rng.getrandbits(32) for x in names})
            self.check(row)
            # One frame base, and the next object starts at the next aligned address.
            self.assertEqual((row[names[0]] % 16, row[names[1]] - row[names[0]]), (0, 16))
            seen.add(row[names[3]] % 16)
        # An alignment of 4 gives each multiple of 4, so a mask of 16 bytes has a counterexample.
        self.assertEqual(seen, {0, 4, 8, 12})

    def test_a_refutation_holds_at_each_place(self):
        """`require_each_place` on programs of one, two or four blocks. Register k is the result of row k."""
        a, b, w = 1 << 50, 2 << 50, 32
        names = {a: "$object.frame.0.0123456789ab.size16.align16.strong", b: "$object.frame.1.0123456789ab.size8.align4.strong"}
        one, two, free = ("in", a, w), ("in", b, w), ("in", 3 << 50, w)

        def lit(value):
            return "lit", w, format(value % (1 << w), "08x")

        def rows(*exprs, start=0):
            return [(1 if e[0] == "op" and e[1].startswith("G_ICMP") else w, start + k, e) for k, e in enumerate(exprs)]

        def op(key, *args):
            return "op", key, 1 if key.startswith("G_ICMP") else w, [("in", x, w) if type(x) is int else x for x in args]

        def straight(*exprs):
            return [(rows(*exprs), ("ret", "SI_RETURN", [(w, len(exprs) - 1)]))]
        base, other = op("G_AND", one, lit(-16)), op("G_AND", two, lit(-4))

        def branch(condition, left, right):
            """Return `left` or `right`. Register 9 is the condition."""
            return [(rows(base, other) + [(1, 9, condition)],
                     ("brcond", 9, 1, [(w, 8, left)], 2, [(w, 8, right)])),
                    ([], ("br", 2, [(w, 8, ("in", 8, w))])), ([], ("ret", "SI_RETURN", [(w, 8)]))]
        chain = straight(base, op("G_ADD", 0, lit(4)))
        good = dict(
            offsets=(chain, straight(base, op("G_ADD", lit(8), 0))), objects=(straight(base), straight(other)),
            last=(straight(base, op("G_ADD", 0, lit(15))), straight(other, op("G_ADD", 0, lit(7)))),
            mask=(straight(base, op("G_ADD", 0, lit(4)), op("G_AND", 1, lit(-16))), chain),
            back=(straight(base, op("G_ADD", 0, lit(20)), op("G_SUB", 1, lit(20))), straight(other)),
            same=(straight(base, op("G_ADD", 0, lit(4)), op("G_SUB", 1, 0)), straight(lit(5))),
            select=(straight(base, other, op("G_SELECT", ("in", 7 << 50, 1), 0, 1)), straight(base)),
            values=(straight(free), straight(lit(1))),
            branch=(branch(("in", 7 << 50, 1), ("in", 0, w), ("in", 1, w)), straight(base)))
        bad = dict(
            distance=(straight(base, other, op("G_SUB", 1, 0)), straight(lit(16))), end=(straight(base, op("G_ADD", 0, lit(16))), straight(other)),
            before=(straight(base), straight(other, op("G_ADD", 0, lit(-1)))), constant=(straight(base), straight(lit(16))),
            register=(straight(base), straight(free)), mask=(straight(other, op("G_AND", 0, lit(-16))), straight(other)),
            low=(straight(base, op("G_AND", 0, lit(15))), straight(lit(1))), raw=(straight(one), straight(base)),
            index=(straight(base, op("G_ADD", 0, free)), straight(base)), wrap=(straight(base, op("G_ADD+nuw", 0, lit(4))), straight(base)),
            order=(branch(op("G_ICMP:ult", 0, 1), lit(1), lit(2)), straight(lit(1))),
            compare=(straight(base, op("G_ICMP:eq", 0, lit(16)), op("G_ZEXT", ("in", 1, 1))), straight(lit(1))),
            divide=(straight(base, op("G_UDIV", lit(1), 0), lit(1)), straight(lit(2))),
            loop=([(rows(base), ("br", 1, [(w, 8, ("in", 0, w))])),
                   ([(w, 7, op("G_ADD", 8, lit(4)))], ("brcond", 6, 1, [(w, 8, ("in", 7, w))], 2, [])),
                   ([], ("ret", "SI_RETURN", [(w, 8)]))], straight(base)))
        for name, (old, new) in good.items():
            with self.subTest(name):
                region_pointer.require_each_place(old, new, names)
                region_pointer.require_each_place(new, old, names)
        for name, (old, new) in bad.items():
            for one_side, two_side in ((old, new), (new, old)):
                with self.subTest(name), self.assertRaisesRegex(RegionError, "place of the objects"):
                    region_pointer.require_each_place(one_side, two_side, names)
        # Only a global can be alone.
        alone = straight(op("G_AND", one, lit(-8)), op("G_AND", 0, lit(-16))), straight(op("G_AND", one, lit(-8)))
        region_pointer.require_each_place(*alone, {a: "$object.global.g.0123456789ab.size8.align8.strong"})
        with self.assertRaises(RegionError):
            region_pointer.require_each_place(*alone, {a: "$object.frame.0.0123456789ab.size8.align8.strong"})


if __name__ == "__main__":
    unittest.main()
