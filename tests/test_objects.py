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
GLOBAL = {"@a": (64, 16), "@b": (8, 8), "@w": (8, 8), "@c": (32, 32), "@l": (4, 4)}
# `!absolute_symbol` gives the address of these objects.
FIXED = {"@u": 16, "@llvm.amdgcn.module.lds": 16}


def width(ty):
    return int(ty[1:]) if ty[0] == "i" else {0: 64, 1: 64, 3: 32, 4: 64, 5: 32}[int(ty[1:])]


def frame_objects(lines):
    """The size and the alignment of each frame object, from the stack table. The index names the object."""
    rows = (re.search(r"^stack: id: (\d+), .*size: (\d+), alignment: (\d+)", x) for x in lines)
    return {"%" + m[1]: (int(m[2]), int(m[3])) for m in rows if m}


def layout(rng, frame):
    """One possible address for each object: aligned, not zero and apart from the other objects."""
    found = dict(FIXED)
    for objects in (frame, GLOBAL):
        at = rng.randrange(1, 4096)
        for name in rng.sample(sorted(objects), len(objects)):
            size, align = objects[name]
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
                sizes, points = {**frame, **GLOBAL}, [point(k, frame) for k in range(300)]
                self.assertEqual(any(differs(source, target, p) for p in points), expected == REFUTED)
                if expected != REFUTED:
                    continue
                given = self.rows[name]["function"]["inputs"]
                objects = {("%" if d[0] == "frame" else "@") + d[1]: v & -d[3]
                           for x, v in given.items() if (d := region_pointer.described(x))}
                self.assertTrue(differs(source, target, ({"$vgpr2": 0, **given}, objects)), given)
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


def back(*names):
    """The gap of each pair in both directions."""
    return {x + end: UNMATCHED for x in names for end in ("", "_back")}


class Frames(Production, unittest.TestCase):
    CASES = Group("frame_.*")
    GAPS = dict(back("frame_exchanged", "frame_exchanged_index", "frame_moved", "frame_added_before", "frame_added_after",
                     "frame_added_between"), frame_apart="REGIONS_REFUTED", frame_declared_twice=UNMATCHED,
                frame_undeclared="unmodeled-object", frame_sgpr_spill="unmodeled-object")


class Printed(Production, unittest.TestCase):
    """The pair of the review in the printed form of llc, a new name (P) and another index (R)."""
    CASES = type("Cases", (), dict(build=staticmethod(object_cases.llc_pairs)))
    MODULE = staticmethod(object_cases.llc_module)
    GAPS = back("llc_moved")


@fx.real_library_check
class Globals(Production, unittest.TestCase):
    CASES = Group("global_.*")
    GAPS = dict(global_weak="can have one address", global_external="can have one address",
                global_mergeable="can have one address", global_alias="unmodeled-object",
                global_declared_twice=UNMATCHED, global_local_empty="unmodeled-object",
                global_local="the compiler can know the address", global_absolute="the compiler can know the address",
                global_metadata=UNMATCHED, global_callee_trap="unmodeled-object", global_renamed=UNMATCHED,
                global_local_dynamic="unmodeled-object", global_unmentioned=UNMATCHED, **back("global_exchanged"))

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


class Alignment(Production, unittest.TestCase):
    CASES = Group("assert_.*")


class Casts(Production, unittest.TestCase):
    CASES = Group("legalized_.*|null_.*|bitcast_.*|private_null")
    GAPS = dict(bitcast_3_5="unmodeled-address-space-cast")


class Local(Production, unittest.TestCase):
    CASES = Group("local_.*|flat_.*")
    GAPS = dict.fromkeys(("local_to_flat_unchecked", "local_flat_local", "flat_local_flat"),
                         "a refutation cannot select an aperture")


PRODUCTION = (Frames, Globals, Alignment, Casts, Local, Printed)


class Import(unittest.TestCase):
    def test_each_pair_is_in_one_group(self):
        names = [n for group in PRODUCTION for n in group.CASES.build()]
        self.assertEqual(sorted(names), sorted([*object_cases.build(), *object_cases.llc_pairs()]))

    def graph(self, name, side=0):
        one, two = (object_cases.module({"f": x}) for x in object_cases.build()[name][:2])
        return region_graph.graph_of(two if side else one, "f", "old", other=one if side else two).doc

    def locations(self, doc):
        return [r["loc"] for i in doc["instrs"] for r in i["reads"] if "loc" in r]

    def test_the_input_names_state_the_declarations(self):
        for name, want in dict(frame_offsets=r"\$object\.frame\.0\.[0-9a-f]{12}\.size16\.align16\.strong",
                               global_offsets=r"\$object\.global\.a\.[0-9a-f]{12}\.size64\.align16\.strong",
                               global_weak_chain=r"\$object\.global\.w\.[0-9a-f]{12}\.size8\.align8\.weak",
                               global_mergeable=r"\$object\.global\.m\.[0-9a-f]{12}\.size8\.align8\.weak",
                               global_local=r"\$object\.global\.l\.[0-9a-f]{12}\.size4\.align4\.fixed",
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
            return {s: region_replay.project(a, "f", s, other=b)[2].doc for s, a, b in (("old", old, new), ("new", new, old))}

        def witness(found, inputs):
            rows = [dict(location=x, type=t) for x, t in inputs]
            return found, {x: 4096 * (k + 1) for k, (x, _) in enumerate(inputs)}, dict(old=end, new=end), \
                dict(entry=dict(inputs=rows), conclusion="behavioral_refinement")
        good = {}
        for name in ("frame_other_index", "frame_objects", "global_objects"):
            found = graphs(name)
            good[name] = [(r["loc"], r["type"]) for s in ("old", "new") for i in found[s]["instrs"] for r in i["reads"] if "loc" in r]
            with self.subTest(name):
                self.assertEqual(len(set(good[name])), 2)
                self.assertIn("Refutation.top", region_program.render_refutation(*witness(found, good[name]))[0])
        for name, like in (("frame_moved", "frame_other_index"), ("frame_exchanged_index", "frame_other_index"),
                           ("global_renamed", "global_objects"), ("global_unmentioned", "global_objects")):
            with self.subTest(name), self.assertRaises((BindingError, region_program.Unsupported)):
                adapter.refutation_check(*witness(graphs(name), good[like]))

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
            for name, want in (("l", known), ("llvm.amdgcn.module.lds", True)):
                lines = object_cases.Side([f"%0:_(p3) = G_GLOBAL_VALUE @{name}", "$vgpr0 = COPY %0(p3)",
                                           "S_ENDPGM 0, implicit $vgpr0"])
                lines.uses = ["@" + name]
                lines.convention = convention
                with self.subTest(convention=convention, name=name):
                    text = object_cases.module({"f": lines})
                    if convention == "amdgpu_gfx_whole_wave ":  # Its first argument is the original exec mask.
                        text = text.replace("@f()", "@f(i1 %x)")
                    doc = region_graph.graph_of(text, "f", "old", other=text).doc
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
                doc = region_graph.graph_of(text, "f", "old", other=text).doc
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
        for good in ({a: 4096, b: 4112}, {a: 4111}, {a: 4096, g: 4096}, {w: 64}, {a: 4096, "$vgpr0": 4200}, {"$vgpr0": 0}):
            with self.subTest(good):
                self.check(good)
        for bad, reason in (({a: 0}, "address"), ({a: 15}, "address"), ({a: (1 << 32) - 16}, "address"),
                            ({a: 65528}, None), ({a: 65536}, "address"), ({a: 4096, b: 4104}, "overlap"),
                            ({g: 64, w: 128}, "one address"), ({g: 64, other: 128}, "two declarations"),
                            ({fixed: 64}, "can know"), ({"$src_shared_base": 1 << 32}, "aperture"), ({a: 4096, "$vgpr0": 4100}, "address of an object")):
            with self.subTest(bad):
                if reason is None:
                    self.check(bad)
                    continue
                with self.assertRaisesRegex(RegionError, reason):
                    self.check(bad)
        with self.assertRaisesRegex(RegionError, "no address"):
            self.check({a: 4096}, [b])

    def test_the_samples_are_possible_places(self):
        names = ["$object.frame.a.0123456789ab.size16.align16.strong", "$object.frame.b.0123456789ab.size8.align4.strong",
                 "$object.global.g.0123456789ab.size64.align32.strong"]
        rng, seen = random.Random(1), set()
        for _ in range(100):
            row = region_pointer.place({x: rng.getrandbits(32) for x in names})
            self.check(row)
            seen.add(row[names[1]] % 16)
        # An alignment of 4 gives each multiple of 4, so a mask of 16 bytes has a counterexample.
        self.assertEqual(seen, {0, 4, 8, 12})


if __name__ == "__main__":
    unittest.main()
