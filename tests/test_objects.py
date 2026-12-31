"""Object identity and alignment facts in the function theorem (28A01, 28A04, 28A07, 28A08).

`Theorems` checks GMIR/Pointer.lean. The production groups run the pairs of object_cases.py through `gmir diff` and strict
replay, and compare each verdict with `run`, an interpreter of the MIR text that uses nothing of the pipeline. `Import` tests
the trusted reader without Lean proofs.
"""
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


def layout(frame):
    """One possible address for each object: aligned, not zero and apart from the other objects.

    The frame objects follow each other from one base, in the order of the index (PrologEpilogInserter.cpp). A
    scavenging slot of 4 bytes can be before them.
    """
    found, at = dict(FIXED), 0x1004
    for name in sorted(frame, key=lambda x: int(x[1:])):
        size, align = frame[name]
        found[name] = -(-at // align) * align
        at = found[name] + size
    at = 0x2000
    for name in sorted(GLOBAL):
        size, align = GLOBAL[name]
        at = -(-at // align) * align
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
        def differs(source, target, point):
            a, b = run(source, *point), run(target, *point)
            return a is not None and a != b
        for name, (source, target, expected) in self.cases.items():
            if expected == OPEN:
                continue
            with self.subTest(name):
                frame = frame_objects(source)
                self.assertEqual(frame, frame_objects(target))
                sizes = {**frame, **GLOBAL, **LDS}
                if expected != REFUTED:
                    state = {WIDE: 16, "$vgpr0": 16, "$vgpr2": 1, "$src_shared_base": 1 << 32}
                    self.assertFalse(differs(source, target, (state, layout(frame))))
                    continue
                given = self.rows[name]["function"]["inputs"]
                objects = {("%" if d[0] == "frame" else "@") + d[1]: v & -d[3]
                           for x, v in given.items() if (d := region_pointer.described(x))}
                # An aperture is no input of the witness. The difference exists for each aperture.
                self.assertNotIn("$src_shared_base", given)
                state = {"$vgpr2": 0, "$src_shared_base": 1 << 32, **given}
                self.assertTrue(differs(source, target, (state, objects)), given)
                # The addresses of the witness are possible.
                for x, base in objects.items():
                    size, align = sizes[x]
                    self.assertTrue(0 < base and base % align == 0, given)
                    self.assertTrue(all(y == x or v + sizes[y][0] <= base or base + size <= v
                                        for y, v in objects.items()), given)

    def test_an_open_pair_names_its_gap(self):
        self.assertEqual({k for k, v in self.cases.items() if v[2] == OPEN} - set(self.gaps), set(self.GAPS))
        for name in set(self.GAPS) - set(self.ILLEGAL):
            with self.subTest(name):
                self.unsupported(name, self.rows[name])


UNMATCHED = "unmatched-object"
PLACE = "can depend on the place of the objects"
# A local difference only. The frame layout of the compiler hides the difference.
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
                        conclusion="behavioral_refinement", admissible={"and": [dict(defined=0), dict(defined=1)]})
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

if __name__ == "__main__":
    unittest.main()
