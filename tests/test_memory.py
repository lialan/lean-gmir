"""Sequential memory in the function theorem (28A09 to 28A16).

The production classes run the pairs of memory_cases.py through `gmir diff` and strict replay. `Reader` tests the trusted importer.
"""
from pathlib import Path
import tempfile
import re
import types
import unittest

import memory_cases
import native_report
import region_fixtures as fx
import store_cases
import test_flags
from slots import each
from gmir_cli import gmir, replay

CASES = memory_cases.build()


def select(*ids):
    names = [n for i in ids for n in memory_cases.ID[i]]
    return {n: c for n, c in CASES.items() if any(n == x or x[-1] == "*" and n.startswith(x[:-1]) for x in names)}


def width(ty):
    return int(ty[1:]) if ty[0] == "i" else {0: 64, 1: 64, 3: 32, 4: 64, 5: 32}[int(ty[1:])]


def memory_bytes(witness):
    """The first covering row supplies permission. Unspecified bytes are zero."""
    rights = {}
    for segment, first, size, level in witness["ranges"]:
        for at in range(first, first + size):
            rights.setdefault((segment, at), level)
    cells = dict.fromkeys(rights, 0)
    cells.update({(s, a): v for s, a, v in witness["cells"]})
    return cells, rights


def chosen(table, ids):
    """The pairs of the acceptance IDs in the case module `table`."""
    names = [n for i in ids for n in table.ID[i]]
    return {n: c for n, c in table.build().items() if any(n == x or x[-1] == "*" and n.startswith(x[:-1]) for x in names)}


@fx.real_library_check
class MemoryPairs(test_flags.Pairs):
    """`IDS` selects the pairs of one class."""
    MODULE = staticmethod(store_cases.module)
    SHARDS = 1
    IDS = ()

    @staticmethod
    def compare(here, before, after):
        return test_flags.Pairs.compare(here, *fx.same_inputs(before, after))

    def reasons(self, wanted):
        """Each function has no verdict, and the answer names the reason."""
        for name in set(wanted) - set(self.ILLEGAL):
            row = self.rows[name]
            self.unsupported(name, row)

    @classmethod
    def setUpClass(cls):
        cls.CASES = types.SimpleNamespace(build=lambda: select(*cls.IDS))
        super().setUpClass()

    def witness(self, name):
        """(inputs, memory) of a counterexample. A counterexample without a memory in its state permits no access."""
        function = self.function(name)
        return function["inputs"], function.get("memory", dict(ranges=[], cells=[], probes=[]))


class TablePairs(MemoryPairs):
    """`TABLE` is a case module, and `IDS` selects the pairs of one class."""
    TABLE = None

    @classmethod
    def setUpClass(cls):
        cls.CASES = types.SimpleNamespace(build=lambda: chosen(cls.TABLE, cls.IDS))
        super(MemoryPairs, cls).setUpClass()


class Observation(MemoryPairs, unittest.TestCase):
    """28A09 to 28A12."""
    SHARDS = 6
    IDS = ("28A09", "28A10", "28A11", "28A12")

    def test_an_escape_is_the_reason(self):
        for name in ("frame_escaped_store", "frame_escaped_return"):
            self.unsupported(name, self.rows[name])
        self.unsupported("frame_uninitialized_twice", self.rows["frame_uninitialized_twice"])


class Projection(MemoryPairs, unittest.TestCase):
    """28A15: internal accesses and the external observation."""
    SHARDS = 6
    IDS = ("28A15.1", "28A15.2", "28A15.3", "28A15.4", "28A15.5")

    def test_a_new_access_is_undefined(self):
        for name in self.known("new_load", "new_store_same", "new_alignment"):
            self.assertEqual(self.rows[name]["function"]["ends"], dict(old="returns", new="undefined"), name)


class OnlyMemory(MemoryPairs, unittest.TestCase):
    """28A16: functions without a register result."""
    IDS = ("28A16.1", "28A16.2", "28A16.3", "28A16.4", "28A16.5", "28A16.6", "28A16.7")
    # Three of the nine functions have no evidence. Strict replay rejects an output that has no other function.
    SHARDS = 3

    def test_no_sure_observation_gives_a_named_gap(self):
        for name in ("only_memory_volatile", "only_memory_hidden", "nothing"):
            self.unsupported(name, self.rows[name])


class Effects(MemoryPairs, unittest.TestCase):
    """28A13 and 28A14: each space, a branch, a loop, and each effect without a model."""
    SHARDS = 6
    IDS = ("28A13", "28A14")
    # MachineVerifier needs a memory operand. The reader does not guess one.
    ILLEGAL = ("effect_no_operand", "effect_no_operand_new")
    REASON = dict(
        volatile_load="volatile-effect", atomic_load="atomic-effect", atomic_store="atomic-effect",
        atomic_rmw="unmodeled-memory-opcode", fence="unmodeled-memory-opcode", invariant="unmodeled-memory-attribute",
        nontemporal="unmodeled-memory-attribute", no_operand="missing-memory-operand",
        vector_store="unmodeled-memory-operand")

    def test_an_unknown_effect_is_named_and_not_dropped(self):
        for name in self.REASON:
            for suffix in ("", "_new"):
                if f"effect_{name}{suffix}" not in self.ILLEGAL:
                    self.unsupported(name, self.rows[f"effect_{name}{suffix}"])

    def test_a_choice_without_a_rule_is_named(self):
        for name in ("choice_undef_flag", "choice_undef_phi"):
            self.unsupported(name, self.rows[name])


@fx.real_library_check
class Forged(unittest.TestCase):
    """Strict replay refuses changed evidence of a memory claim. Each change has its own copy."""
    NAMES = ("certified", "new_alignment", "only_memory")

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        for k, side in enumerate(("before", "after")):
            (cls.root / (side + ".mir")).write_text(store_cases.module({n: CASES[n][k] for n in cls.NAMES}))
        native_report.completed(gmir("diff", cls.root / "before.mir", cls.root / "after.mir", "--forward", "--output", cls.root / "out"))
        cls.rows = native_report.functions(cls.root / "out")

    def test_the_original_evidence_is_accepted(self):
        self.assertEqual({n: r["status"] for n, r in self.rows.items()},
                         dict(certified="PROVED", new_alignment="REFUTED", only_memory="PROVED"))
        code, answer, error = replay(self.root / "out")
        self.assertEqual((code, answer and answer["status"]), (0, "ACCEPTED"), error)

    def reject(self, name, file, change):
        native_report.forged(self.root / "out", self.root / name, file, change)
        return native_report.rejected(gmir("replay", "--evidence", self.root / name, "--strict"))

    def test_a_changed_binding_or_claim_is_rejected(self):
        at = {n: r["index"] for n, r in self.rows.items()}
        for name, function, change in (("interference", "certified", lambda d: d["memory"].update(interference="none")),
                                       ("spaces", "only_memory", lambda d: d["memory"].update(spaces=[])),
                                       ("effects", "only_memory", lambda d: d["effects"][1].update(insts=[])),
                                       ("alignment", "new_alignment", lambda d: d.update(effects=d["effects"][:1] * 2))):
            with self.subTest(name):
                file = f"binding-{at[function]}.json"
                self.assertEqual(self.reject(name, file, change), ("REPLAY_FAILED", "mismatched " + file))
        self.assertEqual(self.reject("claim", self.rows["certified"]["claim"], lambda text: text + "\n"), ("LEAN_REPLAY_REJECTED", "claim rejected"))

    def test_a_changed_counterexample_is_rejected(self):
        def end(report):
            report["runs"][0]["functions"]["new_alignment"]["ends"]["new"] = "returns"
        self.assertEqual(self.reject("end", "report.json", end), ("REPLAY_FAILED", "mismatched report.json"))

    def test_a_changed_access_is_rejected(self):
        """The captured MIR has the access as text."""
        self.assertEqual(self.reject("access", "right.mir", lambda text: text.replace("addrspace 1)", "align 1, addrspace 1)", 1))[0], "CAPTURE_MISMATCH")


@fx.real_library_check
class Real(unittest.TestCase):
    """The pairs with an access in the local corpus, from the LLVM tests of the AMDGPU combiners. All of them are correct."""
    FILES = fx.ROOT / "tests/gmir/fixtures/memory"
    WANT = {
        "combine-add-nullptr": {"store_via_constant_null"},
        "combine-shifts": {"combine_ashr", "combine_ashr2", "combine_lshr", "combine_shl"},
        "postlegalizer-combiner-sextload-from-sextinreg": {
            "sext_inreg_8_sextload_s8", "sext_inreg_8_sextload_s32", "sext_inreg_16_sextload_s16", "sext_inreg_16_sextload_s32",
            "sext_inreg_8_sextload_s8_volatile", "sext_inreg_16_sextload_s16_volatile"},
        "postlegalizer-combiner-zextload-from-and": {
            "zextload_from_inreg", "zext_inreg_8_zextload_s8", "zext_inreg_8_zextload_s32", "zext_inreg_16_zextload_s16",
            "zext_inreg_16_zextload_s32", "zext_inreg_8_zextload_s8_volatile", "zext_inreg_16_zextload_s16_volatile"},
        "prelegalizer-combiner-divrem": {
            "test_sdiv_srem", "test_sdiv_srem_extra_sdiv", "test_sdiv_srem_extra_srem", "test_sdiv_srem_extra_use",
            "test_srem_sdiv", "test_udiv_urem", "test_urem_udiv",
            *(f"test_{x}_v{n}" for x in ("sdiv_srem", "srem_sdiv", "udiv_urem", "urem_udiv") for n in (2, 4))}}
    # The pointer of this LLVM test is a COPY from VGPR to SGPR. It can be different in each lane, so the tool refuses the function.
    REFUSED = {"regbankcombiner-redundant-and": {"replaceRegWith_requires_copy": "lane-varying input to scalar bank"}}

    def test_bank_rule(self):
        """The LLVM test with a wrong bank, and the same function with a pointer that has no bank."""
        pointer, right = "%0:sgpr(p1) = COPY $vgpr0_vgpr1", "%0:_(p1) = COPY $vgpr0_vgpr1"
        row = "  - { id: 0, class: sgpr,"
        for name, want in self.REFUSED.items():
            with tempfile.TemporaryDirectory() as d:
                sides = []
                for side in ("before.mir", "after.mir"):
                    text = (self.FILES / name / side).read_text()
                    self.assertEqual((text.count(pointer), text.count(row)), (1, 1))
                    sides.append(Path(d) / side)
                    sides[-1].write_text(text.replace(pointer, right).replace(row, row.replace("sgpr", "_")))
                out = Path(d) / "wrong"
                gmir("diff", self.FILES / name / "before.mir", self.FILES / name / "after.mir", "--forward", "--output", out)
                self.assertEqual({n: (r["status"], r.get("reason")) for n, r in native_report.functions(out).items()},
                                 {n: ("UNSUPPORTED", reason) for n, reason in want.items()})
                out = Path(d) / "right"
                native_report.completed(gmir("diff", *sides, "--forward", "--output", out))
                self.assertEqual({n: r["status"] for n, r in native_report.functions(out).items()}, dict.fromkeys(want, "PROVED"))
                self.assertEqual({x["name"]: x["claim"]["status"] for x in native_report.accepted(out, replay(out))}, dict.fromkeys(want, "PROVED"))

    def test_verdicts_and_strict_replay(self):
        self.assertEqual(sum(map(len, self.WANT.values())), 33)
        with tempfile.TemporaryDirectory() as d:
            def one(name):
                out = Path(d) / name
                run = gmir("diff", self.FILES / name / "before.mir", self.FILES / name / "after.mir", "--forward", "--output", out)
                native_report.completed(run)
                return native_report.functions(out), {x["name"]: x for x in native_report.accepted(out, replay(out))}
            for name, (rows, again) in zip(self.WANT, each(one, self.WANT)):
                found = {n: r for n, r in rows.items() if r["status"] != native_report.UNCHANGED and r.get("memory")}
                self.assertEqual(found.keys(), self.WANT[name], name)
                for function, row in found.items():
                    with self.subTest(function):
                        self.assertEqual((row["status"], row["scope"]), ("PROVED", "Function"))
                        self.assertEqual((again[function]["claim"]["status"], again[function]["function"]["status"]), ("PROVED", "PROVED"))
                        if function.endswith("_volatile"):
                            self.assertEqual(row["memory"], dict(model="volatile-read", spaces=[1]))
                        else:
                            self.assertEqual(row["memory"]["interference"], "no-other-agent")


def frame_pairs():
    """name: (source, target). A load of one byte reads the complete aligned block, so bytes after an object must be readable."""
    init = "store i32 %x, %s\n"
    old = memory_cases.lines(init + "%r:_(i32) = G_ZEXTLOAD %s(p5) :: (load (s8) from %stack.0.s0, align 4, addrspace 5)", framed=True)
    new = memory_cases.lines(init + "%r = 0", framed=True)

    # The frame has 16 bytes. All four bytes of the aligned block
    # are initialized and the low byte need not be zero.
    # The same narrow load from a one-byte object has no such extent.
    def short(body):
        return [line.replace("size: 16", "size: 1").replace("store (s32)", "store (s8)") for line in body]

    # A path avoiding the partial block still separates the functions.
    inside = init + "%v:_(i32) = G_ZEXTLOAD %s(p5) :: (load (s8) from %stack.0.s0, align 4, addrspace 5)"

    def branch(result):
        return short(memory_cases.lines(memory_cases.BRANCH.format(before=f"%r = {result}", inside=inside), framed=True))

    def framed(code):
        return short(memory_cases.lines(code, framed=True))

    def guarded(before, access):
        return framed(memory_cases.BRANCH.format(before=before, inside=access))

    # The unchanged load has a separating return even with the entire
    # aligned block present. The other pairs must avoid the tail.
    dynamic = "%a = %s + %y\n" + inside.replace("%s(p5)", "%a(p5)")
    both = inside + "\n" + inside.splitlines()[1].replace("%v:", "%w:").replace("align 4", "align 8")
    fp = "%fval:_(f32) = G_FCONSTANT float 1.000000e+00\n%canon:_(f32) = G_FCANONICALIZE %fval\n"
    masked = ("%u:_(i32) = G_LOAD %p(p1) :: (load (s8), addrspace 1)\n%mask = 255\n"
              "%r:_(i32) = G_AND %u, %mask")
    signed = "%r:_(i32) = G_SEXTLOAD %p(p1) :: (load (s8), addrspace 1)"
    return dict(padded=(old, new), short_frame=(short(old), short(new)), off_path=(branch(1), branch(0)),
                only_tail=(guarded("%r:_(i32) = G_ZEXT %i(i1)", inside), branch(0)),
                same_tail=(framed(inside + "\n%r = 1"), framed(inside + "\n%r = 0")),
                same_tail_copy=(framed(inside + "\n%r:_(i32) = COPY %v"), framed(inside.replace("%v:", "%r:"))),
                dynamic_tail=(guarded("%r = 1", dynamic), guarded("%r = 0", init)),
                two_alignments=(guarded("%r = 1", both), guarded("%r = 0", init)),
                float_tail=(guarded(fp + "%r = 1", inside), guarded(fp + "%r = 0", init)),
                through_tail=tuple(framed(memory_cases.BRANCH.format(before="", inside=access).replace(
                    "ret", result + "\nret")) for access, result in ((inside, masked), (init, signed))))


def widening_texts():
    """The two files of the pairs that widen a load, and of stores before a return."""
    def widened(kind, width, align, mask, bank="_"):
        start = ["liveins: $sgpr0_sgpr1", f"%0:{bank}(p4) = COPY $sgpr0_sgpr1"]
        end = ["$vgpr0 = COPY %1", "SI_RETURN implicit $vgpr0"]
        src = f"%1:{bank}(i32) = G_{kind}LOAD %0 :: (load (s{width}), align {align}, addrspace 4)"
        dst = [f"%2:{bank}(i32) = G_LOAD %0 :: (load (s32), addrspace 4)"]
        if kind == "SEXT":
            dst += [f"%1:{bank}(i32) = G_SEXT_INREG %2, 8"]
        else:
            dst += [f"%3:{bank}(i32) = G_CONSTANT i32 {mask}", f"%1:{bank}(i32) = G_AND %2, %3"]
        return start + [src] + end, start + dst + end

    def dead(fixed):
        start = ["liveins: $vgpr0, $vgpr1", "%0:_(p5) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1"]
        if fixed:
            start += ["%2:_(p5) = G_CONSTANT i32 16", "%3:_(i1) = G_ICMP intpred(eq), %0, %2",
                      "%4:_(i32) = G_ZEXT %3"]
        end = ", %0 :: (store (s32), addrspace 5)"
        return (start + ["G_STORE " + ("%4" if fixed else "%1") + end, "SI_RETURN"],
                start + ["%5:_(i32) = G_CONSTANT i32 0", "G_STORE %5" + end, "SI_RETURN"])

    pairs = dict(rbl_zext16=widened("ZEXT", 16, 4, 65535, "sgpr"), rbl_sext8=widened("SEXT", 8, 4, 0, "sgpr"),
                 wide_zext_p4=widened("ZEXT", 16, 4, 65535), wrong_mask=widened("ZEXT", 16, 4, 255),
                 too_wide=widened("ZEXT", 16, 2, 65535), dead_on_return=dead(False), dead_fixed=dead(True))
    cast = ["liveins: $vgpr0_vgpr1", "%0:_(p0) = COPY $vgpr0_vgpr1", "%1:_(p3) = G_ADDRSPACE_CAST %0"]
    tail = ["G_STORE %3, %1 :: (store (s32), addrspace 3)", "SI_RETURN"]
    pairs["flat_outside_fixed"] = (cast + ["%3:_(i32) = G_CONSTANT i32 0"] + tail,
                                   cast + ["%2:_(p0) = G_CONSTANT i64 4294967312",
                                           "%4:_(i1) = G_ICMP intpred(eq), %0, %2",
                                           "%3:_(i32) = G_ZEXT %4"] + tail)
    unused = [cast[0] + ", $vgpr2", *cast[1:], "%5:_(p3) = COPY $vgpr2"]
    pairs["unused_cast"] = tuple(unused + [f"%3:_(i32) = G_CONSTANT i32 {k}", tail[0].replace("%1", "%5"), tail[1]]
                                 for k in (0, 1))
    texts = []
    for k in (0, 1):
        text = fx.module({n: p[k] for n, p in pairs.items()}, cpu="gfx1100")
        for name in ("dead_on_return", "dead_fixed"):
            text = text.replace(f"@{name}()", f"@{name}(ptr addrspace(5) dead_on_return(4) %p, i32 %x)")
        texts.append(text)
    return texts


def last_byte_texts():
    """A store at the last address of a space, and a store whose address has a known sign."""
    def pair(space, wide=False):
        w, reg = (32, "$vgpr0") if space else (64, "$vgpr0_vgpr1")
        addr = [f"liveins: {reg}", f"%0:_(p{space}) = COPY {reg}"]
        calc = (["%1:_(i32) = G_PTRTOINT %0", "%2:_(i32) = G_CONSTANT i32 31", "%3:_(i32) = G_LSHR %1, %2"]
                if wide else [f"%1:_(p{space}) = G_CONSTANT i{w} -1", "%2:_(i1) = G_ICMP intpred(eq), %0, %1",
                              "%3:_(i32) = G_ZEXT %2"])
        suffix = f", addrspace {space}" if space else ""
        store = [f"G_STORE %3, %0 :: (store (s{32 if wide else 8}){suffix})", "SI_RETURN"]
        return addr + calc + store, addr + ["%3:_(i32) = G_CONSTANT i32 0"] + store

    pairs = {"lds_end": pair(3), "flat_end": pair(0), "scratch_high": pair(5, True)}
    return [fx.module({n: p[k] for n, p in pairs.items()}, cpu="gfx1100") for k in (0, 1)]


@fx.real_library_check
class AddressEnd(unittest.TestCase):
    def run_pairs(self, texts):
        """The rows, and the answer of strict replay for each function."""
        from float_verdicts import run_legal
        with tempfile.TemporaryDirectory() as tmp:
            rows, replayed = run_legal(Path(tmp) / "run", texts)
        return rows, {x["name"]: x for x in replayed}

    def refuted(self, row, again):
        """The inputs of the counterexample."""
        self.assertEqual((row["status"], again["claim"]["status"]), ("REFUTED", "REFUTED"), row.get("reason"))
        self.assertEqual(again["function"]["inputs"], row["function"]["inputs"])
        self.assertTrue(native_report.stated(row["function"]), row["function"]["theorem"])
        return row["function"]["inputs"]

    def test_frame_read_extent(self):
        from float_verdicts import unanswered
        pairs = frame_pairs()
        rows, again = self.run_pairs([memory_cases.module({name: pair[k] for name, pair in pairs.items()}) for k in (0, 1)])
        self.assertEqual(rows.keys(), pairs.keys())
        unanswered(self, rows["short_frame"], again["short_frame"])
        with self.subTest("same_tail_copy"):
            self.assertEqual(rows["same_tail_copy"]["status"], "PROVED", rows["same_tail_copy"].get("reason"))
        for name in pairs.keys() - {"short_frame", "same_tail_copy"}:
            with self.subTest(name):
                inputs = self.refuted(rows[name], again[name])
                if name in ("dynamic_tail", "two_alignments", "float_tail", "through_tail", "off_path"):
                    self.assertEqual(inputs["$vgpr6"], 0)
                elif name == "only_tail":
                    self.assertNotEqual(inputs["$vgpr6"], 0)
                elif name == "padded":
                    self.assertNotEqual(inputs["$vgpr4"] & 255, 0)

    def test_load_widening_and_return(self):
        from float_verdicts import unanswered
        rows, again = self.run_pairs(widening_texts())
        for name in rows:
            with self.subTest(name):
                if name in ("wrong_mask", "too_wide", "unused_cast"):
                    self.refuted(rows[name], again[name])
                else:
                    unanswered(self, rows[name], again[name])

    def test_last_byte(self):
        from float_verdicts import unanswered
        rows, again = self.run_pairs(last_byte_texts())
        for name in ("flat_end", "lds_end"):
            unanswered(self, rows[name], again[name])
        p = self.refuted(rows["scratch_high"], again["scratch_high"])["$vgpr0"]
        self.assertTrue(2 ** 31 <= p and p % 4 == 0 and p + 4 < 2 ** 32)


class Reader(unittest.TestCase):
    """The importer. No Lean."""

    def test_each_pair_belongs_to_an_acceptance_id(self):
        self.assertEqual(set(select(*memory_cases.ID)), set(CASES))


class Theorems(test_flags.Comparison, unittest.TestCase):
    FILES = ("MemoryEffect", "MemoryModel", "MemoryProgram", "MemoryProjection", "MemorySim", "MemoryRefute")

    def test_the_theorems_use_standard_axioms(self):
        names = []
        for f in self.FILES:
            text = (fx.ROOT / f"GMIR/{f}.lean").read_text()
            self.assertIsNone(re.search(r"\b(sorry|admit|native_decide|axiom|bv_decide)\b", text))
            space = ""
            for kind, name in re.findall(r"^(namespace|theorem|end) (\S+)", text, re.M):
                # `GMIR` is open in the text of this test.
                space = {"namespace": "" if name == "GMIR" else name + ".", "end": ""}.get(kind, space)
                names += [space + name] * (kind == "theorem")
        self.assertGreater(len(names), 80)
        body = ("open Lean in\nrun_cmd do\n  for n in [" + ", ".join("``" + n for n in names) + "] do\n"
                "    for ax in ← collectAxioms n do\n      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do\n"
                "        throwError \"{n} uses {ax}\"\n  logInfo \"done\"")
        self.assertIn("done", "\n".join(self.lean(body)))


if __name__ == "__main__":
    unittest.main()
