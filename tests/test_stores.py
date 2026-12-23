"""Stores, overlaps, alias facts and facts of several blocks in the function theorem (28C01 to 28C09).

The production classes run the pairs of store_cases.py through `gmir diff` and strict replay. Each verdict is compared with
`run`, an interpreter of the MIR text from LangRef and GenericOpcode.md that uses nothing of the pipeline. `Reader` and
`Kernel` test the trusted importer and the Lean text: a search that believes a wrong alias fact gets no proof.
"""
import json
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import flag_cases
import memory_cases
import region_alias_search
import region_fixtures as fx
import region_memory
import region_memory_search
import region_program
import region_replay
import store_cases
import test_memory
import test_memory_registry
from region_core.canon import RegionError
from slots import each
from test_memory import State, allowed, replay, width
from test_region_replay import edit
from test_regions import gmir

CASES = store_cases.build()
PLACES = (0x1000, 0x1001, 0x1002, 0x1003, 0x1004, 0x1008, 0x1010, 0x2000)
NUMBERS = (0, 1, 2, 3, 4, 5, 7, 0xff, 0x80, 0xffffffff)


def select(*ids):
    names = [n for i in ids for n in store_cases.ID[i]]
    return {n: c for n, c in CASES.items() if any(n == x or x[-1] == "*" and n.startswith(x[:-1]) for x in names)}


def signed(x, bits):
    return x - (1 << bits) if x >> bits - 1 else x


def number(ty):
    """The width of a printed register type."""
    return width(ty)


STORE = re.compile(r"(?:(%\d+):_\(p\d\) = )?G_(INDEXED_)?STORE (%\d+)\(\w+\), (%\d+)(?:\(p\d\))?(?:, (%\d+)\(i64\), ([01]))? :: "
                   r"\(store \(s(\d+)\)(?:, align (\d+))?(?:, addrspace (\d))?\)")
LOAD = re.compile(r"(%\d+):_\((\w+)\) = G_LOAD (%\d+)\(p\d\) :: \(load \(s(\d+)\)(?:, align (\d+))?(?:, addrspace (\d))?\)")


VSTORE = re.compile(r"G_STORE (%\d+)\(<\d+ x i\d+>\), (%\d+)\(p\d\) :: \(store \(<(\d+) x s(\d+)>\)"
                    r"(?:, align (\d+))?(?:, addrspace (\d))?\)")
VLOAD = re.compile(r"(%\d+):_\(<\d+ x i\d+>\) = G_LOAD (%\d+)\(p\d\) :: \(load \(<(\d+) x s(\d+)>\)"
                   r"(?:, align (\d+))?(?:, addrspace (\d))?\)")


def lanes(line, regs, state):
    """One instruction with a vector operand, on lists of lanes. "undefined", or None if this is another instruction."""
    if m := VSTORE.fullmatch(line) or VLOAD.fullmatch(line):
        store = line.startswith("G_STORE")
        count, size = int(m[3]), int(m[4]) // 8
        # One access: the alignment and the permission are those of the complete vector.
        keys = state.access(int(m[6] or 0), regs[m[2]], count * size, int(m[5] or count * size), 2 if store else 1)
        if keys is None:
            return "undefined"
        rows = [keys[k * size:(k + 1) * size] for k in range(count)]
        if store:
            for row, value in zip(rows, regs[m[1]]):
                state.cells.update({k: None if value is None else value >> 8 * n & 255 for n, k in enumerate(row)})
        else:
            found = [[state.cells.get(k) for k in row] for row in rows]
            regs[m[1]] = [None if None in x else sum(b << 8 * k for k, b in enumerate(x)) for x in found]
        return "done"
    if m := re.fullmatch(r"(%\d+):_\([^=]*\) = (G_BUILD_VECTOR|G_SHUFFLE_VECTOR|G_EXTRACT_VECTOR_ELT) (.*)", line):
        args = [regs[x] for x in re.findall(r"%\d+", m[3])]
        if m[2] == "G_BUILD_VECTOR":
            regs[m[1]] = args
        elif m[2] == "G_SHUFFLE_VECTOR":
            mask = re.search(r"shufflemask\((.*)\)", m[3])[1].split(", ")
            regs[m[1]] = [None if x == "undef" else (args[0] + args[1])[int(x)] for x in mask]
        else:
            regs[m[1]] = args[0][args[1]] if args[1] is not None and args[1] < len(args[0]) else None
        return "done"
    return None


def run(lines, state):
    """(result register or None, bytes outside the frame), or "undefined"."""
    lines = [x for x in lines if not x.startswith("stack: ")]
    regs, at, block, came = {}, 1, "bb.0", None
    while True:
        line = lines[at]
        at += 1
        if line.endswith(":"):
            came, block = block, line[:-1]
        elif line.startswith("S_ENDPGM"):
            kept = {k: v for k, v in state.cells.items() if not (k[0] == 5 and 0x8000 <= k[1] < 0x9000)}
            return next((regs[x] for x in re.findall(r"\$\w+", line)), None), kept
        elif line.startswith("$"):
            regs[line.split()[0]] = regs[re.search(r"%\d+", line)[0]]
        elif line.startswith("G_BR"):
            if line.startswith("G_BRCOND"):
                taken = regs[re.search(r"%\d+", line)[0]]
                if taken is None:
                    return "undefined"
                if not taken:
                    continue
            came, block = block, line.split("%")[-1]
            at = lines.index(block + ":") + 1
        elif done := lanes(line, regs, state):
            if done == "undefined":
                return done
        elif m := STORE.fullmatch(line):
            value, base, size = regs[m[3]], regs[m[4]], int(m[7]) // 8
            place = base
            if m[2]:
                # The new address is base + offset. The mode 1 uses it as the address of the access, and the mode 0 does not.
                new = None if None in (base, regs[m[5]]) else (base + regs[m[5]]) % (1 << 64)
                place = new if m[6] == "1" else base
            keys = state.access(int(m[9] or 0), place, size, int(m[8] or size), 2)
            if keys is None:
                return "undefined"
            state.cells.update({k: None if value is None else value >> 8 * n & 255 for n, k in enumerate(keys)})
            if m[2]:
                regs[m[1]] = new
        elif m := LOAD.fullmatch(line):
            size = int(m[4]) // 8
            assert number(m[2]) == 8 * size
            keys = state.access(int(m[6] or 0), regs[m[3]], size, int(m[5] or size), 1)
            if keys is None:
                return "undefined"
            found = [state.cells.get(k) for k in keys]
            regs[m[1]] = None if None in found else sum(b << 8 * k for k, b in enumerate(found))
        else:
            name, ty, text = re.fullmatch(r"(%\d+):_\((\w+)\) = (.*)", line).groups()
            w, args = number(ty), re.findall(r"%\d+", text)
            op = re.search(r"COPY|G_[A-Z_]+", text)[0]
            if op == "G_PHI":
                regs[name] = regs[{b: r for r, b in re.findall(r"(%\d+)\(\w+\), %(bb\.\d+)", text)}[came]]
                continue
            if op == "COPY" and not args:
                regs[name] = state.inputs[text.split()[1]] % (1 << w)
                continue
            if op == "G_CONSTANT":
                regs[name] = int(text.split()[-1]) % (1 << w)
                continue
            if op == "G_FRAME_INDEX":
                regs[name] = test_memory.FRAME[int(re.search(r"%stack\.(\d+)", text)[1])][0]
                continue
            if op == "G_IMPLICIT_DEF":
                regs[name] = 0      # One possible value. In the pairs with a verdict nothing uses it.
                continue
            values = [regs[x] for x in args]
            if None in values:
                regs[name] = None
                continue
            a, b = (*values, None)[:2]
            narrow = int(re.search(r"\(i(\d+)\)", text)[1]) if op == "G_SEXT" else None
            if op in ("G_SHL", "G_LSHR") and b >= w:
                regs[name] = None
                continue
            kind = re.search(r"intpred\((\w+)\)", text)
            regs[name] = {
                "COPY": lambda: a, "G_FREEZE": lambda: a, "G_ZEXT": lambda: a, "G_TRUNC": lambda: a, "G_SEXT": lambda: signed(a, narrow),
                "G_AND": lambda: a & b, "G_OR": lambda: a | b, "G_ADD": lambda: a + b, "G_PTR_ADD": lambda: a + b,
                "G_SUB": lambda: a - b, "G_SHL": lambda: a << b, "G_LSHR": lambda: a >> b,
                "G_ICMP": lambda: int({"ne": a != b, "eq": a == b, "ult": a < b}[kind[1]])}[op]() % (1 << w)


class StorePairs(test_memory.MemoryPairs):
    """`IDS` selects the pairs of one class."""
    MODULE = staticmethod(store_cases.module)

    @classmethod
    def setUpClass(cls):
        with patch.object(test_memory, "select", select):
            super().setUpClass()

    def test_the_verdicts_agree_with_langref(self):
        rng = random.Random(28)
        for name, (source, target, expected) in self.cases.items():
            if expected == flag_cases.PROVED:
                with self.subTest(name):
                    defined = 0
                    for k in range(600):
                        inputs = {place: rng.choice(PLACES) if ty[0] == "p" else rng.choice((*NUMBERS, rng.getrandbits(32)))
                                  for ty, place in memory_cases.INPUTS.values()}
                        cells = {(s, a): rng.randrange(256) for s in (0, 3, 5)
                                 for a in (*range(0x0ff0, 0x1050), *range(0x2000, 0x2040))}
                        rights = dict.fromkeys(cells, 2)
                        if k % 2:
                            # Only the bytes that the source uses.
                            probe = State(inputs, cells, rights)
                            run(source, probe)
                            rights = {}
                            for key, need in probe.touched:
                                rights[key] = max(rights.get(key, 0), need)
                        old = run(source, State(inputs, cells, rights))
                        self.assertTrue(allowed(old, run(target, State(inputs, cells, rights))), inputs)
                        defined += old != "undefined"
                    self.assertGreater(defined, 20)
            elif expected == flag_cases.REFUTED:
                with self.subTest(name):
                    # The entry state of the kernel theorem is a counterexample here too.
                    doc = json.loads((self.evidence(name) / "refutation.json").read_bytes())
                    given = {**dict.fromkeys((p for _, p in memory_cases.INPUTS.values()), 0), **doc["inputs"]}
                    witness = doc["memory"]
                    cells = {(s, a): 0 for s, first, size, _ in witness["rows"] for a in range(first, first + size)}
                    cells |= {(s, a): v for s, a, v in witness["cells"]}
                    rights = {}
                    for s, first, size, level in witness["rows"]:
                        for a in range(first, first + size):
                            rights.setdefault((s, a), level)
                    old = run(source, State(given, cells, rights))
                    self.assertNotEqual(old, "undefined")
                    self.assertFalse(allowed(old, run(target, State(given, cells, rights))), given)

    def witness(self, name):
        """(inputs, memory) of a counterexample."""
        doc = json.loads((self.evidence(name) / "refutation.json").read_bytes())
        return doc["inputs"], doc["memory"]

    def rejected(self, name, file, change, reason):
        """Strict replay refuses the changed evidence, although each digest is correct again. The change is in a copy."""
        source = self.evidence(name)
        with tempfile.TemporaryDirectory(dir=self.root) as tmp:
            # The complete output, because the snapshots of the input are beside the evidence.
            out = Path(tmp) / "out"
            shutil.copytree(source.parents[1], out)
            path = out / "evidence" / source.name
            edit(path, file, change)
            test_memory.Forged.seal(path)
            with self.subTest((name, file, reason)):
                with self.assertRaises((RegionError, region_replay.proof.Rejected)) as found:
                    region_replay.strict(path)
                self.assertIn(reason, str(found.exception))

    def rules(self, name):
        doc = json.loads((self.evidence(name) / "memory.json").read_bytes())
        return {s["rule"] for b in doc["blocks"] for s in b["steps"]}


def aparts(d):
    return [a for m in d["memories"] for a in m["aparts"]]


@fx.real_library_check
class Overlap(StorePairs, unittest.TestCase):
    """28C01: a byte inside a word."""
    IDS = ("28C01",)

    def test_a_changed_part_is_rejected(self):
        self.assertIn("learn", self.rules("overlay"))

        def keep(d):
            # As if the store of the byte had not changed the word.
            for m in d["memories"]:
                for p in m["parts"]:
                    p["keep"] = list(range(p["span"]["size"]))
        self.rejected("overlay", "memory.json", keep, "Lean rejected")

        def drop(d):
            for m in d["memories"]:
                m["parts"] = []
        self.rejected("overlay", "memory.json", drop, "Lean rejected")


@fx.real_library_check
class Narrow(StorePairs, unittest.TestCase):
    """28C02: a store of fewer bits than the register has."""
    IDS = ("28C02",)

    def test_only_the_memory_type_is_written(self):
        """The wider store also changes the next bytes. For `narrow_wide` they are the only difference."""
        inputs, memory = self.witness("narrow_wide")
        base = inputs["$vgpr0_vgpr1"]
        self.assertTrue({a - base for _, a in memory["probes"]} <= {1, 2, 3}, memory)
        for name, sizes in (("narrow_wide", [1, 4]), ("narrow_size", [2, 1])):
            found = []
            for side in ("old", "new"):
                graph = json.loads((self.evidence(name) / f"graph.{side}.json").read_bytes())
                found += [e["size"] for e in region_memory.effects(graph).values()]
            self.assertEqual(found, sizes, name)

    def test_a_changed_memory_type_is_rejected(self):
        def wide(d):
            row = next(x for x in d["instrs"] if region_memory.is_access(x))
            row["opKey"] = row["opKey"].replace("(store (s8)", "(store (s16)")
        self.rejected("narrow_any", "graph.old.json", wide, "graph.")
        self.rejected("narrow_any", "graph.old.json", test_memory.no_effect, "graph.")


@fx.real_library_check
class Indexed(StorePairs, unittest.TestCase):
    """28C03: a store with an address update."""
    IDS = ("28C03",)

    def test_a_dead_update_keeps_the_store(self):
        """No register differs in these two counterexamples. The bytes at the address do."""
        for name in ("index_dead_deleted", "index_dead_deleted_register", "index_mode_dead"):
            self.assertTrue(self.witness(name)[1]["probes"], name)

    def test_a_changed_mode_is_rejected(self):
        def mode(d):
            row = next(x for x in d["instrs"] if region_memory.is_access(x))
            row["opKey"] = row["opKey"].replace("G_INDEXED_STORE 0", "G_INDEXED_STORE 1")
        self.rejected("index_post", "graph.old.json", mode, "graph.")
        self.rejected("index_post", "graph.old.json", test_memory.no_effect, "graph.")


@fx.real_library_check
class Vectors(StorePairs, unittest.TestCase):
    """28C04: a vector access is one access to its complete range, and each lane has its own bytes."""
    IDS = ("28C04",)
    GAPS = dict(vector_undefined="ambiguous-undefined-value", vector_pointers="unmodeled-memory-operand",
                vector_volatile="volatile-effect")

    def test_each_gap_has_a_name(self):
        for name, reason in self.GAPS.items():
            row = self.all[1][name]
            self.assertEqual(row["status"], "UNSUPPORTED", row)
            self.assertIn(reason, json.dumps(row), name)

    def test_the_range_of_the_access_is_checked(self):
        """The new side with a small alignment has the load of the complete range, and the kernel needs a partner for it."""
        doc = json.loads((self.evidence("vector_aligned_back") / "memory.json").read_bytes())
        steps = [s["rule"] for b in doc["blocks"] for s in b["steps"]]
        self.assertEqual((steps.count("store"), steps.count("load")), (2, 1))

    def test_a_poison_lane_is_the_difference(self):
        inputs, memory = self.witness("vector_poison_back")
        base = inputs["$vgpr0_vgpr1"]
        self.assertTrue(memory["probes"] and {a - base for _, a in memory["probes"]} <= {4, 5, 6, 7}, memory)

    def test_only_a_poison_lane_can_stay_away(self):
        """The rule `fade` names the old register whose bytes are in memory. It is not enough that a store is there."""
        self.assertIn("fade", self.rules("vector_poison_deleted"))

        def other(d):
            # As if the lane with a value was the poison lane.
            step = next(s for b in d["blocks"] for s in b["steps"] if s["rule"] == "fade")
            held = next(h for m in d["memories"] for h in m["held"] if h["exact"] and h["span"] != step["span"])
            step["span"], step["same"] = held["span"], [[held["w"], held["v"]]]
        self.rejected("vector_poison_deleted", "memory.json", other, "Lean rejected")

    def test_only_an_unused_choice_can_go(self):
        self.assertIn("forgetChoice", self.rules("vector_choice_dead"))

        def another(d):
            next(s for b in d["blocks"] for s in b["steps"] if s["rule"] == "forgetChoice")["rule"] = "oldOnly"
        self.rejected("vector_choice_dead", "memory.json", another, "Lean rejected")

        graphs, made = test_memory.documents("vector_choice_dead", *CASES["vector_choice_dead"][:2])
        undefined = next(i[1:3] for i in region_memory.programs(graphs, made)[0]["old"].blocks[0][0] if i[0] == "pick")

        def kept(d):
            # As if a new register had the value of the choice.
            step = next(s for b in d["blocks"] for s in b["steps"] if s["rule"] == "forgetChoice")
            rows = d["relations"][step["to"]]
            rows.append([*undefined, rows[0][2]])
        self.rejected("vector_choice_dead", "memory.json", kept, "Lean rejected")

    def test_a_changed_shape_is_rejected(self):
        def swap(d):
            row = next(x for x in d["instrs"] if region_memory.is_access(x))
            row["reads"][0], row["reads"][1] = row["reads"][1], row["reads"][0]
        self.rejected("vector_scalars", "graph.old.json", swap, "graph.")

        def shape(d):
            row = next(x for x in d["instrs"] if region_memory.is_access(x))
            row["opKey"] = row["opKey"].replace("(<2 x s32>)", "(<4 x s16>)")
        self.rejected("vector_scalars", "graph.old.json", shape, "graph.")
        self.rejected("vector_scalars", "graph.old.json", test_memory.no_effect, "graph.")


@fx.real_library_check
class Real(unittest.TestCase):
    """A real output of the AMDGPU prelegalizer combiner: one lane of a vector load becomes a load of this lane."""
    FILES = fx.ROOT / "tests/gmir/fixtures/memory/combine-extract-vector-load"
    CONSTANT = {"test_ptradd_crash__offset_smaller", "test_ptradd_crash__offset_wider"}     # The address is the constant 0.
    PROVED = {*CONSTANT, "extracting_vec_elt_with_const_idx_preserves_load_mmo_pointer"}

    def test_the_workload_and_its_mutants(self):
        texts = [(self.FILES / (n + ".mir")).read_text() for n in ("before", "after")]

        def at(k, address):
            """The snapshot with another constant address in the two functions."""
            old = "%0:_(p1) = G_CONSTANT i64 0\n" if k == 0 else "%7:_(p1) = G_CONSTANT i64 12\n"
            self.assertEqual(texts[k].count(old), 2)
            return texts[k].replace(old, old.split("i64")[0] + f"i64 {address}\n")
        with tempfile.TemporaryDirectory() as tmp:
            def one(case):
                name, *sides = case
                folder = Path(tmp) / name
                folder.mkdir()
                for which, text in zip(("before", "after"), sides, strict=True):
                    (folder / (which + ".mir")).write_text(text)
                run = gmir("diff", folder / "before.mir", folder / "after.mir", "--forward", "--output", folder / "out")
                self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
                rows = json.loads((folder / "out/report.json").read_text())["functions"]
                code, answer, error = replay(folder / "out")
                self.assertEqual(code, 0, error)
                again = {x["evidence"].split("/")[-1].split("-", 1)[1]: x["claim"]["status"] for x in answer["manifests"]}
                self.assertEqual({n: rows[n]["status"] for n in self.PROVED}, {n: again[n] for n in self.PROVED})
                return {n: rows[n]["status"] for n in self.PROVED if rows[n]["scope"] == "Function"}
            real, null, moved, wrong = each(one, (
                ("real", *texts), ("null", texts[0], at(1, 8)), ("moved", at(0, 4096), at(1, 4108)), ("wrong", at(0, 4096), at(1, 4104))))
        self.assertEqual(real, dict.fromkeys(self.PROVED, "PROVED"))
        # The lane 2 for the lane 3. No object is at address 0, so there this is no counterexample, and no rule proves it.
        self.assertEqual(null.keys() & self.CONSTANT, set())
        self.assertEqual({moved[n] for n in self.CONSTANT}, {"PROVED"})
        self.assertEqual({wrong[n] for n in self.CONSTANT}, {"REFUTED"})


    def test_dead_undefined_lanes_and_wrong_lanes(self):
        """The combiner removes a shuffle and its undefined operand. Each wrong output has another lane.

        No other instruction uses the lanes of the undefined operand. So a refutation removes this choice
        (GMIR/MemoryUnread.lean) and does not enumerate its values."""
        files = fx.ROOT / "tests/gmir/fixtures/memory/prelegalizer-combiner-shuffle"
        before, after = ((files / (n + ".mir")).read_text() for n in ("before", "after"))
        wrong = after
        changes = {"shuffle_vector_to_extract": ("%10(s16), %11(s16), %12(s16)\n", "%11(s16), %10(s16), %12(s16)\n"),
                   "shuffle_vector_to_extract2": ("G_BUILD_VECTOR %8(s16), %9(s16)\n", "G_BUILD_VECTOR %9(s16), %8(s16)\n"),
                   "shuffle_vector_to_extract_odd_elements": ("G_BUILD_VECTOR %5(s16), %6(s16), %7(s16)\n", "G_BUILD_VECTOR %5(s16), %7(s16), %6(s16)\n"),
                   "shuffle_vector_to_copy": ("%7:_(s32) = G_CONSTANT i32 8\n", "%7:_(s32) = G_CONSTANT i32 10\n")}
        for good, bad in changes.values():
            self.assertEqual(wrong.count(good), 1, good)
            wrong = wrong.replace(good, bad)
        with tempfile.TemporaryDirectory() as tmp:
            def one(case):
                name, text = case
                folder = Path(tmp) / name
                folder.mkdir()
                (folder / "after.mir").write_text(text)
                run = gmir("diff", files / "before.mir", folder / "after.mir", "--forward", "--output", folder / "out")
                self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
                rows = json.loads((folder / "out/report.json").read_text())["functions"]
                code, answer, error = replay(folder / "out")
                self.assertEqual(code, 0, error)
                again = {x["evidence"].split("/")[-1].split("-", 1)[1]: x["claim"]["status"] for x in answer["manifests"]}
                return {n: (rows[n]["status"], rows[n]["scope"], again[n]) for n in changes}
            right, other = each(one, (("right", after), ("wrong", wrong)))
        self.assertIn("IMPLICIT_DEF", before)
        self.assertEqual(right, dict.fromkeys(changes, ("PROVED", "Function", "PROVED")))
        self.assertEqual(other, dict.fromkeys(changes, ("REFUTED", "Function", "REFUTED")))


@fx.real_library_check
class Widths(StorePairs, unittest.TestCase):
    """28C05: adjacent ranges, one common byte, and equal starts with different sizes."""
    IDS = ("28C05",)


@fx.real_library_check
class Order(StorePairs, unittest.TestCase):
    """28C06 and 28C07: a store between a store and a load."""
    IDS = ("28C06", "28C07")

    def test_the_counterexamples_have_overlaps(self):
        inputs, _ = self.witness("order_free")
        self.assertEqual(inputs["$vgpr0_vgpr1"], inputs["$vgpr2_vgpr3"])
        for name in ("distinct_weak", "distinct_half"):
            inputs, _ = self.witness(name)
            gap = abs(inputs["$vgpr0_vgpr1"] - inputs["$vgpr2_vgpr3"])
            self.assertIn(gap, (1, 2, 3), name)

    def test_the_alignment_is_a_part_of_the_evidence(self):
        doc = json.loads((self.evidence("distinct_aligned") / "memory.json").read_bytes())
        self.assertEqual({(a["la"], a["da"]) for a in aparts(doc)}, {(4, 4)})

        def weak(d):
            for a in aparts(d):
                a["la"] = a["da"] = 1
        self.rejected("distinct_aligned", "memory.json", weak, "Lean rejected")

        def drop(d):
            for m in d["memories"]:
                m["aparts"] = []
        self.rejected("distinct_aligned", "memory.json", drop, "Lean rejected")


@fx.real_library_check
class Ranges(StorePairs, unittest.TestCase):
    """28C08: a constant and a symbolic offset."""
    IDS = ("28C08",)

    def test_the_range_is_a_part_of_the_evidence(self):
        def forget(d):
            for m in d["memories"]:
                m["bits"] = []
        self.rejected("range_bound", "memory.json", forget, "Lean rejected")


@fx.real_library_check
class Paths(StorePairs, unittest.TestCase):
    """28C09: a fact of one block in another block."""
    IDS = ("28C09",)

    def test_the_facts_at_the_entry_of_a_block(self):
        doc = json.loads((self.evidence("path_store_apart") / "memory.json").read_bytes())
        self.assertTrue(doc["memories"][doc["entry"][2]]["held"])
        self.assertFalse(doc["memories"][doc["entry"][0]]["held"])

        def start(d):
            # The function can not start with a fact.
            d["entry"][0] = d["entry"][2]
        self.rejected("path_store_apart", "memory.json", start, "Lean rejected")

        def stale(d):
            # As if the block 1 had not changed the fact.
            for m in d["memories"]:
                m["dirty"], m["lost"] = [], []
        self.rejected("path_dead", "memory.json", stale, "Lean rejected")

    def test_each_loop_duty_names_the_relation_of_the_memories(self):
        path = self.evidence("loop_apart")
        duties = {d["kind"]: d for d in json.loads((path / "relations.json").read_bytes())["obligations"]}
        self.assertEqual({k: d["evidence"]["source"] for k, d in duties.items()}, dict(
            init="composition.gamma", guard="composition.blocks", body="composition.blocks", backedge="composition.gamma",
            exit="composition.gamma", frame="composition.entry", progress="composition.synchronous-steps"))
        doc = json.loads((path / "memory.json").read_bytes())
        self.assertTrue(doc["memories"][doc["entry"][1]]["held"])

        def other(d):
            for x in d["obligations"]:
                if x["kind"] == "frame":
                    x["evidence"]["digest"] = "0" * 64
        self.rejected("loop_apart", "relations.json", other, "relations.obligations")


class Reader(unittest.TestCase):
    """The importer. No Lean."""

    def effect(self, line):
        lines = store_cases.lines(line, "%x")
        graphs, _ = test_memory.documents("f", lines, lines)
        return next(iter(region_memory.effects(graphs["old"]).values()))

    def test_each_field_comes_from_the_instruction(self):
        e = self.effect("tstore i32 s8 %x, %p, align 4")
        self.assertEqual((e["kind"], e["size"], e["align"], e["value"]["type"], e["truncate"]["type"]), ("store", 1, 4, "i8", "i32"))
        k = "%k:_(i64) = G_CONSTANT i64 4\n"
        pre, post = (self.effect(k + f"%g = istore {x} i32 %x, %p, %k, align 2") for x in ("pre", "post"))
        for e in (pre, post):
            self.assertEqual((e["kind"], e["size"], e["align"]), ("store", 4, 2))
        self.assertEqual(post["address"], post["update"]["base"])
        self.assertNotEqual(pre["address"], pre["update"]["base"])
        self.assertNotIn("truncate", self.effect("store i32 %x, %p"))

    def test_the_older_names_of_types_and_of_the_address(self):
        """The compiler of the historical corpus prints `s32` for `i32`, and a constant address between backquotes."""
        lines, found = store_cases.lines("%v = vec i32 %x, %y\nvstore 2 i32 %v, %p, align 4", "%x"), []
        for text in (lambda t: re.sub(r"([(]|x )i32([)>])", r"\1s32\2", t).replace(
                "(<2 x s32>), align 4", "(<2 x s32>) into `ptr addrspace(1) null`, align 4"), lambda t: t):
            graphs, _ = test_memory.documents("f", lines, lines, text)
            found.append(next(iter(region_memory.effects(graphs["old"]).values())))
            self.assertEqual("`" in json.dumps(graphs["old"]), len(found) == 1)
        old, new = found
        self.assertEqual((old["size"], old["align"], len(old["lanes"])), (8, 4, 2))
        self.assertEqual({k: v for k, v in old.items() if k != "origin"}, {k: v for k, v in new.items() if k != "origin"})

    def test_each_other_store_is_a_gap(self):
        k = "%k:_(i64) = G_CONSTANT i64 4\n"
        for line, reason in (
                ("G_STORE %x(i32), %p(p1) :: (store (s64), addrspace 1)", "unmodeled-memory-width"),
                ("G_STORE %x(i32), %p(p1) :: (store (s1), addrspace 1)", "unmodeled-memory-width"),
                ("G_STORE %x(i32), %p(p1) :: (volatile store (s8), addrspace 1)", "volatile-effect"),
                ("G_STORE %x(i32), %p(p1) :: (store release (s8), addrspace 1)", "atomic-effect"),
                ("G_STORE %x(i32), %p(p1)", "missing-memory-operand"),
                (k + "%g:_(p1) = G_INDEXED_STORE %x(i32), %p, %k(i64), 2 :: (store (s32), addrspace 1)", "unmodeled-memory-operand"),
                (k + "%g:_(p1) = G_INDEXED_STORE %x(i32), %p, %k(i64), 1 :: (store (s32), addrspace 3)", "contradictory-memory-operand"),
                (k + "%g:_(p1) = G_INDEXED_STORE %x(i32), %p, %k(i64), 1 :: (load (s32), addrspace 1)", "contradictory-memory-operand"),
                ("%u:_(i32) = G_IMPLICIT_DEF\nG_STORE %u(i32), %p(p1) :: (store (s8), addrspace 1)", "ambiguous-undefined-value")):
            with self.subTest(line), self.assertRaises(region_program.Unsupported) as found:
                self.effect(line)
            self.assertIn(reason, str(found.exception))

    def test_an_update_of_an_object_address_is_an_escape(self):
        lines = store_cases.lines("%k:_(i32) = G_CONSTANT i32 4\n%g:_(p5) = G_INDEXED_STORE %x(i32), %s, %k(i32), 1 :: "
                                  "(store (s32), addrspace 5)", "%x", framed=True)
        graphs, _ = test_memory.documents("f", lines, lines)
        with self.assertRaisesRegex(region_program.Unsupported, "escaped-object"):
            region_memory.effects(graphs["old"])

    @unittest.skipUnless(test_memory_registry.available(), "the pinned LLVM revision is not on this machine")
    def test_the_pinned_sources_have_the_cited_rules(self):
        """Each rule for a store that the text of region_memory.py cites is in the pinned revision at the cited line."""
        opcodes, reference = "llvm/docs/GlobalISel/GenericOpcode.md", "llvm/docs/LangRef.md"
        verifier, table = "llvm/lib/CodeGen/MachineVerifier.cpp", "llvm/include/llvm/Target/GenericOpcodes.td"
        cited = " ".join(region_memory.__doc__.split())
        for path, where, rows in (
                (opcodes, "GenericOpcode.md:884-885", {884: "If the stored value size is greater than the memory size,",
                                                       885: "the high bits are implicitly truncated."}),
                (opcodes, "GenericOpcode.md:869-871 and 905", {
                    869: r"\$newaddr is set to \$base + \$offset.", 870: r"If \$am is 0 (post-indexed), then the value is loaded from \$base",
                    871: r"then the value is loaded from \$newaddr.", 905: "See description of G_INDEXED_LOAD for indexing behaviour."}),
                (verifier, "MachineVerifier.cpp:1301-1304", {1301: "MI->getOpcode() == TargetOpcode::G_STORE",
                                                            1304: "store memory size cannot exceed value size"}),
                (table, "GenericOpcodes.td:1446-1449", {1446: "def G_INDEXED_STORE", 1448: "(ins type1:$src, ptype0:$base, ptype2:$offset,",
                                                       1449: "unknown:$am"}),
                (reference, "LangRef.md:4953-4965", {4953: "vector elements are laid out in memory in the same way as", 4954: "array types",
                                                     4955: "elements are byte sized", 4962: "packed together (without padding)",
                                                     4963: "For little endian element zero",
                                                     4964: "is put in the least significant bits of the integer"})):
            self.assertIn(where, cited)
            lines = test_memory_registry.show(path)
            for number_, text in rows.items():
                self.assertIn(text, lines[number_ - 1], f"{path}:{number_}")

    def test_each_pair_belongs_to_an_acceptance_id(self):
        self.assertEqual(set(select(*store_cases.ID)), set(CASES))
        self.assertEqual(sorted(store_cases.ID), [f"28C0{k}" for k in range(1, 10)])
        classes = (Overlap, Narrow, Indexed, Vectors, Widths, Order, Ranges, Paths)
        self.assertEqual(sorted(i for c in classes for i in c.IDS), sorted(store_cases.ID))


@fx.real_library_check
class Kernel(unittest.TestCase):
    """The Lean text. The search is not trusted: each wrong alias rule gives a proposal that Lean refuses."""

    def verdict(self, name):
        graphs, made = test_memory.documents(name, *CASES[name][:2])
        try:
            region_memory.check(region_memory_search.compose(graphs, made), graphs, made, timeout=fx.COMMAND_LIMIT)
        except region_memory_search.Failure:
            return "no proof"
        except region_program.Rejected as exc:
            return "rejected" if "Lean rejected" in str(exc) else str(exc)
        return "proved"

    def refused(self, names, target, **wrong):
        """Without the wrong rules the search has no proof. With them the kernel refuses the proposal."""
        self.assertEqual(each(self.verdict, names), ["no proof"] * len(names))
        with patch.multiple(target, **wrong):
            self.assertEqual(each(self.verdict, names), ["rejected"] * len(names), list(wrong))

    def test_no_evidence_for_ranges(self):
        self.refused(["distinct_weak", "distinct_half", "distinct_unknown", "range_none", "range_large", "range_wrap",
                      "range_mask_large", "range_product"], region_alias_search, evidence=lambda mem, old, fact: fact[0] != fact[2])

    def test_no_store_can_be_ignored(self):
        self.refused(["order_free", "last_byte", "path_store_any"], region_alias_search, far=lambda *a: True)

    def test_a_smaller_store_does_not_replace_a_store(self):
        self.refused(["start_dead"], region_memory_search, covers=lambda one, two: one[:2] == two[:2])

    def test_no_store_of_a_value_can_stay_away(self):
        self.refused(["vector_poison_deleted_live", "vector_poison_deleted_all", "vector_poison_deleted_none"],
                     region_memory_search.Planner, poisoned=staticmethod(lambda *a: True))

    def test_no_byte_of_another_store(self):
        """As if the first of two stores gave a common byte."""
        real = region_alias_search.byte_at
        self.refused(["overlay_stale", "last_byte_old"], region_alias_search, cut=lambda mem, old, e, part: part,
                     byte_at=lambda mem, span, j: real(mem.but(parts=mem.parts[::-1]), span, j))

    def test_no_fact_of_one_edge_only(self):
        # `loop_store` is not here: the store in the loop body removes the fact also without the second edge.
        self.refused(["path_store", "path_store_part", "path_load_stale", "loop_back"],
                     region_memory_search.Memory, meet=lambda self, other: self)

    def test_the_program_has_the_meaning_of_the_effect(self):
        """`MemoryEffect.truncate` and `MemoryEffect.indexed` in GMIR/MemoryStore.lean, about which `truncate_runs` and
        `indexed_runs` are theorems, are what the importer makes."""
        body, k = [], "%k:_(i64) = G_CONSTANT i64 4\n"
        for line in ("tstore i32 s8 %x, %p", "tstore i32 s16 %x, %l, align 1", k + "%g = istore pre i32 %x, %p, %k",
                     k + "%g = istore post i32 %x, %p, %k"):
            lines = store_cases.lines(line, "%x")
            graphs, made = test_memory.documents("f", lines, lines)
            insts = region_memory.programs(graphs, made)[0]["old"].blocks[0][0]
            at = next(n for n, i in enumerate(insts) if i[0] == "access")
            first, e = insts[at - 1], insts[at][1]
            effect = (f"kind := .store, place := .space {e['place'][1]}, aw := {e['aw']}, size := {e['size']}, align := {e['align']}, "
                      f"origin := {e['origin']}")
            made_of = f"some [.pure (.det {region_program.lean_inst(first)}), .access {region_memory.lean_effect(e)}] := rfl"
            if line.startswith("tstore"):
                (_, reg, w), = first[2][3]
                body.append(f"example : MemoryEffect.truncate {{ {effect}, addr := {e['addr']}, w := {w}, reg := {reg} }} {e['reg']} = {made_of}")
            else:
                (_, base, _), (_, offset, _) = first[2][3]
                body.append(f"example : MemoryEffect.indexed {{ {effect}, addr := {base}, w := {e['w']}, reg := {e['reg']}, "
                            f"update := some {first[1]} }} {offset} {str(' pre ' in line).lower()} = {made_of}")
        test_memory.Theorems().lean("\n".join(body))


@fx.real_library_check
class Shapes(unittest.TestCase):
    def test_the_program_of_a_vector_access(self):
        """The importer writes the list of `MemoryEffect.vector` in GMIR/MemoryVector.lean. The old side always has the load of
        the complete range, and the new side has it if the alignment is less than the size. test_memory_forms.py has more loads."""
        body = []
        two, four = "%v = vec i32 %x, %y\n", "%v = vec i32 %x, %y, %n, %x\n"
        half, wide = "%b = trunc i16 %x\n%c1 = trunc i16 %y\n%v = vec i16 ", "%b = zext i64 %x\n%v = vec i64 %b, %b\n"
        # The last column says if the new side needs the load of the complete range.
        for start, line, count, w, more in (
                (two, "vstore 2 i32 %v, %p", 2, 32, False), (two, "vstore 2 i32 %v, %p, align 4", 2, 32, True),
                (two, "vstore 2 i32 %v, %l, align 2", 2, 32, True), (two, "vstore 2 i32 %v, %s", 2, 32, True),
                (two, "%w = vload 2 i32 %l, align 2", 2, 32, True),
                ("%v = vec i32 %x, %y, %n\n", "vstore 3 i32 %v, %p, align 16", 3, 32, False),
                (four, "vstore 4 i32 %v, %p, align 8", 4, 32, True), (four, "vstore 4 i32 %v, %s, align 4", 4, 32, True),
                (half + "%b, %c1\n", "vstore 2 i16 %v, %p", 2, 16, False), (half + "%b, %c1, %c1, %b\n", "vstore 4 i16 %v, %l, align 4", 4, 16, True),
                (wide, "vstore 2 i64 %v, %p", 2, 64, False)):
            lines = store_cases.lines(start + line, "%x", framed="%s" in line)
            graphs, made = test_memory.documents("f", lines, lines)
            sides = region_memory.programs(graphs, made)[0]
            for side, whole in ("old", True), ("new", more):
                insts, e = sides[side].blocks[0][0], next(iter(sides[side].found.values()))
                at = [n for n, i in enumerate(insts) if i[0] == "access"]
                self.assertEqual(len(at), count + whole, line)
                rows = [insts[n][1] for n in at]
                pairs = ", ".join(f"({x['addr']}, {x['reg']})" for x in rows[:count])
                insts = insts[at[0] - 1:at[-1] + 1]
                texts = ", ".join(".access " + region_memory.lean_effect(i[1]) if i[0] == "access" else
                                  f".pure (.det {region_program.lean_inst(i)})" for i in insts)
                (aw, addr), = {(i[0], i[2][3][0][1]) for i in insts if i[0] != "access"}
                last = f"(some {rows[count]['reg']})" if whole else "none"
                place = " ".join(map(str, rows[0]["place"]))
                effect = (f"kind := .{e['kind']}, place := .{place}, aw := {aw}, addr := {addr}, size := {count * w // 8}, "
                          f"align := {e['align']}, w := {w}, reg := 0, lanes := {count}, origin := {rows[0]['origin']}")
                body.append(f"example : MemoryEffect.vector {{ {effect} }} {w // 8} [{pairs}] {last} = some [{texts}] := rfl")
        test_memory.Theorems().lean("\n".join(body))


class Theorems(test_memory.Theorems):
    FILES = ("MemorySim", "MemoryFlow", "MemoryAlias", "MemoryStore", "MemoryVector")


class Verifier(unittest.TestCase):
    TABLE = store_cases

    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_the_snapshots_are_valid_mir(self):
        """The machine verifier accepts both sides of each pair. An older llc needs the explicit property."""
        with tempfile.TemporaryDirectory() as tmp:
            def verify(text):
                path = Path(tmp) / "input.mir"
                path.write_text(text.replace("isSSA:           true\n", "isSSA:           true\ntracksRegLiveness: true\n"))
                return subprocess.run([fx.LLC, "-run-pass=none", "-verify-machineinstrs", "-o", os.devnull, path],
                                      capture_output=True, text=True)
            for side in (0, 1):
                text = store_cases.module({n: c[side] for n, c in self.TABLE.build().items()})
                run = verify(text)
                self.assertEqual(run.returncode, 0, run.stderr[:3000])
            run = verify(re.sub(r"(?m)^    liveins: .*\n", "", text))
            self.assertNotEqual(run.returncode, 0)
            self.assertIn("undefined physical register", run.stderr)


if __name__ == "__main__":
    unittest.main()
