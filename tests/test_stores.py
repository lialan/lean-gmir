"""Stores, overlaps, alias facts and facts of several blocks in the function theorem (28C01 to 28C09).

The production classes run the pairs of store_cases.py through `gmir diff` and strict replay. Each verdict is compared with
`run`, an interpreter of the MIR text from LangRef and GenericOpcode.md that uses nothing of the pipeline. `Reader` and
`Kernel` test the trusted importer and the Lean text: a search that believes a wrong alias fact gets no proof.
"""
from concurrent.futures import ThreadPoolExecutor
import json
import random
import re
import unittest
from unittest.mock import patch

import flag_cases
import memory_cases
import region_alias_search
import region_memory
import region_memory_search
import region_program
import store_cases
import test_memory
from test_memory import JOBS, State, allowed, width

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
                "COPY": lambda: a, "G_ZEXT": lambda: a, "G_TRUNC": lambda: a, "G_SEXT": lambda: signed(a, narrow),
                "G_AND": lambda: a & b, "G_OR": lambda: a | b, "G_ADD": lambda: a + b, "G_PTR_ADD": lambda: a + b,
                "G_SUB": lambda: a - b, "G_SHL": lambda: a << b, "G_LSHR": lambda: a >> b,
                "G_ICMP": lambda: int({"ne": a != b, "eq": a == b, "ult": a < b}[kind[1]])}[op]() % (1 << w)


class StorePairs(test_memory.MemoryPairs):
    """`IDS` selects the pairs of one class."""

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

    def rules(self, name):
        doc = json.loads((self.evidence(name) / "memory.json").read_bytes())
        return {s["rule"] for b in doc["blocks"] for s in b["steps"]}


def aparts(d):
    return [a for m in d["memories"] for a in m["aparts"]]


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


class Vectors(StorePairs, unittest.TestCase):
    """28C04: WAITS FOR 27 C. A vector store has no verdict, and it is never dropped."""
    IDS = ("28C04",)

    def test_the_verdicts_agree_with_langref(self):
        self.assertEqual({x[2] for x in self.all[0].values()}, {flag_cases.OPEN})

    def test_each_gap_has_a_name(self):
        for name in select("28C04"):
            row = self.all[1][name]
            self.assertEqual(row["status"], "UNSUPPORTED", row)
            self.assertIn("unmodeled-memory-operand", json.dumps(row), name)


class Widths(StorePairs, unittest.TestCase):
    """28C05: adjacent ranges, one common byte, and equal starts with different sizes."""
    IDS = ("28C05",)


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


class Ranges(StorePairs, unittest.TestCase):
    """28C08: a constant and a symbolic offset."""
    IDS = ("28C08",)

    def test_the_range_is_a_part_of_the_evidence(self):
        def forget(d):
            for m in d["memories"]:
                m["bits"] = []
        self.rejected("range_bound", "memory.json", forget, "Lean rejected")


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

    def test_each_pair_belongs_to_an_acceptance_id(self):
        self.assertEqual(set(select(*store_cases.ID)), set(CASES))
        self.assertEqual(sorted(store_cases.ID), [f"28C0{k}" for k in range(1, 10)])
        classes = (Overlap, Narrow, Indexed, Vectors, Widths, Order, Ranges, Paths)
        self.assertEqual(sorted(i for c in classes for i in c.IDS), sorted(store_cases.ID))


class Kernel(unittest.TestCase):
    """The Lean text. The search is not trusted: each wrong alias rule gives a proposal that Lean refuses."""

    def verdict(self, name):
        graphs, made = test_memory.documents(name, *CASES[name][:2])
        try:
            region_memory.check(region_memory_search.compose(graphs, made), graphs, made, timeout=300)
        except region_memory_search.Failure:
            return "no proof"
        except region_program.Rejected as exc:
            return "rejected" if "Lean rejected" in str(exc) else str(exc)
        return "proved"

    def refused(self, names, target, **wrong):
        """Without the wrong rules the search has no proof. With them the kernel refuses the proposal."""
        with ThreadPoolExecutor(JOBS) as pool:
            self.assertEqual(list(pool.map(self.verdict, names)), ["no proof"] * len(names))
            with patch.multiple(target, **wrong):
                self.assertEqual(list(pool.map(self.verdict, names)), ["rejected"] * len(names), list(wrong))

    def test_no_evidence_for_ranges(self):
        self.refused(["distinct_weak", "distinct_half", "distinct_unknown", "range_none", "range_large", "range_wrap",
                      "range_mask_large", "range_product"], region_alias_search, evidence=lambda mem, old, fact: fact[0] != fact[2])

    def test_no_store_can_be_ignored(self):
        self.refused(["order_free", "last_byte", "path_store_any"], region_alias_search, far=lambda *a: True)

    def test_a_smaller_store_does_not_replace_a_store(self):
        self.refused(["start_dead"], region_memory_search, covers=lambda one, two: one[:2] == two[:2])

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


class Theorems(test_memory.Theorems):
    FILES = ("MemorySim", "MemoryFlow", "MemoryAlias", "MemoryStore")


if __name__ == "__main__":
    unittest.main()
