"""Indexed loads, vector loads, joins and control flow in the function theorem (28B09, 28B10, 28A13 to 28A15).

The production classes run the pairs of form_cases.py through `gmir diff` and strict replay. Each verdict is compared
with `run`, an interpreter of the MIR text from LangRef and GenericOpcode.md that uses nothing of the pipeline. It reads a
vector and an indexed load directly, and does not know the instructions that the importer makes from them.
"""
import json
from pathlib import Path
import re
import shutil
import tempfile
import unittest
from unittest.mock import patch

import form_cases
import region_fixtures as fx
import region_flow_search
import region_memory
import region_memory_search
import region_program
import region_replay
import test_loads
import test_memory
from region_core.canon import RegionError
from test_loads import signed
from test_memory import FRAME, width
from test_region_replay import edit

CASES = form_cases.build()
LOAD = re.compile(r"(%\w+):_\((<\d+ x )?[is](\d+)>?\)(?:, (%\w+):_\(p\d\))? = G_(INDEXED_)?(|ZEXT|SEXT)LOAD (%\w+)(?:\(p\d\))?"
                  r"(?:, (%\w+)\(i\d+\), ([01]))? :: \(load \((<\d+ x )?[is](\d+)>?\)(?:, align (\d+))?(?:, addrspace (\d))?\)")
STORE = re.compile(r"G_STORE (%\w+)\([is]\d+\), (%\w+)\(p\d\) :: \(store \([is](\d+)\)(?:, align (\d+))?(?:, addrspace (\d))?\)")


def select(*ids):
    names = [n for i in ids for n in form_cases.ID[i]]
    return {n: c for n, c in CASES.items() if any(n == x or x[-1] == "*" and n.startswith(x[:-1]) for x in names)}


def free(line):
    """The number of high bits without a rule that this line produces, or 0."""
    m = LOAD.fullmatch(line)
    return int(m[3]) - int(m[11]) if m and not m[6] and not m[2] else 0


def bits(ty):
    return int(ty[1:]) if ty[0] in "is" else width(ty)


def run(lines, state, picks):
    """(first result or None, bytes outside the frame and the other results), or "undefined".

    A function without S_ENDPGM returns each physical register that it writes. `picks` gives the high bits without a rule.
    """
    trace = picks if isinstance(picks, test_memory.ChoiceTrace) else None
    picks, regs, at, block, came = None if trace else iter(picks), {}, 0, None, None

    def ends(names):
        kept = {k: v for k, v in state.cells.items() if not (k[0] == 5 and 0x8000 <= k[1] < 0x9000)}
        first, *more = names
        return regs[first], kept | {("result", n): regs[n] for n in more}
    while at < len(lines):
        line = lines[at]
        at += 1
        if line.startswith("bb."):
            came, block = block, line[:-1]
            if trace:
                picks = trace.enter(int(block[3:]))
            # All PHIs of a block read the registers before the block.
            before, new = dict(regs), {}
            while at < len(lines) and " = G_PHI " in lines[at]:
                incoming = {b: r for r, b in re.findall(r"(%\w+)\(\w+\), %(bb\.\d+)", lines[at])}
                new[lines[at].split(":")[0]] = before[incoming[came]]
                at += 1
            regs.update(new)
            continue
        if line.startswith("liveins:"):
            continue
        if line.startswith("S_ENDPGM"):
            return ends(re.findall(r"\$\w+", line))
        if line.startswith("$"):
            regs[line.split()[0]] = regs[re.search(r"%\w+", line)[0]]
            continue
        if line.startswith("G_BR"):
            if line.startswith("G_BRCOND"):
                taken = regs[re.search(r"%\w+", line)[0]]
                if taken is None:
                    return "undefined"
                if not taken:
                    continue
            came, target = block, line.split("%")[-1]
            at = lines.index(target + ":")
            continue
        if m := STORE.fullmatch(line):
            size, x = int(m[3]) // 8, regs[m[1]]
            keys = state.access(int(m[5] or 0), regs[m[2]], size, m[4], 2)
            if keys is None:
                return "undefined"
            state.cells.update({k: None if x is None else x >> 8 * n & 255 for n, k in enumerate(keys)})
            continue
        if m := LOAD.fullmatch(line):
            count = int(m[10][1:-3]) if m[10] else 1
            lane, space, address = int(m[11]) // 8, int(m[13] or 0), regs[m[7]]
            if m[5]:
                moved = None if None in (address, regs[m[8]]) else (address + regs[m[8]]) % (1 << width(f"p{space}"))
                regs[m[4]] = moved
                address = moved if m[9] == "1" else address
            # One access: the permission and the alignment are those of the complete value.
            keys = state.access(space, address, count * lane, m[12], 1)
            if keys is None:
                return "undefined"
            extra, found = next(picks) if free(line) else 0, []
            for k in range(count):
                part = [state.cells.get(x) for x in keys[k * lane:(k + 1) * lane]]
                value = None if None in part else sum(b << 8 * n for n, b in enumerate(part))
                if value is not None:
                    value = signed(value, 8 * lane) % (1 << int(m[3])) if m[6] == "SEXT" else value | extra << 8 * lane
                found.append(value)
            regs[m[1]] = tuple(found) if m[10] else found[0]
            continue
        name, ty, text = re.fullmatch(r"(%\w+):_\((\w+)\) = (.*)", line).groups()
        w, op, args = bits(ty), re.search(r"COPY|G_[A-Z_]+", text)[0], [x for x in re.findall(r"%\w+", text)]
        if op == "COPY" and not args:
            place = text.split()[1]
            regs[name] = state.register(place, 1 << w)
            continue
        if op == "G_CONSTANT":
            regs[name] = int(text.split()[-1]) % (1 << w)
            continue
        if op == "G_FRAME_INDEX":
            regs[name] = FRAME[int(re.search(r"%stack\.(\d+)", text)[1])][0]
            continue
        values = [regs[x] for x in args]
        if op == "G_EXTRACT_VECTOR_ELT":
            regs[name] = None if values[1] is None or values[1] >= len(values[0]) else values[0][values[1]]
            continue
        if op == "G_SELECT":
            regs[name] = None if values[0] is None else values[1] if values[0] else values[2]
            continue
        if None in values:
            regs[name] = None
            continue
        a, b = (*values, None)[:2]
        last = int(re.search(r"\d+$", text)[0]) if op == "G_SEXT_INREG" else None
        regs[name] = {
            "COPY": lambda: a, "G_ZEXT": lambda: a, "G_TRUNC": lambda: a,
            "G_SEXT_INREG": lambda: signed(a % (1 << last), last),
            "G_SHL": lambda: a << b, "G_LSHR": lambda: a >> b, "G_ASHR": lambda: signed(a, w) >> b, "G_XOR": lambda: a ^ b,
            "G_AND": lambda: a & b, "G_OR": lambda: a | b, "G_ADD": lambda: a + b, "G_PTR_ADD": lambda: a + b,
            "G_SUB": lambda: a - b, "G_UMIN": lambda: min(a, b), "G_UMAX": lambda: max(a, b),
            "G_SMIN": lambda: min(a, b, key=lambda x: signed(x, w)), "G_SMAX": lambda: max(a, b, key=lambda x: signed(x, w)),
            "G_ICMP": lambda: {"ne": a != b, "eq": a == b, "ult": a < b}[re.search(r"intpred\((\w+)\)", text)[1]]}[op]() % (1 << w)
    return ends([x.split()[0] for x in lines if x.startswith("$")])


def vector_list(side):
    """The Lean statement: the instructions of the only vector access of `side` are the list of `MemoryEffect.vector`."""
    e, = (x for x in side.found.values() if "lanes" in x)
    rows, count = side.blocks[0][0], len(e["lanes"])
    # The accesses of one instruction have one origin. The address of the lane 0 is the instruction before the first one.
    origin = next(k for k, x in side.index.items() if side.found.get(k) is e)
    at = [k for k, x in enumerate(rows) if x[0] == "access" and x[1]["origin"] == side.index[origin]]
    part = rows[at[0] - 1:at[-1] + 1]
    lanes, whole = [rows[k][1] for k in at[:count]], [rows[k][1] for k in at[count:]]
    text = ", ".join(f".access {region_memory.lean_effect(x[1])}" if x[0] == "access" else f".pure (.det {region_program.lean_inst(x)})" for x in part)
    effect = (f"kind := .{e['kind']}, place := .{' '.join(map(str, lanes[0]['place']))}, aw := {lanes[0]['aw']}, addr := {part[0][2][3][0][1]}, "
              f"size := {e['size']}, align := {e['align']}, w := {lanes[0]['w']}, reg := 0, lanes := {count}, origin := {lanes[0]['origin']}")
    pairs = ", ".join(f"({x['addr']}, {x['reg']})" for x in lanes)
    last = f"(some {whole[0]['reg']})" if whole else "none"
    return f"example : MemoryEffect.vector {{ {effect} }} {lanes[0]['size']} [{pairs}] {last} = some [{text}] := by rfl"


@fx.real_library_check
class FormPairs(test_loads.LoadPairs):
    """`IDS` selects the pairs of one class."""
    SELECT = staticmethod(select)
    MODULE = staticmethod(form_cases.module)

    @classmethod
    def setUpClass(cls):
        with patch.object(test_loads, "select", cls.SELECT):
            super().setUpClass()

    def test_the_verdicts_agree_with_langref(self):
        with patch.multiple(test_loads, run=run, free=free):
            super().test_the_verdicts_agree_with_langref()

    def rejected(self, name, file, change, reason=None):
        """Strict replay refuses the changed evidence, although each digest is correct again."""
        with tempfile.TemporaryDirectory() as tmp:
            source = self.evidence(name)
            # The complete output, because the snapshots of the input are beside the evidence.
            shutil.copytree(source.parents[1], Path(tmp) / "out")
            path = Path(tmp) / "out/evidence" / source.name
            edit(path, file, change)
            test_memory.Forged.seal(path)
            with self.subTest((name, file, change.__name__)), self.assertRaises((RegionError, region_replay.proof.Rejected)) as found:
                region_replay.strict(path)
            if reason:
                self.assertIn(reason, str(found.exception))

    def reasons(self, wanted):
        """Each function has no verdict, and the answer names the reason."""
        for name, reason in wanted.items():
            row = self.all[1][name]
            self.assertEqual(row["status"], "UNSUPPORTED", (name, row))
            self.assertIn(reason, (row.get("function") or {}).get("reason") or row["reason"], name)


class Indexed(FormPairs, unittest.TestCase):
    """28B09, and the indexed loads of 28A13 to 28A15."""
    IDS = ("28B09",)

    def test_the_address_decides_a_refutation(self):
        """28B09: the two sides load the same value. Only the returned address is different."""
        for name in ("index_address", "index_address_old"):
            source, target, _ = self.cases[name]
            doc = json.loads((self.evidence(name) / "refutation.json").read_bytes())
            self.assertEqual(self.rows[name]["function"]["ends"], dict(old="returns", new="returns"), name)
            given = doc["inputs"]
            rows = doc["memory"]["rows"]
            rights = {(s, a): level for s, first, size, level in rows for a in range(first, first + size)}
            cells = dict.fromkeys(rights, 0) | {(s, a): v for s, a, v in doc["memory"]["cells"]}
            old, new = (run(x, test_memory.State(given, cells, rights), ()) for x in (source, target))
            self.assertEqual(old[0], new[0], name)
            self.assertNotEqual(old[1][("result", form_cases.ADDRESS)], new[1][("result", form_cases.ADDRESS)], name)

    def test_the_two_addresses_hold_different_values(self):
        """28B09: the counterexample of `index_value_only` has other bytes at p and at p + 4."""
        source, target, _ = self.cases["index_value_only"]
        doc = json.loads((self.evidence("index_value_only") / "refutation.json").read_bytes())
        base = doc["inputs"]["$vgpr0_vgpr1"]
        cells = {(s, a): v for s, a, v in doc["memory"]["cells"]}
        self.assertNotEqual(*([cells.get((0, base + at + k), 0) for k in range(4)] for at in (0, 4)))

    def test_a_changed_form_is_rejected(self):
        def later(d):
            row = next(x for x in d["instrs"] if region_memory.is_access(x))
            row["reads"][0] = dict(d["instrs"][0]["reads"][0]) if "def" not in row["reads"][0] else {"def": "bb.0:0#0", "type": "i64"}
        self.rejected("index_post", "graph.new.json", later, "graph.")

        def gone(d):
            row = next(x for x in d["instrs"] if region_memory.is_access(x))
            row["effects"] = None
        self.rejected("index_unused", "graph.old.json", gone, "graph.")

    def test_the_reasons(self):
        self.reasons(dict(index_volatile="volatile-effect"))


class Vectors(FormPairs, unittest.TestCase):
    """The vector loads of 28A13 to 28A15 and narrowing of non-power-of-two byte counts."""
    IDS = ("28A13.vector", "28A14.vector", "28B04.odd")
    # MachineVerifier rejects a load with two memory operands.
    ILLEGAL = ("vector_gap_two", "vector_gap_two_new")
    REASON = dict(volatile="volatile-effect", atomic="atomic-effect", two="multiple-memory-operands",
                  invariant="unmodeled-memory-attribute")

    def test_each_gap_has_a_name(self):
        self.reasons({f"vector_gap_{n}{s}": r for n, r in self.REASON.items() for s in ("", "_new")})
        rest = [n for n in self.all[0] if n.startswith("vector_gap_") and not n.startswith("vector_gap_odd_")]
        self.assertEqual({self.all[1][n]["status"] for n in rest}, {"UNSUPPORTED"})

    def test_the_complete_range_is_the_reason(self):
        for name in ("vector_new_range_short", "vector_unused_new", "vector_lane_alignment"):
            self.assertEqual(self.rows[name]["function"]["ends"], dict(old="returns", new="undefined"), name)
        doc = json.loads((self.evidence("vector_new_range_short") / "refutation.json").read_bytes())
        base = doc["inputs"]["$vgpr0_vgpr1"]
        state = test_memory.State(doc["inputs"], *test_memory.memory_bytes(doc["memory"]))
        self.assertIsNotNone(state.access(1, base, 4, 4, 1))
        self.assertIsNone(state.access(1, base, 8, 4, 1))

    def test_a_smaller_effect_is_rejected(self):
        """28A14: with a smaller effect, the function would need less permission."""
        def change(name, file, rows):
            def changed(d):
                row, before = next(x for x in d["instrs"] if region_memory.is_access(x)), json.dumps(d)
                rows(d, row)
                self.assertNotEqual(json.dumps(d), before)
            changed.__name__ = rows.__name__
            self.rejected(name, file, changed, "graph.")

        def gone(d, row):
            d["instrs"].remove(row)
            for b in d["blocks"]:
                b["instrs"] = [x for x in b["instrs"] if x != row["id"]]

        def smaller(d, row):
            row["opKey"] = row["opKey"].replace("x s32>)", "x s16>)")

        def weaker(d, row):
            row["opKey"] = row["opKey"].replace("x s32>)", "x s32>), align 1")

        def dropped(d, row):
            row["effects"] = None
        for rows in (smaller, weaker, dropped):
            change("vector_lane", "graph.old.json", rows)
        # Nothing reads these lanes, so only the access itself can be the difference.
        change("vector_unused", "graph.old.json", gone)
        change("vector_unused_new", "graph.new.json", gone)


class Joins(FormPairs, unittest.TestCase):
    """28B11 and 28B12: a fact about a value of two loads."""
    IDS = ("28B11.joins", "28B12.joins")

    def test_changed_facts_are_rejected(self):
        def zeros(d):
            rows = [r for m in d["memories"] for r in m["bits"] if " b7 " in r["bits"]]
            self.assertTrue(rows)
            for r in rows:
                r["bits"] = r["bits"].replace(" b7 ", " 0 ")
        self.rejected("two_smin", "memory.json", zeros, "Lean rejected")

        def drop(d):
            for b in d["blocks"]:
                b["steps"] = [s for s in b["steps"] if s["rule"] != "merge"]
        self.rejected("two_smin", "memory.json", drop, "Lean rejected")


class Flow(FormPairs, unittest.TestCase):
    """28B10: loads on one path, facts over edges and in loops."""
    IDS = ("28B10",)

    def test_an_unsafe_path_is_the_reason(self):
        for name in ("guard_hoisted", "guard_other_path"):
            self.assertEqual(self.rows[name]["function"]["ends"], dict(old="returns", new="undefined"), name)

    def test_a_changed_entry_is_rejected(self):
        """What a block knows at its entry must follow on each edge."""
        def stronger(d):
            rows = [r for k in d["entry"] for r in d["memories"][k]["bits"]]
            self.assertTrue(rows)
            for r in rows:
                r["bits"] = " ".join("0" for _ in r["bits"].split(" "))
        self.rejected("flow_phi", "memory.json", stronger, "Lean rejected")

        def nothing(d):
            d["entry"] = [d["entry"][0]] * len(d["entry"])
        self.rejected("flow_phi", "memory.json", nothing, "Lean rejected")
        self.rejected("flow_forward", "memory.json", nothing, "Lean rejected")


class Reader(unittest.TestCase):
    """The importer. No Lean."""

    def accesses(self, *text):
        lines = form_cases.lines("\n".join(text), "%x", "i32", False)
        graphs, made = test_memory.documents("f", lines, lines)
        sides, _ = region_memory.programs(graphs, made)
        return sides["old"].blocks[0][0]

    def test_each_pair_belongs_to_an_acceptance_id(self):
        self.assertEqual(set(select(*form_cases.ID)), set(CASES))
        self.assertEqual({i for c in (Indexed, Vectors, Joins, Flow) for i in c.IDS}, set(form_cases.ID))

    def test_the_address_of_an_indexed_load(self):
        for form, pre in (("pre", True), ("post", False)):
            rows = self.accesses(f"%r, %u = {form} i32 s32 %p, 4")
            total, = (x for x in rows if x[0] != "access" and x[2][0] == "op")
            load, = (x[1] for x in rows if x[0] == "access")
            self.assertEqual(load["addr"], total[1] if pre else total[2][3][0][1], form)

    def test_the_accesses_of_a_vector_load(self):
        rows = [x[1] for x in self.accesses("%v = vload 4 i16 %p, align 4") if x[0] == "access"]
        self.assertEqual([(x["size"], x["align"], x["w"]) for x in rows], [(2, 4, 16), (2, 2, 16), (2, 4, 16), (2, 2, 16), (8, 4, 64)])

    def test_three_byte_store_defaults_to_word_alignment(self):
        store = "G_STORE %x(i32), %p(p1) :: (store (s24), addrspace 1)"
        effect, = (x[1] for x in self.accesses(store) if x[0] == "access")
        self.assertEqual((effect["size"], effect["align"]), (3, 4))
        lines = form_cases.lines(store, "%x", "i32", False)
        state = test_memory.State(*test_memory.word_state())
        self.assertNotEqual(run(lines, state, ()), "undefined")
        self.assertEqual([state.cells[0, 0x1000 + i] for i in range(4)], [7, 0, 0, 4])


@fx.real_library_check
class Kernel(unittest.TestCase):
    """The Lean text. A wrong fact is refused, and the instructions of the importer are those of the theorems."""

    def verdict(self, name):
        graphs, made = test_memory.documents(name, *CASES[name][:2])
        try:
            region_memory.check(region_memory_search.compose(graphs, made), graphs, made, timeout=fx.COMMAND_LIMIT)
        except region_memory_search.Failure:
            return "no proof"
        except region_program.Rejected as exc:
            return "rejected" if "Lean rejected" in str(exc) else str(exc)
        return "proved"

    def test_a_search_with_wrong_facts_gets_no_proof(self):
        """The search is not trusted. Here it believes one source of a join, and the kernel asks for both."""
        def first(facts, x, constant=None):
            return x, tuple(b if b in ("0", "1") else i for i, b in enumerate(facts[0][1]))
        for name in ("two_smax_one", "flow_phi_one"):
            self.assertNotEqual(self.verdict(name), "proved", name)
            with patch.object(region_flow_search, "own", first):
                self.assertEqual(self.verdict(name), "rejected", name)

    def program(self, text):
        lines = form_cases.lines(text, "%x", "i32", False)
        graphs, made = test_memory.documents("f", lines, lines)
        sides, _ = region_memory.programs(graphs, made)
        rows = sides["old"].blocks[0][0]
        first = next(k for k, x in enumerate(rows) if x[0] == "access" or x[2][0] == "op")
        return rows, first

    @staticmethod
    def shown(rows):
        def one(x):
            if x[0] == "access":
                e = x[1]
                return (f".access {{ kind := .load, place := .space {e['place'][1]}, aw := {e['aw']}, addr := {e['addr']}, size := {e['size']}, "
                        f"align := {e['align']}, w := {e['w']}, reg := {e['reg']} }}")
            return f".pure (.det {region_program.lean_inst(x)})"
        return "[" + ", ".join(map(one, rows)) + "]"

    def test_the_program_has_the_expansions_of_the_theorems(self):
        """`IndexedLoad.expand` in GMIR/MemoryForms.lean and `MemoryEffect.vector` in GMIR/MemoryVector.lean are what the importer makes."""
        # The number of the defining instruction (`origin`) has no effect on a run.
        body = ["def bare : MemoryInst → MemoryInst | .access e => .access { e with origin := 0 } | i => i"]
        for form, pre in (("pre", "true"), ("post", "false")):
            rows, k = self.program(f"%r, %u = {form} i32 s32 %p, 4")
            total, (_, e) = rows[k:k + 2]
            base, offset = (x[1] for x in total[2][3])
            body.append(f"example : (IndexedLoad.expand {{ load := {{ kind := .load, place := .space {e['place'][1]}, aw := {e['aw']}, "
                        f"addr := {base}, size := {e['size']}, align := {e['align']}, w := {e['w']}, reg := {e['reg']} }}, offset := {offset}, "
                        f"next := {total[1]}, pre := {pre} }}).map bare = {self.shown(rows[k:k + 2])} := by rfl")
        for n, w, more in ((2, 32, ""), (4, 16, ", align 4"), (4, 8, "")):
            lines = form_cases.lines(f"%v = vload {n} i{w} %p{more}", "%x", "i32", False)
            graphs, made = test_memory.documents("f", lines, lines)
            sides, _ = region_memory.programs(graphs, made)
            body += map(vector_list, sides.values())
        test_memory.Theorems().lean("\n".join(body))


class Theorems(test_memory.Theorems):
    FILES = ("MemoryMerge", "MemoryFlow", "MemoryContext", "MemoryForms", "MemorySim", "MemoryLoad")


if __name__ == "__main__":
    unittest.main()
