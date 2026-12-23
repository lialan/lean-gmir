"""Loads, extensions and memory operands in the function theorem (28B01 to 28B08).

The production classes run the pairs of load_cases.py through `gmir diff` and strict replay. Each verdict is compared
with `run`, an interpreter of the MIR text from LangRef and GenericOpcode.md that uses nothing of the pipeline.
`Reader`, `Views` and `Kernel` test the trusted importer and the Lean text.
"""
import itertools
import json
from pathlib import Path
import random
import re
import tempfile
import unittest
from unittest.mock import patch

import flag_cases
import load_cases
import memory_cases
import region_fixtures as fx
import region_load_search
import region_memory
import region_memory_search
import region_program
import region_replay
import test_memory
from region_choice import lean_site
from test_memory import FRAME, State, allowed, width
from test_region_report import environment, replay
from test_regions import gmir

CASES = load_cases.build()
# The bytes that 28B05 names, and the bytes next to the ends of the ranges of 28B06.
EDGES = (0x80, 0xff, 0x00, 0x7f, 0x81, 0x40)


def select(*ids):
    names = [n for i in ids for n in load_cases.ID[i]]
    return {n: c for n, c in CASES.items() if any(n == x or x[-1] == "*" and n.startswith(x[:-1]) for x in names)}


def signed(x, bits):
    return x - (1 << bits) if x >> bits - 1 else x


def free(line):
    """The number of high bits without a rule that this line produces, or 0."""
    if m := re.search(r"_\(i(\d+)\) = G_LOAD .* \(load \(s(\d+)\)", line) or re.search(r"_\(i(\d+)\) = G_ANYEXT %\d+\(i(\d+)\)", line):
        return int(m[1]) - int(m[2])
    return 0


def run(lines, state, picks):
    """(result register or None, bytes outside the frame), or "undefined". `picks` gives the high bits without a rule."""
    regs, picks = {}, iter(picks)
    for line in lines[1:]:
        extra = next(picks) if free(line) else 0
        if line.startswith("S_ENDPGM"):
            kept = {k: v for k, v in state.cells.items() if not (k[0] == 5 and 0x8000 <= k[1] < 0x9000)}
            return regs[line.split()[-1]], kept
        if line.startswith("$"):
            regs[line.split()[0]] = regs[re.search(r"%\d+", line)[0]]
            continue
        if m := re.fullmatch(r"(?:(%\d+):_\(i(\d+)\) = )?G_(LOAD|ZEXTLOAD|SEXTLOAD|STORE) (?:(%\d+)\(i\d+\), )?(%\d+)\(p(\d)\) :: "
                             r"\((?:load|store) \(s(\d+)\)(?: from unknown-address \+ \d+)?(?:, align (\d+))?(?:, addrspace \d)?\)", line):
            size = int(m[7]) // 8
            keys = state.access(int(m[6]), regs[m[5]], size, int(m[8] or size), 2 if m[3] == "STORE" else 1)
            if keys is None:
                return "undefined"
            if m[3] == "STORE":
                x = regs[m[4]]
                state.cells.update({k: None if x is None else x >> 8 * n & 255 for n, k in enumerate(keys)})
                continue
            found = [state.cells.get(k) for k in keys]
            value = None if None in found else sum(b << 8 * k for k, b in enumerate(found))
            if value is not None:
                value = signed(value, 8 * size) % (1 << int(m[2])) if m[3] == "SEXTLOAD" else value | extra << 8 * size
            regs[m[1]] = value
            continue
        name, ty, text = re.fullmatch(r"(%\d+):_\((\w+)\) = (.*)", line).groups()
        w, op, args = width(ty), re.search(r"COPY|G_[A-Z_]+", text)[0], re.findall(r"%\d+", text)
        values = [regs[x] for x in args]
        if op == "COPY" and not args:
            regs[name] = state.inputs[text.split()[1]] % (1 << w)
            continue
        if op == "G_CONSTANT":
            regs[name] = int(text.split()[-1]) % (1 << w)
            continue
        if op == "G_FRAME_INDEX":
            regs[name] = FRAME[int(re.search(r"%stack\.(\d+)", text)[1])][0]
            continue
        if None in values:
            regs[name] = None
            continue
        a, b = (*values, None)[:2]
        last = int(re.search(r"\d+$", text)[0]) if op == "G_SEXT_INREG" else None
        narrow = int(re.search(r"\(i(\d+)\)", text)[1]) if op in ("G_SEXT", "G_ANYEXT") else None
        if op in ("G_SHL", "G_LSHR", "G_ASHR") and b >= w:
            regs[name] = None
            continue
        regs[name] = {
            "COPY": lambda: a, "G_ZEXT": lambda: a, "G_TRUNC": lambda: a, "G_ANYEXT": lambda: a | extra << narrow,
            "G_SEXT": lambda: signed(a, narrow), "G_SEXT_INREG": lambda: signed(a % (1 << last), last),
            "G_AND": lambda: a & b, "G_OR": lambda: a | b, "G_ADD": lambda: a + b, "G_PTR_ADD": lambda: a + b,
            "G_SUB": lambda: a - b, "G_SHL": lambda: a << b, "G_LSHR": lambda: a >> b, "G_ASHR": lambda: signed(a, w) >> b,
            "G_UMIN": lambda: min(a, b), "G_ICMP": lambda: int(a < b)}[op]() % (1 << w)
        assert op != "G_ICMP" or "(ult)" in text


def outcomes(lines, inputs, cells, rights, guesses=None):
    """The results for each choice of the high bits, or only for the choices in `guesses` and the simple ones."""
    lines = [x for x in lines if not x.startswith("stack: ")]
    sizes = [n for n in map(free, lines) if n]
    if guesses is None:
        assert sum(sizes) <= 16, sizes
        picks = itertools.product(*(range(1 << n) for n in sizes))
    else:
        picks = itertools.product(*(sorted({0, 1, (1 << n) - 1, *(g % (1 << n) for g in guesses)}) for n in sizes))
    return [run(lines, State(inputs, cells, rights), p) for p in picks]


class LoadPairs(test_memory.MemoryPairs):
    """`IDS` selects the pairs of one class."""

    @classmethod
    def setUpClass(cls):
        with patch.object(test_memory, "select", select):
            super().setUpClass()

    def test_the_verdicts_agree_with_langref(self):
        rng, places = random.Random(28), (0x1000, 0x1004, 0x1008, 0x100c, 0x1001, 0x2000)
        for name, (source, target, expected) in self.cases.items():
            if expected == flag_cases.PROVED:
                with self.subTest(name):
                    defined = 0
                    for k in range(240):
                        inputs = {place: rng.choice(places) if ty[0] == "p" else rng.choice((0, 1, 0xff, rng.getrandbits(32)))
                                  for ty, place in memory_cases.INPUTS.values()}
                        inputs["$vgpr1"] = inputs["$vgpr0_vgpr1"] >> 32
                        cells = {(s, a): EDGES[k % 6] if k < 60 else rng.randrange(256)
                                 for s in (0, 3, 5) for a in (*range(0x0ff0, 0x1030), *range(0x2000, 0x2020))}
                        rights = dict.fromkeys(cells, 2)
                        if k % 2:
                            # Only the bytes that the source uses.
                            probe = State(inputs, cells, rights)
                            body = [x for x in source if not x.startswith("stack: ")]
                            run(body, probe, [0] * len(body))
                            rights = {}
                            for key, need in probe.touched:
                                rights[key] = max(rights.get(key, 0), need)
                        for new in outcomes(target, inputs, cells, rights, ()):
                            # The high bits of the new result are the interesting choices of the source.
                            high = [] if new == "undefined" or new[0] is None else [new[0] >> 8, new[0] >> 16]
                            olds = outcomes(source, inputs, cells, rights, high)
                            self.assertTrue(any(allowed(old, new) for old in olds), (inputs, new))
                            defined += "undefined" not in olds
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
                    olds = outcomes(source, given, cells, rights)
                    news = outcomes(target, given, cells, rights, range(1, 256))
                    self.assertNotIn("undefined", olds)
                    self.assertTrue(any(not any(allowed(old, new) for old in olds) for new in news), given)


class Bytes(LoadPairs, unittest.TestCase):
    """28B01 to 28B03: byte order, the number of bytes and the alignment."""
    IDS = ("28B01", "28B02", "28B03")

    def test_the_reason_of_a_refutation_is_the_access(self):
        """The registers of `wide_read` have equal values. The new side reads bytes that the old side does not read."""
        for name in ("wide_read", "wide_read_aligned", "align_raised", "align_raised_word", "extending_new", "any_extending_new"):
            self.assertEqual(self.rows[name]["function"]["ends"], dict(old="returns", new="undefined"), name)
        rows = json.loads((self.evidence("wide_read") / "refutation.json").read_bytes())["memory"]["rows"]
        self.assertEqual([size for _, _, size, _ in rows], [1])

    def test_the_effect_reads_the_memory_type(self):
        for name, sizes in (("wide_read", [1, 4]), ("narrow_read", [4, 1]), ("narrow_read_half", [4, 2])):
            found = []
            for side in ("old", "new"):
                graph = json.loads((self.evidence(name) / f"graph.{side}.json").read_bytes())
                found += [e["size"] for e in region_memory.effects(graph).values()]
            self.assertEqual(found, sizes, name)


class Operands(LoadPairs, unittest.TestCase):
    """28B04: missing, contradictory, unknown and multiple memory operands, and each address space."""
    IDS = ("28B04",)
    REASON = dict(missing="missing-memory-operand", two="multiple-memory-operands", two_different="multiple-memory-operands",
                  other_space="contradictory-memory-operand", no_space="contradictory-memory-operand",
                  store_operand="contradictory-memory-operand", equal_size="contradictory-memory-operand",
                  too_wide="contradictory-memory-operand", unknown_size="unmodeled-memory-operand",
                  bit="unmodeled-memory-width", target_flag="unmodeled-memory-attribute",
                  dereferenceable="unmodeled-memory-attribute", invariant="unmodeled-memory-attribute",
                  volatile="volatile-effect", atomic="atomic-effect")

    def test_each_gap_has_a_name(self):
        for name, reason in self.REASON.items():
            for suffix in ("", "_new"):
                row = self.rows[f"operand_{name}{suffix}"]
                self.assertEqual(row["status"], "UNSUPPORTED", (name, row))
                self.assertIn(reason, row["function"]["reason"], name)


class Extensions(LoadPairs, unittest.TestCase):
    """28B05: a load and its extension, also with the registers of real AMDGPU tests."""
    IDS = ("28B05",)


class Ranges(LoadPairs, unittest.TestCase):
    """28B06: known bits, ranges and sign bits of the value that one load gave."""
    IDS = ("28B06",)

    def test_changed_facts_are_rejected(self):
        def flip(d):
            rows = [r for m in d["memories"] for r in m["bits"]]
            self.assertTrue(rows)
            for r in rows:
                r["bits"] = " ".join("1" if b == "0" else b for b in r["bits"].split(" "))
        self.rejected("range_after_store", "memory.json", flip, "Lean rejected")

        def word(d):
            next(r for m in d["memories"] for r in m["bits"])["bits"] = "0 sorry"
        self.rejected("range_after_store", "memory.json", word, "memory bits")

        def drop(d):
            for m in d["memories"]:
                m["bits"] = []
        self.rejected("range_after_store", "memory.json", drop, "Lean rejected")

    def test_the_counterexample_of_a_small_mask(self):
        """28B06: without the mask 127, a byte with the bit 0x80 has another result."""
        doc = json.loads((self.evidence("mask_zero_small") / "refutation.json").read_bytes())
        (_, _, byte), = doc["memory"]["cells"]
        self.assertTrue(byte & 0x80)


class HighBits(LoadPairs, unittest.TestCase):
    """28B07: the high bits without a rule."""
    IDS = ("28B07",)

    def test_a_changed_extension_is_rejected(self):
        def zero(d):
            row = next(x for x in d["instrs"] if region_memory.is_access(x))
            row["opKey"] = row["opKey"].replace("G_LOAD", "G_ZEXTLOAD")
        self.rejected("zero_to_any", "graph.new.json", zero, "graph.")


class Repeated(LoadPairs, unittest.TestCase):
    """28B08: two loads of one address."""
    IDS = ("28B08",)

    def test_the_reasons(self):
        self.assertIn("volatile-effect", self.rows["repeat_volatile"]["function"]["reason"])
        self.assertIn("uninitialized-memory", self.rows["repeat_uninitialized"]["function"]["reason"])


class Reader(unittest.TestCase):
    """The importer. No Lean."""

    def effect(self, line):
        lines = load_cases.lines(line, "%x")
        graphs, _ = test_memory.documents("f", lines, lines)
        return next(iter(region_memory.effects(graphs["old"]).values()))

    def test_each_field_comes_from_the_operand(self):
        for line, extend, size, align in (
                ("%r = load i32 s8 %p", "any", 1, 1), ("%r = zload i32 s16 %p, align 1", "zero", 2, 1),
                ("%r = sload i64 s32 %p", "sign", 4, 4), ("%r = load i32 %p", "none", 4, 4),
                ("%r = zload i32 s8 %p, align 4", "zero", 1, 4)):
            e = self.effect(line)
            self.assertEqual((e["kind"], e["extend"], e["size"], e["align"]), ("load", extend, size, align), line)

    def test_each_pair_belongs_to_an_acceptance_id(self):
        self.assertEqual(set(select(*load_cases.ID)), set(CASES))
        self.assertEqual(sorted(load_cases.ID), [f"28B0{k}" for k in range(1, 9)])
        self.assertEqual({i for c in (Bytes, Operands, Extensions, Ranges, HighBits, Repeated) for i in c.IDS}, set(load_cases.ID))


class Views(unittest.TestCase):
    """Two names of one register: when the order of the accesses makes them harmless (region_graph.Builder.separate)."""
    READ = "%0:_(p1) = COPY $vgpr0_vgpr1"
    LOAD = "%1:_(i32) = G_LOAD %0(p1) :: (load (s32), addrspace 1)"
    WRITE = "$vgpr0 = COPY %1(i32)"
    RET = "S_ENDPGM 0, implicit $vgpr0"

    def unknown(self, *lines):
        graph = region_replay.project(memory_cases.module(dict(f=list(lines))), "f", "old")[2].doc
        return [x["detail"] for x in graph["unknowns"] if x["kind"] == "register-alias"]

    def test_reads_before_the_first_write(self):
        self.assertEqual(self.unknown("bb.0:", self.READ, self.LOAD, self.WRITE, self.RET), [])
        other = "%2:_(i32) = COPY $vgpr1"
        self.assertEqual(self.unknown("bb.0:", self.READ, other, self.LOAD, self.WRITE, self.RET), [])

    def test_each_other_order_is_a_gap(self):
        again = "%2:_(p1) = COPY $vgpr0_vgpr1"
        wide = "$vgpr0_vgpr1 = COPY %0(p1)"
        one, two = "successors: %bb.1", "successors: %bb.1, %bb.2"
        cond = ["%3:_(i1) = G_ICMP intpred(eq), %1(i32), %1"]
        for name, lines in dict(
                read_after_write=["bb.0:", self.READ, self.LOAD, self.WRITE, again, self.RET],
                read_in_another_block=["bb.0:", one, self.READ, self.LOAD, "G_BR %bb.1", "bb.1:", again, self.WRITE, self.RET],
                both_written=["bb.0:", self.READ, self.LOAD, self.WRITE, wide, self.RET],
                other_view_returned=["bb.0:", self.READ, self.LOAD, self.WRITE, "S_ENDPGM 0, implicit $vgpr0_vgpr1"],
                one_path=["bb.0:", two, self.READ, self.LOAD, *cond, "G_BRCOND %3(i1), %bb.2", "G_BR %bb.1", "bb.1:",
                          "successors: %bb.2", self.WRITE, "bb.2:", self.RET],
                entry_in_a_loop=["bb.0:", "successors: %bb.0, %bb.1", self.READ, self.LOAD, *cond, "G_BRCOND %3(i1), %bb.0",
                                 "G_BR %bb.1", "bb.1:", self.WRITE, self.RET]).items():
            with self.subTest(name):
                self.assertTrue(self.unknown(*lines))


    @fx.real_library_check
    def test_a_function_without_memory(self):
        """The condition also holds for a function that only calculates."""
        def body(shift):
            return ["bb.0:", "%0:_(i64) = COPY $vgpr0_vgpr1", f"%1:_(i64) = G_CONSTANT i64 {shift}", "%2:_(i64) = G_LSHR %0, %1(i64)",
                    "%3:_(i32) = G_TRUNC %2(i64)", "$vgpr0 = COPY %3(i32)", self.RET]
        plain = ["bb.0:", "%0:_(i64) = COPY $vgpr0_vgpr1", "%3:_(i32) = G_TRUNC %0(i64)", "$vgpr0 = COPY %3(i32)", self.RET]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "before.mir").write_text(memory_cases.module(dict(same=body(0), other=body(1))))
            (root / "after.mir").write_text(memory_cases.module(dict(same=plain, other=plain)))
            done = gmir("diff", root / "before.mir", root / "after.mir", "--forward", "--output", root / "out", env=environment({}))
            self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
            rows = json.loads((root / "out/report.json").read_text())["functions"]
            self.assertEqual({n: (r["status"], r["scope"]) for n, r in rows.items()},
                             dict(same=("PROVED", "Function"), other=("REFUTED", "Function")))
            code, answer, err = replay(root / "out")
            self.assertEqual((code, answer and answer["status"]), (0, "ACCEPTED"), err)


@fx.real_library_check
class Kernel(unittest.TestCase):
    """The Lean text. A wrong fact or a wrong effect is refused."""

    def verdict(self, name):
        graphs, made = test_memory.documents(name, *CASES[name][:2])
        try:
            region_memory.check(region_memory_search.compose(graphs, made), graphs, made, timeout=300)
        except region_memory_search.Failure:
            return "no proof"
        except region_program.Rejected as exc:
            return "rejected" if "Lean rejected" in str(exc) else str(exc)
        return "proved"

    def test_a_search_with_wrong_facts_gets_no_proof(self):
        """The search is not trusted. Here it believes a wrong rule, and the kernel does not."""
        real = region_load_search.fact

        def zeros(inst, look):
            found = real(inst, look)
            return found and (found[0], tuple("0" if b == "?" else b for b in found[1]))
        self.assertEqual(self.verdict("zero_to_any"), "no proof")
        with patch.object(region_load_search, "fact", zeros):
            self.assertEqual(self.verdict("zero_to_any"), "rejected")
        # A mask that is too small, as if each AND kept its operand.
        with patch.dict(region_load_search.BITS, G_AND=lambda a, b: a):
            self.assertEqual(self.verdict("mask_zero_small"), "rejected")
            self.assertEqual(self.verdict("mask_sign"), "rejected")

    def test_the_register_width_is_not_the_size(self):
        """A consistent proof about a load of two bytes has another program than the graph."""
        name, real = "any_to_zero", region_memory.access

        def wide(ins, frames, choices):
            e = real(ins, frames, choices)
            return dict(e, value=dict(e["value"], type="i16"), size=2)
        graphs, made = test_memory.documents(name, *CASES[name][:2])
        with patch.object(region_memory, "access", wide):
            text, *_ = region_memory.render(region_memory_search.compose(graphs, made), graphs, made)
        _, *rest = region_memory.render(region_memory_search.compose(graphs, made), graphs, made)
        with self.assertRaisesRegex(region_program.Rejected, "different old program"):
            region_memory.checked((text, *rest), "", 300)

    def test_the_program_has_the_expansion_of_the_effect(self):
        """`MemoryEffect.expand` in GMIR/MemoryLoad.lean, about which `expand_runs` is a theorem, is what the importer makes."""
        body = []
        for line, extend in (("%r = load i32 s8 %p", "any"), ("%r = zload i32 s16 %p", "zero"), ("%r = sload i64 s8 %l", "sign")):
            lines = load_cases.lines(line, "%x")
            graphs, made = test_memory.documents("f", lines, lines)
            sides, _ = region_memory.programs(graphs, made)
            (_, e), extension = next((a, b) for a, b in itertools.pairwise(sides["old"].blocks[0][0]) if a[0] == "access")
            w, reg = (extension[2], extension[3]) if extend == "any" else extension[:2]
            effect = (f"kind := .load, place := .space {e['place'][1]}, aw := {e['aw']}, addr := {e['addr']}, size := {e['size']}, "
                      f"align := {e['align']}, origin := {e['origin']}")
            body.append(f"example : MemoryEffect.expand {{ {effect}, w := {w}, reg := {reg}, extend := .{extend} }} {e['reg']} = "
                        f"some [.access {{ {effect}, w := {e['w']}, reg := {e['reg']} }}, .pure ({lean_site(extension)})] := rfl")
        test_memory.Theorems().lean("\n".join(body))


class Theorems(test_memory.Theorems):
    FILES = ("LoadFacts", "MemoryLoad", "MemorySim")


if __name__ == "__main__":
    unittest.main()
