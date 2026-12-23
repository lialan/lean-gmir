"""Bit-level composition (Phase 2.6, M02): semantics, Lean text, import, function theorems, refutations, replay.

The reference in this file uses nothing of the pipeline: a value is a string of bits, the least significant bit
first. A merge joins the strings, an unmerge and an extraction cut them, an insertion replaces a part.
"""
import itertools
from pathlib import Path
import re
import tempfile
import unittest

import bit_cases
import region_fixtures as fx
import legal_pairs
from mir import Invalid
from region_core.canon import loads
from region_core.exec import POISON
import region_graph
import region_program
import region_semantics
from slots import each, slot
import test_flags
from test_choice_production import run_texts

SHARDS = 6
AXIOMS = ["Classical.choice", "Quot.sound", "propext"]


def bits(x, w):
    return format(x, f"0{w}b")[::-1]


def number(s):
    return int(s[::-1], 2)


def reference(key, outs, ins, xs):
    """The results of one operation by its bit strings. None is poison: one poison operand poisons each result."""
    if None in xs:
        return (None,) * len(outs)
    name, _, at = key.partition(":")
    s = [bits(x, w) for x, w in zip(xs, ins)]
    if name == "G_MERGE_VALUES":
        return (number("".join(s)),)
    if name == "G_UNMERGE_VALUES":
        w = outs[0]
        return tuple(number(s[0][k * w:(k + 1) * w]) for k in range(len(outs)))
    if name == "G_EXTRACT":
        return (number(s[0][int(at):int(at) + outs[0]]),)
    if name == "G_INSERT":
        return (number(s[0][:int(at)] + s[1] + s[0][int(at) + ins[1]:]),)
    assert name == "G_BITCAST"
    return (number(s[0]),)


def shapes():
    """(key, result widths, operand widths) of each form at small widths."""
    for part, count in itertools.product((1, 2, 3, 4), (2, 3, 4)):
        if part * count <= 8:
            yield "G_MERGE_VALUES", (part * count,), (part,) * count
            yield "G_UNMERGE_VALUES", (part,) * count, (part * count,)
    for whole in range(2, 7):
        for part in range(1, whole):
            for at in range(whole - part + 1):
                yield f"G_EXTRACT:{at}", (part,), (whole,)
                yield f"G_INSERT:{at}", (whole,), (whole, part)
    for w in (1, 5, 8):
        yield "G_BITCAST", (w,), (w,)


def wide():
    """Forms at the widths of AMDGPU registers, with values at the limits."""
    yield "G_MERGE_VALUES", (64,), (32, 32)
    yield "G_MERGE_VALUES", (96,), (32, 32, 32)
    yield "G_UNMERGE_VALUES", (32, 32, 32, 32), (128,)
    yield "G_UNMERGE_VALUES", (8, 8), (16,)
    yield "G_EXTRACT:32", (32,), (64,)
    yield "G_EXTRACT:16", (32,), (64,)
    yield "G_INSERT:16", (64,), (64, 32)
    yield "G_INSERT:32", (128,), (128, 64)
    yield "G_BITCAST", (16,), (16,)


def domain(ins):
    """The values of each operand: all of them for one operand of at most 8 bits and for operands of at most 4 bits."""
    return [list(range(1 << w)) if w <= 4 or len(ins) == 1 and w <= 8 else samples(w) for w in ins]


def samples(w):
    return sorted({(x + d) % (1 << w) for x in (0, 1 << w - 1, 1 << w // 2, 0x5A5A5A5A) for d in (-1, 0, 1)})


class Semantics(unittest.TestCase):
    def test_the_executor_agrees_with_the_bit_strings(self):
        for key, outs, ins in [*shapes(), *wide()]:
            run = region_semantics.function(key, (), tuple(f"i{w}" for w in ins), tuple(f"i{w}" for w in outs))
            for xs in itertools.product(*(range(1 << w) if w <= 6 else values for w, values in zip(ins, domain(ins)))):
                with self.subTest(key=key, ins=ins, xs=xs):
                    self.assertEqual(run(*xs), reference(key, outs, ins, xs))

    def test_one_poison_operand_poisons_each_result(self):
        """D18: no part of a poison value is defined, and a merge or an insertion with a poison part is poison."""
        for key, outs, ins in [*shapes(), *wide()]:
            run = region_semantics.function(key, (), tuple(f"i{w}" for w in ins), tuple(f"i{w}" for w in outs))
            for k in range(len(ins)):
                with self.subTest(key=key, ins=ins, poison=k):
                    self.assertEqual(run(*(POISON if i == k else 1 for i in range(len(ins)))), (POISON,) * len(outs))

    def test_the_shape_is_checked(self):
        """MachineVerifier: equal parts that fill the whole; a smaller part inside the whole; equal sizes."""
        good = [("G_UNMERGE_VALUES", ["i32", "i32"], ["i64"]), ("G_UNMERGE_VALUES", ["i8"] * 3, ["i24"]),
                ("G_EXTRACT:32", ["i32"], ["i64"]), ("G_INSERT:0", ["i64"], ["i64", "i32"]),
                ("G_BITCAST", ["i32"], ["i32"]), ("G_MERGE_VALUES", ["i96"], ["i32"] * 3)]
        bad = [("G_UNMERGE_VALUES", ["i32", "i16"], ["i48"]), ("G_UNMERGE_VALUES", ["i32", "i32"], ["i96"]),
               ("G_UNMERGE_VALUES", ["i32"], ["i32"]), ("G_EXTRACT:33", ["i32"], ["i64"]),
               ("G_EXTRACT:0", ["i64"], ["i64"]), ("G_EXTRACT:x", ["i8"], ["i64"]), ("G_INSERT:40", ["i64"], ["i64", "i32"]),
               ("G_INSERT:0", ["i64"], ["i32", "i32"]), ("G_INSERT:0", ["i32"], ["i32", "i32"]),
               ("G_BITCAST", ["i32"], ["i64"]), ("G_MERGE_VALUES", ["i64"], ["i32", "i16"])]
        for key, outs, ins in good:
            region_graph.check_operands(key, outs, ins)
        for key, outs, ins in bad:
            with self.subTest(key=key, outs=outs, ins=ins), self.assertRaises(Invalid):
                region_graph.check_operands(key, outs, ins)


def instrs(lines):
    return region_graph.graph_of(fx.module({"f": fx.number(lines)}), "f", "old").doc["instrs"]


class Import(unittest.TestCase):
    """The MIR forms of the model pin, and the forms that stay outside the model."""

    def only(self, lines, op):
        found = [x for x in instrs(lines) if x["opKey"].startswith(op)]
        self.assertEqual(len(found), 1, found)
        return found[0]

    def test_the_offset_is_part_of_the_key(self):
        ins = self.only(["%x:_(i64) = COPY $vgpr0_vgpr1", "%r:_(i32) = G_EXTRACT %x(i64), 32",
                         "$vgpr0 = COPY %r(i32)"], "G_EXTRACT")
        self.assertEqual((ins["opKey"], ins["defs"]), ("G_EXTRACT:32", ["i32"]))
        ins = self.only(["%x:_(i64) = COPY $vgpr0_vgpr1", "%y:_(i32) = COPY $vgpr2", "%r:_(i64) = G_INSERT %x(i64), %y(i32), 16",
                         "$vgpr0_vgpr1 = COPY %r(i64)"], "G_INSERT")
        self.assertEqual((ins["opKey"], ins["defs"], [r["type"] for r in ins["reads"]]), ("G_INSERT:16", ["i64"], ["i64", "i32"]))

    def test_an_unmerge_has_each_part(self):
        ins = self.only(["%x:_(i96) = COPY $vgpr0_vgpr1_vgpr2", "%a:_(i32), %b:_(i32), %c:_(i32) = G_UNMERGE_VALUES %x(i96)",
                         "$vgpr0 = COPY %c(i32)"], "G_UNMERGE_VALUES")
        self.assertEqual((ins["defs"], ins["effects"]), (["i32"] * 3, None))

    def test_a_scalar_bitcast_keeps_the_bits(self):
        """f16, bf16, f32 and f64 registers hold the bits of their width. The import gives them the integer type."""
        for fp, w in (("f16", 16), ("bf16", 16), ("f32", 32), ("f64", 64)):
            with self.subTest(fp):
                reg = "$vgpr0" if w <= 32 else "$vgpr0_vgpr1"
                lines = [f"%x:_(i32) = COPY $vgpr0", f"%t:_(i{w}) = G_TRUNC %x(i32)" if w < 32 else
                         f"%t:_(i{w}) = G_ZEXT %x(i32)" if w > 32 else "%t:_(i32) = COPY %x(i32)",
                         f"%f:_({fp}) = G_BITCAST %t(i{w})", f"%u:_(i{w}) = G_BITCAST %f({fp})",
                         f"%r:_(i32) = G_TRUNC %u(i{w})" if w > 32 else f"%r:_(i32) = G_ANYEXT %u(i{w})" if w < 32
                         else "%r:_(i32) = COPY %u(i32)", f"{reg[:6]} = COPY %r(i32)"]
                casts = [x for x in instrs(lines) if x["opKey"] == "G_BITCAST"]
                self.assertEqual([(x["defs"], x["effects"]) for x in casts], [([f"i{w}"], None)] * 2)

    def test_a_vector_bitcast_joins_its_lanes(self):
        """Lane 0 has the lowest bits, and it is the first part of the merge (stage Clanes of Phase 2.7)."""
        rows = instrs(["%x:_(<2 x i16>) = COPY $vgpr0", "%r:_(i32) = G_BITCAST %x(<2 x i16>)", "$vgpr1 = COPY %r(i32)"])
        self.assertEqual([x for x in rows if x["opKey"] == "G_BITCAST" or (x["effects"] or {}).get("unknowns")], [])
        merge, = [x for x in rows if x["opKey"] == "G_MERGE_VALUES"]
        self.assertEqual((merge["defs"], [r["type"] for r in merge["reads"]]), (["i32"], ["i16", "i16"]))
        lanes = [x["id"] + "#0" for x in rows if x["defs"] == ["i16"]]
        self.assertEqual([r["def"] for r in merge["reads"]], lanes)
        self.assertEqual([lane.partition("~")[2] for lane in lanes], ["0#0", "1#0"])

    def test_formats_outside_the_model(self):
        """An operation that reads the format, a vector bitcast to a format, and a bitcast without a change of type."""
        lines = ["%x:_(i32) = COPY $vgpr0", "%f:_(f32) = G_BITCAST %x(i32)", "%g:_(f32) = G_ADD %f, %f",
                 "%r:_(i32) = G_BITCAST %g(f32)", "$vgpr0 = COPY %r(i32)"]
        add = self.only(lines, "G_ADD")
        self.assertEqual(add["effects"]["unknowns"], ["unmodeled-type"])
        # test_vector_ops.py has the bitcasts of integer vectors.
        lines = ["%x:_(<2 x f16>) = COPY $vgpr0", "%r:_(i32) = G_BITCAST %x(<2 x f16>)", "$vgpr0 = COPY %r(i32)"]
        # Each lane has its own bitcast with the gap, and the merge has lane 0 in the low bits.
        casts = [x for x in instrs(lines) if x["opKey"].startswith("G_BITCAST")]
        self.assertEqual([(x["defs"], [(r["def"], r["type"]) for r in x["reads"]], x["effects"]["unknowns"]) for x in casts],
                         [(["i16"], [(f"bb.0/0~{k}#0", "f16")], ["unmodeled-type"]) for k in range(2)])
        merge = self.only(lines, "G_MERGE_VALUES")
        self.assertEqual((merge["id"], merge["defs"], merge["reads"]),
                         ("bb.0/1", ["i32"], [{"def": x["id"] + "#0", "type": "i16"} for x in casts]))
        lines = ["%x:_(<2 x i16>) = COPY $vgpr0", "%r:_(f32) = G_BITCAST %x(<2 x i16>)", "$vgpr1 = COPY %r(f32)"]
        self.assertIn("unmodeled-type", self.only(lines, "G_BITCAST")["effects"]["unknowns"])
        with self.assertRaises(Invalid):
            instrs(["%x:_(i32) = COPY $vgpr0", "%r:_(i32) = G_BITCAST %x(i32)", "$vgpr0 = COPY %r(i32)"])


class Rendered(test_flags.Comparison, unittest.TestCase):
    """The Lean text of the function theorem, evaluated by Lean, against the bit strings."""

    def test_the_text_agrees_with_the_bit_strings(self):
        body = ["def shown {w : Nat} (x : Expr w) (e : Env) : String :=",
                '  match x.eval e with | .poison => "p" | .val y => toString y.toNat',
                "def values (w : Nat) (xs : List Nat) : List (Value w) := .poison :: xs.map (.val <| BitVec.ofNat w ·)"]
        jobs = []
        for key, outs, ins in [*shapes(), *wide()]:
            args = [("in", k, w) for k, w in enumerate(ins)]
            values = domain(ins)
            names = [f"x{k}" for k in range(len(ins))]
            env = "(fun _ _ => .poison)"
            for k, w in enumerate(ins):
                env = f"(Regs.set {env} {w} {k} x{k})"
            for slot, out in enumerate(outs):
                if key == "G_BITCAST":
                    text = region_program.lean_atom(args[0])  # The Lean instruction is the copy of its operand.
                elif key == "G_UNMERGE_VALUES":
                    text = region_program.lean_expr(("op", f"{key}#{slot}", out, args))
                else:
                    text = region_program.lean_expr(("op", key, out, args))
                inner = f"[shown ({text} : Expr {out}) (Regs.env {env})]"
                for name, w, xs in reversed(list(zip(names, ins, values))):
                    inner = f"(values {w} {xs}).flatMap fun {name} => {inner}"
                body.append(f'run_cmd Lean.logInfo (" ".intercalate ({inner}))')
                jobs.append((key, outs, ins, slot, list(itertools.product(*([None, *xs] for xs in values)))))
        rows = [x.partition("info: ")[2] or x for x in self.lean("\n".join(body)) if x.strip()]
        self.assertEqual(len(rows), len(jobs))
        for (key, outs, ins, slot, points), row in zip(jobs, rows, strict=True):
            seen = row.split()
            self.assertEqual(len(seen), len(points), (key, ins))
            for xs, value in zip(points, seen, strict=True):
                want = reference(key, outs, ins, xs)[slot]
                self.assertEqual(value, "p" if want is None else str(want), (key, ins, slot, xs))

    def test_the_width_polymorphic_theorems_are_checked(self):
        """GMIR/Fields.lean: the round trips for each width, with the standard axioms only."""
        names = ["extract_insert", "extract_insert_outside", "merge_parts", "part_merge", "getLsbD_insertWord"]
        out = "\n".join(self.lean("\n".join(f"#print axioms GMIR.{n}" for n in names)))
        found = {n: set(a.split(", ")) for n, a in re.findall(r"'GMIR\.(\w+)' depends on axioms: \[([^]]*)\]", out)}
        self.assertEqual(found.keys(), set(names), out)
        for name, axioms in found.items():
            self.assertLessEqual(axioms, {"propext", "Classical.choice", "Quot.sound"}, name)


@fx.real_library_check
class Functions(legal_pairs.Verified, unittest.TestCase):
    """D11 to D20 and 27B01: each pair of bit_cases.py through `gmir diff` and strict replay, as MIR that LLVM accepts."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        cls.cases = bit_cases.build()
        names = list(cls.cases)

        def shard(k):
            return run_texts(cls.root / str(k), [legal_pairs.text({n: cls.cases[n][s] for n in names[k::SHARDS]}) for s in (0, 1)])
        parts = each(shard, range(SHARDS))
        cls.enterClassContext(slot())  # The tests of this class are one more job.
        cls.rows = {n: r for rows, _ in parts for n, r in rows.items()}
        cls.replays = {x["evidence"].split("/")[-1].split("-", 1)[1]: x for _, found in parts for x in found}

    def test_each_pair_has_its_function_verdict(self):
        self.assertEqual(sorted(self.rows), sorted(self.cases))
        for name, (_, _, want) in self.cases.items():
            with self.subTest(name):
                row = self.rows[name]
                self.assertEqual((row["status"], row["scope"]), (want, "Function"), (row.get("reason"), row["regions"]))
                self.assertEqual(row["function"]["status"], want)
                self.assertEqual(row["function"]["axioms"], AXIOMS)
                # A function with a choice site has the claim of the choice model (docs/phase26/choices.md).
                claim = "GMIR.{0}.Refines {1}.old {1}.new".format(
                    "ChoiceProgram" if name.startswith("undef_") else "Program",
                    "Composition" if want == "PROVED" else "Refutation")
                self.assertEqual(row["function"]["theorem"], claim if want == "PROVED" else "¬ " + claim)

    def test_strict_replay_decides_again(self):
        for name, (_, _, want) in self.cases.items():
            with self.subTest(name):
                answer = self.replays[name]
                self.assertEqual((answer["status"], answer["claim"]["status"], answer["function"]["status"]),
                                 ("ACCEPTED", want, want))

    def test_both_parts_of_an_unmerge_cross_a_region_boundary(self):
        """The unchanged unmerge stands between two changed regions. The later one reads both of its parts."""
        self.assertGreaterEqual(len(self.rows["crossing"]["regions"]), 2)
        path, = self.root.glob("*/out/evidence/*-crossing")
        graph = loads((path / "graph.old.json").read_bytes())
        here, = [x for x in graph["instrs"] if x["opKey"] == "G_UNMERGE_VALUES"]
        numbers = region_program.program(graph).names
        parts = {(32, numbers[here["id"] + f"#{k}"]) for k in (0, 1)}
        steps = [s for b in loads((path / "composition.json").read_bytes())["blocks"] for s in b["steps"]]
        regions = [s for s in steps if s["kind"] == "region"]
        self.assertGreaterEqual(len(regions), 2)
        self.assertTrue(any(parts <= {(w, old) for w, old, _ in s["ins"]} for s in regions), [s["ins"] for s in regions])

    def test_each_acceptance_case_has_pairs(self):
        """docs/phase26/bit-composition.md lists these names. Each D case has the verdicts that it needs."""
        for case, (proved, refuted) in LEDGER.items():
            with self.subTest(case):
                for name in proved:
                    self.assertEqual(self.cases[name][2], "PROVED", name)
                for name in refuted:
                    self.assertEqual(self.cases[name][2], "REFUTED", name)
                self.assertTrue(proved or refuted)


# The acceptance cases of M02 and their pairs, as in docs/phase26/bit-composition.md.
LEDGER = {
    "D11": (["unmerge_merge_i64", "unmerge_merge_i64_back", "unmerge_merge_i96", "unmerge_merge_i128",
             "unmerge_merge_i24", "unmerge_merge_i16", "unmerge_merge_i2"], []),
    "D12": (["merge_unmerge", "merge_unmerge_i8", "merge_unmerge_i128"], []),
    "D13": ([], ["swap_merge", "swap_unmerge", "swap_middle"]),
    "D14": (["insert_extract", "insert_extract_i16"], []),
    "D15": (["insert_keeps_low", "insert_keeps_high", "inserts_commute"], []),
    "D16": ([], ["extract_offset_wrong", "insert_offset_wrong", "inserts_overlap"]),
    "D17": (["bitcast_f32", "bitcast_f32_back", "bitcast_f64", "bitcast_f16", "bitcast_bf16", "bitcast_observed"],
            ["bitcast_wrong_half"]),
    "D18": (["merge_poison_removed", "bitcast_poison_kept", "undef_part_kept", "undef_part_narrowed"],
            ["merge_poison_added", "extract_poison_added", "insert_poison_added", "bitcast_poison_added",
             "undef_part_expanded"]),
    "D19": (["llvm_and_s96", "llvm_or_s96", "llvm_xor_s96", "llvm_extract_s32_s64_offset32",
             "llvm_insert_s64_s32_offset16", "narrow_insert_s128", "crossing"], []),
    "D20": ([], ["llvm_and_s96_swapped", "llvm_and_s96_wrong_part", "llvm_extract_s32_s64_offset32_low",
                 "llvm_insert_s64_s32_offset16_mask", "narrow_insert_s128_wrong"]),
}


class Ledger(unittest.TestCase):
    def test_each_pair_is_in_the_ledger_once(self):
        listed = [n for proved, refuted in LEDGER.values() for n in (*proved, *refuted)]
        self.assertEqual(len(listed), len(set(listed)))
        self.assertEqual(sorted(listed), sorted(bit_cases.build()))


if __name__ == "__main__":
    unittest.main()
