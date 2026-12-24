"""Named scalar semantic checks for the shapes recorded in Phase 2.7, 27B17.

Compare the Lean evaluator and executor with independent LangRef and GenericOpcode definitions.
The historical report retains its original counts. It is read only.
"""
import json
import math
import unittest

import region_fixtures as fx
import choice_cases
import region_program
import test_bcore_semantics as oracle
import test_bits
import test_fields
import test_fixed_point
import test_flags
import test_multi_result
from generic_cases import operation
from explicit_semantics import execute
from region_core.exec import POISON
from explicit_semantics import Semantics
from test_scalar_forms import FAMILIES, FIXED, OPEN
from test_region_choice import entry_text, graph, program, registers
from test_scalar_pairs import OPERATIONS, icmp, inreg
from test_worker import check_jobs
from worker import call

RECORD = fx.ROOT / "docs/phase27/scalar-domains.json"
WIDE = (7, 24, 32, 64, 128)
PREDICATES = ("eq", "ne", "ugt", "uge", "ult", "ule", "sgt", "sge", "slt", "sle")
UNARY = ("ABS", "BITREVERSE", "BSWAP", "CTPOP", "CTLS", "CTLZ", "CTTZ", "CTLZ_ZERO_POISON", "CTTZ_ZERO_POISON",
         "CONSTANT_FOLD_BARRIER")
AMOUNT = ("SHL", "LSHR", "ASHR", "ROTL", "ROTR", "SSHLSAT", "USHLSAT")
RESIZE = ("TRUNC", "ZEXT", "SEXT", "TRUNC_SSAT_S", "TRUNC_SSAT_U", "TRUNC_USAT_U")
BINARY = ("ADD", "SUB", "MUL", "AND", "OR", "XOR", "ABDS", "ABDU", "SMIN", "SMAX", "UMIN", "UMAX", "SAVGCEIL", "UAVGCEIL",
          "SAVGFLOOR", "UAVGFLOOR", "SDIV", "UDIV", "SREM", "UREM", "SMULH", "UMULH", "SADDSAT", "UADDSAT", "SSUBSAT",
          "USUBSAT", "CLMUL", "CLMULH", "CLMULR")
BITS = ("G_MERGE_VALUES", "G_UNMERGE_VALUES", "G_EXTRACT", "G_INSERT", "G_BITCAST")
FIELDS = ("G_UBFX", "G_SBFX")
ASSERTIONS = ("G_ASSERT_ZEXT", "G_ASSERT_SEXT", "G_ASSERT_ALIGN")
FREE = ("G_IMPLICIT_DEF", "G_FREEZE", "G_ANYEXT")
# The evaluator of single statements has no such operation. Another test compares its Lean text with the reference.
OTHER_LEAN = {
    "G_CONSTANT_FOLD_BARRIER": "The program model renders it as a copy: test_the_barrier_is_a_copy",
    "G_BITCAST": "The program model renders it as a copy: test_bits.py Rendered",
    **dict.fromkeys(ASSERTIONS, "test_the_text_of_an_assertion_agrees"),
    **dict.fromkeys(FREE, "test_the_lean_executions_of_a_free_result_agree"),
    **dict.fromkeys(sorted(op for op in FIXED if "DIV" in op), "test_bcore_semantics.py Lean")}
# The operand widths of the complete domain, if they are not (8,) or (4, 4). LLVM has no 8-bit G_BSWAP.
COMPLETE = {"G_BSWAP": (16,), "G_SELECT": (1, 4, 4), "G_FSHL": (4, 4, 3), "G_FSHR": (4, 4, 3), "G_INSERT": (8, 4),
            **dict.fromkeys(FIELDS, (4, 3, 3)), **dict.fromkeys(FIXED, (4, 4, 1)), **dict.fromkeys(test_multi_result.CARRY, (4, 4, 1))}
DIVISIONS = {"G_SDIV", "G_UDIV", "G_SREM", "G_UREM", "G_SDIVREM", "G_UDIVREM"}


def shapes():
    """Yield (operation key, operand widths, result widths, domain name)."""
    for name, small, wide in (("complete", (4,), ()), ("limits", (), WIDE)):
        for op in BINARY:
            for w in small or wide:
                yield f"G_{op}", (w, w), (w,), name
        for op in AMOUNT:
            # The amount has its own width: one that cannot hold the width of the value, and wider ones.
            for w, a in [(4, 2), (4, 4), (4, 6)] if small else [(w, a) for w in wide for a in (5, 8, w)]:
                yield f"G_{op}", (w, a), (w,), name
        for op in ("FSHL", "FSHR"):
            for w, a in [(3, 4), (4, 3)] if small else [(w, a) for w in wide for a in (5, 8)]:
                yield f"G_{op}", (w, w, a), (w,), name
        for op in ("SCMP", "UCMP"):
            for w in small or wide:
                yield f"G_{op}", (w, w), (2,), name
        for p in PREDICATES:
            for w in small or wide:
                yield f"G_ICMP:{p}", (w, w), (1,), name
        for w in small or wide:
            yield "G_SELECT", (1, w, w), (w,), name
        for op in UNARY:
            for w in (8,) if small else wide:
                if op == "BSWAP" and w % 16:
                    continue
                out = 8 if op.startswith("CT") else w
                yield f"G_{op}", (w,), (out,), name
        if small:
            yield "G_BSWAP", (16,), (16,), "complete"
        for op in RESIZE:
            pairs = [(8, 4), (8, 1), (7, 3)] if small else [(24, 7), (32, 16), (64, 32), (128, 24)]
            if small and "EXT" in op:
                pairs += [(16, 8), (9, 8)]
            for big, little in pairs:
                yield f"G_{op}", *(((little,), (big,)) if "EXT" in op else ((big,), (little,))), name
        for w, n in [(8, 1), (8, 3), (8, 7)] if small else [(24, 7), (32, 8), (64, 32), (128, 96)]:
            yield f"G_SEXT_INREG:{n}", (w,), (w,), name
        for op in sorted(test_multi_result.PAIRS):
            div, carry = op in test_multi_result.DIVREM, op in test_multi_result.CARRY
            for w in small or (*(8,) * div, *wide):
                yield op, (w, w, *(1,) * carry), (w, w if div else 1), name
        for part, count in [(4, 2), (2, 4), (1, 8)] if small else [(8, 3), (16, 2), (32, 2), (32, 4), (64, 2)]:
            yield "G_UNMERGE_VALUES", (part * count,), (part,) * count, name
            yield "G_MERGE_VALUES", (part,) * count, (part * count,), name
        for whole, part in [(8, 4), (8, 1), (8, 7)] if small else [(24, 7), (32, 8), (64, 32), (128, 24)]:
            for at in sorted({0, 1, (whole - part) // 2, whole - part}):
                yield f"G_EXTRACT:{at}", (whole,), (part,), name
                if part < 7 or not small:
                    yield f"G_INSERT:{at}", (whole, part), (whole,), name
        for w in (8,) if small else (16, 32, 64, 128):
            yield "G_BITCAST", (w,), (w,), name
            for op in ASSERTIONS:
                # An alignment is a power of two, and its largest value has the exponent 62.
                for n in sorted({1 << min(n, 62) if op == "G_ASSERT_ALIGN" else n for n in (1, w // 2, w - 1)}):
                    yield f"{op}:{n}", (w,), (w,), name
        for w in small or wide:
            for op in FIELDS:
                yield op, (w, *((3, 3) if small else (32, 32))), (w,), name
            for op in FIXED:
                legal = oracle.scales(w, op[2] == "S")
                for scale in legal if small else (legal[0], legal[len(legal) // 2], legal[-1]):
                    for edge in ("", ":edge") if small else ("",):
                        yield f"{op}:{scale}{edge}", (w, w, 1), (w,), name


def reference(key, sizes, outs, args):
    """The results, with None for poison, or TRAP."""
    op, _, extra = key.partition(":")
    w = outs[0]
    if op in test_multi_result.PAIRS:
        found = test_multi_result.expected(op, sizes[0], args)
        return test_flags.TRAP if found == "trap" else tuple(found)
    if op in BITS:
        return test_bits.reference(key, outs, sizes, args)
    if op in ASSERTIONS:
        return (test_fields.REFERENCES[op](w, args, sizes, f", {extra}"),)
    if op in FIELDS:
        return (None if None in args else oracle.field(w, op == "G_SBFX", *args),)
    if op in FIXED:
        form, (scale, _, edge), up = (op[2] == "S", "DIV" in op, op.endswith("SAT")), extra.partition(":"), args[2]
        # A poison direction is no direction that a program can have. Then the operands alone decide about undefined behavior.
        if form[1] and not test_fixed_point.runs(form, w, int(scale), bool(edge), bool(up), *args[:2]):
            return test_flags.TRAP
        return (None if None in args else oracle.value(form, w, int(scale), bool(edge), bool(up), *args[:2]),)
    if op == "G_SELECT":
        c, a, b = args
        return (None if c is None else a if c else b,)
    if op in ("G_SSHLSAT", "G_USHLSAT") and args[1] is not None and args[1] >= w:
        return (None,)
    if op == "G_ICMP":
        found = icmp(w, args, sizes, f"intpred({extra})")
    elif op == "G_SEXT_INREG":
        found = inreg(w, args, sizes, f", {extra}")
    elif op == "G_CONSTANT_FOLD_BARRIER":
        found, = args
    elif op == "G_SEXT":
        found = None if args[0] is None else test_flags.signed(args[0], sizes[0]) % (1 << w)
    elif op in OPERATIONS:
        found = None if None in args else OPERATIONS[op](w, args, sizes)
        found = None if found is None else found % (1 << w)
    else:
        found = test_flags.value(op, [], w, args, sizes)
    return found if found == test_flags.TRAP else (found,)


def scenarios(key, sizes):
    """Each case has a semantic role in the independent definition below."""
    op = key.partition(":")[0]
    w = sizes[0]
    sign = 1 << (w - 1)
    if op in FIELDS:
        yield "sign bit", (sign, w - 1, 1)
        yield "empty field", (sign, 0, 0)
    elif op in FIXED:
        yield "floor", (1, 3, 0)
        yield "ceiling", (1, 3, 1)
    elif op in ASSERTIONS:
        yield "all promises hold", (0,)
        yield "misaligned" if op == "G_ASSERT_ALIGN" else "only sign bit", (1 if op == "G_ASSERT_ALIGN" else sign,)
    elif op[2:] in AMOUNT or op in ("G_FSHL", "G_FSHR"):
        base = (sign,) + (1,) * (len(sizes) - 2)
        yield "zero shift", (*base, 0)
        if w < 1 << sizes[-1]:
            yield "full shift", (*base, w)
    elif op == "G_SELECT":
        yield "ignore false poison", (1, 1, None)
        yield "ignore true poison", (0, None, 1)
    else:
        yield "sign boundary", (sign, *((1,) * (len(sizes) - 1)))
        if op in DIVISIONS or op.endswith("ZERO_POISON"):
            yield "zero divisor or zero count", (0,) * len(sizes)
    # A rounding direction is always defined.
    for k in range(len(sizes) - (op in FIXED)):
        yield f"poison operand {k}", tuple(None if i == k else 1 for i in range(len(sizes)))


def batches(jobs, limit=200000):
    """Indices of jobs whose texts fit in one request of the worker."""
    batch, size = [], 0
    for k, job in enumerate(jobs):
        n = len(json.dumps(job))
        if batch and (size + n > limit or len(batch) == 32):
            yield batch
            batch, size = [], 0
        batch.append(k)
        size += n
    yield batch


def compare():
    """(errors, record) over all shapes."""
    errors, record, jobs, wants = [], {}, [], []
    for key, sizes, outs, domain in shapes():
        execute = Semantics.function(key, (), tuple(f"i{w}" for w in sizes), tuple(f"i{w}" for w in outs))
        types, defined = [f"i{w}" for w in sizes], []
        for purpose, args in scenarios(key, sizes):
            want = reference(key, sizes, outs, args)
            given = [POISON if x is None else x for x in args]
            trap = want == test_flags.TRAP
            if Semantics.traps(key, types, given) != trap:
                errors.append(f"{key} {sizes} {purpose} {args}: undefined behavior {not trap}, reference {trap}")
            elif not trap:
                got = tuple(None if x == POISON else x for x in execute(*given))
                if got != want:
                    errors.append(f"{key} {sizes} {purpose} {args}: executor {got}, reference {want}")
                defined.append((args, want))
        record.setdefault(key, {}).setdefault(domain, []).append([list(sizes), list(outs)])
        if key.partition(":")[0] in OTHER_LEAN:
            continue
        groups = {None: defined}
        if key in DIVISIONS:
            # The evaluator of single statements needs a literal divisor, and no signed divisor -1. `leanDivisions` in
            # the record gives the tests with the other divisors. Undefined divisions are not in `defined`.
            groups = {}
            for args, want in defined:
                if key[2] == "U" or args[1] != (1 << sizes[1]) - 1:
                    groups.setdefault(args[1], []).append((args, want))
        for divisor, rows in groups.items():
            literals = [] if divisor is None else [(sizes[1], divisor)]
            for k in range(0, len(rows), 256):
                part = rows[k:k + 256]
                inputs = list(sizes[:1] if literals else sizes)
                jobs.append(operation(key, inputs, list(outs), [args[:len(inputs)] for args, _ in part], literals))
                wants.append((key, sizes, part))
    for batch in batches(jobs):
        for reply, (key, sizes, part) in zip(check_jobs([jobs[k] for k in batch]), (wants[k] for k in batch), strict=True):
            if "rows" not in reply:
                errors.append(f"{key} {sizes}: {reply}")
                continue
            for (args, want), row in zip(part, reply["rows"], strict=True):
                got = tuple(None if x == "poison" else int(x, 16) for x, _ in row["outputs"])
                if got != want:
                    errors.append(f"{key} {sizes} {args}: Lean {got}, reference {want}")
    return errors, record


def free(op):
    """(operand widths, result width, MIR lines) of an operation with a free result."""
    ins, w = dict(G_IMPLICIT_DEF=((), 8), G_FREEZE=((8,), 8), G_ANYEXT=((8,), 10))[op]
    entry = tuple(f"%x:_(i{v}) = COPY $vgpr0" for v in ins)
    return ins, w, choice_cases.block(f"%r:_(i{w}) = {op}" + " %x(i8)" * bool(ins), ("%r", w), entry=entry)


def free_cases(op):
    """A free byte may be one. ANYEXT takes bit eight from the choice."""
    if op == "G_IMPLICIT_DEF":
        yield {}, 1, 1
    elif op == "G_FREEZE":
        yield {"$vgpr0": (8, None)}, 1, 1
        yield {"$vgpr0": (8, 42)}, 1, 42
    else:
        yield {"$vgpr0": (8, 42)}, 256, 298
        yield {"$vgpr0": (8, None)}, 256, None


class Domains(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.errors, cls.widths = compare()
        history = json.loads(RECORD.read_text())
        cls.record, cls.chosen = history["operations"], history["choices"]

    def test_lean_the_executor_and_the_reference_agree(self):
        self.assertEqual(self.errors[:10], [])
        for op in FREE:
            p = program(free(op)[2])
            for entry, coin, want in free_cases(op):
                end = execute(p, [[coin] * len(p.blocks[0][0])], registers(entry))
                self.assertEqual(end[2][0][-1], POISON if want is None else want, op)

    def test_the_barrier_is_a_copy(self):
        """The function theorem has the same instruction for both. The executor compares its values in `compare`."""
        for w in (1, 7, 32, 128):
            line = f"%x:_(i32) = COPY $vgpr0\n%a:_(i{w}) = G_CONSTANT i{w} 1\n%b:_(i{w}) = "
            end = f"\n%c:_(i{w}) = G_ADD %b, %b\n%t:_(i1) = G_ICMP intpred(eq), %c(i{w}), %b\n%r:_(i32) = G_ZEXT %t(i1)\n$vgpr0 = COPY %r(i32)"
            texts = [list(map(region_program.lean_inst, region_program.program(graph((line + x + end).split("\n"))).blocks[0][0]))
                     for x in (f"COPY %a(i{w})", "G_CONSTANT_FOLD_BARRIER %a")]
            self.assertEqual(*texts)

    def test_the_examples_of_the_assignment(self):
        """The bytes that section 8 of the assignment names, with their results written here as numbers."""
        examples = (("G_ROTL", (0x81, 1), 0x03, 8), ("G_ROTL", (0x81, 9), 0x03, 8), ("G_ROTR", (0x81, 1), 0xc0, 8),
                    ("G_FSHL", (0x12, 0x34, 0), 0x12, 8), ("G_FSHR", (0x12, 0x34, 0), 0x34, 8),
                    ("G_FSHL", (0x12, 0x34, 4), 0x23, 8), ("G_FSHR", (0x12, 0x34, 12), 0x23, 8),
                    ("G_UAVGFLOOR", (254, 255), 254, 8), ("G_UAVGCEIL", (254, 255), 255, 8),
                    ("G_ICMP:slt", (0x80, 0x01), 1, 1), ("G_ICMP:ult", (0x80, 0x01), 0, 1))
        jobs = []
        for key, args, want, w in examples:
            sizes = [8] * len(args)
            with self.subTest(key=key, args=args):
                self.assertEqual(reference(key, sizes, [w], args), (want,))
                self.assertEqual(tuple(Semantics.function(key, (), ("i8",) * len(args), (f"i{w}",))(*args)), (want,))
            jobs.append(operation(key, sizes, [w], [args], []))
        replies = check_jobs(jobs)
        self.assertEqual([[int(x, 16) for x, _ in r["rows"][0]["outputs"]] for r in replies], [[want] for _, _, want, _ in examples])

    def test_the_shapes_match_the_historical_record(self):
        self.assertEqual(self.widths, {k: {d: [r["widths"] for r in rows] for d, rows in domains.items()}
                                      for k, domains in self.record.items()})
        for op in FREE:
            ins, w, _ = free(op)
            self.assertEqual(self.chosen[op]["widths"], [list(ins), [w]])

    def test_each_mandatory_opcode_has_a_domain(self):
        """Verify the historical counts independently of the current semantic checks."""
        ops = {op for family in FAMILIES.values() for op in family} - OPEN.keys() - {"G_UMULL", "G_SMULL"}
        found = {}
        for key, domains in self.record.items():
            for name, counts in domains.items():
                found.setdefault(key.partition(":")[0], {}).setdefault(name, []).extend((key, x) for x in counts)
        self.assertEqual(ops - found.keys(), {"G_CONSTANT", *FREE})
        for op, domains in found.items():
            with self.subTest(op):
                self.assertEqual(domains.keys(), {"complete", "limits"})
                sizes = {tuple(x["widths"][0]) for _, x in domains["complete"]}
                narrow = {(8,), (4, 4)} if op not in COMPLETE else {COMPLETE[op]}
                self.assertTrue(narrow & sizes, sizes)
                for key, x in domains["complete"]:
                    # Each value of each operand, and one sample with poison for each operand that can have it.
                    ins = x["widths"][0]
                    self.assertEqual(x["samples"], math.prod(1 << w for w in ins) + len(ins) - (op in FIXED), key)
                wide = {max(x["widths"][0] + x["widths"][1]) for _, x in domains["limits"]}
                self.assertLessEqual({32, 64, 128}, wide)
                for key, x in domains["limits"]:
                    # At least zero, one, the largest value, the signed limits and their neighbors for each operand.
                    self.assertGreaterEqual(x["samples"], math.prod(min(1 << w, 7) for w in x["widths"][0]), key)
        # The two sizes that the assignment gives, for the operations with one operand and with two equal operands.
        for op in ("G_SEXT", "G_ZEXT", "G_UNMERGE_VALUES", "G_EXTRACT", "G_BITCAST", *ASSERTIONS, "G_TRUNC", "G_ABS", "G_CTLZ"):
            self.assertTrue([x for _, x in found[op]["complete"] if (x["widths"][0], x["samples"]) == ([8], 257)], op)
        for op in ("G_MERGE_VALUES", "G_SDIVREM", "G_UDIVREM", "G_ADD", "G_UADDO", "G_SHL"):
            self.assertTrue([x for _, x in found[op]["complete"] if (x["widths"][0], x["samples"]) == ([4, 4], 258)], op)
        for op in FIXED:    # Each legal scale at 4 bits, with each direction and in both readings of a result at the edge.
            self.assertEqual(len(domains := found[op]["complete"]), 2 * len(oracle.scales(4, op[2] == "S")), op)
            self.assertEqual({x["samples"] for _, x in domains}, {16 * 16 * 2 + 2})
        self.assertEqual({op: (x["samples"], x["results"]) for op, x in self.chosen.items()},
                         dict(G_IMPLICIT_DEF=(1, 256), G_FREEZE=(257, 512), G_ANYEXT=(257, 1025)))

    def test_full_shift_and_zero_shift_are_distinct(self):
        for w in WIDE:
            args = (w, w)
            self.assertEqual(reference("G_SHL", args, (w,), (1, 0)), (1,))
            self.assertEqual(reference("G_SHL", args, (w,), (1, w)), (None,))


class Lean(test_flags.Comparison, unittest.TestCase):
    """The operations that the evaluator of single statements does not have. These tests run `lake env lean`."""

    def test_the_text_of_an_assertion_agrees(self):
        jobs = []
        for key, sizes, outs, _ in shapes():
            if key.partition(":")[0] in ASSERTIONS:
                w, = sizes
                expr = region_program.lean_expr(("op", key, w, [("in", 0, w)]))
                for purpose, args in scenarios(key, sizes):
                    jobs.append(((key, purpose), expr, w, sizes, args, reference(key, sizes, outs, args)[0]))
        self.expressions(jobs)

    def test_the_lean_executions_of_a_free_result_agree(self):
        body, wants = ["open Lean"], []
        for op in FREE:
            p = program(free(op)[2])
            body.append(f"def p_{op} : ChoiceProgram := {p.lean()}")
            for entry, coin, want in free_cases(op):
                coins = [[coin] * len(p.blocks[0][0])]
                body.append(f"#eval IO.println (p_{op}.traceEnd {coins} {entry_text(entry)}).compress")
                wants.append((op, want))
        for (op, want), line in zip(wants, self.lean("\n".join(body)), strict=True):
            end = json.loads(line)
            self.assertEqual((end[0], end[2]), ("returns", [want]), op)


if __name__ == "__main__":
    unittest.main()
