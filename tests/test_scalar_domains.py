"""Complete small domains and limits of the scalar operations (Phase 2.7, 27B17).

For each operation the test compares three results: the compiled Lean evaluator, the untrusted executor and a
reference on exact integers or lists of bits. The references are in test_flags.py, test_multi_result.py and
test_scalar_pairs.py. They come from the text of LangRef.md and GenericOpcode.md, and they call nothing of the pipeline.

docs/phase27/scalar-domains.json has the number of samples of each domain. `python3 tests/test_scalar_domains.py
--write` generates the file again. The tests need the built worker and do not start Lean.
"""
import itertools
import json
import re
import sys
import unittest

import region_fixtures as fx
import region_program
import test_flags
import test_multi_result
from generic import operation
from region_core.exec import POISON
from region_semantics import Semantics
from test_scalar_forms import FAMILIES, FIXED, OPEN
from test_region_choice import graph
from test_scalar_pairs import OPERATIONS, icmp, inreg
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
DIVISIONS = {"G_SDIV", "G_UDIV", "G_SREM", "G_UREM", "G_SDIVREM", "G_UDIVREM"}
# These operations have their complete domains in another test.
ELSEWHERE = {
    **dict.fromkeys(FIXED, "test_bcore_semantics.py Oracle and Lean, test_fixed_point.py Meaning"),
    **dict.fromkeys(["G_UBFX", "G_SBFX"], "test_bcore_semantics.py Lean, test_fields.py Meaning"),
    **dict.fromkeys(["G_EXTRACT", "G_INSERT"], "test_fields.py Meaning"),
    **dict.fromkeys(["G_MERGE_VALUES", "G_UNMERGE_VALUES", "G_BITCAST"], "test_bits.py"),
    **dict.fromkeys(["G_IMPLICIT_DEF", "G_FREEZE", "G_ANYEXT"], "test_region_choice.py"),
    **dict.fromkeys(["G_ASSERT_SEXT", "G_ASSERT_ZEXT", "G_ASSERT_ALIGN"], "test_joins.py Meaning"),
    "G_CONSTANT": "A literal has no operand",
}


def corners(w):
    """Values next to each limit, a carry in each half, and a value with different bytes."""
    centers = (0, 1 << w - 1, 1 << w // 2, int("5a3c" * 8, 16))
    return sorted({(x + d) % (1 << w) for x in centers for d in (-1, 0, 1)})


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
            pairs = [(8, 4), (8, 1), (7, 3)] if small else [(24, 7), (64, 32), (128, 24)]
            for big, little in pairs:
                yield f"G_{op}", *(((little,), (big,)) if "EXT" in op else ((big,), (little,))), name
        for w, n in [(8, 1), (8, 3), (8, 7)] if small else [(24, 7), (64, 32), (128, 96)]:
            yield f"G_SEXT_INREG:{n}", (w,), (w,), name
        for op in sorted(test_multi_result.PAIRS):
            div, carry = op in test_multi_result.DIVREM, op in test_multi_result.CARRY
            # The reference looks for a quotient in the complete range.
            for w in small or (7, 8) * div or wide:
                yield op, (w, w, *(1,) * carry), (w, w if div else 1), name


def reference(key, sizes, outs, args):
    """The results, with None for poison, or TRAP."""
    op, _, extra = key.partition(":")
    w = outs[0]
    if op in test_multi_result.PAIRS:
        found = test_multi_result.expected(op, sizes[0], args)
        return test_flags.TRAP if found == "trap" else tuple(found)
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


def points(sizes, domain):
    if domain == "complete":
        yield from itertools.product(*(range(1 << w) for w in sizes))
    else:
        amounts = {0, 1}
        values = [corners(w) for w in sizes]
        if len(sizes) > 1 and sizes[-1] != 1:
            # The counts 0, w - 1, w and w + 1, if the last operand can hold them.
            amounts |= {n for n in (sizes[0] - 1, sizes[0], sizes[0] + 1) if n < 1 << sizes[-1]}
            values[-1] = sorted({*values[-1], *amounts})
        yield from itertools.product(*values)
    for k in range(len(sizes)):
        yield tuple(None if i == k else 1 for i in range(len(sizes)))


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
        count = dict(widths=[list(sizes), list(outs)], samples=0, poison=0, undefined=0)
        for args in points(sizes, domain):
            want = reference(key, sizes, outs, args)
            given = [POISON if x is None else x for x in args]
            trap = want == test_flags.TRAP
            count["samples"] += 1
            count["undefined"] += trap
            count["poison"] += not trap and None in want
            if Semantics.traps(key, types, given) != trap:
                errors.append(f"{key} {sizes} {args}: undefined behavior {not trap}, reference {trap}")
            elif not trap:
                got = tuple(None if x == POISON else x for x in execute(*given))
                if got != want:
                    errors.append(f"{key} {sizes} {args}: executor {got}, reference {want}")
                defined.append((args, want))
        record.setdefault(key, {}).setdefault(domain, []).append(count)
        if key == "G_CONSTANT_FOLD_BARRIER":
            continue  # The program model renders it as a copy (`test_the_barrier_is_a_copy`).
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
        for reply, (key, sizes, part) in zip(call("evalBatch", [jobs[k] for k in batch]), (wants[k] for k in batch), strict=True):
            if "rows" not in reply:
                errors.append(f"{key} {sizes}: {reply}")
                continue
            for (args, want), row in zip(part, reply["rows"], strict=True):
                got = tuple(None if x == "poison" else int(x, 16) for x, _ in row["outputs"])
                if got != want:
                    errors.append(f"{key} {sizes} {args}: Lean {got}, reference {want}")
    return errors, record


def text(record):
    rows = ",\n".join(f"  {json.dumps(k)}: {json.dumps(v)}" for k, v in sorted(record.items()))
    note = ("Generated by tests/test_scalar_domains.py. `widths` has the operand widths and the result widths. The domain "
            "`complete` has each operand value and one row for each poison operand. `limits` has the values next to each "
            "limit. `poison` and `undefined` count the exceptional samples.")
    return "{\n" + f' "comment": {json.dumps(note)},\n "leanDivisions": "test_divisions.py and test_multi_result.py Rendered",\n "elsewhere": {json.dumps(ELSEWHERE)},\n "operations": {{\n{rows}\n }}\n}}\n'


class Domains(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.errors, cls.record = compare()

    def test_lean_the_executor_and_the_reference_agree(self):
        self.assertEqual(self.errors[:10], [])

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
        replies = call("evalBatch", jobs)
        self.assertEqual([[int(x, 16) for x, _ in r["rows"][0]["outputs"]] for r in replies], [[want] for _, _, want, _ in examples])

    def test_the_record_is_current(self):
        self.assertEqual(json.loads(RECORD.read_text()), json.loads(text(self.record)))

    def test_each_mandatory_opcode_has_a_domain(self):
        ops = {op for family in FAMILIES.values() for op in family} - OPEN.keys() - {"G_UMULL", "G_SMULL"}
        here = {re.sub(":.*", "", k) for k in self.record}
        self.assertEqual(ops - here, set(ELSEWHERE))
        for op in here:
            domains = {d for key, found in self.record.items() if key.partition(":")[0] == op for d in found}
            self.assertEqual(domains, {"complete", "limits"}, op)


if __name__ == "__main__":
    if sys.argv[1:] == ["--write"]:
        found, record = compare()
        if found:
            sys.exit("\n".join(found[:20]))
        RECORD.write_text(text(record))
    else:
        unittest.main()
