"""Named scalar semantic checks: the Lean evaluator against independent LangRef and GenericOpcode definitions."""
import json
import unittest

import test_bcore_semantics as oracle
import test_bits
import test_fields
import test_fixed_point
import test_flags
import test_multi_result
from generic_cases import operation
from test_scalar_forms import FIXED
from test_scalar_pairs import OPERATIONS, icmp, inreg
from test_worker import check_jobs
from worker import call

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
# The evaluator of single statements has no such operation.
OTHER_LEAN = {"G_CONSTANT_FOLD_BARRIER", "G_BITCAST", *ASSERTIONS, *(op for op in FIXED if "DIV" in op)}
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
        defined = []
        for _, args in scenarios(key, sizes):
            want = reference(key, sizes, outs, args)
            if want != test_flags.TRAP:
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


class Domains(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.errors, _ = compare()

    def test_lean_and_the_reference_agree(self):
        self.assertEqual(self.errors[:10], [])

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
            jobs.append(operation(key, sizes, [w], [args], []))
        replies = check_jobs(jobs)
        self.assertEqual([[int(x, 16) for x, _ in r["rows"][0]["outputs"]] for r in replies], [[want] for _, _, want, _ in examples])

    def test_full_shift_and_zero_shift_are_distinct(self):
        for w in WIDE:
            args = (w, w)
            self.assertEqual(reference("G_SHL", args, (w,), (1, 0)), (1,))
            self.assertEqual(reference("G_SHL", args, (w,), (1, w)), (None,))


if __name__ == "__main__":
    unittest.main()
