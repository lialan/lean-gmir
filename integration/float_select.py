"""Independent binary32 lanes in the default environment. Replay decodes the original SSA again."""
from float_format import SINGLE
from float_ops import PREDICATES
from mir import Unsupported, array, expect, parse_text


def decode(text):
    types = {}
    obj = parse_text(text, input_types=types, fp_select=True)
    if len(types) != 1 or obj["guard"] != ["true"] or set(obj) - {
            "inputs", "source", "target", "outputs", "guard", "p8", "pointers", "pointer_outputs"}:
        raise Unsupported("expected one unguarded floating input")
    (name, ty), = types.items()
    (_, shape), = obj["inputs"]
    count, width = shape if isinstance(shape, tuple) else (1, shape)
    if not isinstance(count, int) or width != 32 or "f32" not in ty:
        raise Unsupported("expected fixed binary32 input")
    truth = (count, 1) if count > 1 else 1

    def side(nodes, result):
        vectors, comparisons, values = {}, {}, {}

        def constant(ref):
            expect(isinstance(ref, list) and ref[:2] == ["lit", 32], "expected binary32 constant bits")
            return int(ref[2], 16)

        def lanes(ref):
            if count == 1:
                return [constant(ref)]
            expect(isinstance(ref, str) and ref in vectors, "expected constant vector")
            return vectors[ref]

        for dest, op, widths, args in nodes:
            if op == "G_BUILD_VECTOR" and count > 1 and widths == [shape]:
                vectors[dest] = [constant(a) for a in array(args, count)]
            elif op.startswith("G_FCMP:") and op[7:] in PREDICATES and widths == [truth]:
                x, c = array(args, 2)
                expect(x == name, "comparison input")
                comparisons[dest] = (c, PREDICATES.index(op[7:]))
            elif op in ("G_SELECT", "nsz G_SELECT") and widths == [shape]:
                test, c, x = array(args, 3)
                expect(isinstance(test, str) and test in comparisons and comparisons[test][0] == c and x == name,
                       "select must use the compared operands")
                values[dest] = [[v, comparisons[test][1], op.startswith("nsz")] for v in lanes(c)]
            elif op == "G_FMAXIMUM" and widths == [shape]:
                x, c = array(args, 2)
                expect(x == name, "maximum input")
                values[dest] = [[v] for v in lanes(c)]
            else:
                raise Unsupported("fp-select: " + op)
        expect(isinstance(result, str) and result in values, "expected maximum or select result")
        return values[result]

    a, b = array(obj["outputs"], 1)[0]
    outputs = list(map(list, zip(side(obj["source"], a), side(obj["target"], b), strict=True)))
    return [name], dict(fpSelect="binary32-ieee", outputs=outputs), None


def candidates(dag):
    # Construct one witness from the disagreeing operations. No input search:
    # - at -infinity, maxima with unequal numeric thresholds return those thresholds
    # - at a zero tie, a strict selection can retain the negative sign
    # - on unordered inputs, maximum can return the preferred quiet NaN.
    sign = SINGLE.signbit
    for i, (a, b) in enumerate(dag["outputs"]):
        if a == b or SINGLE.is_nan(a[0]) or SINGLE.is_nan(b[0]):
            continue
        if len(a) == len(b) == 1:
            yield dict(witness=[i, sign | (SINGLE.top << SINGLE.frac), 0, a[0], b[0]])
        elif len(a) == 3 and len(b) == 1:
            if a[0] == b[0] == 0 and not a[1] & 1 and not a[2]:
                yield dict(witness=[i, sign, 0, sign, 0])
            elif not a[1] & 8 or not a[2] or a[0] & ~sign:
                nan = SINGLE.nan(0, 0, 1)
                yield dict(witness=[i, nan, 0, a[0] if a[1] & 8 else nan, SINGLE.nan(0, 1, 0)])
        elif len(a) == 1 and b[0] == a[0] == 0:
            if not b[1] & 1 or b[2]:
                yield dict(witness=[i, sign, b[1] & 1, 0, sign])
    if all(a == b or len(a) == 1 and len(b) == 3 and not b[2] and a[0] == b[0] and
           not SINGLE.is_nan(a[0]) and (b[1] == 4 and a[0] != 0 or b[1] == 5 and a[0] != SINGLE.signbit)
           for a, b in dag["outputs"]):
        yield dict(fpSelect=True)


def statement(dag):
    def term(op):
        if len(op) == 1:
            return f"(.maximum {op[0]}#32)"
        return f"(.select {op[0]}#32 {op[1]} {str(op[2]).lower()})"

    claims = [f"FPSelect.Refines {term(a)} {term(b)}" for a, b in dag["outputs"]]
    return "import GMIR\nopen GMIR\n\ndef proposition : Prop := " + " ∧ ".join(claims) + "\n"


def proof_source(dag, proof, demand):
    pairs = dag["outputs"]
    if "witness" in proof:
        row = proof["witness"]
        demand(set(proof) == {"witness"} and type(row) is list and len(row) == 5 and
               all(type(v) is int and 0 <= v < 2**32 for v in row))
        i, x, n, old, new = row
        demand(i < len(pairs))
        proj = ".2" * i + ".1" * (i + 1 < len(pairs))
        return statement(dag) + f"""
theorem verified : ¬ proposition := by
  intro h
  unfold proposition at h
  apply FPSelect.mismatch {x}#32 {n} _ h{proj}
  intro m
  change (Value.val {old}#32 : Value 32) ≠ .val {new}#32
  decide
"""
    demand(proof == dict(fpSelect=True))
    terms = ["FPSelect.refl _" if a == b else "FPSelect.keep _ _ (by decide) (by decide)" for a, b in pairs]
    term = terms.pop()
    for left in reversed(terms):
        term = f"⟨{left}, {term}⟩"
    return statement(dag) + f"theorem verified : proposition := {term}\n"
