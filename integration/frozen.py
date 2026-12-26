"""Joint refinement for frozen lanes, before pure DAG interning.

A frozen G_IMPLICIT_DEF is a free choice of its G_FREEZE (`Freeze.Read` without a live-in). This agrees with
`ChoiceProgram`, where a definition is one `pick`, only if one independent G_FREEZE reads the definition: two of them
read one value in `ChoiceProgram`, and two values if each use of undef has its own. The pin does not decide this, so
`decode` refuses such a definition, as `region_choice.sharing` does for a function. Each lane is a definition of its own.
"""
from mir import Unsupported, expect


def decode(obj, layout):
    inputs = dict(obj["inputs"])
    if "scalable" in layout or obj["guard"] != ["true"]:
        raise Unsupported("guarded or scalable freeze")
    if len(obj["outputs"]) > 64:
        raise Unsupported("too many frozen outputs")

    if any(op == "G_MERGE_VALUES" for _, op, _, _ in obj["target"]) and inputs:
        w = next(iter(inputs.values()))
        packed(obj, w)
        return list(inputs), dict(freeze=w, packed=obj, inputs=list(inputs.values()), outputs=obj["outputs"]), layout

    def side(stmts):
        lanes = {x:(w,i) for i,(x,w) in enumerate(inputs.items())}
        frozen, projected, undefined = {}, {}, set()
        for name, op, widths, args in stmts:
            if op == "G_IMPLICIT_DEF":
                lanes[name] = widths[0], None
            elif op == "G_TRUNC":
                expect(len(args) == len(widths) == 1, "truncation signature")
                if not isinstance(args[0], str) or args[0] not in frozen:
                    raise Unsupported("expected truncation of a frozen value")
                width, read = frozen[args[0]]
                expect(widths[0] < width, "expected narrowing truncation")
                projected[name] = width, read, widths[0]
            elif op == "G_FREEZE":
                expect(len(args) == len(widths) == 1, "freeze signature")
                if isinstance(args[0], str) and args[0] in frozen:
                    # A second freeze sees a defined value and preserves its choice.
                    expect(widths == [frozen[args[0]][0]], "freeze width")
                    frozen[name] = frozen[args[0]]
                    continue
                if not isinstance(args[0], str) or args[0] not in lanes:
                    raise Unsupported("freeze requires a live-in or implicit definition")
                width, index = lanes[args[0]]
                expect(widths == [width], "freeze width")
                if index is None:
                    if args[0] in undefined:
                        raise Unsupported("ambiguous-undefined-value: several G_FREEZE read one G_IMPLICIT_DEF")
                    undefined.add(args[0])
                frozen[name] = width, [index, len(frozen)]
            else:
                raise Unsupported("operation in freeze region " + op)
        return {**{x: (w, r, w) for x, (w, r) in frozen.items()}, **projected}

    src, dst = side(obj["source"]), side(obj["target"])
    outputs = []
    widths = set()
    for a,b in obj["outputs"]:
        if not isinstance(a,str) or not isinstance(b,str) or a not in src or b not in dst:
            raise Unsupported("expected frozen live-outs")
        widths.update((src[a][::2], dst[b][::2]))
        outputs.append([src[a][1], dst[b][1]])
    if len(widths) != 1:
        raise Unsupported("expected a single frozen lane width")
    width, result = widths.pop()
    dag = dict(freeze=width, inputs=list(inputs.values()), outputs=outputs)
    if width != result:
        if not projectable(outputs):
            raise Unsupported("unmatched projected freeze choices")
        dag["low"] = result
    return list(inputs), dag, layout


def projectable(outputs):
    """Projection requires preserved live-ins and a single target choice per shared source."""
    targets = {}
    return all((x is None or x == y) and targets.setdefault(a, b) == b
               for (x, a), (y, b) in outputs)


def search(outputs):
    # Map each source choice to the output supplying its target value.
    mapping = [0] * (1 + max(a[1] for a,_ in outputs))
    seen = {}
    for i, ((x, a), (y, b)) in enumerate(outputs):
        if x is not None and x != y:
            return dict(witness=[i])
        if a in seen and seen[a] != b:
            return dict(witness=[mapping[a], i])
        seen[a] = b
        mapping[a] = i
    return dict(choices=mapping)


def statement(dag):
    if "packed" in dag:
        return packed(dag["packed"], dag["freeze"])

    def read(r):
        x, i = r
        return f"⟨{'none' if x is None else f'some {x}'}, {i}⟩"

    pairs = ",\n  ".join(f"({read(a)}, {read(b)})" for a,b in dag["outputs"])
    prop = f"Valid {dag['freeze']} outputs"
    if "low" in dag:
        prop = f"Projected {dag['freeze']} {dag['low']} outputs"
    return f"""import GMIR
open GMIR.Freeze

def outputs : List (Read × Read) := [
  {pairs}]

def proposition : Prop := {prop}
"""


def proof_source(dag, proof, demand):
    if "packed" in dag:
        demand(proof == dict(packed=True))
        return packed(dag["packed"], dag["freeze"], prove=True)
    source = statement(dag)
    n = len(dag["outputs"])
    if proof.keys() == {"choices"}:
        m = proof["choices"]
        demand(type(m) is list and len(m) <= 64 and all(type(i) is int and 0 <= i < n for i in m))
        term = f"matchChoices outputs {m} (by decide)"
        if "low" in dag:
            term = f"project {dag['low']} outputs ({term})"
        return source + f"\ntheorem verified : proposition := {term}\n"
    demand(proof.keys() == {"witness"})
    pair = proof["witness"]
    demand(type(pair) is list and len(pair) in (1, 2) and all(type(i) is int and 0 <= i < n for i in pair))
    if len(pair) == 1:
        return source + f"""
theorem verified : ¬proposition :=
  wrongInput outputs (by decide) (outputs.get ⟨{pair[0]}, by decide⟩)
    (by decide) (by decide) (by decide)
"""
    i,j = pair
    return source + f"""
theorem verified : ¬proposition :=
  splitChoice outputs (by decide) (outputs.get ⟨{i}, by decide⟩) (outputs.get ⟨{j}, by decide⟩)
    (by decide) (by decide) (by decide) (by decide)
"""


def packed(obj, w, *, prove=False):
    """Bit-blast only the defined part after a freeze. One Bool tracks each input's
    definedness. Quantify every target choice before choosing any source coin.
    """
    inputs = {x: i for i, (x, _) in enumerate(obj["inputs"])}
    if not inputs or not 0 < w <= 256 or any(width != w for _, width in obj["inputs"]):
        raise Unsupported("expected uniform frozen lanes")
    source = {x: (f"d{i}", f"x{i}") for x, i in inputs.items()}
    coins = []
    for x, op, widths, args in obj["source"]:
        if op == "require" and widths == [w] and args[0] == ["lit", 1, "0"]:
            source[x] = ("false", f"(0#{w})")
        elif op == "G_FREEZE" and len(args) == 1 and isinstance(args[0], str) and args[0] in inputs:
            expect(widths == [w], "freeze width")
            i = inputs[args[0]]
            source[x] = ("true", f"(if d{i} then x{i} else s{len(coins)})")
            coins.append(i)
        else:
            raise Unsupported("packed freeze source " + op)

    values, choices, bindings, follow = {}, [], [], {}
    def operand(a):
        if isinstance(a, list):
            n = int(a[2], 16)
            if n and n & (n + 1) == 0:
                return a[1], f"((BitVec.allOnes {n.bit_length()}).setWidth {a[1]})"
            return a[1], f"({n}#{a[1]})"
        if a not in values:
            raise Unsupported("packing requires defined operands")
        return values[a]

    def bind(x, width, term):
        expect(0 < width <= 256, "packed width")
        var = f"r{len(bindings)}"
        bindings.append(f"let {var} : BitVec {width} := {term}")
        values[x] = width, var

    for x, op, widths, args in obj["target"]:
        k = widths[0]
        if op in ("G_FREEZE", "G_IMPLICIT_DEF"):
            expect(widths == [w], "packed lane width")
            c = f"c{len(choices)}"
            choices.append(c)
            if op == "G_IMPLICIT_DEF":
                # Undef may appear directly at an observation, never in arithmetic.
                if any(x in refs for _, _, _, refs in obj["target"]) or sum(b == x for _, b in obj["outputs"]) != 1:
                    raise Unsupported("shared packed undef")
                bind(x, w, c)
            else:
                expect(len(args) == 1 and isinstance(args[0], str) and args[0] in inputs, "freeze live-in")
                i = inputs[args[0]]
                follow.setdefault(i, c)
                bind(x, w, f"if d{i} then x{i} else {c}")
            continue
        operands = [operand(a) for a in args]
        sizes = [size for size, _ in operands]
        terms = [term for _, term in operands]
        if op == "G_UNMERGE_VALUES":
            expect(sizes == [sum(widths)] and len(widths) > 1 and len(set(widths)) == 1, "unmerge widths")
            for j in range(len(widths)):
                bind(x if not j else f"{x}.{j}", k, f"({terms[0]} >>> {j*k}).setWidth {k}")
            continue
        expect(len(widths) == 1, "packed result count")
        if op == "G_MERGE_VALUES":
            expect(len(sizes) >= 2 and len(set(sizes)) == 1 and sum(sizes) == k, "merge widths")
            term = " ++ ".join(reversed(terms))
        elif op == "G_TRUNC":
            expect(len(sizes) == 1 and sizes[0] > k, "truncation width")
            term = f"{terms[0]}.setWidth {k}"
        elif op in ("G_AND", "G_OR"):
            expect(sizes == [k, k], "logical widths")
            term = (" &&& " if op == "G_AND" else " ||| ").join(terms)
        elif op in ("G_SHL", "G_LSHR"):
            expect(len(sizes) == 2 and sizes[0] == k, "shift widths")
            if not isinstance(args[1], list) or int(args[1][2], 16) >= k:
                raise Unsupported("variable or out-of-range packed shift")
            term = terms[0] + (" <<< " if op == "G_SHL" else " >>> ") + str(int(args[1][2], 16))
        else:
            raise Unsupported("packed freeze target " + op)
        bind(x, k, term)

    goals = []
    for a, b in obj["outputs"]:
        if not isinstance(a, str) or a not in source or not isinstance(b, str) or b not in values:
            raise Unsupported("packed freeze output")
        defined, bits = source[a]
        size, result = values[b]
        expect(size == w, "packed output width")
        goals.append(f"({defined} = true → {bits} = {result})")
    if not choices or not goals:
        raise Unsupported("missing packed choices or results")
    defined = " ".join(f"d{i}" for i in inputs.values())
    variables = " ".join([*(f"x{i}" for i in inputs.values()), *choices])
    text = f"import GMIR\nset_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false\n\ndef proposition : Prop :=\n  ∀ ({defined} : Bool) ({variables} : BitVec {w}),\n"
    if coins:
        names = " ".join(f"s{i}" for i in range(len(coins)))
        text += f"  ∃ {names} : BitVec {w},\n"
    text += "  " + "\n  ".join(bindings) + "\n  " + " ∧ ".join(goals) + "\n"
    if prove:
        text += f"\ntheorem verified : proposition := by\n  intro {defined} {variables}\n"
        for i in coins:
            text += f"  refine ⟨{follow.get(i, '0')}, ?_⟩\n"
        text += """  simp only [Bool.false_eq_true, false_implies, true_implies, and_true, true_and]
  all_goals repeat' apply And.intro
  all_goals
    intros
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_allOnes, BitVec.getLsbD_zero, BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_or]
    all_goals grind only [BitVec.getLsbD_of_ge]
"""
    return text
