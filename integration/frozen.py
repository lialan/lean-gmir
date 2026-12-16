"""Joint refinement for frozen lanes, before pure DAG interning."""
from mir import Unsupported, expect


def decode(obj, layout):
    inputs = dict(obj["inputs"])
    if "scalable" in layout or obj["guard"] != ["true"]:
        raise Unsupported("guarded or scalable freeze")
    if len(obj["outputs"]) > 64:
        raise Unsupported("too many frozen outputs")

    def side(stmts):
        lanes = {x:(w,i) for i,(x,w) in enumerate(inputs.items())}
        frozen = {}
        for name, op, widths, args in stmts:
            if op == "G_IMPLICIT_DEF":
                lanes[name] = widths[0], None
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
                frozen[name] = width, [index, len(frozen)]
            else:
                raise Unsupported("operation in freeze region " + op)
        return frozen

    src, dst = side(obj["source"]), side(obj["target"])
    outputs = []
    widths = set()
    for a,b in obj["outputs"]:
        if not isinstance(a,str) or not isinstance(b,str) or a not in src or b not in dst:
            raise Unsupported("expected frozen live-outs")
        widths.update((src[a][0], dst[b][0]))
        outputs.append([src[a][1], dst[b][1]])
    if len(widths) != 1:
        raise Unsupported("expected a single frozen lane width")
    return list(inputs), dict(freeze=widths.pop(), inputs=list(inputs.values()), outputs=outputs), layout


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
    def read(r):
        x, i = r
        return f"⟨{'none' if x is None else f'some {x}'}, {i}⟩"

    pairs = ",\n  ".join(f"({read(a)}, {read(b)})" for a,b in dag["outputs"])
    return f"""import GMIR
open GMIR.Freeze

def outputs : List (Read × Read) := [
  {pairs}]

def proposition : Prop := Valid {dag['freeze']} outputs
"""


def proof_source(dag, proof, demand):
    source = statement(dag)
    n = len(dag["outputs"])
    if proof.keys() == {"choices"}:
        m = proof["choices"]
        demand(type(m) is list and len(m) <= 64 and all(type(i) is int and 0 <= i < n for i in m))
        return source + f"""
theorem verified : proposition :=
  matchChoices outputs {m} (by decide)
"""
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
