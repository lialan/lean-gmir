"""Generate a kernel-checked proof for values that an index or a condition selects.

A dynamic access to a vector is a chain of G_SELECT and G_ICMP with each position
(region_vector.py). The other strategies split on the poison of each input, so the
cost is exponential in the number of lanes. This one splits only on the inputs that
decide a condition, and on the constants that they are compared with. In each case
one lane is left and both sides read it, so the lanes stay arbitrary values.

The result is a proof attempt. Lean can reject it, and then the next strategy runs.
"""

SCALAR = {"G_AND": "&&&", "G_OR": "|||", "G_XOR": "^^^", "G_ADD": "+", "G_SUB": "-"}
MAX_CASES = 160
MAX_NODES = 400
# The number of ends of the case split in one theorem, with the poison cases.
MAX_LEAVES = 1280
# The number of operations in one term. A shared node counts at each use.
MAX_TERM = 64
MEANING = ("choose, compareVal, requireBit, shift, strict, add, sub, band, bor, bxor, resizeVal, "
           "Refines.refl, Indexed.poison_refines, BitVec.ofBool")


def dynamic_element(vector, replacement, select, otherwise, bound):
    """Lane order for both MIR front ends. A poison index poisons every
    comparison. For out-of-range indices the caller must either poison
    the index first or supply poison as the fallback and guard each write.
    A proven bound can shorten the extraction chain, never the result.
    """
    if replacement is not None:
        return [select(k, replacement, old) for k, old in enumerate(vector)]
    for k in reversed(range(min(len(vector), bound))):
        otherwise = select(k, vector[k], otherwise)
    return [otherwise]


def literal(ref):
    return int(ref[2], 16) if ref[0] == "lit" else None


def conditions(dag):
    """The nodes and the inputs that decide a condition of a G_SELECT or a premise."""
    todo = [args[0] for op, _, args in dag["nodes"] if op in ("G_SELECT", "require")]
    nodes, inputs = set(), set()
    while todo:
        ref = todo.pop()
        if ref[0] == "in":
            inputs.add(ref[1])
        elif ref[0] == "n" and ref[1] not in nodes:
            nodes.add(ref[1])
            todo += dag["nodes"][ref[1]][2]
    return nodes, sorted(inputs)


def width_of(dag, ref):
    return ref[2] if ref[0] == "in" else ref[1] if ref[0] == "lit" else dag["nodes"][ref[1]][1][ref[2]]


def spread(dag, ref, seen):
    """The number of operations in the text of `term`, without writing it."""
    if ref[0] != "n":
        return 0
    if ref[1] not in seen:
        seen[ref[1]] = 1 + sum(spread(dag, a, seen) for a in dag["nodes"][ref[1]][2])
    return seen[ref[1]]


def term(dag, ref):
    """The number that Lean shows for a reference if no input is poison, or None. A long one is None too."""
    return written(dag, ref) if spread(dag, ref, {}) <= MAX_TERM else None


def written(dag, ref):
    if ref[0] == "in":
        return f"v{ref[1]}"
    if ref[0] == "lit":
        return f"{literal(ref)}#{ref[1]}"
    op, _, args = dag["nodes"][ref[1]]
    parts = [written(dag, a) for a in args]
    return f"({parts[0]} {SCALAR[op]} {parts[1]})" if op in SCALAR and None not in parts else None


def atom(dag, ref):
    """Follow operations that can be undone. Return the reference and the way back from a value to its value."""
    w, back = width_of(dag, ref), []
    while ref[0] == "n":
        op, _, args = dag["nodes"][ref[1]]
        value = literal(args[1]) if len(args) == 2 else None
        if value is None or op not in ("G_XOR", "G_ADD", "G_SUB"):
            break
        back.append((op, value))
        ref = args[0]

    def undo(number):
        for op, value in back:
            number = number ^ value if op == "G_XOR" else number - value if op == "G_ADD" else number + value
        return number % (1 << w)
    return ref, undo, not back


def atoms(dag):
    """List (term, width, points, bound, mask, limits) for each number to split on, or None.

    The points below `bound` are complete. `mask` says that the number has the form `x &&& mask`. `limits` has the
    numbers of its comparisons `x < n`.
    """
    nodes, inputs = conditions(dag)
    table = {}
    for i in inputs:
        if dag["inputs"][i] == 1:
            table[f"v{i}"] = [1, {0, 1}, None, set()]
    for k in nodes:
        op, _, args = dag["nodes"][k]
        if not op.startswith("G_ICMP:"):
            continue
        value = [literal(a) for a in args]
        if value.count(None) != 1:
            return None
        ref, undo, direct = atom(dag, args[value.index(None)])
        name, w = term(dag, ref), width_of(dag, ref)
        if name is None:
            return None
        number, predicate = next(v for v in value if v is not None), op.partition(":")[2]
        row = table.setdefault(name, [w, set(), None, set()])
        if predicate in ("eq", "ne"):
            row[1].add(undo(number))
        elif predicate == "ult" and value[0] is None and number <= 64:
            row[1].update(undo(x) for x in range(number))
            row[3] |= {number} if direct else set()
        else:
            return None
        if ref[0] == "n":
            inner, _, parts = dag["nodes"][ref[1]]
            mask = literal(parts[1])
            if inner == "G_AND" and mask is not None and mask < 64 and mask & (mask + 1) == 0:
                row[1].update(range(mask + 1))
                row[2] = mask
    # A plain input first: its value decides the numbers that are computed from it.
    return [(name, w, sorted(points), next(k for k in range(len(points) + 1) if k not in points), mask, sorted(limits))
            for name, (w, points, mask, limits) in sorted(table.items(), key=lambda x: (x[0][0] == "(", x[0]))]


def candidate(dag, layout):
    if layout and layout.keys() == {"inputs", "outputs"} and lane_bound(dag):
        return True
    # A statement with a copy or a premise has a layout. The strategy needs one value for each input and output.
    if layout and (layout.keys() != {"inputs", "outputs"} or any(n != 1 for _, n, _ in layout["inputs"])
                   or any(n != 1 for n, _ in layout["outputs"])):
        return False
    if "model" in dag or "freeze" in dag or dag["guard"] != ["true"] or len(dag["nodes"]) > MAX_NODES:
        return False
    if not any(op == "G_SELECT" for op, _, _ in dag["nodes"]):
        return False
    found = atoms(dag)
    if not found:
        return False
    cases = len(dag["outputs"])
    for _, _, points, *_ in found:
        cases *= len(points) + 1
    return cases <= MAX_CASES and leaves(dag, conditions(dag)[1], found, MAX_LEAVES // len(dag["outputs"])) is not None


def leaves(dag, inputs, rows, limit):
    """The number of ends in the text of `inputs_of`, or None if there are more than `limit`.

    A condition that reads many inputs has few numbers, but each poison input starts one more branch.
    """
    free, spent = outside(dag), 0
    todo = [(0, tuple(rows))]
    while todo:
        k, left = todo.pop()
        spent += 1
        if spent > limit:
            return None
        if k == len(inputs):
            spent += ends(left)
        else:
            todo.append((k + 1, left))
            after = without(left, inputs[k])
            if k + 1 < len(inputs) and (after or free.intersection(inputs[k + 1:])):
                todo.append((k + 1, after))
    return spent if spent <= limit else None


def ends(rows):
    """The number of ends in the text of `split`."""
    total = 0
    for _, _, points, *_ in reversed(rows):
        total = (len(points) + 1) * (1 + total)
    return total or 1


def without(rows, i):
    """The numbers that do not read input `i`."""
    return tuple(r for r in rows if f"v{i}" not in r[0].replace("(", " ").replace(")", " ").split())


def outside(dag):
    """The inputs that something else than a condition reads: an operation, the value of a selection or an output."""
    nodes, _ = conditions(dag)
    refs = [a for k, (op, _, args) in enumerate(dag["nodes"]) if k not in nodes
            for a in (args[1:] if op == "G_SELECT" else args)]
    refs += [r for o in dag["outputs"] for r in o if type(r) in (list, tuple) and r and r[0] == "in"]
    return {a[1] for a in refs if a[0] == "in"}


def computed(dag, limit=2):
    """The first inputs that an operation outside the conditions reads. Their poison can also need a case."""
    nodes, inputs = conditions(dag)
    found = {a[1] for k, (op, _, args) in enumerate(dag["nodes"]) if k not in nodes and op != "G_SELECT"
             for a in args if a[0] == "in"}
    return sorted(found - set(inputs))[:limit]


class Script:
    """The tactic lines. `data` lists the reads that need a case for poison in the last step."""

    def __init__(self, dag):
        self.dag = dag
        self.data = [f"cases e.read {dag['inputs'][i]} {i}" for i in computed(dag)]

    def finish(self, facts):
        simp = f"simp [{', '.join([*facts, MEANING])}]"
        cases = "".join(f" | ({' <;> '.join([*self.data[:k + 1], simp])} <;> done)" for k in range(len(self.data)))
        return f"(first | ({simp} <;> done){cases})"


def split(finish, rows, facts, pad, depth=0):
    """Tactic lines for the remaining numbers. `facts` names what is known."""
    if not rows:
        return [pad + finish(facts)]
    (name, w, points, bound, mask, limits), rest = rows[0], rows[1:]
    out, names = [], []
    for k, p in enumerate(points):
        c = f"c{depth}_{k}"
        names.append(c)
        out.append(f"{pad}by_cases {c} : {name} = {p}#{w}")
        out.append(f"{pad}· first")
        out.append(f"{pad}  | {finish([*facts, c])}")
        if rest:
            out.append(f"{pad}  | skip")
            out += split(finish, rest, [*facts, c], pad + "    ", depth + 1)
    known = [*facts, *names]
    if bound:
        cases = " | ".join(["rfl"] * bound)
        equal = " ∨ ".join(f"k = {k}" for k in range(bound))
        out.append(f"{pad}have r{depth} : ∀ k, k < {bound} → {name} ≠ BitVec.ofNat {w} k := by")
        out.append(f"{pad}  intro k hk")
        out.append(f"{pad}  have : {equal} := by omega")
        out.append(f"{pad}  rcases this with {cases}")
        out += [f"{pad}  · exact c{depth}_{points.index(k)}" for k in range(bound)]
        if mask is not None and bound == mask + 1:
            return [*out, f"{pad}exact (Indexed.mask_absurd r{depth}).elim"]
        if bound >= 1 << w:
            return [*out, f"{pad}exact (Indexed.width_absurd (by decide) r{depth}).elim"]
        out.append(f"{pad}have u{depth} := Indexed.ult_false r{depth}")
        known.append(f"u{depth}")
        for n in limits:
            if n < bound:  # Another bound of the same number, for example of a branch.
                out.append(f"{pad}have u{depth}_{n} := Indexed.ult_false (n := {n}) (fun k hk => r{depth} k (by omega))")
                known.append(f"u{depth}_{n}")
    out.append(f"{pad}first")
    out.append(f"{pad}| {finish(known)}")
    if rest:
        out.append(f"{pad}| skip")
        out += split(finish, rest, known, pad + "  ", depth + 1)
    return out


def inputs_of(script, inputs, rows, pad):
    """Split on the poison of each input that decides a condition."""
    dag, finish = script.dag, script.finish
    if not inputs:
        return split(finish, rows, [], pad)
    i, rest = inputs[0], inputs[1:]
    out = [f"{pad}cases e.read {dag['inputs'][i]} {i} with", f"{pad}| poison =>", f"{pad}  first",
           f"{pad}  | {finish([])}"]
    # No number reads this input after that, so the split on it is left out. If no number is left, each condition is poison.
    # Then a case of another input helps only if something else reads that input.
    left = without(rows, i)
    if rest and (left or outside(dag).intersection(rest)):
        out += [f"{pad}  | skip", *inputs_of(script, rest, left, pad + "    ")]
    return [*out, f"{pad}| val v{i} =>", *inputs_of(script, rest, rows, pad + "  ")]


def theorem(dag):
    if bound := lane_bound(dag):
        return lane_theorem(dag, *bound)
    _, inputs = conditions(dag)
    head = f"""
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
theorem verified : rewrite.Valid := by
  intro e he hg o ho
  clear he hg
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [Expr.eval, Pieces.eval, Op.eval]
"""
    return head + "\n".join(inputs_of(Script(dag), inputs, atoms(dag), "    ")) + "\n"


def lane_bound(dag):
    """Split on the original index only. The derived indices may wrap independently."""
    if dag.get("guard") != ["true"] or len(dag["nodes"]) > MAX_NODES:
        return None
    _, inputs = conditions(dag)
    if len(inputs) != 1 or len(dag["inputs"]) > 12:
        return None
    for op, _, args in dag["nodes"]:
        if op == "G_ICMP:ult" and args[0][0] == "in" and args[0][1] == inputs[0]:
            n = literal(args[1])
            if n and n <= 16 and (n + 2) * len(dag["outputs"]) <= MAX_CASES:
                return inputs[0], args[0][2], n
    return None


def lane_theorem(dag, index, width, n):
    # After evaluating the selectors, split only reads still used in each
    # result. A bitcast through smaller pieces preserves poison as well as bits.
    positions = " ∨ ".join(f"x = {j}#{width}" for j in range(n))
    reads = "\n".join(f"        all_goals try ((conv => pattern e.read {w} {j}); cases e.read {w} {j})"
                      for j, w in enumerate(dag["inputs"]) if j != index)
    return f"""
set_option linter.unusedSimpArgs false in
theorem verified : rewrite.Valid := by
  intro e he hg o ho
  clear he hg
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [Expr.eval, Pieces.eval, Op.eval]
    cases e.read {width} {index} with
    | poison => simp [{MEANING}, extractBits]
    | val x =>
      by_cases h : x.toNat < {n}
      · have : {positions} := by simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
        rcases this with {" | ".join(["rfl"] * n)} <;> simp [{MEANING}, extractBits]
{reads}
        all_goals simp [Refines]
        all_goals
          apply BitVec.eq_of_getLsbD_eq
          intro k hk
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
            BitVec.getLsbD_ushiftRight]
          grind only [BitVec.getLsbD_of_ge]
      · have u : x.ult {n}#{width} = false := by simp [BitVec.ult, h]
        simp [u, {MEANING}, extractBits]
"""
