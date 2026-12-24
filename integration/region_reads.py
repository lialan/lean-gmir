"""The Lean text of the check that the old side writes each virtual register before it reads it (GMIR/Reads.lean).

The kernel checks the layout and each theorem, so an error in this file can only lose a proof.
"""

READS = 4000    # Instructions in one theorem, about.


def index(leaves):
    """The `Index` tree of `leaves`: (first number, Lean text), in the order of the numbers. Equal neighbors join."""
    rows = [r for k, r in enumerate(leaves) if not k or r[1] != leaves[k - 1][1]]

    def tree(rows):
        if len(rows) == 1:
            return f"(.leaf {rows[0][1]})"
        half = len(rows) // 2
        return f"(.node {rows[half][0]} {tree(rows[:half])} {tree(rows[half:])})"
    return tree(rows)


def by_block(values, default):
    """A function from the number of a block to `values`, as a decision tree. A `match` compares one number after the other."""
    values = list(values)

    def tree(a, b):
        if len(set(values[a:b])) == 1:
            return values[a]
        half = (a + b) // 2
        return f"(cond (Nat.blt pc {half}) {tree(a, half)} {tree(half, b)})"
    return f"fun pc => cond (Nat.blt pc {len(values)}) {tree(0, len(values))} {default}"


def layout(prog, size):
    """The `Layout` for the first `size` numbers, and its `base`: which block writes which virtual registers."""
    from region_program import LOCATIONS, target
    count, edges, phis, body = len(prog.blocks), [], {}, []
    for b, (insts, term) in enumerate(prog.blocks):
        body.append([(w, d) for w, d in map(target, insts) if d < LOCATIONS])
        for to, moves in ([(term[1], term[2])] if term[0] == "br" else [(term[2], term[3]), (term[4], term[5])]
                          if term[0] == "brcond" else []):
            phis[to] = list(map(target, moves))
            edges.append((b, to))
    # The positions of the instructions go up. A second result or a register of a choice site has a later number.
    base, spans = min(len(prog.index), size), []
    for b in range(count):
        early, late = ([d for _, d in rows if d < base] for rows in (phis.get(b, []), body[b]))
        both = early + late
        spans.append((both[0], early[-1] + 1 if early else both[0], both[-1] + 1, both) if both else (0, 0, 0, both))
    used = sorted((first, stop) for first, _, stop, both in spans if both)
    if any(both != sorted(set(both)) for *_, both in spans) or any(a[1] > b[0] for a, b in zip(used, used[1:])):
        base, spans = 0, [(0, 0, 0, [])] * count      # Another order of the numbers: one bit for each register.

    def mask(rows):
        return sum(1 << (d - base) for d in {d for _, d in rows} if d >= base)
    adds = [(1 << b, mask(body[b]), mask(phis.get(b, []))) for b in range(count)]
    everything = mask([r for rows in (*phis.values(), *body) for r in rows])
    state = [(0, 0)] + [((1 << count) - 1, everything)] * (count - 1)
    arrive, changed = {}, True
    for a, to in edges:
        arrive.setdefault(to, []).append(a)
    while changed:
        changed = False
        for b in range(1, count):
            done, extra = state[b]
            for a in arrive.get(b, ()):
                done &= state[a][0] | adds[a][0]
                extra &= state[a][1] | adds[a][1] | adds[b][2]
            if (done, extra) != state[b]:
                state[b], changed = (done, extra), True
    owner = {d: f"({w + 1}, {b if d < base else 0})" for b in range(count) for w, d in (*phis.get(b, []), *body[b])}
    widths = [(i, owner.get(i, "(0, 0)")) for i in range(size)]
    homes = [(b, f"⟨{hex(done)}, {spans[b][0]}, {spans[b][1]}, {spans[b][2]}, {hex(extra)}⟩")
             for b, (done, extra) in enumerate(state)]
    return f"⟨{size}, {base}, {index(widths)}, {index(homes)}⟩", base


def joined(texts):
    """The list of a block body, or of a part of it: `(a ++ (b ++ []))`."""
    body = "[]"
    for text in reversed(list(texts)):
        body = f"({text} ++ {body})"
    return body


def theorems(prog, pieces, base, name="old"):
    """The theorem `reads` about the Lean program `name`, with its lemmas. `written` is the layout.

    `pieces` has (Lean text, number of instructions) for the lists that make each block body. It is None if the body has
    another form. The kernel frees its terms after each theorem, so a function with more than READS instructions gets one
    theorem for each block, or for each part of a long block.
    """
    from region_program import LOCATIONS, lean_term, target
    head = f"theorem reads : {name}.readsOK written = true := "
    if pieces is None or sum(len(insts) for insts, _ in prog.blocks) <= READS:
        return [head + "by decide +kernel"]
    sites = prog.CHOICES or prog.FLOATS
    walk, whole = ("readsSites", "ReadsAllSites") if sites else ("readsInsts", "ReadsAll")
    kind = "FPProgram" if prog.FLOATS else "ChoiceProgram" if prog.CHOICES else "Program"
    cut_rule = "readsFP_cut" if prog.FLOATS else walk + "_cut"

    def listed(texts):
        return f"(compileAll .none {joined(texts)})" if prog.FLOATS else joined(texts)
    out = []
    for b, ((insts, term), parts) in enumerate(zip(prog.blocks, pieces, strict=True)):
        home = f"(written.block.at {b})"
        groups, at = [([], 0)], 0
        for text, size in parts:
            if at - groups[-1][1] >= READS // 2:
                groups.append(([], at))
            groups[-1][0].append(text)
            at += size
        # The numbers at the start of a group: those of `Layout.next` and `Layout.more` after the earlier instructions.
        writes = [target(i)[1] for i in insts]
        starts = [(f"{home}.start", f"{home}.extra")]
        for _, first in groups[1:]:
            done = {d for d in writes[:first] if d < LOCATIONS}
            number = max((d + 1 for d in done if d < base), default=None)
            mask = sum(1 << (d - base) for d in done if d >= base)
            starts.append((f"{home}.start" if number is None else str(number),
                           f"({home}.extra ||| {hex(mask)})" if mask else f"{home}.extra"))
        final = f"(({lean_term(term)} : Jump).readsOK written {b})"
        for k, (texts, _) in enumerate(groups):
            then = final if k + 1 == len(groups) else f"(ends {starts[k + 1][0]} {starts[k + 1][1]})"
            out.append(f"theorem reads_{b}_{k} : {walk} written {home}.before {home}.first {then} {listed(texts)} "
                       f"{starts[k][0]} {starts[k][1]} = true := by decide +kernel")
        proof = f"reads_{b}_{len(groups) - 1}"
        for k in reversed(range(len(groups) - 1)):
            cut = "(.cons " * len(groups[k][0]) + ".nil" + ")" * len(groups[k][0])
            proof = f"({cut_rule} {cut} reads_{b}_{k} {proof})"
        out.append(f"theorem reads_{b} : {walk} written {home}.before {home}.first {final} "
                   f"{listed(text for text, _ in parts)} {home}.start {home}.extra = true := {proof}")
    spine = ".nil"
    for b in reversed(range(len(prog.blocks))):
        spine = f"(.cons (m := {b + 1}) reads_{b} rfl {spine})"
    blocks = f"({name}.at .none).blocks" if prog.FLOATS else f"{name}.blocks"
    return [*out, f"{head}{kind}.readsOK_of_blocks (by decide +kernel) (show {whole} written 0 {blocks} from {spine})"]
