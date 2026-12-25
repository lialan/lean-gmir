"""One symbolic hardware lane suffices: no operation reads another lane."""
from symbolic_bits import Circuit, bits, value


def query(codes, registers, budget):
    c = Circuit()
    lane, active, scc = c.word(5), c.fresh(), c.fresh()
    entry = {r: c.word(32) for r in registers}

    def execute(code):
        dst, lhs, rhs, *suffix = code
        cells = entry.copy()
        cells[dst] = c.select(active, c.add(entry[lhs], entry[rhs])[0], entry[dst])
        if len(suffix) == 3:
            r, x, index = suffix
            cells[r] = c.select(c.equal(lane, bits(5, index)), bits(32, x), cells[r])
        if len(suffix) == 2:
            return cells, c.equal(bits(32, suffix[0]), bits(32, suffix[1]))
        return cells, scc

    (old, a), (new, b) = map(execute, codes)
    different = {r: -c.equal(old[r], new[r]) for r in entry}
    goal = c.either(c.xor(a, b), c.any(different.values()))
    # Prefer a difference outside EXEC when there is one. No concrete trial.
    model = c.solve(goal, budget, prefer=[-active])
    if model is None:
        return None
    index = value(model, lane)
    # Complete the single symbolic bit to a partial wave mask.
    mask = 1 << index
    if active not in model:
        mask ^= (1 << 32) - 1
    reg = next((r for r, literal in different.items() if literal in model), codes[0][0])
    return {"$exec": mask, "$scc": int(scc in model), "lane": index, "register": reg,
            **{f"$vgpr{r}": value(model, word) for r, word in entry.items()}}
