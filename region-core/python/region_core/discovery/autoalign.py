"""Dominance cuts and alignments derived from symbolic changes to loop guards."""
import hashlib
import json

from . import relfind
from .relfind import Prog, succs

ROUNDS = 6


def shape(prog):
    """Entry, return blocks and natural loops (header to block set) of one program."""
    entry = prog.order[0]
    seen, todo = set(), [entry]
    while todo:
        b = todo.pop()
        if b not in seen:
            seen.add(b)
            todo.extend(succs(prog, b))
    preds = {b: [p for p in prog.order if p in seen and b in succs(prog, p)] for b in seen}
    dom = {b: {entry} if b == entry else seen.copy() for b in seen}
    changed = True
    while changed:
        changed = False
        for b in prog.order:
            if b in seen and b != entry:
                smaller = {b} | set.intersection(*(dom[p] for p in preds[b]))
                if smaller != dom[b]:
                    dom[b], changed = smaller, True
    back = [(p, h) for h in prog.order if h in seen for p in preds[h] if h in dom[p]]
    loops = {}
    for latch, head in back:
        body, todo = loops.setdefault(head, {head}), [latch]
        while todo:
            b = todo.pop()
            if b not in body:
                body.add(b)
                todo.extend(preds[b])
    return dict(entry=entry, rets=[b for b in prog.order if b in seen and prog.is_ret(b)],
                loops={h: [b for b in prog.order if b in loops[h]] for h in prog.order if h in loops})


def contract_digest(old, new, total):
    """Digest of what no round may change: programs, inputs, observation, direction, conclusion."""
    doc = dict(old=old.text, new=new.text, direction="old->new", observation="ret", total=total,
               inputs=dict(params=old.params, oldFree=old.frees, newFree=new.frees))
    return hashlib.sha256(json.dumps(doc, sort_keys=True).encode()).hexdigest()


def proposals(old, new):
    """Pair headers, then group paths by the change in distance to the exit."""
    old = old if isinstance(old, Prog) else Prog(old, "old")
    new = new if isinstance(new, Prog) else Prog(new, "new")
    a, b = shape(old), shape(new)
    if len(a["rets"]) != 1 or len(b["rets"]) != 1 or len(a["loops"]) != len(b["loops"]) or len(a["loops"]) > 1:
        return
    exits = ("X", a["rets"][0], b["rets"][0])
    entry = ("P", a["entry"], b["entry"])
    if not a["loops"]:
        yield "sync", dict(cuts=[entry, exits], arcs=[("P", "X", True, True)])
        return
    (ho, lo), = a["loops"].items()
    (hn, ln), = b["loops"].items()
    cuts = [entry, ("H", ho, hn), exits]
    frame = [("P", "H", True, True), ("H", "X", True, True)]
    yield "sync", dict(cuts=cuts, arcs=[*frame, ("H", "H", True, True)])
    old_trip, new_trip = relfind.trip(old, ho, "o"), relfind.trip(new, hn, "n")
    if not old_trip or not new_trip or old_trip[0] != new_trip[0]:
        return
    left, right = old_trip[1], new_trip[1]
    if max(left) > max(right):
        small, large, loop, head, prog = "newHit", "old", lo, ho, old
        left, right = right, left
    else:
        small, large, loop, head, prog = "oldHit", "new", ln, hn, new
    if len(left) != 1 or any(d % left[0] for d in right):
        return
    counts = sorted({d // left[0] for d in right}, reverse=True)
    if counts[0] <= 1:
        return
    arcs = [("H", "H", True, True, {small: j}) if j > 1 else ("H", "H", True, True) for j in counts]
    yield f"stop-{counts[0]}", dict(cuts=cuts, arcs=[*frame, *arcs])
    if counts != [2, 1]:
        return

    def phased(inner):
        # The smaller side is at its header at both inner cuts. The larger side is at its header, then inside.
        at = (lambda block: (ho, block)) if large == "new" else (lambda block: (block, hn))
        moves = (lambda small_moves, large_moves: (small_moves, large_moves)) if large == "new" else (
            lambda small_moves, large_moves: (large_moves, small_moves))
        return dict(cuts=[entry, ("H", ho, hn), ("half", *at(head)), ("tail", *at(inner)), exits],
                    arcs=[*frame, ("H", "half", *moves(True, False)), ("half", "H", True, True),
                          ("H", "tail", True, True), ("tail", "H", *moves(False, True))])
    for inner in loop:
        # An inner block that can go back to the header early, and can also stay in the loop.
        after = succs(prog, inner)
        if inner != head and head in after and any(t in loop and t != head for t in after):
            yield "phased-" + inner, phased(inner)


def first_failure(sol):
    for x in sol["unresolved"]:
        return x["failure"], x.get("need")
    for x in sol["attempts"]:
        if x.get("failure"):
            return x["failure"], x.get("kind")
    return None, None


def solve(old, new, *, total=False, budget=None, root=None, rounds=ROUNDS, proposer=proposals,
          name="auto"):
    """Search an alignment and its relations. Lean decides when `root` is given.

    Returns `status` (`CHECKED`, `DISCOVERED` without Lean, `REFUTED`,
    `UNRESOLVED` or `UNKNOWN`), the `solution` of the last successful round,
    the `rounds` log and, when the budget ends the search, the best local
    evidence found so far in `partial`.
    """
    fixed = contract_digest(Prog(old, "old") if isinstance(old, str) else old,
                            Prog(new, "new") if isinstance(new, str) else new, total)
    log, partial, status, solution, known = [], None, "UNRESOLVED", None, {}
    listed = proposer(old, new)
    for k, (label, alignment) in enumerate(listed):
        if k >= rounds:
            log.append(dict(round=k, proposal=label, status="UNKNOWN", failure="verifier-limit", need="rounds",
                            contract=fixed))
            status = "UNKNOWN"
            break
        row = dict(round=k, proposal=label, contract=fixed,
                   alignment=dict(cuts=[list(c) for c in alignment["cuts"]], arcs=[list(a) for a in alignment["arcs"]]))
        try:
            sol = relfind.discover(old, new, alignment, total=total, budget=budget, name=f"{name}-{label}")
        except ValueError as exc:
            log.append(dict(row, status="UNKNOWN", failure="try-other-cut", need=str(exc)))
            continue
        failure, need = first_failure(sol)
        row.update(status=sol["status"], failure=None if sol["status"] == "DISCOVERED" else failure,
                   need=None if sol["status"] == "DISCOVERED" else need, fingerprint=sol.get("fingerprint"))
        # A relation at a cut pair that an earlier round found in the same form. It is found again, not trusted.
        row["sameRelationAsEarlier"] = sorted(
            c for c, atoms in sol["relations"].items()
            if atoms and known.get((c, tuple(next(x[1:] for x in alignment["cuts"] if x[0] == c)))) == atoms)
        for c, atoms in sol["relations"].items():
            known[c, tuple(next(x[1:] for x in alignment["cuts"] if x[0] == c))] = atoms
        # The abstract search has no separate local proofs, so no proof is reused between rounds.
        row["reusedLocalProofs"] = []
        if sol["status"] == "REFUTED":
            log.append(dict(row, counterexample=sol["counterexample"], failure=None, need=None))
            return dict(status="REFUTED", solution=sol, rounds=log, contract=fixed, partial=None)
        if sol["status"] == "DISCOVERED":
            if root is None:
                log.append(row)
                return dict(status="DISCOVERED", solution=sol, rounds=log, contract=fixed, partial=None)
            ok, seconds, out, theorems = relfind.lean_check(sol, root)
            row.update(lean=dict(ok=ok, seconds=round(seconds, 2), theorems=theorems,
                                 detail=None if ok else relfind.first_error(out)))
            if ok:
                log.append(row)
                return dict(status="CHECKED", solution=sol, rounds=log, contract=fixed, partial=None)
            row.update(status="UNRESOLVED", failure="need-stronger-fact", need="lean")
        if sol["status"] == "UNKNOWN" and failure == "verifier-limit":
            status = "UNKNOWN"
        closed = {c: atoms for c, atoms in sol["relations"].items() if atoms}
        if closed and (partial is None or len(closed) >= len(partial["relations"])):
            # Local evidence stays when the search ends without a proof.
            partial = dict(proposal=label, relations=closed, facts=sol["facts"])
        log.append(row)
    return dict(status=status, solution=solution, rounds=log, contract=fixed, partial=partial)


__all__ = ["contract_digest", "proposals", "shape", "solve"]
