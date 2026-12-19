"""Alignment search for two abstract programs. Untrusted search.

Input: two programs of the IR of `relfind`, and nothing else. The caller gives
no cut, no phase, no hit count and no invariant. `proposals` reads only the
control flow and lists alignments in a fixed order:

1. `sync`: one old loop iteration for one new loop iteration;
2. `stop-k`: the side with the smaller loop goes round up to `k` times for one
   round of the other side (a stop rule at the loop header);
3. `phased`: cut pairs inside the larger loop (`half`, `tail`).

`solve` tries them in that order. A proposal that the relation discoverer
cannot close is a recoverable failure: the next proposal is tried. A found
solution goes to Lean, and only a proof that Lean accepts ends the search with
`CHECKED`. A concrete counterexample ends it with `REFUTED`, because it does
not depend on the alignment. Each round is logged with its proposal, its
failure and the digest of the fixed contract, which no round may change.
"""
import hashlib
import json

from . import relfind
from .relfind import Prog, succs

MAX_HITS = 4
ROUNDS = 6


def shape(prog):
    """Entry, return blocks and natural loops (header to block set) of one program."""
    entry, seen, stack, back = prog.order[0], set(), [], []

    def walk(b):
        seen.add(b)
        stack.append(b)
        for t in succs(prog, b):
            if t in stack:
                back.append((b, t))
            elif t not in seen:
                walk(t)
        stack.pop()
    walk(entry)
    preds = {b: [p for p in prog.order if p in seen and b in succs(prog, p)] for b in prog.order}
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
    """Yield `(name, alignment)` in the fixed order. Only the control flow is read."""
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
    if len(lo) == len(ln):
        return
    # The side with the smaller loop body takes more rounds for one round of the other side.
    small, large, loop, head = ("oldHit", "new", ln, hn) if len(lo) < len(ln) else ("newHit", "old", lo, ho)
    prog = new if large == "new" else old

    def stop(k):
        return dict(cuts=cuts, arcs=[*frame, *[("H", "H", True, True, {small: j}) for j in range(k, 1, -1)],
                                     ("H", "H", True, True)])

    def phased(inner):
        # The smaller side is at its header at both inner cuts. The larger side is at its header, then inside.
        at = (lambda block: (ho, block)) if large == "new" else (lambda block: (block, hn))
        moves = (lambda small_moves, large_moves: (small_moves, large_moves)) if large == "new" else (
            lambda small_moves, large_moves: (large_moves, small_moves))
        return dict(cuts=[entry, ("H", ho, hn), ("half", *at(head)), ("tail", *at(inner)), exits],
                    arcs=[*frame, ("H", "half", *moves(True, False)), ("half", "H", True, True),
                          ("H", "tail", True, True), ("tail", "H", *moves(False, True))])
    yield "stop-2", stop(2)
    for inner in loop:
        # An inner block that can go back to the header early, and can also stay in the loop.
        after = succs(prog, inner)
        if inner != head and head in after and any(t in loop and t != head for t in after):
            yield "phased-" + inner, phased(inner)
    for k in range(3, min(MAX_HITS, len(loop)) + 1):
        yield f"stop-{k}", stop(k)


def first_failure(sol):
    for x in sol["unresolved"]:
        return x["failure"], x.get("need")
    for x in sol["attempts"]:
        if x.get("failure"):
            return x["failure"], x.get("kind")
    return None, None


def solve(old, new, *, total=False, budget=None, root=None, rounds=ROUNDS, proposer=proposals, seed=1,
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
            sol = relfind.discover(old, new, alignment, total=total, budget=budget, name=f"{name}-{label}", seed=seed)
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
            log.append(dict(row, counterexample=sol["counterexample"]))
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
