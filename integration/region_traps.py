"""Find the reason for each trap of a changed region. Untrusted search.

`InstsSim.traps` (GMIR/Traps.lean) needs a reason for each condition of the new
side: the local certificate shows it, or the old side has the same condition.
`plan` proposes positions in the two condition lists, which Lean computes
itself (`oldConds`, `newConds`). A wrong proposal does not elaborate.

A condition is a key `(signed, dividend, divisor)` over interned expressions of
the region inputs, so two spellings of one condition are equal here.
"""
from region_core.statement import postorder

import fixed_point
import traps


class Terms:
    """Interned expressions."""

    def __init__(self):
        self.ids, self.rows = {}, []

    def node(self, *key):
        if key not in self.ids:
            self.ids[key] = len(self.rows)
            self.rows.append(key)
        return self.ids[key]

    def literal(self, term):
        row = self.rows[term]
        return row[2] if row[0] == "lit" else None

    def result(self, term, slot):
        """One result of an operation. The first result stands for the operation."""
        return self.node("result", term, slot) if slot else term

    def trap(self, op, width, args):
        """The condition key of a division, or None if it never traps."""
        if fixed_point.divides(op):
            # `Expr.runs` of a fixed-point division is about the complete operation. No divisor is safe for it.
            return op, *args
        if op not in traps.DIVISIONS or traps.safe(op, width, self.literal(args[1])):
            return None
        return op[2] == "S", *args


def of_statement(terms, dag, side):
    """The conditions that `traps.expand` writes for one side, in its order."""
    ids, found = {}, {}

    def ref(a):
        if a[0] == "in":
            return terms.node("in", a[1])
        if a[0] == "lit":
            return terms.node("lit", a[1], int(a[2], 16))
        return terms.result(ids[a[1]], a[2])
    for n in postorder(dag, side):
        op, flags, types, args = dag["nodes"][n]
        refs = [ref(a) for a in args]
        # A copy has no node in the certificate and is no operation of the program. Nor have a scalar G_BITCAST and a barrier.
        ids[n] = refs[0] if op in ("COPY", "G_BITCAST", "G_CONSTANT_FOLD_BARRIER") else terms.node("op", op, frozenset(flags), types[0], *refs)
        key = terms.trap(op, int(types[0][1:]), refs)
        if key:
            found[key] = None
    return list(found)


def of_instructions(terms, insts, inputs, consts, condition=None, state=None):
    """`trapConds` of one side: one key for each division of the list that can trap.

    `condition(width, expression, operands)` gives another key for each instruction, or None (`needConds`).
    `state` has the values of registers at the start. It has those at the end after the call.
    """
    state, found = {} if state is None else state, []
    for w, r, value in consts:
        state.setdefault((w, r), terms.node("lit", f"i{w}", value))
    for k, key in enumerate(inputs):
        state.setdefault(key, terms.node("in", k))

    def atom(a):
        if a[0] == "lit":
            return terms.node("lit", f"i{a[1]}", int(a[2], 16))
        key = a[2], a[1]
        return state[key] if key in state else terms.node("free", *key)
    for w, dst, expr in insts:
        if expr[0] == "op":
            # An operation with two results is two instructions here. Each one has the condition.
            name, _, slot = expr[1].partition("#")
            op, *flags = name.split("+")
            args = [atom(a) for a in expr[3]]
            if key := condition(w, expr, args) if condition else terms.trap(op, w, args):
                found.append(key)
            # The type in the statement is the one of the first result, which is the type of the first operand.
            first = (expr[3][0][2] if expr[3][0][0] == "in" else expr[3][0][1]) if slot and op != "G_UNMERGE_VALUES" else w
            state[w, dst] = terms.result(terms.node("op", op, frozenset(flags), f"i{first}", *args), int(slot or 0))
        else:
            state[w, dst] = atom(expr)
    return found


def plan(lists, ins, consts, dag=None):
    """Positions for `InstsSim.traps`, or None if the plain region step is enough.

    `dag` is the statement of the local certificate. Raise `LookupError` with the
    count of open conditions if a trap of the new side has no reason.
    """
    terms = Terms()
    old = of_instructions(terms, lists["old"], [(w, a) for w, a, _ in ins], consts["old"])
    new = of_instructions(terms, lists["new"], [(w, b) for w, _, b in ins], consts["new"])
    marked = dag is not None and traps.needs_header(dag)
    if not marked and not new:
        return None
    assume, show = (of_statement(terms, dag, s) for s in (0, 1)) if marked else ([], [])
    return positions(old, new, assume, show)


class Unjustified(LookupError):
    """A new division has no matching condition."""


def positions(old, new, assume, show):
    """Use the first occurrence of each condition, including repeated results."""
    def first(keys):
        indices = {}
        for i, key in enumerate(keys):
            indices.setdefault(key, i)
        return indices

    source, target = first(old), first(new)
    if not source.keys() >= set(assume) or not target.keys() >= set(show):
        raise LookupError("a condition of the local statement is not a condition of the region")
    known = first(show)
    shared = [k for k in target if k not in known and k in source]
    known.update((k, i) for i, k in enumerate(shared, len(show)))
    if missing := target.keys() - known.keys():
        raise Unjustified(f"{len(missing)} division conditions of the new side have no reason")
    return dict(assume=[source[k] for k in assume], show=[target[k] for k in show],
                shared=[source[k] for k in shared], all=[known[k] for k in new])
