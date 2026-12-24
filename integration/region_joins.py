"""Lean text for facts about the PHIs of an edge (27A11 and 27A12). Trusted part, used by `region_context.Facts`.

A value fact is `["value", w, r, op, n]`. It says that register `r` of width `w` is equal to `op r n`:

    G_AND   each bit that is zero in `n` is zero in `r`     G_OR    each bit that is one in `n` is one in `r`
    G_UMIN  `r` is at most `n`, as an unsigned number       G_UMAX  `r` is at least `n`

With the operation `COPY`, `n` is the number of another register of the same width, and `r` is equal to it. Two lanes that
come from one frozen value have this relation after a PHI: each lane alone can have every value.

It holds also for poison, so it does not say that `r` is defined. No value fact is believed. Each edge that writes `r`
with a PHI needs its own reason in `composition.joins`:

    from, slot         the block of the jump, and 0 for the only or the true edge, 1 for the false edge
    fact               the value fact
    defs, conds, base  the facts before the jump, or of the edge itself, that the local statement uses
    certificate        the certificate of the local statement, or null if both sides of the equation are one term

At a loop header, the edge from outside is the entry case and the backedge is the induction step. Lean checks each
reason with `FactFlow.deduce` (GMIR/JoinFacts.lean). An edge without a reason has no proof of the block.
"""
import re

from region_core.canon import require

OPERATIONS = ("G_AND", "G_OR", "G_UMIN", "G_UMAX")
FIELDS = {"from", "slot", "fact", "defs", "conds", "base", "certificate"}


def instruction(ref):
    """The equation of a value fact as an instruction tuple of `region_program.Program`."""
    require(len(ref) == 5, "composition value fact")
    _, w, r, op, n = ref
    require(type(w) is int and w > 0 and type(r) is int and r >= 0, "composition value fact register")
    if op == "COPY":
        require(type(n) is int and n >= 0 and n != r, "composition value fact register")
        return w, r, ("in", n, w)
    require(op in OPERATIONS, "composition value fact operation")
    require(type(n) is str and re.fullmatch("[0-9a-f]+", n) and len(n) == (w + 3) // 4 and int(n, 16) >> w == 0,
            "composition value fact literal")
    return w, r, ("op", op, w, [("in", r, w), ("lit", w, n)])


def name(k):
    """The name of the local statement of row `k` of `composition.joins` in `composition.contexts`."""
    return f"edge-{k}"


def certificates(doc):
    """The certificate of each reason that needs one."""
    rows = doc.get("joins", [])
    require("joins" not in doc or "facts" in doc, "composition.joins without facts")
    for row in rows:
        require(type(row) is dict and row.keys() == FIELDS, "composition.joins row")
        require(row["certificate"] is None or type(row["certificate"]) is str, "composition.joins certificate")
    return {name(k): row["certificate"] for k, row in enumerate(rows) if row["certificate"] is not None}


def edges(term):
    """The target, the PHIs and the condition of each edge of a jump."""
    if term[0] == "br":
        return [(term[1], term[2], None)]
    if term[0] == "brcond":
        return [(term[2], term[3], ["edge", term[1], True]), (term[4], term[5], ["edge", term[1], False])]
    return []


class Joins:
    """The reasons of one document. `facts` is the `region_context.Facts` that owns the names of the facts."""

    def __init__(self, facts, doc, cases, guarded):
        self.facts, self.cases, self.guarded = facts, cases, guarded
        self.rows, self.used = {}, set()
        certificates(doc)
        for k, row in enumerate(doc.get("joins", [])):
            require(all(type(row[x]) is int and row[x] >= 0 for x in ("from", "slot")), "composition.joins edge")
            require(all(type(row[x]) is list for x in ("fact", "defs", "conds", "base")), "composition.joins row")
            key = row["from"], row["slot"], tuple(row["fact"])
            require(key not in self.rows, "composition.joins has two reasons for one fact")
            self.rows[key] = k, row

    def named(self):
        """Each fact that a reason mentions."""
        return [ref for _, row in self.rows.values() for ref in [row["fact"], *row["defs"], *row["conds"]]]

    def reason(self, b, slot, phis, before, edge, ref, theorem):
        """The theorem that the edge gives one fact. `phis` is the Lean list of the PHIs of the edge."""
        require((b, slot, tuple(ref)) in self.rows, "composition fact without a reason")
        self.used.add((b, slot, tuple(ref)))
        _, row = self.rows[b, slot, tuple(ref)]
        facts, x = self.facts, "X" + theorem
        pool = [*before, *([edge] if edge else [])]
        used = [*row["defs"], *row["conds"]]
        require(all(r in pool for r in used), "composition.joins uses a fact that does not hold")
        fact = facts.fact(ref)
        head = f"theorem {theorem} : FactFlow {facts.list(before)} [] {facts.option(edge)} {phis} [{fact}] := "
        out = [f"def {x} : Context := {facts.context(row)}"]
        if row["certificate"] is None:
            # The two sides of the equation are one term under the definitions, or two literals. The kernel compares them.
            require(row["conds"] == [], "composition.joins without a certificate")
            gives = "(fun _ _ _ => rfl)"
        else:
            case, text = self.cases[row["certificate"]]
            guard = self.guarded(text)
            require(guard or not row["conds"], "composition.joins premises")
            rule = f"({x}.factRule {phis} {fact})"
            shown = f"guardRule ({x}.given []) [] {rule}" if guard else rule
            proved = f"b{theorem} ▸ {case}.verified"
            out.append(f"theorem b{theorem} : {shown} = {case}.rewrite := rfl")
            gives = f"(.of_rule ({f'guardRule_valid.1 ({proved})' if guard else f'.plain ({proved})'}))"
        return [*out, f"{head}.deduce (C := {x}) [{', '.join(str(pool.index(r)) for r in used)}] rfl {gives}"]

    def block(self, b, term, before):
        """Theorems for the edges of a block, and the proof of `Jump.Carries`."""
        out, proofs = [], []
        for slot, (target, phis, edge) in enumerate(edges(term)):
            after, written = self.facts.start[target], {(w, dst) for w, dst, _ in phis}
            text = "[" + ", ".join(map(self.facts.lean_inst, phis)) + "]"
            head = f"FactFlow {self.facts.list(before)} [] {self.facts.option(edge)} {text}"
            # A fact about a PHI needs its reason. Each other fact holds before the edge or is its condition.
            parts, plain = [], []

            def flush():
                if plain:
                    parts.append(f"m_{b}_{slot}_{len(parts)}")
                    out.append(f"theorem {parts[-1]} : {head} {self.facts.list(plain)} := "
                               f".mk {self.facts.origins(before, plain, edge=edge)} (by decide +kernel) rfl")
                    plain.clear()
            for k, ref in enumerate(after):
                if ref[0] == "value" and (ref[1], ref[2]) in written:
                    flush()
                    theorem = f"j_{b}_{slot}_{k}"
                    out.extend(self.reason(b, slot, text, before, edge, ref, theorem))
                    parts.append(theorem)
                else:
                    plain.append(ref)
            flush()
            proof = parts.pop() if parts else "(.mk [] rfl rfl)"
            for part in reversed(parts):
                proof = f"(FactFlow.append {part} {proof})"
            out.append(f"theorem e_{b}_{slot} : {head} {self.facts.list(after)} := {proof}")
            proofs.append(f"e_{b}_{slot}")
        return out, "trivial" if not proofs else proofs[0] if len(proofs) == 1 else f"⟨{', '.join(proofs)}⟩"

    def finish(self):
        """A reason that no edge used says nothing about the program. It is an error in the document."""
        require(self.used == set(self.rows), "composition.joins has an unused reason")
