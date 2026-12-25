"""Block-local site steps for the sequential memory planner. Lean checks FPMemoryStep.sites."""
from region_compose import reads
from region_float import MARKS, formats, is_conversion, is_fp, relaxes, shape, trip
import region_float_search as floats
from region_program import target


def pairing(a, c):
    """The rule for one site on both sides, or None."""
    if floats.marked(a, c):
        return "mark" if a[0] in MARKS else "rewrite"
    if {a[0], c[0]} & {*MARKS, "rewrite"}:
        return None
    return "site" if shape(a) == shape(c) else "relax" if relaxes(a, c) else None


def extends(inst):
    """The rule `extend` has a theorem for this conversion."""
    if inst[0] not in ("cast", "castIn"):
        return False
    a, b = formats(inst)
    try:
        return a.width < b.width and bool(trip(inst))
    except ValueError:
        return False


def missed_trips(insts, plan):
    """Extensions taken as twins whose truncations lost their result relation."""
    twins = {}
    for step, state in plan.every():
        rule = step.get("fp", {}).get("rule")
        if rule not in ("twin", "old"):
            continue
        i = state[0] - 1  # Both rules consume one old instruction.
        inst = insts[i]
        if rule == "twin" and extends(inst):
            twins[target(inst)] = i
        elif rule == "old" and is_conversion(inst):
            first = twins.get(reads(inst)[0])
            if first is not None and floats.folds(insts[first], inst):
                yield first


def recanon(planner, emit, found, mem, a, old):
    """Reuse a canonical result while its new-side mate is still live."""
    if a is None or a[0] not in ("canon", "canonIn") or not mem.free(target(a)):
        return
    x, operand = target(a), reads(a)[0]
    for b, k, kind in mem.sites:
        first = old((b, k))
        if kind != "result" or shape(first) != shape(a) or target(first) != operand:
            continue
        for y in planner.new_partners(found, *operand):
            yield emit("fp", 1, 0, planner.write(found, [x], (), [(*x, y)]), mem.forget(x, old),
                       fp=dict(rule="recanon", operand=first[-1], mate=y))


def steps(planner, emit, found, mem, a, c, at, old):
    """The steps with a site. `a` and `c` are the next instructions of both sides, and `at` is the position of `a`.

    `mem.sites` has the old sites that a fact of `FPMemoryStep` describes: (block, index, "via" or "result").
    """
    fa, fc = a is not None and is_fp(a), c is not None and is_fp(c)
    if fa and mem.free(target(a)):
        x, operands, kept = target(a), reads(a), mem.forget(target(a), old)

        def noted(kind):
            return kept if x in operands else kept.but(sites=[(*at, kind), *kept.sites])
        rule = pairing(a, c) if fc else None
        if rule and all(v == w and planner.related(found, v, q, r) for (v, q), (w, r) in zip(operands, reads(c))):
            y = target(c)
            yield emit("fp", 1, 1, planner.write(found, [x], [y], [(*x, y[1])]), noted("result") if rule == "site" else kept,
                       fp=dict(rule=rule))
            # The search continues with the other steps only if this one gives no proof: an operation can have a later partner.
        if fc:
            # Prefer pairing two sites to consuming only the old one.
            yield from recanon(planner, emit, found, mem, a, old)
        extension = emit("fp", 1, 0, planner.write(found, [x]), noted("via"), fp=dict(rule="extend")) if extends(a) else None
        if extension and at in planner.prefer_extend:
            yield extension
        for b, k, kind in mem.sites:
            first = old((b, k))
            if kind == "via" and target(first) == operands[0] and is_conversion(a) and floats.folds(first, a):
                rule, name, (w, e) = "truncate", "operand", reads(first)[0]
            elif kind == "result" and shape(first) == shape(a) and reads(first) == operands:
                rule, name, (w, e) = "twin", "first", target(first)
            else:
                continue
            for y in planner.new_partners(found, w, e):
                yield emit("fp", 1, 0, planner.write(found, [x], (), [(*x, y)]), kept, fp={"rule": rule, name: e, "mate": y})
        if extension and at not in planner.prefer_extend:
            yield extension
        elif not extension and a[0] not in MARKS:
            yield emit("fp", 1, 0, planner.write(found, [x]), kept, fp=dict(rule="old"))
    if fc:
        yield emit("fp", 0, 1, planner.write(found, (), [target(c)]), mem, fp=dict(rule="new"))
