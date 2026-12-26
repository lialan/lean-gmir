"""Symbolic paths for integer choice refutations and certificates of divergence.

The path condition includes every transfer through the incoming PHIs. A cycle
requires equality on the control slice at a repeated block. Reaching the search
bound contributes no outcome. GMIR/Refute.lean checks the slice and period.
"""
from types import SimpleNamespace
from typing import NamedTuple

import fixed_point
import symbolic
from region_choice import Exhausted
from region_compose import reads
from region_core import contract as rules
from region_core.exec import Unsupported as NotExecutable
from region_partial import FIELDS, limited, partial
from region_plan import Logic
from region_program import (LOCATIONS, SOURCE_BITS, admissible, can_trap, check_refutation, is_site, location, programs, stop,
                            target, width)


def may_trap(inst):
    """In one of the readings of GMIR/Reading.lean."""
    return can_trap(inst) or partial(inst[2])


def control_slice(blocks, visited):
    """The registers that decide traps and branches in the visited blocks, closed under reads."""
    insts, keep = [], set()
    for b in visited:
        body, term = blocks[b]
        insts += body
        if term[0] == "br":
            insts += term[2]
        elif term[0] == "brcond":
            keep.add((1, term[1]))
            insts += [*term[3], *term[5]]
    for inst in insts:
        if may_trap(inst):
            keep.update(reads(inst))
    changed = True
    while changed:
        changed = False
        for inst in insts:
            if (inst[0], inst[1]) in keep and not keep.issuperset(reads(inst)):
                keep.update(reads(inst))
                changed = True
    return sorted(keep)


class Path(NamedTuple):
    guard: int
    end: dict
    coins: list
    tag: object = None
    outputs: tuple = ()
    writes: tuple = ()


def read(regs, key):
    return regs.get(key, Logic.lit(key[0], None))


class Transfer(Logic):
    """One variable per entry bit and per dynamic choice bit, shared by all its uses."""

    def __init__(self, inputs, defined=()):
        super().__init__()
        self.inputs = {n: self.fresh(w, (w, location(n)) in defined) for n, w in sorted(inputs)}
        self.entry = {(len(x[1]), location(n)): x for n, x in self.inputs.items()}
        self.universal, self.quotients = set(), {}
        self.domain = 1
        self.limits = set()

    def expression(self, inst, regs, guard=1):
        w, _, expr = inst

        def atom(a):
            return self.lit(a[1], int(a[2], 16)) if a[0] == "lit" else read(regs, (a[2], a[1]))
        if expr[0] != "op":
            return atom(expr), 1
        if form := fixed_point.parse(expr[1]):
            args = [atom(a) for a in expr[3]]
            if len(args) == 2 and fixed_point.exact(expr[1]):
                args.append(self.lit(1, 0))
            return self.fixed(w, form, args, guard)
        args = [atom(a) for a in expr[3]]
        if expr[1] == "TRUTH":
            ok, bits = args[0]
            invalid = self.all((guard, ok, self.any(bits[1:])))
            if invalid:
                self.limits.add("TRUTH operand range")
            self.domain = self.both(self.domain, self.neg(invalid))
            return (ok, bits[:1]), 1
        if expr[1] in FIELDS:
            return self.field(w, expr[1], args, guard), 1
        if limited(expr):
            raise Exhausted("symbolic transfer needs an operand range proof for " + expr[1])
        safe = 1
        if can_trap(inst):
            op, _, slot = expr[1].partition("#")
            if op not in ("G_UDIV", "G_UREM", "G_UDIVREM", "G_SDIV", "G_SREM", "G_SDIVREM"):
                raise Exhausted("unsupported symbolic trap condition for " + expr[1])
            safe = self.both(args[1][0], self.any(args[1][1]))
            a, b = args[0][1], args[1][1]
            ok = self.both(args[0][0], args[1][0])
            signed = op.startswith("G_S")
            remainder = slot == "1" or op in ("G_SREM", "G_UREM")
            if signed:
                minimum = self.equal(a, self.lit(w, 1 << (w - 1))[1])
                overflow = self.both(self.all(b), self.either(self.neg(args[0][0]), minimum))
                safe = self.both(safe, self.neg(overflow))
            if a == b:
                return (ok, self.lit(w, int(not remainder))[1]), safe
            if signed:
                def negate_if(sign, word):
                    return self.mux(sign, (1, self.add((0,) * w, word, True)[0]), (1, word))[1]

                quotient, rem = self.divide(negate_if(a[-1], a), negate_if(b[-1], b))
                result = negate_if(a[-1], rem) if remainder else negate_if(self.xor(a[-1], b[-1]), quotient)
                return (ok, result), safe
            if expr[1] == "G_UREM":
                mask = self.add(b, self.lit(w, 1)[1], True)[0]
                multiple = self.any(map(self.both, b, mask))
                if not self.both(guard, multiple):
                    return (ok, tuple(map(self.both, a, mask))), safe
            if expr[1] == "G_UDIV" and w > 8 and max(b) > 1:
                # Congruent symbolic quotients agree. Demand separation for
                # every interpretation, including the actual unsigned quotient.
                if (a, b) not in self.quotients:
                    bits = self.fresh(w)[1]
                    self.universal.update(self.support(bits))
                    self.quotients[a, b] = bits
                return (ok, self.quotients[a, b]), safe
        return self.operation(w, expr[1], args), safe

    def field(self, w, op, args, guard):
        """The field is defined only for size > 0 and offset + size <= w."""
        value, low, size = args
        n = max(w.bit_length(), len(low[1]), len(size[1])) + 1
        offset, count = (x[1] + (0,) * (n - len(x[1])) for x in (low, size))
        end = self.add(offset, count)[0]
        fits = self.neg(self.add(self.lit(n, w)[1], end, True)[1])
        valid = self.all((low[0], size[0], self.any(count), fits))
        if self.both(guard, self.neg(valid)):
            self.limits.add("field operand range")
        self.domain = self.both(self.domain, self.either(self.neg(guard), valid))
        shifted = self.operation(w, "G_LSHR", [value, low])[1]
        bits = []
        for i, bit in enumerate(shifted):
            inside = self.add(self.lit(n, i)[1], count, True)[1]
            fill = bits[-1] if bits and op == "G_SBFX" else 0
            bits.append(self.ite(inside, bit, fill))
        return (value[0], tuple(bits))

    def fixed(self, w, form, args, guard):
        """FixOp.ratio and FixOp.value. Work on magnitudes in twice the width."""
        signed, division, sat, scale, edge = form
        (_, a), (_, b), (_, (up,)) = args
        zero = (0,) * w

        def magnitude(x):
            if not signed:
                return x
            return self.mux(x[-1], (1, self.add(zero, x, True)[0]), (1, x))[1]

        x, y = magnitude(a), magnitude(b)
        negative = self.xor(a[-1], b[-1]) if signed else 0
        if division:
            dividend = (0,) * scale + x + (0,) * (w - scale)
            base, rem = self.divide(dividend, y + zero)
            fractional = self.any(rem)
        else:
            product = self.multiply(x + zero, y + zero)
            base = product[scale:] + (0,) * scale
            fractional = self.any(product[:scale])

        # Rounding a negative number down increases its absolute value.
        away = self.both(fractional, self.xor(up, negative))
        rounded = self.add(base, (away,) + (0,) * (2 * w - 1))[0]
        top = self.lit(2 * w, (1 << (w - int(signed))) - 1)
        bound = self.mux(negative, self.lit(2 * w, 1 << (w - 1)), top)[1]
        overflow = self.add(bound, rounded, True)[1]
        beyond = self.add(bound, base, True)[1] if edge else overflow
        fits = 1 if sat else self.neg(beyond)
        # If only the other direction fits, that result is the bound.
        mag = self.mux(overflow, (1, bound), (1, rounded))[1][:w]
        bits = self.mux(negative, (1, self.add(zero, mag, True)[0]), (1, mag))[1]
        nonzero = self.any(b) if division else 1
        # FixOp.fitsBoth also checks the unselected rounding direction.
        if not sat:
            outside = self.either(self.add(bound, base, True)[1], self.both(fractional, self.equal(base, bound)))
            self.require_operands(guard, args, self.neg(self.both(nonzero, outside)))
        defined = self.all(x[0] for x in args)
        value = self.all((defined, nonzero, fits)), bits
        if not division:
            return value, 1
        if not sat and args[0][0] != 1:
            # FixOp.runs_one covers all possible poison dividends by monotonicity.
            def runs_at(endpoint):
                return self.fixed(w, form, [self.lit(w, endpoint), *args[1:]], 0)[1]

            low = -(1 << (w - 1)) if signed else 0
            high = (1 << (w - int(signed))) - 1
            fits = self.ite(args[0][0], fits, self.both(runs_at(low), runs_at(high)))
        return value, self.all((args[1][0], args[2][0], nonzero, fits))

    def require_operands(self, guard, args, fits):
        # Function witnesses must stay in range for each rounding choice.
        defined = self.all(x[0] for x in args)
        required = self.both(defined, fits)
        if self.both(guard, self.neg(required)):
            self.limits.add("fixed-point operand range")
        self.domain = self.both(self.domain, self.either(self.neg(guard), required))

    def enumeration(self, inst, regs, guard, used):
        """Bound the product of ChoiceInst.numbers before building a witness."""
        w, _ = target(inst)
        kind = inst[0]
        if kind == "pick":
            active = 1
        elif kind == "freeze":
            active = self.neg(read(regs, (w, inst[3]))[0])
        elif kind == "anyext":
            active = read(regs, (inst[1], inst[4]))[0]
            w -= inst[1]
        elif kind == "use":
            ok, (flag,) = read(regs, (1, inst[4]))
            active = self.both(ok, flag)
        else:
            raise Exhausted("unsupported symbolic choice " + kind)
        needed = self.both(guard, active)
        if not needed:
            return used
        if used + w <= SOURCE_BITS:
            return used + w
        self.limits.add("source choice enumeration limit")
        self.domain = self.both(self.domain, self.neg(needed))
        if not self.domain:
            raise Exhausted("source choice enumeration limit")
        return used

    def choice(self, inst, regs, old):
        w, _ = target(inst)
        coin = self.fresh(w)
        if old:
            self.universal.update(self.nodes[n][0] for n in coin[1])
        kind = inst[0]
        if kind == "pick":
            return coin, coin
        if kind == "anyext":
            low = read(regs, (inst[1], inst[4]))
            return (low[0], low[1] + coin[1][inst[1]:]), coin
        if kind == "freeze":
            x = read(regs, (w, inst[3]))
            return self.mux(x[0], x, coin), coin
        if kind == "use":
            flag = read(regs, (1, inst[4]))
            ok, bits = self.mux(flag[1][0], coin, read(regs, (w, inst[3])))
            return (self.both(flag[0], ok), bits), coin
        raise Exhausted("unsupported symbolic choice " + kind)

    def cycle(self, blocks, at, regs, history, guard):
        for i, (b, before) in enumerate(history):
            if at != b:
                continue
            keep = control_slice(blocks, {k for k, _ in history[i:]})
            same = self.all(self.ite(a[0], self.both(b[0], self.equal(a[1], b[1])), self.neg(b[0]))
                            for r in keep for a, b in [(read(before, r), read(regs, r))])
            if self.both(guard, same):
                end = dict(kind="diverges", lead=i, period=len(history) - i, keep=[list(r) for r in keep])
                yield Path(self.both(guard, same), end, [])
                guard = self.both(guard, self.neg(same))

    def paths(self, program, old, cycles=False):
        """A bounded symbolic unfolding. Missing paths cannot satisfy a source obligation."""
        todo = [(0, self.entry, 1, [], (), [], 0)]
        self.incomplete = False
        steps = 0
        while todo:
            at, before, guard, coins, writes, history, used = todo.pop()
            if cycles:
                for path in self.cycle(program.blocks, at, before, history, guard):
                    yield path
                    guard = self.both(guard, self.neg(path.guard))
                if not guard:
                    continue
            if len(coins) >= 32:
                self.incomplete = True
                continue
            insts, term = program.blocks[at]
            steps += 1 + len(insts)
            if steps > 8000:
                raise Exhausted("symbolic path limit")
            regs, row = dict(before), []
            coins = [*coins, row]
            for inst in insts:
                coin, safe = None, 1
                if inst[0] == "access":
                    writes, safe, allowed = self.access(inst[1], regs, writes, old=old)
                    if not old:
                        guard = self.both(guard, allowed)
                elif is_site(inst):
                    if old:
                        used = self.enumeration(inst, regs, guard, used)
                    regs[target(inst)], coin = self.choice(inst, regs, old)
                else:
                    regs[target(inst)], safe = self.expression(inst, regs, guard)
                row.append(coin)
                if bad := self.both(guard, self.neg(safe)):
                    yield Path(bad, stop("undefined"), coins)
                guard = self.both(guard, safe)
                if not guard:
                    break
            if not guard:
                continue
            if term[0] == "ret":
                outputs = tuple((w, r if r >= LOCATIONS else None, read(regs, (w, r))) for w, r in term[2])
                yield Path(guard, stop("returns"), coins, term[1], outputs, writes)
                continue
            if term[0] == "br":
                edges = [(guard, *term[1:])]
            else:
                ok, (bit,) = read(regs, (1, term[1]))
                if bad := self.both(guard, self.neg(ok)):
                    yield Path(bad, stop("undefined"), coins)
                guard = self.both(guard, ok)
                edges = [(self.both(guard, bit), *term[2:4]), (self.both(guard, self.neg(bit)), *term[4:6])]
            for cond, dest, phis in edges:
                if cond:
                    moved = {target(i): self.expression(i, regs)[0] for i in phis}
                    todo.append((dest, {**regs, **moved}, cond, coins, writes, [*history, (at, before)], used))

    def differences(self, a, b):
        """Disjuncts of failed refinement. One defined source bit can suffice."""
        if a.end["kind"] == "undefined":
            return
        if a.end["kind"] != b.end["kind"] or a.tag != b.tag or len(a.outputs) != len(b.outputs):
            yield 1
            return
        for x, y in zip(a.outputs, b.outputs):
            if x[:2] != y[:2]:
                yield 1
                return
            (ok, left), (valid, right) = x[2], y[2]
            yield self.both(ok, self.neg(valid))
            for i, j in zip(left, right, strict=True):
                if i != j:
                    yield self.both(ok, self.xor(i, j))

    def separating(self, left, b):
        if self.universal:
            # A different bit or path may defeat each source choice.
            conflict = self.any(self.both(a.guard, self.any(self.differences(a, b))) for a in left)
            separation = self.all((self.domain, b.guard, conflict))
            if self.quotients and separation:
                self.limits.add("abstract unsigned quotient")
            return self.forall(self.universal, separation)
        for a in left:
            if guard := self.all((self.domain, a.guard, b.guard)):
                for diff in self.differences(a, b):
                    if found := self.both(guard, diff):
                        return found
        return 0

    def factors(self, programs):
        # Exponent and normalization decisions precede fraction bits. The
        # variable order changes no constraint or input domain.
        if any(inst[0] == "int" or not is_site(inst) and inst[2][0] == "op" and
               inst[2][1] in ("G_UITOFP", "G_SITOFP", "G_FPTOSI", "G_FPTOUI")
               for program in programs for body, _ in program.blocks for inst in body):
            # Shift controls need their low bits first, even in the presence
            # of a conversion. Trace their definitions back to the entry.
            controls = set()
            for program in programs:
                for body, _ in program.blocks:
                    needed = set()
                    for inst in reversed(body):
                        if is_site(inst):
                            continue
                        if inst[2][0] == "op" and inst[2][1] in FIELDS:
                            needed.update(reads(inst)[1:])
                        if target(inst) in needed:
                            needed.remove(target(inst))
                            needed.update(reads(inst))
                    controls.update(needed)
            for name, (ok, bits) in self.inputs.items():
                key = len(bits), location(name)
                if key in controls:
                    bits = self.fresh(len(bits), group=-1)[1]
                else:
                    bits = bits[::-1]
                self.inputs[name] = self.entry[key] = ok, bits

    def solve(self, source, target_program, cycles=False):
        """Existential shared entry and target coins, universal source coins.

        A source path either returns a conflicting observation or (for deterministic
        cycles only) has a different fate. Unknown and undefined source paths fail.
        """
        try:
            if not cycles:
                self.factors((source, target_program))
            left = list(self.paths(source, True, cycles))
            incomplete = self.incomplete
            right = list(self.paths(target_program, False, cycles))
            if cycles and self.universal:
                raise Exhausted("a cycle needs an exact quotient transfer")
            # For stores prefer a visible memory difference. Keep the first separating
            # trap if the remaining paths are equivalent or exhaust the diagram budget.
            stores = any(path.writes for path in left + right)
            fallback = None
            for b in right:
                if cycles:
                    for a in left:
                        if "diverges" not in (a.end["kind"], b.end["kind"]):
                            continue
                        model = self.model(self.all((self.domain, a.guard, b.guard, self.any(self.differences(a, b)))))
                        if model:
                            return self.given(model), dict(old=a.end, new=b.end)
                else:
                    if fallback and b.end["kind"] == "undefined":
                        continue
                    try:
                        model = self.model(self.separating(left, b))
                    except Exhausted:
                        if fallback:
                            return fallback
                        raise
                    if model:
                        coins = [[model(x) if x else 0 for x in row] for row in b.coins]
                        result = self.given(model), max(len(a.coins) for a in left), coins, b.end["kind"], model
                        if not stores or b.end["kind"] != "undefined":
                            return result
                        fallback = result
            if fallback:
                return fallback
            if incomplete or self.incomplete:
                raise Exhausted("symbolic block bound reached without a separating path")
            if self.limits:
                raise Exhausted("no separation under constraints: " + ", ".join(sorted(self.limits)))
        except (NotExecutable, RecursionError) as exc:
            raise Exhausted(f"symbolic transfer unavailable: {exc}") from exc
        return None

    def given(self, model):
        return {name: v for name, word in self.inputs.items() if (v := model(word)) is not None}


class Reading(Transfer):
    """A single ChoiceProgram.refutes obligation, including its chosen edge reading.

    This is distinct from a whole-function RefutedInRange claim. A nonfitting
    product produces poison and a nonfitting quotient traps in this reading.
    """

    def require_operands(self, guard, args, fits):
        # A single reading needs no cross-reading range premise.
        pass


def refute_choices(source, target, inputs, required=()):
    from families.choices import minimum_separation, wide_minimum
    from region_unread import without

    if wide_minimum(source, target):
        found = minimum_separation(source, target, inputs, required)
    else:
        source = SimpleNamespace(blocks=without(source.blocks))
        found = Transfer(inputs, required).solve(source, target)
    if found:
        given, fuel, coins, kind, _ = found
        return given, dict(old=dict(kind="returns", fuel=fuel, every=True), new=dict(kind=kind, coins=coins))
    return None


def refute_integer(graphs, contract, *, budget):
    """The symbolic.refute interface for integer choices, including bounded loops."""
    sides = programs(graphs)
    if not sides["old"].CHOICES or sides["old"].FLOATS:
        return dict(status="unsupported", reason="requires integer choices")
    if (contract["direction"] != rules.DIRECTION or rules.target_gaps(contract) or
            contract["conclusion"] != rules.REFINES or
            contract["events"] or contract.get("placement") or
            contract.get("memory", {}).get("accesses", "none") != "none"):
        return dict(status="unsupported", reason="unsupported integer choice contract")
    inputs = [(x["location"], width(x["type"])) for x in contract["entry"]["inputs"]]
    try:
        found = refute_choices(sides["old"], sides["new"], inputs, admissible(contract))
    except Exhausted as exc:
        reason = str(exc)
    else:
        if found is None:
            return dict(status="none", reason="no separating choice path")
        given, ends = found
        checked = symbolic.attempt(check_refutation, graphs, given, ends, contract)
        if "theorem" in checked:
            return dict(status="candidate", inputs=given, ends=ends, facts=checked)
        reason = checked["reason"]
    answer = symbolic.refute(graphs, contract, budget=budget)
    if answer["status"] != "candidate":
        return dict(status="limit", reason=f"{reason}. SAT {answer['status']}: {answer['reason']}")
    return answer


def refute(graphs, contract):
    from region_unread import deterministic

    sides = programs(graphs)
    choices = sides["old"].CHOICES
    if choices:
        blocks = deterministic(sides)
        if blocks is None:
            raise Exhausted("cycle proof requires deterministic transfer")
        sides = {s: SimpleNamespace(blocks=bs) for s, bs in blocks.items()}
    inputs = [(x["location"], width(x["type"])) for x in contract["entry"]["inputs"]]
    defined = admissible(contract)
    found = Transfer(inputs, defined).solve(sides["old"], sides["new"], cycles=True)
    if found and choices:
        _, ends = found
        ends["old"]["every"] = True
    return found
