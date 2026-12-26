"""Fast-math flags and `nneg` on floating-point operations (Phase 2.9, C2, 29C08 to 29C15). Trusted part.

Source: LangRef.md at the model pin, "Fast-Math Flags" and "Rewrite-based flags", and the text of each operation.
`region_float.with_flags` calls `Flags.expand` for each instruction with a flag, before it reads the formats. It writes the flag
as other instructions, so that a flag is a part of the program, of the claim and of its evidence. No flag is dropped to get a
verdict.

A VALUE flag is a condition of its own instruction:

    nnan, ninf   poison if an operand or the result is a NaN, or an infinity. For G_SELECT only the result counts
    nneg         on G_UITOFP: poison if the operand is negative
    nsz          each operand that is a zero can have the other sign: `FP_FLIP`, one choice for each execution of the
                 instruction. For G_SITOFP and G_UITOFP it is the sign of a zero result. For IEEE 2019 extrema
                 only a pair of zeros permits another ordering, selected once by FP_PICK

The poison is `nuw G_ADD bad, bad` on `i1`, and a G_SELECT with it as the condition (`guard_select` in GMIR/FPGuard.lean).

A REWRITE flag (contract, reassoc, arcp, afn) permits another expression, and only if EACH instruction of the expression has
the flag. The rewrites with an exact form in the text are ordinary instructions, and `FP_PICK` selects one of the results:

    contract   a * b + c, a * b - c and c - a * b with one rounding. Not in bf16: the pin does not name that rounding
    reassoc    (a + b) + c as a + (b + c) and b + (a + c), and the same for products
    arcp       a / b as a * (1 / b), a / (b / c) as a * (c / b), and both in the other direction

The result of a rewrite is an instruction too. It has the rewrite flags that ALL instructions of its expression have, so the
last instruction of each form has an `FP_HOLE` of its own with these flags.

Two instructions stand for each other rewrite (GMIR/FPFlag.lean):

    FP_HOLE      the flags of the instruction. Alone they permit nothing, but the new function cannot have a flag that the old one
                 does not have
    FP_REWRITE   the flags that permit a rewrite in this function (`Flags.active`), and the complete expression. `FP_PICK` selects
                 its result or the ordinary one. No refutation depends on a rewrite that this model does not know

An `FP_REWRITE` reads the ordinary result and the operands, and its key has the text of the expression (`Flags.identity`): the
operation, its type, all its flags, the type of each operand, each constant, and the operands that are one register. So Lean has one
set of results for two of them only if the texts are equal and each operand has one value on both sides. Only an expression of ONE
instruction with one or two operands of the type of the result has such a text. The text of each other expression names the side and
the instruction. No instruction of the other side has it, so there is no proof about a function that keeps such an expression.

A value flag is a condition of the ORIGINAL value. The pin: "Whether or not a flag like `nnan` is present on any or all of the
rewritten instructions is based on whether or not it is possible for said instruction to have a NaN input or output, given the
original flags". So a test never reads a value that a rewrite can change (`Flags.reached`). Each result with a rewrite flag is such a
value, also if only an `FP_REWRITE` stands for the rewrite, and so is each value that depends on it: by an operand, by memory or by the path. If a
test needs such a value, `shadow` calculates the original value again, without a rewrite. A form that has no such calculation is a gap.

One execution of an instruction has one choice, for example one sign for a NaN result. A second calculation would have a choice of its
own. So the result of a second calculation with a choice has two readers only: the class test of a value flag, and a COPY for such a test.
Each other reader is a gap (`Flags.loose`). The choice cannot change the test: in the default denormal modes it is the sign or the payload of
a NaN, or the sign of a zero, in another mode it is also a subnormal number or a zero, and a class test sees only if the value is a NaN or an
infinity. Each other original value is the same number in both calculations, if no rewrite changes the ordinary one.

Each other form is a gap with the reason `fp-flags`.
"""
from float_format import BFLOAT, FORMATS, UNIQUE, Gap, constant, format_of
from float_wide import MODED, ROUNDING

VALUE = ("nnan", "ninf", "nsz", "nneg")
REWRITE = ("contract", "reassoc", "arcp", "afn")        # The order of `GMIR.FPPermit`.
FAST = ("nnan", "ninf", "nsz", "arcp", "contract", "afn", "reassoc")      # `fast` of LLVM IR. MIR prints these seven flags.
# The class bits of a forbidden value: signaling and quiet NaN, negative and positive infinity.
CLASSES = {"nnan": 3, "ninf": 516}
# The reader of the text cannot make these keys.
FLIP, HOLE, PICK, OTHER = "FP_FLIP", "FP_HOLE", "FP_PICK", "FP_REWRITE"

INTEGERS = ("G_SITOFP", "G_UITOFP")
SIMPLE = ("G_FADD", "G_FSUB", "G_FMUL")
ARITHMETIC = (*SIMPLE, "G_FDIV", "G_FSQRT", "G_FMA", "G_FPEXT", "G_FPTRUNC", "G_FCANONICALIZE", "G_FNEG", "G_FABS")
# Class of the other zero in a tie (+0 for minimum, -0 for maximum).
OTHER_ZERO = {"G_FMINIMUM": 64, "G_FMAXIMUM": 32, "G_FMINIMUMNUM": 64, "G_FMAXIMUMNUM": 32}
LEGACY_EXTREMA = ("G_FMINNUM", "G_FMAXNUM", "G_FMINNUM_IEEE", "G_FMAXNUM_IEEE")
EXTREMA = (*LEGACY_EXTREMA, *OTHER_ZERO)
# The flags with a stated meaning. A pair that is not here is a gap:
# - G_FMINNUM/G_FMAXNUM have conflicting specifications. The _IEEE forms have no matching LangRef intrinsic.
# - `nsz` on G_SELECT: one text names the operands and another one only the result.
# - `nsz` on G_FCOPYSIGN: the text does not say if the sign operand is an operand in this sense.
# - G_FMAD has an intermediate result, and no text says if a value flag applies to it.
# - `reassoc` on G_FCMP: the text says that it has an effect, and it does not say which one.
LEGAL = {
    **dict.fromkeys(ROUNDING, ("nnan", "ninf", "nsz")),
    **{k: ("nnan", "ninf", "nsz", *REWRITE) for k in (*ARITHMETIC, *OTHER_ZERO)},
    **{k: ("nnan", "ninf", *REWRITE) for k in (*LEGACY_EXTREMA, "G_FCOPYSIGN", "G_SELECT")},
    "G_FCMP": ("nnan", "ninf", "nsz", "contract", "arcp", "afn"),
    "G_SITOFP": ("nnan", "ninf", "nsz", *REWRITE),
    "G_UITOFP": ("nnan", "ninf", "nsz", "nneg", *REWRITE),
    "G_FMAD": REWRITE,
}
# LangRef.md, `fcmp`: only nnan, ninf and reassoc have an effect.
WITHOUT_EFFECT = {"G_FCMP": ("nsz", "contract", "arcp", "afn")}
PRODUCTS, SUMS = ("G_FMUL", "G_FMA", "G_FMAD"), ("G_FADD", "G_FSUB", "G_FMA", "G_FMAD")
# The operations with a second calculation. G_FCMP, G_FMAD and G_FCANONICALIZE have none.
CHOOSING = (*ROUNDING, *SIMPLE, "G_FDIV", "G_FSQRT", "G_FMA", "G_FPEXT", "G_FPTRUNC")      # The bits of a NaN result are a choice.
SHADOWED = (*CHOOSING, "G_FNEG", "G_FABS", "G_FCOPYSIGN", *INTEGERS)
# The result is a NaN, or an infinity, only if an operand is one. So the test of the operands is enough.
KEEPING = (*ROUNDING, "G_FNEG", "G_FABS", "G_FCOPYSIGN", "G_FPEXT", *EXTREMA)
ALTERNATIVES = 12       # The largest number of rewrites with an exact form in one function. `FP_REWRITE` stands for the others.
# The operations of an expression with a text. Each one gives poison for a poison operand, as `FP_REWRITE` does.
DESCRIBED = (*SIMPLE, "G_FDIV", "G_FSQRT", "G_FNEG", "G_FABS", "G_FCANONICALIZE", "G_FCOPYSIGN", *EXTREMA)


def nothing():
    """The effects of an instruction that an instruction of the text becomes."""
    return {k: [] for k in ("mayRead", "mayWrite", "mustWrite", "guardedWrites", "events", "unknowns")}


def meaning(ins):
    """The instruction without a flag, for `region_float.imported`. The reader stops at the flags of an instruction, so it did not
    test the types: that function must do it."""
    effects = ins["effects"]
    if effects and effects.get("unknowns") == ["unmodeled-flag"]:
        effects = dict(effects, unknowns=["unmodeled-type"])
    return [dict(ins, flags=[], effects=effects)]


def name_of(ins):
    return ins["opKey"].split(" ")[0]


def flagged(ins):
    """`Flags.expand` must read the instruction."""
    return bool(ins["flags"]) and name_of(ins) in LEGAL


def node(read):
    """The register or the location of an operand."""
    return read.get("def", read.get("loc"))


class Flags:
    """The flags of one function. The types of `graph` name the formats (`region_float.declared`)."""

    def __init__(self, graph, moded):
        """`moded` says if a denormal mode is not the default one, or it raises `Gap`."""
        self.graph, self.moded = graph, moded
        self.declared = {f"{ins['id']}#{k}": t for ins in graph["instrs"] for k, t in enumerate(ins["defs"])}
        self.order = {ins["id"]: k for k, ins in enumerate(graph["instrs"])}
        self.maker = {f"{ins['id']}#{k}": ins for ins in graph["instrs"] for k in range(len(ins["defs"]))}
        self.places = self.locations()
        # The values that each value is calculated from. A location without a write in its block has the values of all writes.
        self.sources = {}
        for ins in graph["instrs"]:
            for d in [f"{ins['id']}#{k}" for k in range(len(ins["defs"]))]:
                self.sources.setdefault(d, set()).update(self.value(ins, r) for r in ins["reads"])
            for w in ins["writes"]:
                self.sources[f"{ins['id']}@{w['location']}"] = {self.value(ins, w["value"])}
                self.sources.setdefault(w["location"], set()).add(f"{ins['id']}@{w['location']}")
        for edge in graph["edges"]:
            for t in edge["transfer"]:
                self.sources.setdefault(t["def"], set()).add(node(t["value"]))
        # A store and a load can carry a value, so a function with an event has one expression.
        self.connected = any((ins["effects"] or {}).get("events") for ins in graph["instrs"])
        self.undefined = None
        self.plan()

    # The function

    def locations(self):
        """(instruction, location) -> the value that the instruction reads there."""
        by_name, found = {ins["id"]: ins for ins in self.graph["instrs"]}, {}
        looped = any(e["to"] == self.graph["entry"] for e in self.graph["edges"])
        for block in self.graph["blocks"]:
            here = {}
            for name in block["instrs"]:
                ins = by_name[name]
                for r in (*ins["reads"], *(w["value"] for w in ins["writes"])):
                    if "loc" in r:
                        first = r["loc"] + "@entry" if block["id"] == self.graph["entry"] and not looped else r["loc"]
                        found[name, r["loc"]] = here.get(r["loc"], first)
                here.update((w["location"], f"{name}@{w['location']}") for w in ins["writes"])
        return found

    def value(self, ins, read):
        """The value that an operand of the instruction has."""
        return self.places.get((ins["id"], read["loc"]), read["loc"]) if "loc" in read else node(read)

    def flags(self, ins):
        """The flags with an effect. A form without a stated meaning raises `Gap`."""
        key, flags = name_of(ins), set(ins["flags"])
        if wrong := sorted(flags - set(LEGAL[key])):
            raise Gap(f"fp-flags: {wrong[0]} on {key}")
        return flags - set(WITHOUT_EFFECT.get(key, ()))

    def has(self, ins, flag):
        return ins is not None and name_of(ins) in LEGAL and flag in ins["flags"] and flag not in WITHOUT_EFFECT.get(name_of(ins), ())

    def origin(self, read):
        """The value behind the copies of a register."""
        value, seen = node(read), set()
        while value not in seen and (ins := self.maker.get(value)) and ins["opKey"] == "COPY" and len(ins["reads"]) == 1:
            seen.add(value)
            value = self.value(ins, ins["reads"][0])
        return value

    def made_by(self, read, op, flag):
        """The instruction `op` with the flag that gives the operand, else None."""
        ins = self.maker.get(self.origin(read))
        return ins if ins and name_of(ins) == op and self.has(ins, flag) and self.regular(ins) else None

    @staticmethod
    def regular(ins):
        return len(ins["defs"]) == 1 and not ins["writes"] and " " not in ins["opKey"] and all("def" in r for r in ins["reads"])

    def expression(self, ins, flag):
        """The other instructions with the flag that the value is calculated from, in the order of the text."""
        if self.connected:
            return [x for x in self.graph["instrs"] if x is not ins and self.has(x, flag)]
        seen, todo = set(), [self.value(ins, r) for r in ins["reads"]]
        while todo:
            value = todo.pop()
            if value not in seen:
                seen.add(value)
                todo += self.sources.get(value, ())
        found = {self.maker[v]["id"] for v in seen if v in self.maker and self.has(self.maker[v], flag)}
        return [self.maker[i + "#0"] for i in sorted(found, key=self.order.get)]

    def active(self, ins, rewrites):
        """(flag, the other instructions of the expression) for each flag that permits a rewrite of this result in this function.

        A rewrite replaces the result of an expression, and all its instructions need the flag. So the flag of an operand
        permits no other value for the operand itself, and each other user of the operand still sees the ordinary value.
        """
        key, found = name_of(ins), []
        for flag in rewrites:
            others = self.expression(ins, flag)
            names = [name_of(x) for x in others]
            if flag == "contract":
                # G_FMAD is a product and a sum, and `LegalizerHelper::lowerFMad` gives its flags to both.
                some = (bool(names) or key == "G_FMAD") and any(n in PRODUCTS for n in [key, *names]) and any(n in SUMS for n in [key, *names])
            elif flag == "arcp":
                some = "G_FDIV" in [key, *names]
            elif flag == "reassoc":
                # One sum or one product of two values has no other form. With a constant or one value two times it can have one.
                values = [self.origin(r) for r in ins["reads"]]
                plain = len(set(values)) == len(values) and not any(
                    "CONST" in self.maker[v]["opKey"].upper() or self.maker[v]["opKey"] == "IMPLICIT_DEF" for v in values if v in self.maker)
                some = bool(names) or key not in SIMPLE or not plain
            else:
                some = True
            if some:
                found.append((flag, others))
        return found

    def identity(self, ins, active):
        """(text, operands) of the complete expression of the result. The operands are a part of the identity: the proof relates each one.

        `active` finds an instruction with the flag also behind an instruction without it, so it can find more instructions than the pin
        permits. If there is one, this expression has no text of its own.
        """
        key, reads = name_of(ins), ins["reads"]
        types = [self.declared.get(node(r)) for r in reads]
        if key not in DESCRIBED or not 1 <= len(reads) <= 2 or any(others for _, others in active) or not self.regular(ins) or \
                {format_of(t) for t in types if t} != {format_of(self.declared[ins["id"] + "#0"])} or None in types:
            return f"?{self.graph['side']}/{ins['id']}", None
        operands, seen = [], []
        for r, ty in zip(reads, types):
            value = self.origin(r)
            if value not in seen:
                seen.append(value)
            made = self.maker.get(value)
            known = "v" if made is None or name_of(made) != "G_FCONSTANT" else self.bits_of(made)
            operands.append(f"{seen.index(value)}.{ty}.{known}")
        flags = "+".join(sorted(ins["flags"]))
        return f"{key}/{self.declared[ins['id'] + '#0']}/{flags}/{'/'.join(operands)}", [reads[0], reads[-1]]

    def bits_of(self, ins):
        """The bits of a G_FCONSTANT."""
        try:
            f = format_of(self.declared[ins["id"] + "#0"])
            _, word, text = ins["opKey"].split(" ", 2)
            return f"c{constant(f, text):0{f.width // 4}x}" if word == f.keyword else "?" + ins["id"]
        except (Gap, ValueError):
            return "?" + ins["id"]

    def plan(self):
        """Find the rewrites with an exact form, and the values that they can change."""
        self.rewrites, count = {}, 0
        for ins in self.graph["instrs"]:
            if flagged(ins) and self.regular(ins) and not set(ins["flags"]) - set(LEGAL[name_of(ins)]):
                some = self.forms(ins)
                if some and count + len(some) <= ALTERNATIVES:
                    self.rewrites[ins["id"]] = some
                    count += len(some)
        self.changed = self.reached(ins["id"] + "#0" for ins in self.graph["instrs"] if any(self.has(ins, f) for f in REWRITE))
        # The original values that a test needs.
        self.shadows, todo = set(), [node(r) for ins in self.graph["instrs"] if flagged(ins) and {"nnan", "ninf"} & self.known(ins)
                                     for r in ins["reads"]]
        while todo:
            value = todo.pop()
            if value in self.changed and value not in self.shadows and (ins := self.maker.get(value)):
                self.shadows.add(value)
                todo += [self.value(ins, r) for r in ins["reads"]]
        for value in self.shadows & self.declared.keys():
            self.declared[self.maker[value]["id"] + SHADOW + "#0"] = self.declared[value]
        # The second calculations with a choice, and the copies of their results.
        self.loose, size = {v for v in self.shadows if self.again(self.maker[v]) and self.chooses(self.maker[v])}, -1
        while size != len(self.loose):
            size = len(self.loose)
            self.loose |= {v for v in self.shadows if self.maker[v]["opKey"] == "COPY" and any(
                self.value(self.maker[v], r) in self.loose for r in self.maker[v]["reads"])}

    def again(self, ins):
        """The original value of the result needs a second calculation, because a rewrite can change an operand."""
        return any(self.value(ins, r) in self.changed for r in ins["reads"])

    def chooses(self, ins):
        """Two calculations with equal operands can have two results. With `nnan` a NaN is poison, so its bits are no choice.
        A minimum or maximum can still choose between two zeros."""
        key = name_of(ins)
        if self.has(ins, "nsz") or key in EXTREMA:
            return True
        try:
            moded = self.moded()
        except Gap:
            moded = True
        return key in CHOOSING and (moded or not self.has(ins, "nnan"))

    def reached(self, start):
        """The values that depend on one of these values. A load can depend on each store. If a branch depends on them, the path can be
        another one, and so can each value of a PHI, of a location at the start of a block and of a load."""
        found, size = set(start), -1
        effects = [(ins, ins["effects"] or {}) for ins in self.graph["instrs"]]
        stores = [ins for ins, e in effects if e.get("mayWrite") or e.get("events")]
        loads = {f"{ins['id']}#{k}" for ins, e in effects if e.get("mayRead") or e.get("events") for k in range(len(ins["defs"]))}
        joined = {t["def"] for e in self.graph["edges"] for t in e["transfer"]} | {w["location"] for ins, _ in effects for w in ins["writes"]}
        while size != len(found):
            size = len(found)
            found |= {d for d, some in self.sources.items() if some & found}
            if any(e["condition"] and node(e["condition"]["read"]) in found for e in self.graph["edges"]):
                found |= joined | loads
            if any(self.value(ins, r) in found for ins in stores for r in ins["reads"]):
                found |= loads
        return found

    def known(self, ins):
        return set(ins["flags"]) & set(LEGAL[name_of(ins)])

    def forms(self, ins):
        """The rewrites of one result: each one has a list of (operation, operands), and the other instruction of the expression
        or None. An operand is a register, the number of an earlier entry, or the text of a constant."""
        key, found = name_of(ins), []
        if len(ins["reads"]) != 2:
            return found
        x, y = ins["reads"]
        declared = self.declared.get(ins["id"] + "#0")
        f = FORMATS.get(declared) or UNIQUE.get(declared)
        if f is None:
            return found
        if self.has(ins, "contract") and key in ("G_FADD", "G_FSUB") and f is not BFLOAT:
            for at, (value, other) in enumerate(((x, y), (y, x))):
                if made := self.made_by(value, "G_FMUL", "contract"):
                    a, b = made["reads"]
                    if key == "G_FADD":
                        found.append(([("G_FMA", (a, b, other))], made))
                    elif at == 0:
                        found.append(([("G_FNEG", (other,)), ("G_FMA", (a, b, 0))], made))
                    else:
                        found.append(([("G_FNEG", (a,)), ("G_FMA", (0, b, other))], made))
        if self.has(ins, "reassoc") and key in ("G_FADD", "G_FMUL"):
            for value, other in ((x, y), (y, x)):
                if made := self.made_by(value, key, "reassoc"):
                    a, b = made["reads"]
                    found += [([(key, (b, other)), (key, (a, 0))], made), ([(key, (a, other)), (key, (b, 0))], made)]
        if self.has(ins, "arcp") and key == "G_FDIV":
            found.append(([("G_FDIV", ("one", y)), ("G_FMUL", (x, 0))], None))
            if made := self.made_by(y, "G_FDIV", "arcp"):
                b, c = made["reads"]
                found.append(([("G_FDIV", (c, b)), ("G_FMUL", (x, 0))], made))
        if self.has(ins, "arcp") and key == "G_FMUL":
            for value, other in ((x, y), (y, x)):
                if made := self.made_by(value, "G_FDIV", "arcp"):
                    c, b = made["reads"]
                    found.append(([("G_FDIV", (b, c)), ("G_FDIV", (other, 0))], made))
                    if self.is_one(c, f):
                        found.append(([("G_FDIV", (other, b))], made))
        return found

    def is_one(self, read, f):
        ins = self.maker.get(self.origin(read))
        if ins is None or name_of(ins) != "G_FCONSTANT":
            return False
        _, word, text = ins["opKey"].split(" ", 2)
        try:
            return word == f.keyword and constant(f, text) == f.bias << f.frac
        except ValueError:
            return False

    # One instruction

    def expand(self, ins):
        """The instructions for one instruction with a flag. The last one has its name."""
        key, flags = name_of(ins), self.flags(ins)
        if len(ins["defs"]) != 1 or ins["writes"] or key != "G_FCMP" and " " in ins["opKey"] or any(
                "undef" in x for x in ins["opKey"].split(" ")[1:]) or any("def" not in r for r in ins["reads"]):
            raise Gap("fp-flags: form of " + key)
        self.defined(ins)
        if not flags:
            return meaning(ins)
        # A rewrite can change the number and order of flushes. Value flags still test the original operation.
        if (key in MODED or key == "G_FMAD") and not flags.isdisjoint(REWRITE) and self.moded(ins["defs"][0]):
            raise Gap(f"fp-environment: rewrite flag on {key} in a non-default denormal mode")
        return Expansion(self, ins, flags).steps

    def defined(self, ins):
        """Several instructions read the operands now, and each execution must have one value for each operand."""
        if self.undefined is None:
            from region_choice import undefined_values      # It reads the families.
            always, sometimes = undefined_values(self.graph)
            self.undefined = always | sometimes
        if any(node(r) in self.undefined for r in ins["reads"]) or any("undef" in x for x in ins["opKey"].split(" ")[1:]):
            raise Gap("fp-flags: undefined operand of " + name_of(ins))

    def original(self, ins, read):
        """The register with the value that no rewrite changed."""
        if self.value(ins, read) not in self.changed:
            return read
        maker = self.maker.get(node(read))
        if maker is None or not shadowable(maker):
            raise Gap(f"fp-flags: a rewrite can change an operand of {name_of(ins)}")
        return {"def": maker["id"] + SHADOW + "#0", "type": read["type"]}

    def exact(self, ins):
        """A second calculation of the instruction can read the original values of its operands."""
        if name_of(ins) != "COPY" and any(self.value(ins, r) in self.loose for r in ins["reads"]):
            raise Gap(f"fp-flags: a second calculation of {name_of(ins)} reads another choice")

    def shadow(self, ins):
        """The original value of an instruction without a flag, if a later test needs it."""
        if ins["id"] + "#0" not in self.shadows or not shadowable(ins):
            return []
        self.defined(ins)
        self.exact(ins)
        return [dict(ins, id=ins["id"] + SHADOW, reads=[self.original(ins, r) for r in ins["reads"]])]


class Expansion:
    """The instructions of one flagged instruction."""

    def __init__(self, owner, ins, flags):
        self.owner, self.ins, self.steps, self.count = owner, ins, [], 0
        key, declared, name = name_of(ins), owner.declared, ins["id"] + "#0"
        self.type = declared.get(name, ins["defs"][0])
        rewrites = tuple(f for f in REWRITE if f in flags)
        mask, reads = sum(m for f, m in CLASSES.items() if f in flags), ins["reads"]
        # G_SELECT returns the bits of one operand, so only its type says that they are a number.
        format_of(declared.get(node(reads[0]), "") if key == "G_FCMP" else self.type)
        shown = name in owner.shadows and shadowable(ins)
        needed = mask or shown
        if "nneg" in flags and node(reads[0]) in owner.changed:
            raise Gap(f"fp-flags: a rewrite can change an operand of {key}")
        originals = [owner.original(ins, r) if needed else r for r in reads]
        signs = "nsz" in flags
        if signs and owner.moded():
            raise Gap("fp-flags: nsz with a denormal mode that is not the default one")
        values, tested = reads, originals
        if signs and key not in INTEGERS and key not in OTHER_ZERO:
            values = [self.flip(r) for r in reads]
        value = self.operation(values)
        if signs and key in INTEGERS:
            value = self.flip(value)
        elif signs and key in OTHER_ZERO:
            value = self.extreme(key, reads, value)
        # The value without a rewrite of this instruction or of an earlier one.
        same = originals == reads
        if same:
            first = value
        elif shown or mask and key != "G_FCMP" and key not in KEEPING:
            # Without the signs of `nsz`: they do not change the class, and each other reader refuses such a value (`Flags.loose`).
            owner.exact(ins)
            first = self.operation(originals)
        ordinary = value
        for form in owner.rewrites.get(ins["id"], ()):
            value = self.step("G_SELECT", self.type, self.choice(FLAG, PICK), self.form(form), value)
        if active := owner.active(ins, rewrites):
            other = self.other(active, ordinary)
            value = self.step("G_SELECT", self.type, self.choice(FLAG, PICK), other, value)
        if rewrites:
            value = self.hole(key, rewrites, value)
        guard = None
        if mask or "nneg" in flags:
            if key == "G_SELECT":
                tested = [first]
            elif key in INTEGERS:
                tested = [first]
            elif key != "G_FCMP" and (same or key not in KEEPING):
                tested = [*tested, first]
            guard = self.guard(tested, mask, reads[0] if "nneg" in flags else None)
        if shown:
            # A later test needs the original value.
            self.step("COPY", self.type, first, name=ins["id"] + SHADOW) if guard is None else self.step(
                "G_SELECT", self.type, guard, first, first, name=ins["id"] + SHADOW)
        if guard is not None:
            self.step("G_SELECT", self.type, guard, value, value, name=ins["id"])
        elif value["def"] == self.steps[-1]["id"] + "#0":
            self.steps[-1] = dict(self.steps[-1], id=ins["id"])     # Without a copy, a proof knows the value of a constant result.
        else:
            self.step("COPY", self.type, value, name=ins["id"])

    def extreme(self, key, reads, ordered):
        """Keep the ordinary arm available for every input, including NaNs and poison."""
        if len(reads) != 2:
            raise Gap("fp-flags: form of " + key)
        x, y = reads
        # Mask 96 accepts either zero. With equal signs the two arms return identical bits.
        both = self.plain("G_AND", FLAG, self.step("G_IS_FPCLASS 96", FLAG, x), self.step("G_IS_FPCLASS 96", FLAG, y))
        prefer_x = self.step(f"G_IS_FPCLASS {OTHER_ZERO[key]}", FLAG, x)
        other = self.step("G_SELECT", self.type, prefer_x, x, y)
        alternate = self.step("G_SELECT", self.type, both, other, ordered)
        return self.step("G_SELECT", self.type, self.choice(FLAG, PICK), alternate, ordered)

    def flip(self, read):
        ty = self.owner.declared.get(node(read), read["type"])
        format_of(ty)
        return self.choice(ty, FLIP, read)

    def operation(self, reads):
        if name_of(self.ins) == "G_SELECT":
            return self.step("G_SELECT", self.type, *reads)
        name = self.fresh()
        self.owner.declared[name + "#0"] = self.type
        return self.append(meaning(dict(self.ins, id=name, reads=list(reads))), self.type)

    def hole(self, key, rewrites, value):
        """`region_float.site_key` puts the format into the key."""
        format_of(self.type)
        return self.choice(self.type, f"{HOLE} {key}:{','.join(rewrites)}", value)

    def other(self, active, value):
        """A result of a rewrite without a rule. `region_float.site_key` puts the format into the key."""
        format_of(self.type)
        text, operands = self.owner.identity(self.ins, active)
        return self.choice(self.type, f"{OTHER} {','.join(flag for flag, _ in active)}:{text}", value, *(operands or [value, value]))

    def form(self, form):
        (steps, other), made = form, []
        for op, operands in steps:
            made.append(self.step(op, self.type, *(made[x] if type(x) is int else self.one() if x == "one" else x for x in operands)))
        flags = tuple(f for f in REWRITE if all(self.owner.has(x, f) for x in (self.ins, other or self.ins)))
        return self.hole(op, flags, made[-1])

    def one(self):
        f = format_of(self.type)
        return self.step(f"G_FCONSTANT {f.keyword} f0x{f.bias << f.frac:0{f.width // 4}X}", self.type)

    def guard(self, tested, mask, integer):
        """`nuw G_ADD bad, bad` on `i1`: it is poison exactly if one of the values is forbidden."""
        bad, seen = [], []
        for r in tested if mask else ():
            if r not in seen:
                seen.append(r)
                bad.append(self.step(f"G_IS_FPCLASS {mask}", FLAG, r))
        if integer:
            digits = (int(integer["type"][1:]) + 3) // 4
            bad.append(self.plain("G_ICMP:slt", FLAG, integer, dict(imm="0" * digits, type=integer["type"])))
        total = bad[0]
        for b in bad[1:]:
            total = self.plain("G_OR", FLAG, total, b)
        return self.plain("G_ADD", FLAG, total, total, flags=["nuw"])

    # Instructions

    def fresh(self):
        self.count += 1
        return f"{self.ins['id']}.f{self.count}"

    def append(self, steps, ty):
        self.steps += steps
        name = steps[-1]["id"] + "#0"
        self.owner.declared[name] = ty
        return {"def": name, "type": steps[-1]["defs"][0]}

    def record(self, op, ty, reads, name=None, **given):
        return dict(dict(self.ins, id=name or self.fresh(), opKey=op, flags=[], defs=[ty], reads=list(reads), writes=[],
                         effects=None, valueIdentity="structural"), **given)

    def plain(self, op, ty, *reads, **given):
        """An instruction of the model as it is."""
        return self.append([self.record(op, ty, reads, **given)], ty)

    def step(self, op, ty, *reads, name=None):
        """An instruction with the types of the text."""
        return self.append([self.record(op, ty, reads, name=name)], ty)

    def choice(self, ty, op, *reads):
        return self.append([self.record(op, ty, reads, valueIdentity="unique", effects=dict(
            nothing(), unknowns=["nondeterministic-value"]))], ty)


FLAG = "i1"
SHADOW = ".original"


def shadowable(ins):
    key = name_of(ins)
    # With `nnan`, a minimum or maximum has no choice except the sign of a zero.
    return not ins["writes"] and len(ins["defs"]) == 1 and (
        key in ("COPY", "G_SELECT") or key in SHADOWED or key in EXTREMA and "nnan" in ins["flags"])
