"""What one instruction family declares. The families are in integration/families/, and docs/families.md is the manual.

A family has one file. It declares each operation once: the operands, the types, the immediate, the flags, the results,
the Lean text, the executable semantics, the traps and the choices. It also declares its proof strategies, its replay
checks, its tests and its document. The central modules read these declarations and have no list of operations.

This module has the types of the declarations and small helpers. It imports nothing from integration/, because
mir.py and traps.py read the families.

Two kinds of field occur. A checker field decides what a claim says, or what strict replay accepts: `types`, `limits`,
`lean`, `expand`, `flags`, `stable`, `rounding`, `derived`, `lower`, `project`, `pair`, `refutation` and the strategies. A
wrong value there can state another program. Lean prints each program back, and `region_program.check` compares it with the
projection, but the reading of MIR stays outside Lean. The other fields only guide the search: `run`, `traps` and
`defined`. Tests compare them with Lean.
"""
from collections import namedtuple
from dataclasses import dataclass, fields
import re
from typing import Callable, Mapping, Optional

# G_UNMERGE_VALUES and G_MERGE_VALUES have at most this many parts (the limit of `Decode.instruction` for local
# statements). LLVM has no such limit: MachineVerifier compares the sizes only. No operation can have more results.
PARTS = 64


class Invalid(Exception):
    """A family file breaks a rule of this module. It is an error of the repository, so nothing catches it."""


# The operand widths `ins`, the result widths `outs`, the flags and the immediate of one instruction.
Shape = namedtuple("Shape", "outs ins flags extra")


@dataclass(frozen=True)
class Immediate:
    """An operand of MIR that is a part of the operation key, as in `G_SEXT_INREG:8`.

    `place` is `first` or `last`. `pattern` matches the MIR text, and its group 1 is the immediate. `key` matches the
    immediate in a key. `values` lists all legal ones if there are few; each of them is then an own operation of the table.
    `text` writes the operand of a local statement.
    """
    place: str
    pattern: str
    key: str
    values: tuple = ()
    text: str = "{}"


NUMBER = Immediate("last", "(0|[1-9][0-9]{0,3})", "0|[1-9][0-9]{0,3}")


@dataclass(frozen=True)
class Operation:
    """One generic opcode.

    name      the opcode
    operands  the number of register operands. `variadic` permits more
    types     types(outs, ins, extra) -> bool: the rule of MachineVerifier for the widths. False is invalid MIR
    lean      the Lean expression: a template with {0}, {1}, {extra} and {slot}, one template for each result, or
              lean(texts, args, extra, slot) -> text. `args` are the operand atoms
    run       run(Shape) -> function of the operand values. It returns one integer for each result, or None for poison.
              The caller masks a single result and handles poison operands. Only `raw` operations see `POISON`
    stable    the meaning does not depend on the LLVM revision
    outs      outs(first, w) -> result widths, from the width of operand 0 and of the result. Only for several results
    limits    limits(outs, ins, extra, args) -> bool: what the Lean model needs beyond `types`. False is unsupported, and a
              text is the reason of the gap
    gap       gap(outs, ins) -> reason or None: valid MIR that this model gives no value
    flags     flag -> condition(Flagged) -> tree: the legal flags that the model states. GMIR/Flags.lean has their meaning
    hints     flags that say nothing about the value, for example `unpredictable`. The reader drops them
    expand    expand(w, args, extra) -> tree: the Lean value as nested nodes of operations that have `lean`. Then `lean` is
              None, and mir.py replaces the opcode in a local statement by these nodes
    traps     traps(w, values, extra) -> bool: immediate undefined behavior, with the condition of a division. traps.py writes
              this condition into local statements, so another condition needs a change there and in GMIR/Traps.lean.
              traps.py does not write the condition of an operation with a rounding direction
    rounding  rounding(extra, w) -> reason or None: the operation has a rounding direction. None is a form with one result.
              `nondeterministic-value` is a form whose direction is a choice of each execution: region_choice.py gives it a
              site. Another reason is a form without a meaning. A program has the direction as one more operand of width 1,
              and `run` and `lean` get it. Only the forms in `immediate.values` are operations of the table
    """
    name: str
    operands: int
    types: Callable
    lean: object
    run: Optional[Callable]
    stable: bool
    variadic: bool = False
    immediate: Optional[Immediate] = None
    outs: Optional[Callable] = None
    limits: Optional[Callable] = None
    gap: Optional[Callable] = None
    flags: Mapping = None
    hints: tuple = ()
    expand: Optional[Callable] = None
    traps: Optional[Callable] = None
    rounding: Optional[Callable] = None
    # The Lean instruction is a copy of operand 0.
    copy: bool = False
    # Defined operands give a defined result (`Expr.defd`).
    defined: bool = False
    # A plan of region_plan.py can contain the operation.
    planned: bool = True
    # `run` handles poison and the masks itself.
    raw: bool = False
    # The operands from this number on are literals in Lean if all of them are constants of the function. If not, they are
    # registers, and `limits` decides if the Lean model has that form.
    literals: Optional[int] = None
    # The operation moves or resizes bits, so an undef operand with a floating-point type is no further gap.
    transparent: bool = False
    # The operation does not read the format of a floating-point register. `declared` checks the types as LLVM spells them.
    formats: bool = False
    # Only the hook `lower` or `project` of a family writes this opcode into a graph, because its types do not name a
    # floating-point format. The reader gives it no meaning, and it is not in the table of operations. True is the hook of
    # the family of this operation. A text is the name of another family, and `families.collect` checks that it has the hook.
    derived: object = False
    declared: Optional[Callable] = None
    # The opcode in a local statement, if it is not `name`, or statement(args, extra) -> text.
    statement: object = None
    # mir.py and GMIR/Decode.lean read the opcode in local statements only because this family says so.
    syntax: bool = False
    # Optional symbolic bit transfer for untrusted choice planning.
    diagram: Optional[Callable] = None

    def __post_init__(self):
        make = self.run
        if make is None:
            return

        def scoped(shape):
            run = make(shape)

            def apply(*args):
                from worker import require_evaluation
                require_evaluation()
                return run(*args)
            return apply
        object.__setattr__(self, "run", scoped)


@dataclass(frozen=True)
class Site:
    """One kind of choice site: a tuple `(kind, *fields)`, a constructor of `ChoiceInst` in GMIR/Choice.lean.

    fields   the names of the fields. `w` and `dst` name the register that the site writes
    reads    reads(field values) -> the registers `(width, number)`
    writes   writes(field values) -> the written value as a Lean function of the registers and the choice number
    tests    the number of decidable side conditions of the lemma `ChoicesSim.<kind>`
    run      run(values, read, number) -> value for one choice number. `read(w, r)` gives the value of a register
    numbers  numbers(values, read) -> the choice numbers that give each result once
    also     also(values, number) -> other registers `(width, number)` that the site writes, with their values
    """
    kind: str
    fields: tuple
    reads: Callable
    writes: Callable
    tests: int
    run: Callable
    numbers: Callable
    also: Callable = lambda values, number: {}


@dataclass(frozen=True)
class Choice:
    """An opcode with a nondeterministic result. `site(w, dst, atom)` gives its site, or None if the types do not fit."""
    name: str
    operands: int
    site: Optional[Callable]


@dataclass(frozen=True)
class Strategy:
    """A proof of a local statement that Lean can reject.

    `candidate(dag, layout)` decides if the strategy applies, `theorem(dag)` gives the Lean text of `verified`. Strict replay calls
    both again. The strategies run in the order of `order`: those below 50 before the general bitwise tactic, those from 50
    to 99 after the value facts and before the case split, and the others after the case split, so a statement that a general
    tactic proves keeps its certificate. The tactics for premises
    (`enumerate`, `premises`) come last, but a statement with premises gets them before the general bitwise tactic. Two
    strategies with one number run in the order of their names.
    """
    name: str
    order: int
    candidate: Callable
    theorem: Callable


@dataclass(frozen=True)
class Step:
    """A fixed proof of one output: `rule(dag, src, dst)` gives a Lean term or None."""
    name: str
    rule: Callable


@dataclass(frozen=True)
class Extension:
    """Target requirements of a family of pre-ISel value operations."""
    name: str
    version: int
    prefix: str
    architectures: tuple
    stages: tuple
    cpus: tuple
    wave: Optional[int]
    features: tuple
    capabilities: tuple
    assumptions: tuple
    replay_dependencies: tuple
    base: str = "gmir-v1"


@dataclass(frozen=True)
class TargetOperation:
    """An original target instruction. No generic decoder entry.

    `widths` permits one scalar result and equally typed reads. For other
    shapes, `signatures` lists (result LLTs, operand LLTs) in MIR order.
    A declaration without a Lean value checks the input but remains opaque.
    `supplied` permits interpreting unversioned supplied MIR at the model pin.
    `lean` names a value on already chosen operands. It cannot authorize an application
    to an instruction. Each expansion step names a generic operation and its operand
    indices in the original reads followed by earlier results. A typed unary recipe
    can also read input-width zero, result-width all ones or a decimal result-width literal.
    The last step writes the original result. The theorem checks this sequence
    against the declared value.
    """
    name: str
    operands: int
    widths: tuple
    lean: Optional[str] = None
    effects: tuple = ("read-operands", "write-result")
    implicit: tuple = ()
    counterexample: bool = False
    steps: tuple = ()
    theorem: str = ""
    signatures: tuple = ()
    supplied: bool = False
    gap: str = "no enabled extension for this operation"
    fp_site: bool = False
    # Exact MIR opcode and intrinsic ID. The internal operation name is never a MIR spelling.
    intrinsic: tuple = ()
    # A zero-operand intrinsic with a family-checked execution context.
    context: bool = False

    def accepts(self, results, inputs):
        if self.signatures:
            return (tuple(results), tuple(inputs)) in self.signatures
        return (len(results) == 1 and results[0] in {f"i{w}" for w in self.widths}
                and inputs == results * self.operands)


@dataclass(frozen=True)
class Family:
    """One instruction family.

    operations  the deterministic operations, or TargetOperation declarations for an extension
    extension   the requirements shared by the target operations of this family
    choices     the opcodes with a choice
    sites       the kinds of choice sites
    strategies  proofs of local statements that Lean can reject
    steps       fixed proofs of one output
    tests       modules of tests/ (`test_shifts`) and Lean files (`tests/RegionShifts.lean`). integration/check.sh runs them
    document    the page of the family below docs/
    lemmas      the Lean files with the lemmas of the family
    lower       lower(graph, source) -> graph: rewrite the FlowGraph after the reader. `source` is a `Source`, or None if the
                caller has only the function. The hooks run in the order of the family names
    project     project(graph, source) -> graph: rewrite the FlowGraph of the production path after each `lower`.
                `region_replay.project` calls it. `region_graph.graph_of` does not: its graph has the operations of the MIR
    pair        pair(old, new): raise mir.Unsupported if the two graphs have no common statement
    refutation  refutation(graphs, inputs, sides): raise RegionError if the entry state is not a state of the machine.
                `sides` has the two programs of the claim. The answer is True if the difference must exist for each
                value of the registers that the entry state omits
    """
    name: str
    operations: tuple
    tests: tuple
    document: str
    lemmas: tuple
    choices: tuple = ()
    sites: tuple = ()
    strategies: tuple = ()
    steps: tuple = ()
    lower: Optional[Callable] = None
    project: Optional[Callable] = None
    pair: Optional[Callable] = None
    refutation: Optional[Callable] = None
    extension: Optional[Extension] = None


# What `lower` and `project` can read: the text of the snapshot, the function, the side, and other() -> the text of the
# other side. `other` is None if the caller has no other side.
# `revision` is the LLVM commit of the compiler that wrote the snapshot, or None if the capture does not name one.
Source = namedtuple("Source", "text function side other revision", defaults=(None,))


# The certificate forms of proof.py. A strategy or a step cannot have one of these names.
RESERVED = frozenset("""binaryBoolean closed bitEquality bitwise commuteCongr enumerate facts freeze model observed output premise premises
    refineExpr registry scalar semantics sourcePoison specialization steps transfer witness wordSym sameValue neutralLeft neutralRight introduceNeutralLeft
    introduceNeutralRight doubleNeg absNeg convertExtended convertZeroExtended""".split())


def check(family, name):
    """Raise `Invalid` if a declaration is incomplete. `name` is the name of the file."""
    def need(good, what):
        if not good:
            raise Invalid(f"family {name}: {what}")
    need(type(family) is Family, "FAMILY is not a family.Family")
    need(family.name == name, f"the field name is {family.name!r}, but it must be the file name")
    ext = family.extension
    if ext is not None:
        need(type(ext) is Extension and re.fullmatch(r"[a-z][a-z0-9-]*", ext.name), "invalid extension")
        need(type(ext.version) is int and ext.version > 0 and ext.base == "gmir-v1", "invalid extension version or base")
        need(re.fullmatch(r"G_[A-Z0-9]+_", ext.prefix), "invalid target prefix")
        need(ext.wave is None or (type(ext.wave) is int and ext.wave > 0), "invalid wave size")
        for field in ("architectures", "stages", "cpus", "features", "capabilities", "assumptions", "replay_dependencies"):
            items = getattr(ext, field)
            need(type(items) is tuple and (items or field == "features") and all(type(x) is str and x for x in items)
                 and len(set(items)) == len(items), f"invalid extension {field}")
        need(ext.stages == ("gmir",) and family.operations and not family.choices, "expected GMIR value operations")
    operation = TargetOperation if ext else Operation
    for field, kind in dict(operations=operation, choices=Choice, sites=Site, strategies=Strategy, steps=Step).items():
        value = getattr(family, field)
        need(type(value) is tuple and all(type(x) is kind for x in value), f"{field} must be a tuple of {kind.__name__}")
    need(family.operations or family.choices or family.lower, "it declares no operation, no choice and no `lower`")
    for field in ("tests", "lemmas"):
        value = getattr(family, field)
        need(type(value) is tuple and value and all(type(x) is str and x for x in value), f"{field} is missing")
    need(type(family.document) is str and re.fullmatch(r"docs/[\w./-]+\.md", family.document), "document is missing")
    for op in family.operations:
        def want(good, what, op=op):
            need(good, f"{op.name}: {what}")
        need(type(op.name) is str and re.fullmatch(r"[A-Z][A-Z0-9_]*", op.name), f"operation name {op.name!r}")
        want(type(op.operands) is int and (op.operands > 0 or (ext and op.context and op.operands == 0)), "operands is missing")
        if ext:
            want(op.name.startswith(ext.prefix), "wrong target namespace")
            want(type(op.intrinsic) is tuple and (not op.intrinsic or
                 (len(op.intrinsic) == 2 and op.intrinsic[0] in ("G_INTRINSIC", "G_INTRINSIC_CONVERGENT")
                  and re.fullmatch(r"llvm\.[a-z0-9.]+", op.intrinsic[1]))), "invalid intrinsic")
            want(type(op.context) is bool and (not op.context or
                 (op.intrinsic and op.intrinsic[0] == "G_INTRINSIC" and op.operands == 0 and op.widths == (32,)
                  and not op.steps and not op.fp_site)), "invalid context read")
            want(not op.intrinsic or not op.lean or op.context, "missing intrinsic context")
            want(type(op.widths) is tuple and all(type(w) is int and w > 0 for w in op.widths)
                 and tuple(sorted(set(op.widths))) == op.widths, "invalid scalar widths")
            want(type(op.signatures) is tuple and bool(op.signatures) != bool(op.widths), "expected one type rule")
            for results, inputs in op.signatures:
                want(type(results) is tuple and results and type(inputs) is tuple and len(inputs) == op.operands
                     and all(type(t) is str and t for t in results + inputs), "invalid target signature")
                if op.steps:
                    # A formatted result also needs the bit signature checked after format erasure.
                    if results == ("f32",):
                        want((("i32",), inputs) in op.signatures, "missing binary32 bit signature")
                    else:
                        want(op.operands == 1 and len(results) == 1 and
                             all(re.fullmatch(r"i[1-9][0-9]*", t) for t in results + inputs),
                             "expected a scalar expansion")
            want((op.lean is None and not op.steps and not op.fp_site and not op.context) or (type(op.lean) is str and op.lean), "Lean value is missing")
            want(type(op.supplied) is bool and (not op.supplied or op.lean), "invalid supplied MIR policy")
            want(type(op.gap) is str and op.gap, "missing model gap")
            want(op.effects == ("read-operands", "write-result") and op.implicit == (), "unsupported effects")
            want(type(op.fp_site) is bool and (not op.fp_site or (op.signatures and not op.steps)), "invalid FP site")
            want(op.counterexample is bool(op.steps or op.fp_site or op.context), "counterexample support requires a checked expansion")
            want(type(op.steps) is tuple and bool(op.steps or op.fp_site or op.context) == bool(op.theorem), "missing expansion or theorem")
            want(len(op.steps) != 1, "expansion needs a temporary to bind the model identity")
            for k, (key, indices) in enumerate(op.steps):
                want(type(key) is str and type(indices) is tuple and
                     all((type(i) is int and 0 <= i < op.operands + k) or
                         (op.signatures and type(i) is str and (i in ("zero", "ones") or
                          re.fullmatch(r"0|[1-9][0-9]*", i))) for i in indices), "invalid expansion step")
            continue
        want(op.diagram is None or callable(op.diagram), "invalid diagram transfer")
        want(callable(op.types), "types is missing")
        want(op.copy or callable(op.run), "run is missing")
        want(type(op.stable) is bool, "stable is missing")
        want(op.derived is False or op.derived is True and (family.lower or family.project) or type(op.derived) is str and op.derived,
             "a derived operation needs the hook `lower` or `project`, or it names the family that has it")
        texts = op.lean if type(op.lean) is tuple else (op.lean,)
        want((op.lean is not None) + bool(op.copy) + bool(op.expand) == 1, "set exactly one of lean, expand and copy")
        want(op.lean is None or texts and all(callable(x) or type(x) is str and x for x in texts), "lean is missing")
        want(not (op.outs and (op.flags or op.expand)), "an operation with several results has no flag and no expansion")
        want(not (op.expand and op.flags), "an operation with an expansion states no flag")
        want(type(op.transparent) is bool, "transparent must be bool")
        want(op.rounding is None or callable(op.rounding) and op.immediate, "a rounding direction needs an immediate")
        want(op.flags is None or all(map(callable, op.flags.values())), "a flag has no condition")
        want(op.immediate is None or type(op.immediate) is Immediate and op.immediate.place in ("first", "last"),
             "immediate must be a family.Immediate with the place first or last")
    for x in (*family.choices, *family.sites, *family.strategies, *family.steps):
        for field in fields(x):
            # IMPLICIT_DEF has no site of its own: each use of its register has one. The hook `lower` of a family gives an
            # opcode without a site another key, which has one.
            need(getattr(x, field.name) is not None or type(x) is Choice and field.name == "site" and
                 (x.name == "IMPLICIT_DEF" or family.lower), f"{type(x).__name__}: {field.name} is missing")
    for x in (*family.strategies, *family.steps):
        need(type(x.name) is str and x.name.isidentifier() and x.name not in RESERVED, f"proof name {x.name!r}")
    for x in family.strategies:
        need(type(x.order) is int and 0 <= x.order < 150, f"{x.name}: order must be 0 to 149")
    for field in ("lower", "project", "pair", "refutation"):
        need(getattr(family, field) is None or callable(getattr(family, field)), f"{field} is not a function")


# Trees: `("node", key, result widths, slot, operands)` over the atoms ("in", register, width) and ("lit", width, digits).


def node(name, width, *operands):
    return ("node", name, [width], 0, list(operands))


def literal(w, value):
    return ("lit", w, format(value, f"0{(w + 3) // 4}x"))


def atom_width(atom):
    return atom[2] if atom[0] == "in" else atom[1]


class Flagged:
    """What the condition of a flag can read: the opcode, the widths, the operands and the value without flags."""

    def __init__(self, op, w, args):
        self.op, self.w, self.args = op, w, args
        self.a, self.b, self.iw = args[0], args[-1], atom_width(args[0])
        self.zero, self.value = literal(self.iw, 0), node(op, w, *args)


# Numbers


def signed(x, w):
    return x - (1 << w) if x >> (w - 1) else x


def clamp(x, lo, hi):
    return min(max(x, lo), hi)


def truncated(a, b):
    q = abs(a) // abs(b)
    return -q if (a < 0) != (b < 0) else q


POISON = "poison"       # `region_core.exec.POISON`


# Type rules that several families use


def same(outs, ins, extra):
    """Each operand has the type of the result."""
    return all(w == outs[0] for w in ins)


def amount(count):
    """The last `count` operands are amounts of any width."""
    return lambda outs, ins, extra: all(w == outs[0] for w in ins[:-count])


# Local statements


def atoms(guard, h="hg"):
    if guard[0] != "and":
        yield guard, h
        return
    pair = f"(Bool.and_eq_true_iff.mp {h})"
    yield guard[1], pair + ".1"
    yield from atoms(guard[2], pair + ".2")


def semantic_scope(dag):
    """The budget of a case split: each input adds a poison case."""
    return ("nodes" in dag and len(dag["nodes"]) <= 32 and
            len(dag["inputs"]) <= 4 and len(dag["outputs"]) * 2**len(dag["inputs"]) <= 64)


def input_cases(dag):
    """Split each input into the concrete and poison cases, in binder order."""
    return " <;> ".join(f"cases e.read {w} {i}" for i, w in enumerate(dag["inputs"]))


def rewrite_intro(outputs, prepare="clear he hg"):
    """Give each output its own goal. A strategy can keep or specialize the guard."""
    setup = f"\n  {prepare}" if prepare else ""
    return f"""theorem verified : rewrite.Valid := by
  intro e he hg o ho{setup}
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(outputs))}"""
