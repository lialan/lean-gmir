"""What one instruction family declares. The families are in integration/families/, and docs/families.md is the manual.

A family has one file. It declares each operation once: the operands, the types, the immediate, the flags, the results,
the Lean text, the executable semantics, the traps and the choices. It also declares its proof strategies, its replay
checks, its tests and its document. The central modules read these declarations and have no list of operations.

This module has the types of the declarations and small helpers. It imports nothing from integration/, because
mir.py and traps.py read the families.

Two kinds of field occur. A checker field decides what a claim says, or what strict replay accepts: `types`, `limits`,
`lean`, `expand`, `flags`, `stable`, `lower`, `pair`, `refutation` and the strategies. A wrong value there can state another
program. Lean prints each program back, and `region_program.check` compares it with the projection, but the reading of
MIR stays outside Lean. The other fields only guide the search: `run`, `traps`, `limit` and `defined`. Tests compare them with Lean.
"""
from collections import namedtuple
from dataclasses import dataclass, fields
import re
from typing import Callable, Mapping, Optional

# G_UNMERGE_VALUES has at most this many parts (the limit of `Decode.instruction` for local statements). No operation
# can have more results.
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
    limits    limits(outs, ins, extra, args) -> bool: what the Lean model needs beyond `types`. False is unsupported
    gap       gap(outs, ins) -> reason or None: valid MIR that this model gives no value
    flags     flag -> condition(Flagged) -> tree: the legal flags that the model states. GMIR/Flags.lean has their meaning
    expand    expand(w, args, extra) -> tree: the Lean value as nested nodes of operations that have `lean`. Then `lean` is
              None, and mir.py replaces the opcode in a local statement by these nodes
    traps     traps(w, values) -> bool: immediate undefined behavior, with the condition of a division. traps.py writes
              this condition into local statements, so another condition needs a change there and in GMIR/Traps.lean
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
    expand: Optional[Callable] = None
    traps: Optional[Callable] = None
    # The Lean instruction is a copy of operand 0.
    copy: bool = False
    # Defined operands give a defined result (`Expr.defd`).
    defined: bool = False
    # A plan of region_plan.py can contain the operation.
    planned: bool = True
    # An operand that makes the result poison if its value is the result width or more.
    limit: Optional[int] = None
    # `run` handles poison and the masks itself.
    raw: bool = False
    # The operands from this number on are constants of the function, and Lean takes them as literals.
    literals: Optional[int] = None
    # The operation does not read the format of a floating-point register. `declared` checks the types as LLVM spells them.
    formats: bool = False
    declared: Optional[Callable] = None
    # The opcode in a local statement, if it is not `name`, or statement(args, extra) -> text.
    statement: object = None
    # mir.py and GMIR/Decode.lean read the opcode in local statements only because this family says so.
    syntax: bool = False
    # `((operand types), "result types")` for the Evaluator test, which compares `run` with Lean, for example
    # `(("i32", "i32=7"), "i32")` with a constant operand. Without them, the test takes the types from the operand count.
    samples: tuple = ()


@dataclass(frozen=True)
class Site:
    """One kind of choice site: a tuple `(kind, *fields)`, a constructor of `ChoiceInst` in GMIR/Choice.lean.

    fields   the names of the fields. `w` and `dst` name the register that the site writes
    reads    reads(field values) -> the registers `(width, number)`
    writes   writes(field values) -> the written value as a Lean function of the registers and the choice number
    tests    the number of decidable side conditions of the lemma `ChoicesSim.<kind>`
    run      run(values, read, number) -> value for one choice number. `read(w, r)` gives the value of a register
    numbers  numbers(values, read) -> the choice numbers that give each result once
    """
    kind: str
    fields: tuple
    reads: Callable
    writes: Callable
    tests: int
    run: Callable
    numbers: Callable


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
    both again. The strategies run in the order of `order`: those below 50 before the general bitwise tactic, the
    others after the value facts and before the case split. Two strategies with one number run in the order of their names.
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
class Family:
    """One instruction family.

    operations  the deterministic operations
    choices     the opcodes with a choice
    sites       the kinds of choice sites
    strategies  proofs of local statements that Lean can reject
    steps       fixed proofs of one output
    tests       modules of tests/ (`test_shifts`) and Lean files (`tests/RegionShifts.lean`). integration/check.sh runs them
    document    the page of the family below docs/
    lemmas      the Lean files with the lemmas of the family
    lower       lower(graph, source) -> graph: rewrite the FlowGraph after the reader. `source` is a `Source`
    pair        pair(old, new): raise mir.Unsupported if the two graphs have no common statement
    refutation  refutation(graphs, inputs): raise RegionError if the entry state is not a state of the machine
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
    pair: Optional[Callable] = None
    refutation: Optional[Callable] = None


# What `lower` can read: the text of the snapshot, the function, the side, and other() -> the text of the other side.
Source = namedtuple("Source", "text function side other")


# The certificate forms of proof.py. A strategy or a step cannot have one of these names.
RESERVED = frozenset("""binaryBoolean bitEquality bitwise commuteCongr facts freeze model observed output premise refineExpr registry
    semantics sourcePoison specialization steps transfer witness wordSym sameValue neutralLeft neutralRight introduceNeutralLeft
    introduceNeutralRight doubleNeg absNeg convertExtended convertZeroExtended""".split())


def check(family, name):
    """Raise `Invalid` if a declaration is incomplete. `name` is the name of the file."""
    def need(good, what):
        if not good:
            raise Invalid(f"family {name}: {what}")
    need(type(family) is Family, "FAMILY is not a family.Family")
    need(family.name == name, f"the field name is {family.name!r}, but it must be the file name")
    for field, kind in dict(operations=Operation, choices=Choice, sites=Site, strategies=Strategy, steps=Step).items():
        value = getattr(family, field)
        need(type(value) is tuple and all(type(x) is kind for x in value), f"{field} must be a tuple of {kind.__name__}")
    need(family.operations or family.choices, "it declares no operation and no choice")
    for field in ("tests", "lemmas"):
        value = getattr(family, field)
        need(type(value) is tuple and value and all(type(x) is str and x for x in value), f"{field} is missing")
    need(type(family.document) is str and re.fullmatch(r"docs/[\w./-]+\.md", family.document), "document is missing")
    for op in family.operations:
        def want(good, what, op=op):
            need(good, f"{op.name}: {what}")
        need(type(op.name) is str and re.fullmatch(r"[A-Z][A-Z0-9_]*", op.name), f"operation name {op.name!r}")
        want(type(op.operands) is int and op.operands > 0, "operands is missing")
        want(callable(op.types), "types is missing")
        want(op.copy or callable(op.run), "run is missing")
        want(type(op.stable) is bool, "stable is missing")
        texts = op.lean if type(op.lean) is tuple else (op.lean,)
        want((op.lean is not None) + bool(op.copy) + bool(op.expand) == 1, "set exactly one of lean, expand and copy")
        want(op.lean is None or all(callable(x) or type(x) is str and x for x in texts), "lean is missing")
        want(not (op.outs and (op.flags or op.expand)), "an operation with several results has no flag and no expansion")
        want(not (op.expand and op.flags), "an operation with an expansion states no flag")
        want(op.flags is None or all(map(callable, op.flags.values())), "a flag has no condition")
        want(op.immediate is None or type(op.immediate) is Immediate and op.immediate.place in ("first", "last"),
             "immediate must be a family.Immediate with the place first or last")
    for x in (*family.choices, *family.sites, *family.strategies, *family.steps):
        for field in fields(x):
            # Only IMPLICIT_DEF has no site of its own: each use of its register has one.
            need(getattr(x, field.name) is not None or type(x) is Choice and field.name == "site",
                 f"{type(x).__name__}: {field.name} is missing")
    for x in (*family.strategies, *family.steps):
        need(type(x.name) is str and x.name.isidentifier() and x.name not in RESERVED, f"proof name {x.name!r}")
    for x in family.strategies:
        need(type(x.order) is int and 0 <= x.order < 100, f"{x.name}: order must be 0 to 99")
    for field in ("lower", "pair", "refutation"):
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
