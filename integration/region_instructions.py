"""Register uses, definitions and successors of the instructions in a Lean program."""
from types import SimpleNamespace

import families


def source(read):
    """The definition or location read by a graph operand."""
    return read.get("def", read.get("loc"))


def is_site(inst):
    return type(inst[0]) is str


def site_fields(inst):
    """The family declaration of a choice site and its fields by name."""
    site = families.SITES[inst[0]]
    return site, SimpleNamespace(**dict(zip(site.fields, inst[1:], strict=True)))


def target(inst):
    """The register `(width, number)` that an instruction or a choice site writes."""
    if not is_site(inst):
        return inst[:2]
    fields = site_fields(inst)[1]
    return fields.w, fields.dst


def site_reads(inst):
    """The registers `(width, number)` that a site reads."""
    site, fields = site_fields(inst)
    return site.reads(fields)


def reads(inst):
    if is_site(inst):
        return site_reads(inst)
    expr = inst[2]
    atoms = expr[3] if expr[0] == "op" else [expr]
    return [(a[2], a[1]) for a in atoms if a[0] == "in"]


def following(term):
    """The blocks that can come after a terminator."""
    return {"br": term[1:2], "brcond": term[2:5:2]}.get(term[0], ())


def terminal(term):
    if term[0] == "ret":
        return set(map(tuple, term[2]))
    phis = term[2] if term[0] == "br" else [*term[3], *term[5]]
    return {r for i in phis for r in reads(i)} | ({(1, term[1])} if term[0] == "brcond" else set())
