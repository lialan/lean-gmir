"""Collect the instruction families of this directory. docs/families.md is the manual.

Each `NAME.py` declares one `FAMILY`. The order is the sorted order of the names. A file `_NAME.py` is a helper, and a family
must import it. Any other entry is an error, and so is a duplicate operation or an incomplete declaration: no command then
runs. The directory is fixed. No option, environment variable or entry point adds another one, and a link is an error,
so no code from outside the repository can declare an operation.

An operation that no family declares has no meaning: each function that uses it is UNSUPPORTED.

`dependencies.CHECKER` contains all files of this directory by a pattern, so a changed, new or removed family
makes old evidence stale.
"""
import importlib
from pathlib import Path
import re
import sys

import family as protocol
from family import Invalid

HERE = Path(__file__).resolve().parent


def names(directory):
    """The sorted family names and helper names of the directory."""
    found, helpers = [], []
    for path in sorted(directory.iterdir()):
        if path.name in ("__init__.py", "__pycache__") and not path.is_symlink():
            continue
        if path.is_symlink() or not path.is_file() or not re.fullmatch(r"_?[a-z][a-z0-9_]*\.py", path.name):
            raise Invalid(f"unknown entry {path.name} in {directory}: only files NAME.py and _NAME.py are permitted")
        (helpers if path.name.startswith("_") else found).append(path.stem)
    return found, helpers


def load(name):
    module = importlib.import_module(f"{__name__}.{name}")
    if Path(module.__file__).resolve() != HERE / (name + ".py"):
        raise Invalid(f"family {name} comes from {module.__file__}")
    if not hasattr(module, "FAMILY"):
        raise Invalid(f"family {name}: no FAMILY in {name}.py")
    protocol.check(module.FAMILY, name)
    return module.FAMILY


def collect(families):
    """Index the declarations by name. Two declarations of one name are an error."""
    tables = {k: {} for k in ("operations", "choices", "sites", "strategies", "steps")}
    owner = {}
    for family in families:
        for kind, table in tables.items():
            for x in getattr(family, kind):
                key = x.kind if kind == "sites" else x.name
                # An opcode is deterministic or has a choice. A strategy and a step share the certificate format.
                group = "operation" if kind in ("operations", "choices") else "site" if kind == "sites" else "proof"
                if (group, key) in owner:
                    raise Invalid(f"duplicate {group} {key} in the families {owner[group, key]} and {family.name}")
                owner[group, key] = family.name
                table[key] = x
    return tables


FOUND, HELPERS = names(HERE)
FAMILIES = tuple(map(load, FOUND))
for helper in HELPERS:
    if f"{__name__}.{helper}" not in sys.modules:
        raise Invalid(f"no family imports the helper {helper}")
TABLES = collect(FAMILIES)
OPERATIONS, CHOICES, SITES, STEPS = (TABLES[k] for k in ("operations", "choices", "sites", "steps"))
STRATEGIES = {x.name: x for x in sorted(TABLES["strategies"].values(), key=lambda x: (x.order, x.name))}


def split(key):
    """The declaration and the immediate of an operation key without flags and slot. (None, "") for an unknown one."""
    name, _, extra = key.partition(":")
    return OPERATIONS.get(name), extra


def modeled(key):
    """The operation of the key has a meaning: a family declares it, and its immediate is one of the listed values."""
    op, extra = split(key)
    if op is None:
        return False
    if op.immediate is None:
        return ":" not in key
    return extra in op.immediate.values if op.immediate.values else True


def exact(key):
    """The key of an instruction: also the immediate has the exact form."""
    op, extra = split(key)
    return modeled(key) and (op.immediate is None or re.fullmatch(op.immediate.key, extra) is not None)


def listed(select=lambda op: True):
    """The sorted names of the operations. A listed immediate is a part of the name, as in `G_ICMP:eq`."""
    return sorted(name for op in OPERATIONS.values() if select(op) for name in (
        [f"{op.name}:{v}" for v in op.immediate.values] if op.immediate and op.immediate.values else [op.name]))


def text(op, texts, args, extra="", slot=0):
    """The Lean expression of one result. `texts` are the operands as Lean text, `args` the operands."""
    lean = op.lean[slot] if type(op.lean) is tuple else op.lean
    return lean(texts, args, extra, slot) if callable(lean) else lean.format(*texts, extra=extra, slot=slot)


def tests():
    """The test modules and the Lean files that the families declare."""
    return sorted({x for family in FAMILIES for x in family.tests})
