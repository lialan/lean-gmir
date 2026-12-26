"""Collect the instruction families of this directory. docs/families.md is the manual.

Each `NAME.py` declares one `FAMILY`. The order is the sorted order of the names. A file `_NAME.py` is a helper, and a family
must import it. Any other entry is an error, and so is a duplicate operation or an incomplete declaration: no command then
runs. The directory is fixed. No option, environment variable or entry point adds another one, and a link is an error,
so no code from outside the repository can declare an operation.

An operation that no family declares has no meaning: each function that uses it is UNSUPPORTED.

`dependencies.CHECKER` contains all files of this directory by a pattern, so a changed, new or removed family
makes old evidence stale.
"""
from dataclasses import asdict
from functools import cache
import importlib
from pathlib import Path
import re
import sys

import family as protocol
from family import Invalid


def home(root):
    """The directory `root`/families. It and its __init__.py must be real files of the repository, not links."""
    directory = root / "families"
    for path in (directory, directory / "__init__.py"):
        if path.is_symlink() or path.resolve() != path:
            raise Invalid(f"{path} is a link, or it comes from outside the repository")
    return directory


# family.py stands next to the directory. The path of this file cannot say where the directory should be.
HERE = home(Path(protocol.__file__).resolve().parent)
if Path(__file__).resolve() != HERE / "__init__.py":
    raise Invalid(f"the families come from {__file__}")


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
    families = tuple(families)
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
    hooks = {family.name for family in families if family.lower or family.project}
    extensions = {}
    for family in families:
        if ext := family.extension:
            if ext.name in extensions or any(f.extension.prefix == ext.prefix for f in extensions.values()):
                raise Invalid(f"duplicate extension or namespace {ext.name} ({ext.prefix})")
            extensions[ext.name] = family
    tables["extensions"] = dict(sorted(extensions.items()))
    for op in (*tables["operations"].values(), *tables["choices"].values()):
        if type(op) is not protocol.TargetOperation and any(op.name.startswith(f.extension.prefix) for f in extensions.values()):
            raise Invalid(f"{op.name}: target opcode in a generic family")
    tables["intrinsics"] = {}
    for op in tables["operations"].values():
        if type(op) is protocol.TargetOperation:
            if op.intrinsic:
                opcode, ident = op.intrinsic
                key = opcode, f"intrinsic(@{ident})"
                if key in tables["intrinsics"]:
                    raise Invalid(f"duplicate intrinsic {ident}")
                tables["intrinsics"][key] = op.name
            continue
        if type(op.derived) is str and op.derived not in hooks:
            raise Invalid(f"{op.name}: the family {op.derived} has no hook `lower` or `project` for the derived operation")
    return tables


FOUND, HELPERS = names(HERE)
from ._expansion import checked as checked_expansion

FAMILIES = tuple(map(load, FOUND))
for helper in HELPERS:
    if f"{__name__}.{helper}" not in sys.modules:
        raise Invalid(f"no family imports the helper {helper}")
TABLES = collect(FAMILIES)
# Only unconditional operations are visible to the generic decoders, evaluator and proof strategies.
OPERATIONS = {key: op for key, op in TABLES["operations"].items() if type(op) is protocol.Operation}
if any(op.derived for op in OPERATIONS.values()) and not any(family.lower or family.project for family in FAMILIES):
    raise Invalid("a derived operation needs the hook `lower` or `project` of a family")
CHOICES, SITES, STEPS = (TABLES[k] for k in ("choices", "sites", "steps"))
STRATEGIES = {x.name: x for x in sorted(TABLES["strategies"].values(), key=lambda x: (x.order, x.name))}


def extension(name):
    """Only a family in this checkout can supply a model."""
    if name not in TABLES["extensions"]:
        raise Invalid(f"unknown extension {name}")
    return TABLES["extensions"][name]


def target_family(opcode):
    """The owner of a target namespace, including its still unsupported opcodes."""
    return next((f for f in TABLES["extensions"].values() if opcode.startswith(f.extension.prefix)), None)


def original_opcode(item):
    """Resolve the exact first operand for an intrinsic, in import and replay."""
    opcode, args = item.get("opcode"), item.get("arguments")
    if args and (name := TABLES["intrinsics"].get((opcode, args[0]))):
        return name
    if (op := target_operation(opcode)) and op.intrinsic:
        from mir import Unsupported
        raise Unsupported(f"{opcode}: expected {op.intrinsic[0]} intrinsic(@{op.intrinsic[1]})")
    return opcode


def target_operation(opcode):
    op = TABLES["operations"].get(opcode)
    return op if type(op) is protocol.TargetOperation else None


@cache
def model_digest(name):
    """Commit to the complete value model independently of proof search and traversal order."""
    from dependencies import digests
    from worker import HEADER, digest
    family = extension(name)
    files = digests(family.lemmas)
    if files.keys() != set(family.lemmas):
        raise Invalid(f"{name}: missing Lean model")
    return digest(dict(extension=asdict(family.extension), llvm=HEADER["llvm"], files=files,
                       operations={op.name: asdict(op) for op in family.operations}))


def dependency(name, operations):
    family = extension(name)
    return dict(id=name, version=family.extension.version, modelDigest=model_digest(name),
                requiredCapabilities=sorted(family.extension.capabilities), operations=sorted(operations))


def available_extensions():
    """Installed models, independent of the target or the operations used by a function."""
    return [dependency(name, enabled) for name, family in sorted(TABLES["extensions"].items())
            if (enabled := [op.name for op in family.operations if op.lean])]


def split(key):
    """The declaration and the immediate of an operation key without flags and slot. (None, "") for an unknown one."""
    name, _, extra = key.partition(":")
    return OPERATIONS.get(name), extra


def modeled(key):
    """The reader gives the operation of the key a meaning: a family declares it, and its immediate is a listed value.

    The reader gives no meaning to a `derived` operation. A family hook (`Family.lower` or `Family.project`) or a checked
    target expansion can emit it later. A form with a free rounding direction represents a choice.
    """
    op, _ = split(key)
    return op is not None and not op.derived and permitted(op, key)


def permitted(op, key):
    """The immediate of the key is one of the listed values, or the operation lists none and has no rounding direction."""
    if op.immediate is None:
        return ":" not in key
    return key.partition(":")[2] in op.immediate.values if op.immediate.values or op.rounding else True


def exact(key):
    """The key of a program instruction with one result: also the immediate has the exact form.

    It can be a `derived` operation, because a program is made after the hooks of the families.
    """
    op, extra = split(key)
    return op is not None and permitted(op, key) and (
        op.immediate is None or re.fullmatch(op.immediate.key, extra) is not None)


def listed(select=lambda op: True):
    """The sorted names of the operations that the reader models. A listed immediate is a part of the name, as in `G_ICMP:eq`."""
    return sorted(name for op in OPERATIONS.values() if select(op) and not op.derived for name in (
        [f"{op.name}:{v}" for v in op.immediate.values] if op.immediate and (op.immediate.values or op.rounding) else [op.name]))


def text(op, texts, args, extra="", slot=0):
    """The Lean expression of one result. `texts` are the operands as Lean text, `args` the operands."""
    lean = op.lean[slot] if type(op.lean) is tuple else op.lean
    return lean(texts, args, extra, slot) if callable(lean) else lean.format(*texts, extra=extra, slot=slot)


def tests():
    """The test modules and the Lean files that the families declare."""
    return sorted({x for family in FAMILIES for x in family.tests})
