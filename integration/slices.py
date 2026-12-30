"""Project matched machine traces to typed, pure SSA obligations."""
import json
import re

from worker import native_run
from ir_layout import check, check_p0_layout as check_p0_layout
from mir import REGISTER, TYPE, Unsupported

OUTPUT = re.compile(rf"(\$\w+) = COPY ({REGISTER})\({TYPE}\)")
USE = re.compile(rf"({REGISTER})(?:\({TYPE}\))?")
RETURN = r"(RET_ReallyLR|PseudoRET|RetRA|SI_RETURN|SI_RETURN_TO_EPILOG)( implicit \$\w+(, implicit \$\w+)*)?"


def memory_change(left, right):
    """Report changes to MMOs without claiming any fact about their validity."""
    return native_run("mir-text", "memory-changes", "", text=json.dumps(dict(base=left, head=right))) or None


def fresh_prefix(lines, prefix):
    while any(prefix in line for line in lines):
        prefix += "_"
    return prefix


def project(left, right, fixture, *, little=None, original=True):
    """Project both blocks with one shared set of physical inputs."""
    request = dict(base=left, head=right, fixture=fixture, little=little, original=original)
    try:
        result = native_run("mir-text", "project", "", text=json.dumps(request))
    except ValueError as exc:
        raise Unsupported(str(exc)) from exc
    return result["inputs"], result["src"], result["dst"], result["info"]


def lower_instructions(lines, triple):
    """Expand target instructions only when the dump identifies the target."""
    try:
        result = native_run("mir-text", "lower", triple, text="\n".join(lines))
    except ValueError as exc:
        raise Unsupported(str(exc)) from exc
    return result["lines"], result["expanded"]
