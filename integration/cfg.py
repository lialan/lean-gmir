"""Request guarded values for an acyclic machine control flow graph."""
import re

from mir import Unsupported
from worker import native_run

LABEL = re.compile(r"bb\.(\d+)[^:]*:")


def flatten(lines):
    try:
        return native_run("mir-text", "cfg", "", text="\n".join(lines))["lines"]
    except ValueError as exc:
        raise Unsupported(str(exc)) from exc
