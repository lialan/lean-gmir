"""Bind each deterministic test input for exactly one semantic operation."""
from contextlib import contextmanager
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
for p in ("integration", "region-core/python"):
    if str(ROOT / p) not in sys.path:
        sys.path.insert(0, str(ROOT / p))

import region_choice  # noqa: E402
import region_semantics  # noqa: E402
from region_core import exec as execution  # noqa: E402
import worker  # noqa: E402


@contextmanager
def explicit(inputs):
    """Isolate one literal semantic fixture from production."""
    data = worker.canonical(inputs)
    source = worker._source.set(("user-eval", data))
    entry = execution._entry.set(data)
    try:
        yield
    finally:
        execution._entry.reset(entry)
        worker._source.reset(source)


class Semantics:
    @staticmethod
    def function(*signature):
        op = region_semantics.function(*signature)

        def apply(*args):
            with explicit(args):
                return op(*args)
        return apply

    @staticmethod
    def traps(op, types, values):
        with explicit(values):
            return region_semantics.traps(op, types, values)


def behaviors(program, entry, **kwargs):
    with explicit(sorted(entry.items())):
        return region_choice.behaviors(program, entry, **kwargs)


def paths(program, entry, **kwargs):
    with explicit(sorted(entry.items())):
        return list(region_choice.paths(program, entry, **kwargs))


def execute(program, coins, entry):
    with explicit([sorted(entry.items()), coins]):
        return region_choice.execute(program, coins, entry)
