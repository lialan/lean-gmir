"""Bind each deterministic test input for exactly one semantic operation."""
import region_choice
import region_semantics
from test_worker import explicit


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
