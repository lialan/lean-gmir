"""Adapter values and the entry bound by the caller of concrete execution."""
from contextvars import ContextVar

POISON = "poison"
_entry = ContextVar("execution_entry", default=None)


class Unsupported(ValueError):
    pass
