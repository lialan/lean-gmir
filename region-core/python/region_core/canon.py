"""Canonical JSON and content identifiers.

The byte format equals integration/worker.py `canonical`. A test compares them.
"""
import hashlib
import json


class RegionError(ValueError):
    """An input breaks a protocol rule. The message names the field."""


class InvalidProgram(RegionError):
    """The program itself is malformed, so it has no behavior to compare."""


def require(condition, message):
    if not condition:
        raise RegionError(message)


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def digest(obj):
    return hashlib.sha256(canonical(obj)).hexdigest()


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def local_id(obj):
    """Identify a cut, port, region or obligation by its canonical content."""
    return digest(obj)[:16]


def distinct(rows):
    """Drop repeated documents and keep the first of each."""
    return list({canonical(x): x for x in rows}.values())


def intervals(indices):
    """Encode sorted distinct indices as half-open ranges."""
    result = []
    for i in sorted(indices):
        if result and result[-1][1] == i:
            result[-1][1] = i + 1
        else:
            result.append([i, i + 1])
    return result


def expand(ranges, limit=None):
    result = []
    for lo, hi in ranges:
        require(0 <= lo < hi and (limit is None or hi <= limit), "coveredIds")
        require(not result or result[-1] < lo, "coveredIds order")
        result.extend(range(lo, hi))
    return result


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON key")
    return obj


def loads(data):
    try:
        return json.loads(data, object_pairs_hook=unique)
    except RecursionError as exc:
        raise RegionError("JSON nesting") from exc
