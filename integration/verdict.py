"""Aggregate the requested units, never extrapolate to the surrounding PR."""
from collections import Counter

EXIT = {"PROVED": 0, "TOOL_ERROR": 1, "INVALID_INPUT": 2, "UNSUPPORTED": 3,
        "REFUTED": 4, "UNKNOWN": 5, "PARTIAL": 6, "EMPTY": 7, "PATCH_CONFLICT": 1}


def category(row):
    status = row["status"]
    if status.startswith(("SLICE_", "CFG_")):
        status = status.partition("_")[2]
    if status in ("COMPILATION_FAILURE", "TOOL_ERROR"):
        return "TOOL_ERROR"
    if status in ("GMIR_CHANGE", "NO_GMIR_CHANGE", "NO_COMPARABLE_GMIR", "SKIPPED"):
        return "SKIPPED"
    if status in ("PAIR_UNVERIFIED", "CAPTURE_LIMIT"):
        return "UNSUPPORTED"
    return status if status in EXIT else "UNKNOWN"


def equivalence(forward, reverse):
    """Conjunction for a single pair, distinct from coverage across many units."""
    if forward["status"] == reverse["status"] == "NO_GMIR_CHANGE":
        return "NO_GMIR_CHANGE"
    states = {category(forward), category(reverse)}
    for status in ("TOOL_ERROR", "INVALID_INPUT", "REFUTED", "UNSUPPORTED", "UNKNOWN"):
        if status in states:
            return status
    return "PROVED" if states == {"PROVED"} else "UNKNOWN"


def combine(rows):
    states = {category(r) for r in rows}
    for status in ("TOOL_ERROR", "INVALID_INPUT", "PATCH_CONFLICT", "REFUTED"):
        if status in states:
            return status
    if not states or states == {"SKIPPED"}:
        return "EMPTY"
    if states == {"PROVED"}:
        return "PROVED"
    # Partial coverage needs at least one proof. Skipped units alone add none.
    if "PROVED" in states:
        return "PARTIAL"
    return "UNKNOWN" if "UNKNOWN" in states else "UNSUPPORTED"


def summary(rows, scope):
    rows = list(rows)
    counts = Counter(map(category, rows))
    attempted = sum(counts[k] for k in ("PROVED", "REFUTED", "UNKNOWN"))
    return dict(requestedScope=scope, discovered=len(rows), attempted=attempted,
                proven=counts["PROVED"], refuted=counts["REFUTED"], unknown=counts["UNKNOWN"],
                unsupported=counts["UNSUPPORTED"], skipped=counts["SKIPPED"],
                invalid=counts["INVALID_INPUT"], errors=counts["TOOL_ERROR"] + counts["PATCH_CONFLICT"],
                conclusions=dict(Counter(r.get("conclusion") or "none" for r in rows)),
                bases=dict(Counter(r.get("basis") or "none" for r in rows)),
                coverage=attempted / len(rows) if rows else 0, verdict=combine(rows))
