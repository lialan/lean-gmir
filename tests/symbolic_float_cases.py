"""Focused comparison with Search's saved regressions and the original fixture expectations."""
from concurrent.futures import ProcessPoolExecutor
import importlib
import json
from pathlib import Path
import resource
import signal
import time

import region_fixtures as fx
import region_program as rp
import symbolic_float
from mode_cases import moded
from region_core.contract import build
from region_replay import project, semantic_profile
from symbolic_bits import Limit, Unsupported

TABLES = ("test_region_float", "test_region_convert", "test_float_modes",
          "test_region_arith", "test_region_fused", "test_float_minmax")
MEMORY = ("test_stores", "test_memory_forms", "test_summary", "test_widths")
# Search review regressions beyond the original 83. Only fixture names
# belong here. Each query gets the original pair and contract alone.
ADDITIONAL = {
    "test_fastmath": (
        "nnan_sum_add", "ninf_sum_without", "ninf_sum_nnan", "nsz_plus_zero_without",
        "nsz_add", "nsz_times_zero", "nsz_two_uses", "nsz_division_without", "nsz_other_zero",
        "fuse_without", "fuse_only_mul", "fuse_only_add", "fuse_added", "fuse_reassociate",
        "reassociate_without", "reassociate_inner", "reassociate_outer", "reassociate_two_uses",
        "reciprocal_without", "reciprocal_without_f16", "reciprocal_without_f64",
        "five_thirds_f16_without", "five_thirds_f16_changed", "afn_removed", "no_union",
        "no_union_reassociate",
    ),
    "test_summary": ("region_unknown", "address_stale"),
    "test_widths": ("copy_w16_p1_weak_wrong", "move_w16_p1_weak_wrong"),
}
P0 = Path(".build/p0")


def pair(test, name, row):
    if test in ("test_float_modes", "test_float_minmax"):
        if test == "test_float_modes":
            _, attr, a, b, _ = row
        else:
            _, a, b, _, attr = row
        texts = [moded({name: (body, attr)}) for body in (a, b)]
    else:
        texts = [fx.module({name: body}) for body in row[1:3]]
    rows = [project(text, name, side) for text, side in zip(texts, ("old", "new"))]
    graphs = [r[2] for r in rows]
    contract = build(*graphs, [r[1] for r in rows], semantic_profile(*graphs))
    return dict(old=graphs[0].doc, new=graphs[1].doc), contract


def timeout(*_):
    raise Limit("query deadline")


def check(task):
    test, name, expected, group = task
    result = dict(test=test, case=name, old_verdict="UNKNOWN" if group in ("regression", "additional") else expected,
                  new_verdict=None if group == "proved" else "UNKNOWN", theorem=None,
                  expected=expected, axioms=[], reason="", group=group)
    start = time.monotonic()
    previous = signal.signal(signal.SIGALRM, timeout)
    signal.alarm(57)
    try:
        row = importlib.import_module(test).CASES[name]
        if test not in MEMORY:
            graphs, contract = pair(test, name, row)
            if group == "kept" and not rp.programs(graphs)["old"].FLOATS:
                result["group"] = "deterministic"
            answer = symbolic_float.query(graphs, contract, 50000)
        else:
            from test_memory import documents
            from symbolic_float_memory import query
            answer = query(*documents(name, *row[:2]), 50000)
        result["status"] = answer["status"]
        result["reason"] = answer.get("reason", "")
        if answer["status"] == "candidate":
            facts = answer["facts"]
            assert facts["theorem"] and set(facts["axioms"]) <= set(rp.AXIOMS)
            result.update(new_verdict="REFUTED", inputs=answer["inputs"], ends=answer["ends"],
                          reason="Kernel checked the original function pair", **facts)
            if "memory" in answer:
                result["memory"] = answer["memory"]
    except (Unsupported, rp.Unsupported, Limit) as exc:
        result.update(status="limit" if isinstance(exc, Limit) else "unsupported", reason=str(exc))
    except Exception as exc:
        result.update(status="error", reason=f"{type(exc).__name__}: {exc}"[:1200])
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, previous)
    result["time"] = round(time.monotonic()-start, 3)
    result["workerPeakKiB"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    result["childPeakKiB"] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    return result


def additional():
    for test, names in ADDITIONAL.items():
        for name in names:
            row = importlib.import_module(test).CASES[name]
            assert row[2 if test in MEMORY else 3] == "REFUTED"
            yield test, name, "REFUTED", "additional"


def tasks():
    saved = json.loads((P0 / "regressions-Search.json").read_text())
    keys = {(Path(r["test"]).stem, r["case"]) for r in saved}
    assert len(keys) == len(saved) == 83
    for test, name in sorted(keys):
        yield test, name, "REFUTED", "regression"
    yield from additional()
    for expected, group in (("REFUTED", "kept"), ("PROVED", "proved")):
        for test in TABLES:
            for name, row in importlib.import_module(test).CASES.items():
                if row[4 if test == "test_float_modes" else 3] == expected and (test, name) not in keys:
                    yield test, name, expected, group
    for test in ("test_fastmath", *MEMORY):
        for name, row in importlib.import_module(test).CASES.items():
            if row[2 if test in MEMORY else 3] == "PROVED":
                yield test, name, "PROVED", "proved"


if __name__ == "__main__":
    results = []
    with ProcessPoolExecutor(max_workers=10) as pool:
        for row in pool.map(check, tasks()):
            results.append(row)
            print(json.dumps(row), flush=True)
    for group, size in (("regression", 83), ("additional", 30), ("kept", 327),
                        ("proved", 700 + 79 + 65 + 52 + 13 + 218), ("deterministic", 190)):
        rows = [r for r in results if r["group"] == group]
        path = "FloatSolve-result" if group == "regression" else "FloatSolve-" + group
        (P0 / (path + ".json")).write_text(json.dumps(rows, indent=2) + "\n")
        assert len(rows) == size, (group, len(rows))
    assert all(r["time"] < 60 and r["workerPeakKiB"] + r["childPeakKiB"] < 4 * 1024**2 for r in results)
    assert all(r["status"] in ("none", "limit", "unsupported") if r["group"] == "proved"
               else r["new_verdict"] == "REFUTED" for r in results)
