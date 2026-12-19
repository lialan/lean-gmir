"""Paths and loaders of the public tests. No file here needs a MIR parser."""
import json
from pathlib import Path
import sys

CORE = Path(__file__).resolve().parents[1]
for p in ("conformance", "python"):
    if str(CORE / p) not in sys.path:
        sys.path.insert(0, str(CORE / p))

import flow  # noqa: E402
from region_core import contract, evidence  # noqa: E402
from region_core.alignment import align  # noqa: E402
from region_core.closure import close  # noqa: E402
from region_core.graph.model import Graph, load  # noqa: E402


def stored(name):
    """Load one saved pair of graphs."""
    return [load(json.loads((CORE / "conformance" / f"{name}.{side}.json").read_text())) for side in ("old", "new")]


def expected(case):
    return json.loads((CORE / "conformance" / case / "expected.json").read_text())


def setup(old, new, *, budget=None, **kw):
    """Align one pair with abstract profiles and the default budget."""
    used = budget or evidence.budget()
    made = contract.build(old, new, [dict(side="old"), dict(side="new")], "abstract")
    return made, used, align(old, new, made, None, used, **kw)


def closed(old, new, k=0, **kw):
    made, used, plans = setup(old, new, **kw)
    return plans[k], close(plans[k], old, new, made, used["limits"])


def observe(graph, entry):
    state = {k: tuple(v) if isinstance(v, list) else v for k, v in entry.items()}
    result = flow.run(graph, state, flow.Semantics)
    return [list(v) if isinstance(v, tuple) else v for _, v in sorted((result["observed"] or {}).items())]


__all__ = ["CORE", "Graph", "closed", "expected", "flow", "load", "observe", "setup", "stored"]
