"""Search only. Every candidate still belongs to the original proof obligation."""
import subprocess

import mir
import region_pointer  # Sets the RegionCore import path for standalone use.
import region_program
from region_core.canon import RegionError
from symbolic_bits import Limit, Unsupported
from symbolic_program import query


def attempt(fn, *args):
    try:
        return fn(*args)
    except (Limit, subprocess.TimeoutExpired, RecursionError) as exc:
        return dict(status="limit", reason=str(exc))
    except (region_program.Rejected, region_program.Unsupported) as exc:
        if "verifier-limit" in str(exc) or "verifier-timeout" in str(exc):
            return dict(status="limit", reason=str(exc)[:400])
        prefix = "checker rejection: " if isinstance(exc, region_program.Rejected) else ""
        return dict(status="unsupported", reason=prefix + str(exc)[:400])
    except (Unsupported, RegionError, mir.Unsupported, mir.Invalid, OSError, subprocess.CalledProcessError) as exc:
        return dict(status="unsupported", reason=str(exc)[:400])
    except (ValueError, LookupError) as exc:
        return dict(status="unsupported", reason=f"encoding error ({type(exc).__name__}): {str(exc)[:400]}")


def refute(graphs, contract, *, budget, check=True, use_bound=True):
    """Case.refute owns the check in production. Standalone queries check here."""
    return attempt(query, graphs, contract, budget, None, check, use_bound)


def refute_path(graphs, contract, region, local, *, budget, check=True):
    return attempt(query, graphs, contract, budget, (region, local), check)


def refute_dag(names, dag, layout=None, *, budget):
    from symbolic_dag import statement
    return attempt(statement, names, dag, layout, budget)
