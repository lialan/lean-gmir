"""Classify source files and digest them.

`CHECKER` files decide whether a certificate is still valid. `SEARCH` files
only decide what is found. `OTHER` files belong to neither. Every tracked
file below GMIR, integration and region-core matches exactly one table.
"""
from functools import cache
import hashlib
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
CORE = "region-core/python/region_core"
CHECKER = (
    "GMIR/**/*.lean", "GMIR.lean", "Main.lean", "MainCore.lean", "AMDGCN.lean", "region-core/lean/**/*.lean",
    "integration/families/*.py",
    # The IR and target adapters delegate layout and translation checks here.
    "mir-infra/gmir/Driver.h", "mir-infra/gmir/Driver.cpp", "mir-infra/gmir/RunOptions.cpp",
    "mir-infra/gmir/Translation.cpp", "mir-infra/gmir/TextMIR.cpp",
    "mir-infra/gmir/TextMIR.h", "mir-infra/gmir/TextCFG.cpp", "mir-infra/gmir/TextFrames.cpp",
    "mir-infra/gmir/TextDocuments.cpp", "mir-infra/gmir/TextPrinter.cpp", "mir-infra/gmir/TextVScale.cpp",
    "lean-toolchain", "lakefile.toml", "lake-manifest.json",
    *(f"integration/{n}" for n in (
        "analysis.py", "bank_legalize.py", "bitwise.py", "dependencies.py", "family.py", "fixed.py", "fixed_point.py", "float_boundary.py", "float_arith.py", "float_env.py", "float_flags.py", "float_format.py", "float_ops.py", "float_select.py", "float_proof.py", "float_wide.py", "frozen.py", "indexed.py", "ir.py", "ir_layout.py", "lean_bridge.py", "library_cache.py", "library_check.py", "mir.py", "mir_documents.py", "models.py", "target_slices.py",
        "opcodes.txt", "pairs.py", "policies.py", "proof.py", "region_asserts.py", "region_bulk.py", "region_capture.py", "region_choice.py", "region_chunks.py", "region_context.py", "region_convert.py", "region_edges.py", "region_float.py", "region_float_access.py", "region_float_lanes.py", "region_float_memory.py", "region_graph.py", "region_instructions.py", "region_joins.py", "region_load.py", "region_memory.py", "region_partial.py", "region_pointer.py", "region_program.py", "region_replay.py",
        # region_partial.py runs these two in strict replay.
        "region_semantics.py", "region_traps.py", "region_reads.py", "region_schedule.py", "region_unread.py", "region_vector.py", "region_vector_ops.py", "region_vector_types.py", "region_ranges.py", "verdict.py",
        "selection.py", "statement_nodes.py", "target.py", "traps.py", "words.py", "worker.py")),
    "region-core/schema/*.json", f"{CORE}/*.py", f"{CORE}/binding/*.py", f"{CORE}/graph/*.py",
    f"{CORE}/statement/*.py", f"{CORE}/effects/*.py")
SEARCH = (
    "integration/symbolic*.py",
    *(f"integration/{n}" for n in (
        "cfg.py", "cli.py", "compilers.py", "float_choice.py", "gisel.py", "live_ir.py", "live_pr.py", "live_slices.py", "live_checks.py", "offline.py", "reduction_slice.py",
        "region_alias_search.py", "region_bulk_search.py", "region_compose.py", "region_cycle.py", "region_evidence.py", "region_facts.py", "region_float_memory_search.py", "region_float_search.py", "region_flow_search.py", "region_invariants.py", "region_free_search.py", "region_load_search.py", "region_memory_facts.py", "region_memory_search.py", "region_plan.py", "region_rank.py", "region_scope.py", "region_summary.py", "region_weave_search.py", "regions.py", "slices.py", "verify.py")),
    *(f"{CORE}/{n}/*.py" for n in ("alignment", "closure", "discovery", "exec", "keys", "planner", "store")))
OTHER = (
    "region-core/tests/**/*", "region-core/conformance/**/*", "region-core/scripts/*", "region-core/README.md",
    "region-core/reports/*",
    "integration/*.patch", "integration/*.lean", "integration/*.sh", "integration/policy.json",
    "integration/mibench.json", "integration/requirements.txt",
    *(f"integration/{n}.py" for n in (
        "access", "applications", "archive", "archive_replay", "baseline", "borrow", "candidates", "catalog",
        "catalog_timing", "choices", "clients", "codegen", "compare", "coverage_report", "discover", "dominance",
        "egraph", "emit", "fact_implication", "fact_oracle", "fold_hooks", "fold_oracle",
        "fold_regions", "freeze", "generic", "historical", "history", "history_timing", "instances", "intrinsics",
        "joint_check", "lanes", "ledger", "logic_audit", "materialize", "mibench", "opcheck", "ordinary_check",
        "paired", "parallel", "pilot", "projections", "recheck", "recipe_emit", "recipes", "replay", "results",
        "roundtrips", "siblings", "synthesis", "vectors")))


def ensure_region_core():
    """Make the bundled Python package available to standalone entry points."""
    path = str(ROOT / "region-core/python")
    if path not in sys.path:
        sys.path.insert(0, path)


def expand(patterns):
    files = {p for pattern in patterns for p in ROOT.glob(pattern) if p.is_file()}
    return sorted(p for p in files if "__pycache__" not in p.parts)


def digests(patterns):
    return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in expand(patterns)}


def checker_files():
    return digests(CHECKER)


@cache
def search_digest():
    from worker import digest
    return digest(dict(version=3, files=digests(SEARCH)))
