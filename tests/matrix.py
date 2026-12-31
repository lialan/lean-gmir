#!/usr/bin/env python3
"""The consolidated regression matrix: 16 groups, their test groups and their results.

    PYTHONPATH=tests:region-core/tests python3 -B -S tests/matrix.py jobs [REGEX]   the job list for run_groups.py
    python3 -B -S tests/matrix.py shard N TOTAL < JOBS                             part N of the TOTAL (16) CI shards
    PYTHONPATH=tests:region-core/tests python3 -B -S tests/matrix.py report LOGS..  one Markdown row for each group

Each test of `tests/` and `region-core/tests/` belongs to exactly one job, and each job to one of the groups 1 to 12, 14
and 15. A name starts with its group, for example `g06-test_control-0`. The groups 13 (corpus) and 16 (long chains) are the
long measurements. No job runs them. `heavy` jobs start several processes each.
"""
from collections import Counter, defaultdict
from pathlib import Path
import re
import sys
import unittest

import region_fixtures  # noqa: F401 (sets the module path)

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent))     # As in `python3 -m unittest` from the root: some tests import `bot` and `tests`.
GROUPS = {
    1: "Lean builds and proof audits", 2: "Unified verification pipeline", 3: "Region composition",
    4: "Semantic alignment", 5: "Relation discovery", 6: "CFG and PHI", 7: "Real `count_mask` loop", 8: "Loop mutations",
    9: "Incremental verification", 10: "Strict replay and tampering", 11: "Isolated RegionCore",
    12: "New P0 acceptance cases", 13: "Historical AMDGPU MIR corpus", 14: "Integer Legalizer cases",
    15: "Non-AMDGPU GMIR", 16: "Long chains"}
# Module to (group, number of parallel parts), one in each line. A module of `P0` needs no line: it is in group 12 with
# one part (`place`). Another module of tests/ is in group 2 with one part.
MODULES = dict(
    test_no_fuzzing=(1, 1),
    test_library_cache=(1, 4),
    test_run_groups=(1, 3),
    test_cli=(2, 104),
    test_cli_automatic=(2, 12),
    test_pipeline=(2, 4),
    test_regions=(2, 2),
    test_symbolic=(12, 2),
    test_region_report=(2, 2),
    test_region_capture=(2, 3),
    test_region_lean_binding=(2, 2),
    test_gisel=(2, 2),
    test_region_compose=(3, 16),
    test_region_choice=(3, 6),
    test_region_alignment=(4, 3),
    test_region_realign=(4, 3),
    test_region_discovery=(5, 6),
    test_relfind=(5, 1),
    test_control=(6, 1),
    test_region_baseline=(7, 2),
    test_region_loop_mutants=(8, 3),
    test_region_incremental=(9, 2),
    test_region_replay=(10, 5),
    test_region_hardening=(10, 3),
    test_memory_contract=(10, 3),
    test_acceptance_27=(10, 1),
    test_hardening=(10, 1),
    test_region_isolated_core=(11, 1),
    test_region_core_exe=(11, 1),
    test_conformance=(11, 1),
    test_schema=(11, 1),
    test_refinement=(12, 8),
    test_flags=(12, 1),
    test_shifts=(12, 1),
    test_divisions=(12, 1),
    test_choice_production=(12, 1),
    test_multi_result=(12, 1),
    test_bits=(12, 1),
    test_region_float=(12, 3),
    test_region_arith=(12, 3),
    test_region_fused=(12, 3),
    test_float_minmax=(12, 3),
    test_region_convert=(12, 3),
    test_fastmath=(12, 3),
    test_float_modes=(12, 3),
    test_widths=(12, 1),
    test_phase26_fixes=(12, 12),
    test_facts=(12, 1),
    test_fact_directions=(12, 2),
    test_entry_parity=(12, 1),
    test_deferred_27=(12, 1),
    test_legalizer=(14, 1),
    test_live_pr=(15, 3),
)
# The modules with the P0 acceptance cases of one group of instructions.
P0 = {"test_" + x for x in """
    amdgpu_gmir amdgpu_integer amdgpu_med3 amdgpu_scan amdgpu_ubyte arith_sites bits bulk bulk_legalizer
    choice_production contract_v3 control dfp divisions dround extension_reuse fastmath fields fixed_point flags
    float_env float_joined float_matrix float_memory float_minmax float_modes float_release float_sites float_vectors
    historical_loads integer_flows joins memory_context memory_forms memory_lanes multi_result objects placement
    pointers preisel_composition preisel_intrinsics preisel_memory preisel_scalar preisel_vectors readings
    region_alignment region_arith region_choice region_convert region_fastmath region_float region_fused
    register_views selected shared_choices shifts smin3_expansion store_packing truths vector vector_flow vector_ops
    vector_stores
""".split()}
# These classes make the evidence of all their tests in `setUpClass`, so a class is one job. The class `Production` of a
# module of `P0` needs no entry.
WHOLE = {("test_" + m, c) for m, c in (
    ("flags", "Production"), ("shifts", "Production"), ("divisions", "Production"), ("control", "Production"),
    ("choice_production", "Production"), ("multi_result", "Functions"), ("bits", "Functions"), ("entry_parity", "Examples"),
    ("facts", "Production"), ("float_modes", "Limits"), ("float_modes", "Forgery"), ("fastmath", "OtherEvidence"),
    ("region_convert", "Contexts"),
    *(("acceptance_27", x) for x in ("Entries", "Tampering", "Cache")),
    ("legalizer", "Legalizer"), ("memory_contract", "Contract"), ("memory_contract", "Replay"),
    *(("pointers", x) for x in ("Global", "Private", "Integers", "Each", "Spaces")),
    *(("objects", x) for x in ("Frames", "Printed", "Globals", "Alignment", "Casts", "Local")),
    ("placement", "Names"), ("placement", "Pressure"),
    ("fixed_point", "Rounding"), ("range_facts", "Production"), ("scalar_pairs", "Several"), ("scalar_pairs", "Pinned"),
    *(("memory", x) for x in ("Observation", "Projection", "OnlyMemory", "Effects", "Forged", "Real", "AddressEnd")),
    *(("loads", x) for x in ("Bytes", "Operands", "Extensions", "Shared", "Ranges", "HighBits", "Repeated", "Forged", "Views")),
    *(("memory_forms", x) for x in ("Indexed", "Vectors", "Joins", "Flow")),
    *(("memory_context", x) for x in ("Paths", "Values", "Kept")),
    *(("historical_loads", x) for x in ("Historical", "Demonstration", "Mutants")),
    *(("bulk", x) for x in ("Copies", "Moves", "Fills")), *(("composition", x) for x in ("Regions", "Loops", "Refusals")),
    *(("free", x) for x in ("Values", "Copies")), *(("memory_kernel", x) for x in ("Kernel", "Compute")), ("memory_model", "Model"), ("bulk_legalizer", "Legalizer"),
    *(("memory_acceptance", x) for x in ("Lanes", "Bits", "Frames", "Entries")),
    *(("widths", x) for x in ("Scalar", "AnyExtended", "ZeroExtended", "SignExtended", "Stores", "Copies", "Moves", "Fills")),
    *(("resize", x) for x in ("Forward", "Parts", "Dead", "Merged")), *(("summary", x) for x in ("Regions", "Order")),
    *(("stores", x) for x in ("Overlap", "Narrow", "Indexed", "Vectors", "Widths", "Order", "Ranges", "Paths", "Real")),
    ("shared_choices", "Forgery"), ("fixed_point", "Rounding"), ("scalar_pairs", "Several"), ("scalar_pairs", "Pinned"), ("scalar_pairs", "Production"),
    *(("range_facts", x) for x in ("Production", "Conversions", "Modes", "Fused", "Integers", "Memory", "Transfers", "Orders")),
    *(("integer_flows", x) for x in ("Wide", "Legalizer", "Copies", "Combiner", "RealLegalizer", "RealCarry")))}
# Tests in another group than their module.
COUNT_MASK = re.compile(r"RD02|loop_duty|total_conclusion|straight_line_branch_and_loop|test_machine_loops")
FOREIGN = re.compile(r"aarch64|riscv|mips|test_pack|test_known_tuple", re.I)
# The Lean files of the P0 acceptance cases. Each other file of tests/ is in group 1.
P0_LEAN = {
    "PreISelComposition", "RegionArith", "RegionArithSites", "RegionBehavior", "RegionBulk", "RegionChoice",
    "RegionControl", "RegionConvert", "RegionDivisions", "RegionFacts", "RegionFastMath", "RegionFlags",
    "RegionFloat", "RegionFloatMatrix", "RegionFloatMemory", "RegionFloatMode", "RegionFloatUnary",
    "RegionFloatVector", "RegionForms", "RegionFused", "RegionPacking", "RegionShifts"}
# Reflection.lean writes a proof file next to itself, so tests/reflection.sh runs a copy of it.
# TrustProbe.lean shows that the audit finds bad proofs, so its output names `sorryAx`: the gate runs it directly.
# Veir.lean needs the VeIR checkout of tests/veir.sh and is not run.
OTHER_LEAN = {"Reflection", "TrustProbe", "Veir"}
# The owning Lean test classes run these files and check their output, so they have no job of their own.
AUDITED = {"RegionReading", "RegionRange", "RegionScalars", "RegionFloatMode", "RegionArith", "RegionFastMath"}
TARGET_LEAN = {"RegionLoop": 7, "RegionTotal": 7, "RegionComposition": 3, "RegionDiscovery": 5, "RegionDiscoveryGiven": 5}


def cases(suite):
    for x in suite:
        if isinstance(x, unittest.TestSuite):
            yield from cases(x)
        else:
            yield x


def place(module):
    """The group and the number of parts of a test module."""
    return MODULES.get(module) or ((12, 1) if module in P0 else (2, 1))


def jobs():
    """Yield (name, what). `what` is a Lean file, the modules for leanchecker or unittest names."""
    libraries = ("GMIR", "RegionCore", "AMDGCN")
    yield "leanchecker-g01", " ".join(libraries)     # run_groups.py knows this command by its name.
    for path in sorted(p for p in HERE.glob("*.lean") if p.stem not in OTHER_LEAN | AUDITED):
        group = 12 if path.stem in P0_LEAN else TARGET_LEAN.get(path.stem, 1)
        yield f"g{group:02d}-lean-{path.stem}", f"tests/{path.name}"
    modules = [p.stem for d in (HERE, HERE.parent / "region-core/tests") for p in sorted(d.glob("test_*.py"))]
    if unknown := (MODULES.keys() | P0) - set(modules):
        sys.exit(f"unknown modules: {sorted(unknown)}")
    for module in modules:
        group, count = place(module)
        tests = list(cases(unittest.defaultTestLoader.loadTestsFromName(module)))
        names = sorted({x.id() for x in tests})
        for x in tests:
            if type(x).__name__ == "_FailedTest":
                sys.exit(f"{module} does not load: {x._exception}")
        parts = defaultdict(list)
        for name in names:
            cls = name.split(".")[1]
            if (module, cls) in WHOLE or cls == "Production" and module in P0:
                parts[group, cls.lower() + "-heavy"].append(name)
            elif COUNT_MASK.search(name):
                parts[7, "0"].append(name)
            elif FOREIGN.search(name):
                parts[15, "0"].append(name)
            else:
                parts[group, None].append(name)
        rest = parts.pop((group, None), [])
        for k in range(count):
            if rest[k::count]:
                parts[group, str(k)] += rest[k::count]
        # The remaining tests of a production module are independent and slow.
        for (g, part), found in parts.items():
            yield f"g{g:02d}-{module}-{part}", " ".join(sorted(found))


def partition(lines):
    """A round robin over the 16 shards, with the heavy jobs first."""
    parts = [[] for _ in range(16)]
    for index, line in enumerate(sorted(lines, key=lambda row: "-heavy " not in row), 1):
        parts[index % 16].append(line)
    return parts


def uncovered(lines, parts):
    """Why the parts do not have each job exactly one time, or None. An empty part is a shard without work."""
    if sorted(line for part in parts for line in part) != sorted(lines):
        return "the parts and the job list are different"
    if not all(parts):
        return f"part {[bool(part) for part in parts].index(False)} is empty"
    names = Counter(line.split()[0] for line in lines)
    if twice := sorted(name for name, count in names.items() if count > 1):
        return f"a name occurs two times: {twice}"
    return None


def report(folders):
    """Print the results of the logs. A group without a log is not run, and a skipped test is not a pass."""
    rows = {g: Counter() for g in GROUPS}
    skips, bad = [], []
    for folder in folders:
        for path in sorted(Path(folder).glob("*.log")):
            group = re.match(r"(?:leanchecker-)?g(\d\d)\b", path.name)
            if not group:
                continue
            row, text = rows[int(group[1])], path.read_text(errors="replace")
            row["jobs"] += 1
            end = re.search(r"^Ran (\d+) tests? in .*\n\n(OK|FAILED)(?: \((.*)\))?", text, re.M)
            if end:
                row["tests"] += int(end[1])
                extra = dict(re.findall(r"(\w+)=(\d+)", end[3] or ""))
                row["skipped"] += int(extra.get("skipped", 0))
                if end[2] != "OK":
                    bad.append(path.stem)
            elif "lean" not in path.name:
                bad.append(path.stem)
            skips += re.findall(r"^(\w+) \(([\w.]+)\).*?\.\.\. skipped (.*)$", text, re.M)
    print("| Group | Subject | Jobs | Tests | Skipped |\n|---|---|---|---|---|")
    for g, row in rows.items():
        print(f"| {g} | {GROUPS[g]} | " + (f"{row['jobs']} | {row['tests']} | {row['skipped']} |" if row["jobs"] else
              "no job | | |" if g in (13, 16) else "**not run** | | |"))
    for name, where, reason in skips:
        print(f"- skipped `{where.rpartition('.')[0].split('.')[0]}.{name}`: {reason}")
    if bad:
        print("- without a complete pass: " + ", ".join(bad))
    return bool(bad)


def main():
    if sys.argv[1:2] == ["shard"] and len(sys.argv) == 4:
        lines = sys.stdin.read().splitlines()
        parts, (number, total) = partition(lines), map(int, sys.argv[2:])
        if total != len(parts) or number not in range(total):
            sys.exit(f"shard {number} of {total}, but the matrix has the shards 0 to {len(parts) - 1}")
        if why := uncovered(lines, parts):
            sys.exit(why)
        print(*parts[number], sep="\n")
        return 0
    if sys.argv[1:2] == ["report"] and sys.argv[2:]:
        return report(sys.argv[2:])
    if sys.argv[1:2] != ["jobs"] or len(sys.argv) > 3:
        sys.exit(__doc__)
    for name, what in jobs():
        if len(sys.argv) < 3 or re.search(sys.argv[2], name):
            print(name, what)
    return 0


if __name__ == "__main__":
    sys.exit(main())
