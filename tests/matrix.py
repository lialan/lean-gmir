#!/usr/bin/env python3
"""The consolidated regression matrix of Phase 2.6 (spec section 11): 16 groups, their test groups and their results.

    PYTHONPATH=tests:region-core/tests python3 -B -S tests/matrix.py jobs [REGEX]   the job list for run_groups.py
    python3 -B -S tests/matrix.py shard N < JOBS                                   one CI shard (0 to 15)
    PYTHONPATH=tests:region-core/tests python3 -B -S tests/matrix.py report LOGS..  one Markdown row for each group

Each test of `tests/` and `region-core/tests/` belongs to exactly one job, and each job to one of the groups 1 to 12, 14
and 15. A name starts with its group, for example `g06-test_cfg-0`. The groups 13 (corpus) and 16 (long chains) are the
two commands of docs/phase26/measure.py; the check script runs them. `heavy` jobs start several processes each.
"""
from collections import Counter, defaultdict
from pathlib import Path
import re
import sys
import unittest

import region_fixtures  # noqa: F401 (sets the module path)
import families

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent))     # As in `python3 -m unittest` from the root: some tests import `bot` and `tests`.
GROUPS = {
    1: "Lean builds and proof audits", 2: "Unified verification pipeline", 3: "Region composition",
    4: "Semantic alignment", 5: "Relation discovery", 6: "CFG and PHI", 7: "Real `count_mask` loop", 8: "Loop mutations",
    9: "Incremental verification", 10: "Strict replay and tampering", 11: "Isolated RegionCore",
    12: "New P0 acceptance cases", 13: "Historical AMDGPU MIR corpus", 14: "Integer Legalizer cases",
    15: "Non-AMDGPU GMIR", 16: "Long chains"}
# Module to (group, number of parallel parts), one in each line. A module that a family declares needs no line: it is in
# group 12 with one part (`place`). Another module of tests/ is in group 2 with one part.
MODULES = dict(
    test_no_fuzzing=(1, 1),
    test_cut=(1, 1),
    test_logic_audit=(1, 1),
    test_library_cache=(1, 4),
    test_run_groups=(1, 3),
    test_cli=(2, 104),
    test_cli_automatic=(2, 12),
    test_pipeline=(2, 4),
    test_regions=(2, 2),
    test_symbolic=(12, 2),
    test_symbolic_float=(12, 2),
    test_live_extraction=(2, 2),
    test_region_report=(2, 2),
    test_region_capture=(2, 3),
    test_region_lean_binding=(2, 2),
    test_gisel=(2, 2),
    test_region_compose=(3, 16),
    test_region_repairs=(3, 3),
    test_region_choice=(3, 6),
    test_region_alignment=(4, 3),
    test_region_realign=(4, 3),
    test_region_handover=(4, 1),
    test_autoalign=(4, 1),
    test_region_discovery=(5, 6),
    test_relfind=(5, 1),
    test_cfg=(6, 4),
    test_dominance=(6, 1),
    test_control=(6, 1),
    test_region_baseline=(7, 2),
    test_region_loop_mutants=(8, 3),
    test_region_mutants=(8, 2),
    test_region_incremental=(9, 2),
    test_region_chunks=(9, 3),
    test_region_replay=(10, 5),
    test_region_hardening=(10, 3),
    test_memory_contract=(10, 3),
    test_acceptance_27=(10, 1),
    test_forgery=(10, 1),
    test_hardening=(10, 1),
    test_region_isolated_core=(11, 1),
    test_region_core_exe=(11, 1),
    test_conformance=(11, 1),
    test_fuzz=(11, 1),
    test_graph=(11, 1),
    test_phases=(11, 1),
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
    test_coverage=(12, 1),
    test_memory_registry=(12, 1),
    test_widths=(12, 1),
    test_phase26_fixes=(12, 12),
    test_facts=(12, 1),
    test_fact_directions=(12, 2),
    test_entry_parity=(12, 1),
    test_deferred_27=(12, 1),
    test_form_evidence=(12, 1),
    test_legalizer=(14, 1),
    test_live_pr=(15, 3),
)
# These modules and tests need the consumer checkout `.consumer` of integration/setup.sh, or the compiler plugin that
# integration/build.sh makes from it. That is another repository, and the matrix does not make it. The report lists
# each one, so nobody can read it as a pass. integration/check.sh runs them.
CONSUMER = {"test_" + m for m in (
    "borrow choices dominance fact_implication history joint mibench ordinary ordinary_check predicates readback recipes results "
    "roundtrips siblings synthesis vectors inventory joint_check setup oracle_boundary choice_windows").split()} | {
    "test_discovery.Search.test_joint_search", "test_discovery.Search.test_parallel_emission",
    "test_logic_audit.LogicAudit.test_exact_domain", "test_logic_audit.LogicAudit.test_wrong_theorem",
    "test_pilot.Pilot.test_descriptors", "test_pilot.Pilot.test_direct_emission", "test_pilot.Pilot.test_domain",
    "test_pilot.Pilot.test_selection", "test_recheck.Recheck.test_fixed_compiler_inputs",
    "test_recheck.Recheck.test_no_sample_option",
    "test_recheck.Recheck.test_replay_only", "test_recheck.Recheck.test_wrong_database"}
# These classes make the evidence of all their tests in `setUpClass`, so a class is one job. The class `Production` of a
# module that a family declares needs no entry.
WHOLE = {("test_" + m, c) for m, c in (
    ("profile_acceptance", "Timing"), ("profile_acceptance", "Corpus"),
    ("profile_acceptance", "History"), ("profile_acceptance", "Batches"),
    ("phase211", "Corpus"), ("phase211", "Legalizer"),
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
    *(("bulk", x) for x in ("Copies", "Moves", "Fills", "Kernel")), *(("composition", x) for x in ("Regions", "Loops", "Refusals")),
    *(("free", x) for x in ("Values", "Copies", "Kernel")), *(("memory_kernel", x) for x in ("Kernel", "Compute")), ("memory_model", "Model"), ("bulk_legalizer", "Legalizer"),
    *(("memory_acceptance", x) for x in ("Lanes", "Bits", "Frames", "Entries", "Cache")),
    *(("widths", x) for x in ("Scalar", "AnyExtended", "ZeroExtended", "SignExtended", "Stores", "Copies", "Moves", "Fills")),
    *(("resize", x) for x in ("Forward", "Parts", "Dead", "Merged", "Kernel")), *(("summary", x) for x in ("Regions", "Order", "Kernel")),
    *(("stores", x) for x in ("Overlap", "Narrow", "Indexed", "Vectors", "Widths", "Order", "Ranges", "Paths", "Kernel", "Real")),
    ("shared_choices", "Forgery"), ("fixed_point", "Rounding"), ("scalar_pairs", "Several"), ("scalar_pairs", "Pinned"), ("scalar_pairs", "Production"),
    *(("range_facts", x) for x in ("Production", "Conversions", "Modes", "Fused", "Integers", "Memory", "Transfers", "Orders")),
    *(("integer_flows", x) for x in ("Wide", "Legalizer", "Copies", "Combiner", "RealLegalizer", "RealCarry")))}
# Tests in another group than their module.
COUNT_MASK = re.compile(r"RD02|loop_duty|total_conclusion|straight_line_branch_and_loop|test_machine_loops")
FOREIGN = re.compile(r"aarch64|riscv|mips|test_pack|test_known_tuple", re.I)
# The generated Lean files of the P0 acceptance cases, with those that a family declares (`p0_lean`). Each other file of
# tests/ is in group 1.
P0_LEAN = {"RegionBehavior", "RegionFlags", "RegionShifts", "RegionDivisions", "RegionControl", "RegionChoice",
           "RegionFacts"}
# Reflection.lean writes a proof file next to itself, so integration/reflection.sh runs a copy of it.
# TrustProbe.lean shows that the audit finds bad proofs, so its output names `sorryAx`: the gate runs it directly.
# Veir.lean needs the VeIR checkout of integration/veir.sh and is not run.
OTHER_LEAN = {"Reflection", "TrustProbe", "Veir"}
# The owning Lean test classes run these files and check their output, so they have no job of their own.
AUDITED = {"RegionReading", "RegionRange", "RegionScalars", "RegionFloatMode", "RegionArith", "RegionFastMath"}
TARGET_LEAN = {"RegionLoop": 7, "RegionTotal": 7, "RegionComposition": 3, "RegionDiscovery": 5, "RegionDiscoveryGiven": 5}


def place(module):
    """The group and the number of parts of a test module."""
    return MODULES.get(module) or ((12, 1) if module in families.tests() else (2, 1))


def p0_lean():
    return P0_LEAN | {Path(x).stem for x in families.tests() if x.endswith(".lean")}


def cases(suite):
    for x in suite:
        if isinstance(x, unittest.TestSuite):
            yield from cases(x)
        else:
            yield x


def jobs():
    """Yield (name, what). `what` is a Lean file, the modules for leanchecker or unittest names."""
    libraries = ("GMIR", "RegionCore", "AMDGCN")
    yield "leanchecker-g01", " ".join(libraries)     # run_groups.py knows this command by its name.
    for path in sorted(p for p in HERE.glob("*.lean") if p.stem not in OTHER_LEAN | AUDITED):
        group = 12 if path.stem in p0_lean() else TARGET_LEAN.get(path.stem, 1)
        yield f"g{group:02d}-lean-{path.stem}", f"tests/{path.name}"
    for name in ("Context", "Intrinsic", "VectorIndex"):     # The Lean files of integration/check.sh
        yield f"g01-lean-integration-{name}", f"integration/{name}.lean"
    modules = [p.stem for d in (HERE, HERE.parent / "region-core/tests") for p in sorted(d.glob("test_*.py"))]
    if unknown := MODULES.keys() - set(modules):
        sys.exit(f"unknown modules: {sorted(unknown)}")
    declared = {*families.tests(), "test_families"}
    if (HERE.parent / ".consumer").is_dir():
        sys.exit("the matrix is for a checkout without .consumer; use integration/check.sh")
    for module in modules:
        if module in CONSUMER:
            continue
        group, count = place(module)
        tests = list(cases(unittest.defaultTestLoader.loadTestsFromName(module)))
        names = sorted({x.id() for x in tests} - CONSUMER)
        for x in tests:
            if type(x).__name__ == "_FailedTest":
                sys.exit(f"{module} does not load: {x._exception}")
        parts = defaultdict(list)
        for name in names:
            cls = name.split(".")[1]
            if (module, cls) in WHOLE or cls == "Production" and module in declared:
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
    """Keep the heavy-first round robin, reserving shard 1 for the Phase 2.11 corpus."""
    parts = [[] for _ in range(16)]
    for index, line in enumerate(sorted(lines, key=lambda row: "-heavy " not in row), 1):
        cycle, shard = divmod(index, 16)
        if line.split()[0] == "g02-test_phase211-corpus-heavy":
            shard = 1
        elif shard == 1:
            # Spread only the displaced jobs across shards 0, 2, ..., 15.
            shard = cycle % 15
            if shard:
                shard += 1
        parts[shard].append(line)
    if len(parts[1]) != 1:
        raise ValueError("expected exactly one Phase 2.11 corpus group")
    return parts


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
              "measure.py | | |" if g in (13, 16) else "**not run** | | |"))
    for name, where, reason in skips:
        print(f"- skipped `{where.rpartition('.')[0].split('.')[0]}.{name}`: {reason}")
    print("- not run, because they need the checkout `.consumer` or its plugin: " + ", ".join(f"`{m}`" for m in sorted(CONSUMER)))
    if bad:
        print("- without a complete pass: " + ", ".join(bad))
    return bool(bad)


def main():
    if sys.argv[1:2] == ["shard"] and len(sys.argv) == 3:
        for line in partition(sys.stdin.read().splitlines())[int(sys.argv[2])]:
            print(line)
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
