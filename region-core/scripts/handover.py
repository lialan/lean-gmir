"""Write the Phase 2 hand-over package for Phase 3 (plan 02, rows S08 and S15).

Run it from the worktree with the project interpreter:
  . ~/gmir/bin/env.sh; unset PYTHONPATH PYTHONHOME
  python3 -S region-core/scripts/handover.py --output DIR

DIR must not exist. The script runs the GMIR pipeline five times, packages the
evidence, replays every bundle in strict mode from its packaged place, and
writes what it observed into each CONCLUSION.json. It exits with status 1 if an
observed result is not the expected result. It exits with status 2 if a
command fails. The log of all sub-commands goes to
~/gmir/p2-logs/handover-<time>.log, or to the file that --log names.

The script reads the worktree. It does not change the worktree and it does not
build Lean code. It uses the built binary .lake/build/bin/gmir as it is.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
import traceback

ROOT = Path(__file__).resolve().parents[2]
for _p in ("integration", "tests", "region-core/python"):
    if str(ROOT / _p) not in sys.path:
        sys.path.insert(0, str(ROOT / _p))

import region_fixtures as fx  # noqa: E402
import library_cache  # noqa: E402
import proof  # noqa: E402
import region_program  # noqa: E402
import region_replay  # noqa: E402
import test_regions  # noqa: E402
from region_core.canon import digest, loads  # noqa: E402
from test_region_compose import TOTAL, rows, spin  # noqa: E402
from test_region_replay import edit, reseal  # noqa: E402
from worker import BIN  # noqa: E402

AXIOMS = ["Classical.choice", "Quot.sound", "propext"]
DEFAULT = region_program.CONCLUSION


class Failed(Exception):
    """A command or a precondition failed. The package is not complete."""


class Log:
    def __init__(self, path):
        self.path = path
        path.parent.mkdir(parents=True, exist_ok=True)
        self.file = path.open("a")

    def write(self, text):
        self.file.write(text if text.endswith("\n") else text + "\n")
        self.file.flush()


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def run(log, args, **kw):
    """Run one command. Keep stdout and stderr in the log. A non-zero exit stops the script."""
    args = [str(a) for a in args]
    log.write("$ " + " ".join(args))
    started = time.monotonic()
    done = subprocess.run(args, capture_output=True, text=True, **kw)
    seconds = time.monotonic() - started
    log.write(f"[exit {done.returncode}, {seconds:.1f} s]\n--- stdout\n{done.stdout}\n--- stderr\n{done.stderr}")
    if done.returncode:
        raise Failed(f"command failed with exit {done.returncode}: {' '.join(args)}\n{done.stderr.strip()}")
    return done, seconds


def git_head():
    done = subprocess.run(["git", "-C", str(ROOT), "rev-parse", "HEAD"], capture_output=True, text=True)
    if done.returncode:
        raise Failed("git rev-parse HEAD failed: " + done.stderr.strip())
    return done.stdout.strip()


def line_of(path, pattern):
    """The first line of `path` that matches `pattern`, as (number, text). Stop if there is none."""
    for k, text in enumerate((ROOT / path).read_text().splitlines(), 1):
        if re.search(pattern, text):
            return k, text.strip()
    raise Failed(f"anchor not found: {pattern!r} in {path}")


def ref(path, pattern):
    return f"`{path}:{line_of(path, pattern)[0]}`"


# ---------------------------------------------------------------- pipeline runs

def function_row(out):
    report = json.loads((out / "report.json").read_bytes())
    # The report can show one row in more than one place. Equal copies count once.
    found = {json.dumps(r, sort_keys=True): r for r in rows(report) if r["regions"]}
    if len(found) != 1:
        raise Failed(f"{out}/report.json: expected one function row with regions, found {len(found)} different")
    return next(iter(found.values()))


def evidence_dir(out):
    found = sorted(p for p in (out / "evidence").glob("*") if p.is_dir())
    if len(found) != 1:
        raise Failed(f"{out}: expected one evidence directory, found {len(found)}")
    return found[0]


def run_diff(log, work, name, pair, flags):
    """`gmir diff` on one function pair. Each run has a fresh input directory."""
    inputs = work / (name + "-input")
    inputs.mkdir()
    for k, which in enumerate(("before", "after")):
        (inputs / (which + ".mir")).write_text(fx.module({name: pair[k]}))
    out = work / (name + "-out")
    command = [BIN, "diff", inputs / "before.mir", inputs / "after.mir", "--forward", *flags, "--output", out]
    _, seconds = run(log, command, cwd=ROOT)
    shown = ["gmir", "diff", "input/before.mir", "input/after.mir", "--forward", *flags, "--output", "run"]
    return inputs, out, seconds, " ".join(shown)


def run_offline(log, work, name):
    """`gmir offline` on one frozen capture, as `Composition.setUpClass` does."""
    inputs = fx.offline(work / (name + "-input"), dict(base=fx.saved(name)), head="1" * 40)
    out = work / (name + "-out")
    _, seconds = run(log, [BIN, "offline", inputs, "--output", out], cwd=ROOT)
    return Path(inputs), out, seconds, "gmir offline input --output run"


def package_run(inputs, out, target):
    """Copy the run directory with its raw snapshots, and the inputs, into one bundle."""
    target.mkdir(parents=True)
    shutil.copytree(out, target / "run")
    shutil.copytree(inputs, target / "input")
    return target / "run" / "evidence" / evidence_dir(out).name


def strict(path):
    """Strict replay from the packaged place. Return what was observed, never raise for a rejection."""
    started = time.monotonic()
    try:
        answer = region_replay.strict(path)
    except proof.Rejected as exc:
        return dict(result="REJECTED", message=str(exc), seconds=round(time.monotonic() - started, 1))
    manifest, = answer["manifests"]
    function = manifest.get("function")
    keep = ("status", "scope", "conclusion", "theorem", "axioms", "inputs")
    return dict(result=answer["status"], manifestStatus=manifest.get("status"),
                function=None if function is None else {k: function[k] for k in keep if k in function},
                rechecked=manifest.get("rechecked"), trusted=manifest.get("trusted"),
                seconds=round(time.monotonic() - started, 1))


# ------------------------------------------------------------------ the bundles

def claim_of(row):
    f = row.get("function") or {}
    return dict(status=row["status"], scope=row.get("scope"), conclusion=row.get("conclusion"),
                functionStatus=f.get("status"), theorem=f.get("theorem"), axioms=f.get("axioms"),
                reason=f.get("reason") or row.get("reason"), inputs=f.get("inputs"))


def expect_proved(conclusion):
    def check(claim, replay):
        return [
            ("status", claim["status"] == "PROVED"),
            ("scope", claim["scope"] == "Function"),
            ("conclusion", claim["conclusion"] == conclusion),
            ("axioms", claim["axioms"] == AXIOMS),
            ("replay", replay["result"] == "ACCEPTED"),
            ("replay.function", (replay.get("function") or {}).get("status") == "PROVED"),
            ("replay.conclusion", conclusion == DEFAULT
             or (replay.get("function") or {}).get("conclusion") == conclusion)]
    return check


def expect_refuted(claim, replay):
    return [
        ("status", claim["status"] == "REFUTED"),
        ("functionStatus", claim["functionStatus"] == "REFUTED"),
        ("theorem", (claim["theorem"] or "").startswith("¬ ")),
        ("axioms", claim["axioms"] == AXIOMS),
        ("replay", replay["result"] == "ACCEPTED"),
        ("replay.function", (replay.get("function") or {}).get("status") == "REFUTED")]


def expect_regions_only(claim, replay):
    return [
        ("status", claim["status"] == "REGIONS_PROVED"),
        ("conclusion", claim["conclusion"] == TOTAL),
        ("reason", "missing-rank" in str(claim["reason"])),
        ("replay", replay["result"] == "ACCEPTED"),
        ("replay.function", replay.get("function") is None)]


def expect_rejected(field):
    def check(claim, replay):
        return [("replay", replay["result"] == "REJECTED"),
                ("replay.message", field in replay.get("message", ""))]
    return check


def write_conclusion(bundle, doc):
    (bundle / "CONCLUSION.json").write_text(json.dumps(doc, indent=1, ensure_ascii=False) + "\n")


def build_bundles(log, work, out):
    """Run the pipeline, package each bundle, replay it, and record the result."""
    evidence = out / "evidence"
    results = {}

    def finish(name, claim, path, replay, check, extra):
        checks = check(claim, replay)
        failed = [k for k, ok in checks if not ok]
        doc = dict(bundle=name, evidence=str(path.relative_to(out / "evidence" / name)), claim=claim,
                   replay=replay, expected="; ".join(k for k, _ in checks), matches=not failed,
                   mismatches=failed, **extra)
        write_conclusion(evidence / name, doc)
        results[name] = doc
        log.write(f"[bundle {name}] matches={not failed} mismatches={failed}")

    # 1. proved-default: count-mask from the frozen capture, default conclusion.
    inputs, run_out, seconds, command = run_offline(log, work, "count-mask")
    path = package_run(inputs, run_out, evidence / "proved-default")
    claim = claim_of(function_row(run_out))
    finish("proved-default", claim, path, strict(path), expect_proved(DEFAULT), dict(
        source="tests/gmir/fixtures/24.0.0git/count-mask (fx.saved, fx.offline)", command=command,
        pipelineSeconds=round(seconds, 1),
        statement="For every gmir-entry-v2 register file, the old function allows each behavior of the new one "
                  "(GMIR.Program.RefinesOn). If the old function returns, the new one returns a related "
                  "result. If the old function diverges, the new one diverges. An entry with old "
                  "undefined behavior allows each new behavior. No claim that the old function returns."))
    default_out = run_out

    # 2. proved-total: a countdown that always stops, with --total.
    pair = [spin(new, True) for new in (False, True)]
    inputs, run_out, seconds, command = run_diff(log, work, "down", pair, ["--total"])
    path = package_run(inputs, run_out, evidence / "proved-total")
    finish("proved-total", claim_of(function_row(run_out)), path, strict(path), expect_proved(TOTAL), dict(
        source="spin(new, True) in tests/test_region_compose.py", command=command,
        pipelineSeconds=round(seconds, 1),
        statement="On every admissible entry (the DefinedOn inputs of the contract) the old function returns, "
                  "and the new function returns a related result (GMIR.Program.Total)."))

    # 3. refuted: the wrong back edge of count_mask; the kernel runs both functions on one entry.
    pair = test_regions.cases()["count_mask_bad_backedge"]
    inputs, run_out, seconds, command = run_diff(log, work, "count_mask_bad_backedge", pair, [])
    path = package_run(inputs, run_out, evidence / "refuted")
    finish("refuted", claim_of(function_row(run_out)), path, strict(path), expect_refuted, dict(
        source="count_mask_bad_backedge in tests/test_regions.py::cases()", command=command,
        pipelineSeconds=round(seconds, 1),
        statement="¬ GMIR.Program.RefinesOn old new A, from one legal gmir-entry-v2 state (the inputs field). "
                  "The kernel ran both programs on it."))

    # 4. regions-only: a loop that can run forever, with --total. No rank, so no function theorem.
    pair = [spin(new, False) for new in (False, True)]
    inputs, run_out, seconds, command = run_diff(log, work, "spin", pair, ["--total"])
    path = package_run(inputs, run_out, evidence / "regions-only")
    finish("regions-only", claim_of(function_row(run_out)), path, strict(path), expect_regions_only, dict(
        source="spin(new, False) in tests/test_region_compose.py", command=command,
        pipelineSeconds=round(seconds, 1),
        statement="Each region is proved. There is no function theorem: the total conclusion needs a "
                  "rank for the old side, and the old loop can run forever (reason missing-rank). "
                  "The bundle has no function.json."))

    # 5. forged-rejected: proved-default with a weaker loop-header relation, completely sealed again.
    target = evidence / "forged-rejected"
    target.mkdir()
    shutil.copytree(evidence / "proved-default" / "run", target / "run")
    shutil.copytree(evidence / "proved-default" / "input", target / "input")
    path = target / "run" / "evidence" / evidence_dir(default_out).name
    edit(path, "composition.json", lambda d: d["gamma"].__setitem__(1, d["gamma"][0]))
    composition = loads((path / "composition.json").read_bytes())
    edit(path, "function.json", lambda d: d.update(composition=digest(composition)))
    reseal(path)
    claim = dict(claim_of(function_row(default_out)), forged=True)
    finish("forged-rejected", claim, path, strict(path), expect_rejected("function.json"), dict(
        source="copy of proved-default", command="see README.md, section Forged bundle",
        forgery="composition.json gamma[1] := gamma[0] (the loop header keeps the entry relation); "
                "function.json composition := digest(composition.json); then reseal() computes every "
                "digest of the manifest again (tests/test_region_replay.py::reseal)",
        rejectedBy="function.json: strict replay renders the stored composition again. The trusted renderer "
                   "rejects it before Lean runs: a `same` step must keep its relation "
                   f"(check `composition same step relation`, integration/region_program.py:"
                   f"{line_of('integration/region_program.py', 'composition same step relation')[0]})",
        statement="No claim. The files claim the proved-default theorem, but strict replay must reject them."))
    return results


# ----------------------------------------------------------- static documents

RC_ENTRY = [
    # (file, namespace prefix, name, why)
    ("region-core/lean/RegionCore/Behavior.lean", "RegionCore.", "BehaviorRefines",
     "def: the function-level contract. The old side allows each behavior of the new side"),
    ("region-core/lean/RegionCore/Behavior.lean", "RegionCore.", "behaviorRefines_iff",
     "deterministic machines: the contract is the return clause and the divergence clause"),
    ("region-core/lean/RegionCore/Behavior.lean", "RegionCore.", "behaviorRefines_of_lockstep",
     "the contract from one step on each side; used by GMIR. The return clause comes from `returns_of_lockstep`"),
    ("region-core/lean/RegionCore/Behavior.lean", "RegionCore.TargetSim.", "behaviorRefines",
     "the contract for nondeterministic machines, from a simulation that the new side drives"),
    ("region-core/lean/RegionCore/Simulation.lean", "RegionCore.", "CutObligation",
     "def: the cut-point obligation (each cut pair reaches the next cut pair, or both return)"),
    ("region-core/lean/RegionCore/Simulation.lean", "RegionCore.", "returns_of_cuts",
     "cut-point simulation: returns of the old side give related returns of the new side"),
    ("region-core/lean/RegionCore/Simulation.lean", "RegionCore.", "functionRefines_of_cuts",
     "cut-point simulation at function level: the return clause only"),
    ("region-core/lean/RegionCore/Simulation.lean", "RegionCore.", "returns_of_lockstep",
     "lock-step form of the cut-point theorem: the return clause only; used by the slot machine and by "
     "`behaviorRefines_of_lockstep`"),
    ("region-core/lean/RegionCore/Simulation.lean", "RegionCore.", "returns_of_measure",
     "termination of one machine from a decreasing measure"),
    ("region-core/lean/RegionCore/Simulation.lean", "RegionCore.", "FunctionRefines.trans",
     "composition of two return clauses"),
    ("region-core/lean/RegionCore/Loop.lean", "RegionCore.LoopProof.", "cutObligation",
     "loop rule: a LoopProof gives the cut obligation"),
    ("region-core/lean/RegionCore/Loop.lean", "RegionCore.LoopProof.", "functionRefines",
     "loop rule at function level: the return clause only"),
    ("region-core/lean/RegionCore/Loop.lean", "RegionCore.", "LoopProof.functionTotal",
     "loop rule with the old-side rank: total conclusion"),
    ("region-core/lean/RegionCore/Loop.lean", "RegionCore.", "LoopTotal.returns",
     "the old side returns from an invariant and a rank"),
    ("region-core/lean/RegionCore/Alignment.lean", "RegionCore.", "cutObligation_of_arcs",
     "the cut obligation from an arc graph with progress ranks (paths of different length)"),
]
GMIR_ENTRY = [
    ("GMIR/Simulation.lean", "GMIR.", "Program.refines_of_blocks", "function theorem, default conclusion"),
    ("GMIR/Total.lean", "GMIR.", "Program.total_of_certificate", "function theorem, total conclusion"),
    ("GMIR/Refute.lean", "GMIR.", "Program.not_refines_of_refutes", "function refutation from one entry state"),
    ("GMIR/Choice.lean", "GMIR.", "ChoiceProgram.refines_of_blocks",
     "function theorem for nondeterministic values, default conclusion"),
    ("GMIR/Choice.lean", "GMIR.", "ChoiceProgram.not_refines_of_refutes",
     "function refutation: one execution of the new side against every execution of the old side"),
    ("GMIR/ChoiceRegion.lean", "GMIR.", "ChoicesSim.planned", "step rule: a changed region with choices"),
    ("GMIR/Simulation.lean", "GMIR.", "regionRule_keep", "region rule: a kept register"),
    ("GMIR/Simulation.lean", "GMIR.", "regionRule_refl", "region rule: an equal register"),
]


def entry_points():
    lines = ["# Reusable theorem entry points", "",
             "Lines refer to the worktree at the commit in `MANIFEST.json`. The `RegionCore` files are also",
             "in this directory (`RegionCore/`), with the same lines.", "",
             "## RegionCore (no GMIR import)", "",
             "| Name | File:line | First line of the statement | Use |", "|---|---|---|---|"]
    missing = []

    def table(entries):
        for path, prefix, name, why in entries:
            short = name.split(".")[-1] if prefix.endswith("LoopProof.") else name
            try:
                k, text = line_of(path, rf"^(theorem|def|structure) {re.escape(short)}\b")
            except Failed:
                missing.append(prefix + name)
                continue
            lines.append(f"| `{prefix}{name}` | `{path}:{k}` | `{text}` | {why} |")
    table(RC_ENTRY)
    lines += ["", "## GMIR instance", "", "| Name | File:line | First line of the statement | Use |", "|---|---|---|---|"]
    table(GMIR_ENTRY)
    if missing:
        lines += ["", "Not found (not listed above): " + ", ".join(f"`{m}`" for m in missing)]
    return "\n".join(lines) + "\n", missing


def adapters():
    shared = "RegionCore.returns_of_lockstep"
    contract = "RegionCore.behaviorRefines_of_lockstep"
    behavior = "region-core/lean/RegionCore/Behavior.lean"
    gmir_use = line_of("GMIR/Simulation.lean", r"refine behaviorRefines_of_lockstep")[0]
    returns = line_of(behavior, r"refine returns_of_lockstep")[0]
    diverges = line_of(behavior, r"refine diverges_of_lockstep")[0]
    slot_use = line_of("tests/RegionMutableSlots.lean", r"refine returns_of_lockstep")[0]
    machine = line_of("GMIR/Program.lean", r"^def Program.machine")[0]
    adapter = line_of("integration/region_replay.py", r"^class Adapter")[0]
    render = line_of("integration/region_program.py", r"^def render\(")[0]
    top = line_of("integration/region_program.py", r"else 'refines'\}_of_\" \+")[0]
    choice = line_of("GMIR/Choice.lean", r"^theorem ChoiceProgram\.refines_of_blocks\b")[0]
    slots = line_of("tests/RegionMutableSlots.lean", r"^abbrev slotM")[0]
    theorem = line_of("tests/RegionMutableSlots.lean", r"^theorem count_mask_slots \(")[0]
    gmir_doc = f"""# Adapter (a): GMIR programs

Pointers:
- `GMIR/Program.lean:{machine}` `Program.machine`: a GMIR program as a `RegionCore.Machine`. The state is a
  configuration of block number and register file (`Config`); the observation is `Obs`.
- `integration/region_program.py:{render}` `render`: writes the two programs and the function theorem as Lean
  source. Line {top} applies `Program.refines_of_blocks`. If a side has a nondeterministic value, both sides
  are a `ChoiceProgram`, and the line applies `ChoiceProgram.refines_of_blocks` (`GMIR/Choice.lean:{choice}`).
  If an operation has a result on a range of operands only, `render` applies `refinesInEach_of_blocks` of the same type.
- `integration/region_replay.py:{adapter}` `Adapter`: what strict replay needs to know about GMIR (syntax,
  capture check, semantic profile, checker and search digests).

The GMIR adapter reads two MIR functions, projects them to `FlowGraph/v1` graphs, and renders the two
programs and a block relation as Lean source. The function theorem `Program.refines_of_blocks` proves
`old.Refines new`, which is the contract `RegionCore.BehaviorRefines` on the two programs. Its proof
(`GMIR/Simulation.lean:{gmir_use}`) applies `{contract}` with the relation "same block
number and the block relation holds". That theorem proves the two clauses of the contract:
- return clause: the shared theorem `{shared}` (`{behavior}:{returns}`);
- divergence clause: `RegionCore.diverges_of_lockstep` (`{behavior}:{diverges}`).

Strict replay uses `Adapter` to render the programs again from the stored graphs and to make Lean check
the theorem again.
"""
    slot_doc = f"""# Adapter (b): a two-slot machine without PHI nodes

Pointers:
- `tests/RegionMutableSlots.lean:{slots}` `slotM a b`: a machine with a program counter and a memory of
  mutable 32-bit slots (`MState`). It has no registers and no PHI nodes. The slots `a` and `b` are parameters.
- `tests/RegionMutableSlots.lean:{theorem}` `count_mask_slots`: for any two distinct slots and each
  defined input, if the old GMIR `count_mask` program returns, `slotM a b` returns a related result. This is
  the return clause (`FunctionRefines`). It is not the complete contract: it says nothing about divergence.

This is the comparison of plan section 3.6 (B01, second representation). The state representation is
different from GMIR: no register file, no block arguments, and one GMIR block is matched by one or two
machine steps. The proof `slot_lockstep` (`tests/RegionMutableSlots.lean:{slot_use}`) applies
`{shared}` directly. The GMIR adapter uses the same theorem for its return clause.
Only the relation and the per-step lemmas are specific to this machine. The result is a test of the
interface. It is not a machine-code correctness claim. Other abstract machines on the same core:
`tests/RegionLoop.lean` (the loop rule `LoopProof`), `tests/RegionRelation.lean` (relations over slot readers).
"""
    pointers = ["GMIR/Program.lean", "GMIR/Simulation.lean", "GMIR/Choice.lean", "integration/region_program.py",
                "integration/region_replay.py", "tests/RegionMutableSlots.lean",
                "region-core/lean/RegionCore/Simulation.lean", behavior]
    return gmir_doc, slot_doc, shared, pointers


def benchmarks():
    """B01 to B08 (plan 01, section 6.5) against the records that cover them."""
    ms = "tests/RegionMutableSlots.lean"
    rc = "tests/RegionComposition.lean"
    tc = "region-core/tests/test_conformance.py"
    values = ref(tc, r"def test_values")
    rows_ = [
        ("B01", "count_mask: PHI form and two-slot form (plan 01, 6.4 and the second representation)",
         f"{ref(ms, r'^/-! ## The two-slot machine')} `count_mask_slots` ({ref(ms, r'^theorem count_mask_slots [(]')}); "
         f"`tests/RegionLoop.lean` a ({ref('tests/RegionLoop.lean', r'^/-! ## a[.]')})",
         f"{values}; `test_loops_of_both_forms` {ref(tc, r'def test_loops_of_both_forms')}; "
         f"`test_last_write` {ref(tc, r'def test_last_write')}; evidence bundle `proved-default`"),
        ("B02", "diamond: explicit PHI against two branches that write one slot",
         f"Partial: GMIR diamond with PHI on both sides, swapped PHI sources refuted, {ref(rc, r'^/-! ## B[.]')}, "
         f"{ref(rc, r'^theorem swap_refuted')}. No Lean record for the slot form.",
         f"{values} (`forms`, `swapped`, `swapped_slots`)"),
        ("B03", "parallel swap on the back edge",
         f"{ref(ms, r'^/-! ## B03')} (`swap_refines`, `swap_wrong_rejected`)",
         f"{values} (`sequential` gives (2, 2))"),
        ("B04", "same slot read then written; entry and exit share a name",
         f"Wrong variants only: decrement before the mask {ref(ms, r'^/-! ### Negative: decrement')}, "
         f"same slot at entry and exit {ref(ms, r'^theorem same_slot_rejected')}",
         f"{values} (`late_mask`); `test_loops_of_both_forms` {ref(tc, r'def test_loops_of_both_forms')}"),
        ("B05", "write the low 16 bits, read 32 bits",
         f"{ref(ms, r'^/-! ## B05/B06')} (`keep_unwritten`, `partial_refines`, `partial_wrong_rejected`)",
         f"{values} (`lost_high`); `test_demand` {ref(tc, r'def test_demand')}"),
        ("B06", "conditional write, then a wider read",
         f"Bit-field form only: {ref(ms, r'B06: a bit field')} (`field_keeps`). No Lean record for the "
         "per-lane guard and restore order.",
         f"{values} (`early_restore`); `test_demand` {ref(tc, r'def test_demand')}"),
        ("B07", "multi-entry cycle, unknown target, missing effect",
         "no record",
         f"Phase 1 graph analysis only: `test_open_effects` {ref(tc, r'def test_open_effects')} (the gap "
         "makes coverage partial). No Lean record and no Phase 2 function-level record."),
        ("B08", "extra block on the back edge; paths of different length",
         f"{ref(ms, r'^/-! ## B08')} (`cuts`, `extra_refines`). Positive only: no wrong variant in Lean.",
         f"`test_different_block_counts` {ref(tc, r'def test_different_block_counts')}; {values}"),
    ]
    out = ["# B01–B08 records", "",
           "Definitions: plan 01 (`01-gmir-region-extraction.md`), section 6.5. Fixtures:",
           "`region-core/conformance/B0*/`. Lines refer to the worktree at the commit in `MANIFEST.json`.",
           "\"Lean\" is a kernel-checked theorem on abstract machines. \"Pipeline\" is a Python test.", "",
           "| Case | Shape | Lean record | Pipeline record |", "|---|---|---|---|"]
    out += [f"| {a} | {b} | {c} | {d} |" for a, b, c, d in rows_]
    return "\n".join(out) + "\n"


README = """# Phase 2 hand-over package (plan 02, rows S08 and S15)

Made by `region-core/scripts/handover.py` at commit `{commit}`. `MANIFEST.json` lists the versions and a
sha256 for every file in this directory.

## Contents

- `MANIFEST.json`: commit, `lean-toolchain`, `lake-manifest.json` packages, schema names and revisions,
  checker file digests, search digest, checker digest, sha256 of every packaged file.
- `schema/`: the contract schemas (`region-core/schema/*.json`).
- `lean/RegionCore.lean`, `lean/RegionCore/`: the `RegionCore` library sources. In the repository it is the
  `lean_lib` `RegionCore` with `srcDir = "region-core/lean"`. It does not import `GMIR`.
- `lean/ENTRY_POINTS.md`: the reusable theorems, with file and line.
- `adapters/`: two execution adapters. Both get the return clause from one `RegionCore` theorem (`{shared}`).
- `evidence/<bundle>/`: five bundles. Each has `run/` (the output directory of the run, with `snapshots/`,
  `report.json`, `run.json` and `evidence/<id>/`), `input/` (the inputs of the run) and `CONCLUSION.json`.
- `B01-B08.md`: the benchmark cases and the records that cover them.

Other modules that Phase 3 takes from the repository (pointers, not copied):
- alignment: `region-core/python/region_core/alignment/`
- discovery: `region-core/python/region_core/discovery/`
- GMIR adapter: `integration/region_replay.py`, `integration/region_program.py`, `GMIR/`

## Bundles

| Bundle | Pipeline result | Strict replay | Matches the expectation |
|---|---|---|---|
{bundle_rows}

## Replay

Run from the worktree at the commit in `MANIFEST.json`, after `lake build`:

```
. ~/gmir/bin/env.sh; unset PYTHONPATH PYTHONHOME
P={out}
{replay_commands}
```

The command prints the replay result as JSON. For `forged-rejected` it must fail with a message that names
`function.json`. In Python: `region_replay.strict(path)` returns the result or raises `proof.Rejected`.

### Forged bundle

`forged-rejected` is `proved-default` with one change: `composition.json` `gamma[1] := gamma[0]` (the loop
header keeps only the entry relation). `function.json` gets the new composition digest, and `reseal`
(`tests/test_region_replay.py`) computes every digest of the manifest again. The hash chain is complete,
so no digest check catches it. Strict replay renders the composition again, and the trusted renderer
(`integration/region_program.py`) rejects it before Lean runs. `CONCLUSION.json` records the message.

## Trust boundary

- A function row is `PROVED` only if the Lean kernel checked `GMIR.Program.RefinesOn old new A` or
  `GMIR.Program.Total old new (DefinedOn inputs)`. The theorem depends on `propext`, `Classical.choice` and
  `Quot.sound` only. `A` requires defined physical inputs under `gmir-entry-v2`. The `RegionCore.BehaviorRefines` conclusion
  label is `behavioral_refinement`.
- A function row is `REFUTED` at function level only if the kernel checked `¬ GMIR.Program.RefinesOn old new A`
  from one concrete entry state. A step limit refutes nothing: divergence needs a cycle that the kernel checks.
- Trusted Python: the MIR reader, the capture, the graph projection, `integration/region_program.py` (it
  renders the two programs and the theorem statement), and strict replay. Lean prints both programs again
  and replay compares them with the graphs.
- Not trusted: alignment, relation discovery, the composer (`region_compose.py`), the rank proposal
  (`region_rank.py`), `relfind.py`. A wrong proposal fails in Lean.
- `--compiled` uses `native_decide`. Its rows never become `PROVED`.
- The slot machine of `adapters/slot-machine.md` is a test of the interface, not machine-code evidence.

## Limits

- Replay needs the repository at the commit in `MANIFEST.json`. The checker digest binds the evidence to the
  checker sources. Another commit with other checker files rejects the bundles.
- The package does not build Lean. It was made with the binary `.lake/build/bin/gmir` as it was.
- The `gmir` executable imports `AMDGCN` (`Main.lean:{amdgcn}`). The `GMIR` and `RegionCore` libraries do not.
  This script does not check that the main flow builds without the hardware libraries (S15, last part).
- `lake-manifest.json` has no packages, so there are no package revisions to list.
- B07 has no Lean record. See `B01-B08.md` for partial records.
"""


def write_static(out, commit, missing_box):
    (out / "schema").mkdir()
    for p in sorted((ROOT / "region-core/schema").glob("*.json")):
        shutil.copy2(p, out / "schema" / p.name)
    lean = out / "lean"
    lean.mkdir()
    shutil.copy2(ROOT / "region-core/lean/RegionCore.lean", lean / "RegionCore.lean")
    shutil.copytree(ROOT / "region-core/lean/RegionCore", lean / "RegionCore",
                    ignore=shutil.ignore_patterns("*.olean", "*.ilean", "__pycache__"))
    text, missing = entry_points()
    missing_box.extend(missing)
    (lean / "ENTRY_POINTS.md").write_text(text)
    gmir_doc, slot_doc, shared, pointers = adapters()
    (out / "adapters").mkdir()
    (out / "adapters/gmir.md").write_text(gmir_doc)
    (out / "adapters/slot-machine.md").write_text(slot_doc)
    (out / "B01-B08.md").write_text(benchmarks())
    return shared, pointers


def manifest(out, commit, pointers, results, seconds):
    import dependencies
    lake = json.loads((ROOT / "lake-manifest.json").read_text())
    schemas = []
    for p in sorted((ROOT / "region-core/schema").glob("*.json")):
        doc = json.loads(p.read_text())
        schemas.append(dict(file=p.name, schema=doc.get("schema"), revision=doc.get("revision")))
    files = {str(p.relative_to(out)): sha256(p) for p in sorted(out.rglob("*"))
             if p.is_file() and p.name != "MANIFEST.json"}
    doc = dict(
        commit=commit, leanToolchain=(ROOT / "lean-toolchain").read_text().strip(),
        lakePackages=[dict(name=x.get("name"), rev=x.get("rev"), url=x.get("url")) for x in lake["packages"]],
        schemas=schemas, checkerFiles=dependencies.checker_files(), searchDigest=dependencies.search_digest(),
        checkerDigest=proof.checker_digest(), binary=dict(path=".lake/build/bin/gmir", sha256=sha256(BIN)),
        script=dict(path="region-core/scripts/handover.py", sha256=sha256(__file__)),
        pointers={p: sha256(ROOT / p) for p in pointers},
        bundles={k: dict(matches=v["matches"], replay=v["replay"]["result"]) for k, v in results.items()},
        seconds=round(seconds, 1), files=files)
    (out / "MANIFEST.json").write_text(json.dumps(doc, indent=1, ensure_ascii=False) + "\n")
    return doc


def readme(out, commit, shared, results):
    table = []
    commands = []
    for name, r in results.items():
        c, rp = r["claim"], r["replay"]
        claim = f"{c['status']}" + (f", {c['conclusion']}" if c.get("conclusion") else "") \
            + (f", reason {c['reason']}" if c.get("reason") else "")
        if name == "forged-rejected":
            claim = "files claim PROVED (forged)"
        seen = rp["result"] + (f", function {rp['function']['status']}" if rp.get("function") else "") \
            + (f": `{rp['message'][-160:]}`" if rp.get("message") else "")
        table.append(f"| `{name}` | {claim} | {seen} | {'yes' if r['matches'] else 'NO'} |")
        commands.append(f".lake/build/bin/gmir replay --strict --evidence \"$P/evidence/{name}/{r['evidence']}\"")
    amdgcn = line_of("Main.lean", r"^import AMDGCN")[0]
    (out / "README.md").write_text(README.format(
        commit=commit, shared=shared, bundle_rows="\n".join(table), out=out,
        replay_commands="\n".join(commands), amdgcn=amdgcn))


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--output", type=Path, required=True, help="new directory for the package")
    parser.add_argument("--log", type=Path, help="log file (default ~/gmir/p2-logs/handover-<time>.log)")
    args = parser.parse_args()
    # The package is acceptance evidence, so each library check is a real one.
    library_cache.disable()
    out = args.output.expanduser().resolve()
    if out.exists():
        parser.error(f"{out} exists; give a new directory")
    log = Log(args.log or Path.home() / "gmir/p2-logs" / time.strftime("handover-%Y%m%d-%H%M%S.log"))
    print("log:", log.path, file=sys.stderr)
    if not Path(BIN).is_file():
        print(f"error: {BIN} is missing; build it first", file=sys.stderr)
        return 2
    started = time.monotonic()
    out.mkdir(parents=True)
    work = Path(tempfile.mkdtemp(prefix="handover-work-", dir=out.parent))
    try:
        commit = git_head()
        missing = []
        shared, pointers = write_static(out, commit, missing)
        results = build_bundles(log, work, out)
        readme(out, commit, shared, results)
        doc = manifest(out, commit, pointers, results, time.monotonic() - started)
    except Failed as exc:
        log.write("FAILED: " + str(exc))
        print("error:", exc, file=sys.stderr)
        print(f"the package in {out} is incomplete; the run outputs stay in {work}", file=sys.stderr)
        return 2
    except Exception:
        log.write(traceback.format_exc())
        print(f"the run outputs stay in {work}", file=sys.stderr)
        raise
    shutil.rmtree(work)
    summary = dict(output=str(out), commit=commit, files=len(doc["files"]), seconds=doc["seconds"],
                   missingEntryPoints=missing,
                   bundles={k: dict(status=v["claim"]["status"], replay=v["replay"]["result"],
                                    matches=v["matches"], mismatches=v["mismatches"]) for k, v in results.items()})
    log.write(json.dumps(summary, indent=1, ensure_ascii=False))
    print(json.dumps(summary, indent=1, ensure_ascii=False))
    return 0 if all(v["matches"] for v in results.values()) else 1


if __name__ == "__main__":
    sys.exit(main())
