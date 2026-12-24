"""Check every pinned predicate mapping against its Lean obligation."""
from pathlib import Path
import subprocess
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from catalog import TOOL, ordinary, pinned
from coverage_report import impossible_guard
from worker import canonical, checked_registry, issue, replay


def predicate(atoms, widths, result):
    """Express consumer facts directly on a symbolic Env, independently of catalog.predicate."""
    def facts(i):
        return f"(e.facts {widths[i]} {i})"

    def mask(term):
        kind, i = term
        return facts(i) + {"Z": ".zero", "O": ".one"}[kind]

    def atom(a):
        match a:
            case ["def", i]:
                return f"e.read {widths[i]} {i} != .poison"
            case ["one", i]:
                return f"{facts(i)}.one == 1 && {facts(i)}.zero == ~~~(1 : BitVec {widths[i]})"
            case ["all", term]:
                return f"{mask(term)} == BitVec.allOnes {widths[term[1]]}"
            case ["all2", t, u]:
                return f"{mask(t)} ||| {mask(u)} == BitVec.allOnes {widths[t[1]]}"
            case ["msb", term]:
                return f"{mask(term)}.msb"
            case ["hiones", term, j]:
                return f"top {mask(term)} ({widths[term[1]]} - {widths[j]})"
            case ["lowones", term, "r"]:
                return f"bottom {mask(term)} {result}"
            case ["ltw", i, j]:
                return f"decide ({facts(i)}.max < {widths[j]})"
            case ["ugew", i, j]:
                n = result if j == "r" else widths[j]
                return f"decide ({n} ≤ {facts(i)}.min)"
            case ["ult" | "ule" as op, i, j]:
                rel = "<" if op == "ult" else "≤"
                return f"decide ({facts(i)}.max {rel} {facts(j)}.min)"
            case ["abits", i, j]:
                return f"top {facts(i)}.zero ({widths[i]} - {facts(j)}.min)"
            case ["lead" | "trail" | "trailc" | "leadc" as op, term, j]:
                fn = "top" if op.startswith("lead") else "bottom"
                n = f"({widths[term[1]]} - {facts(j)}.min)" if op.endswith("c") else f"{facts(j)}.max"
                return f"{fn} {mask(term)} {n}"
            case ["fitsfp", 0, signed, 32]:
                return f"Binary32.fits {str(signed).lower()} {facts(0)}"
            case _:
                raise ValueError(a)

    match atoms:
        case [["hiones", ["Z", 1], 0], ["lowones", ["O", 1], 0]]:
            # Consistent masks with every bit specified uniquely determine both fields.
            low = f"((BitVec.allOnes {widths[0]}).setWidth {widths[1]})"
            return f"{facts(1)}.one == {low} && {facts(1)}.zero == ~~~{low}"
        case [["fpclass", 0, 472], ["fpintegral", 0]]:
            # This consumer clause requires the concrete binary32 interpretation.
            return "Binary32.integral (e.read 32 0)"
    return " && ".join(f"({atom(a)})" for a in atoms) or "true"


def obligation(dag, atoms, result):
    expected = predicate(atoms, dag["inputs"], result)
    return f"""
example (e : Env) : (gmir% r#"{canonical(dag).decode()}"#).guard.holds e = ({expected}) := by
  first | rfl | simp [Guard.holds, BitVec.or_comm, Bool.and_comm]
"""


class GuardBridge(unittest.TestCase):
    def test_mapped_clauses(self):
        from fact_implication import check, queries
        properties = ["import GMIR.Quote", "open GMIR"]
        queries_by_width, _, keys = queries()
        feasibility = check(queries_by_width)
        registry = checked_registry()
        jobs = []
        for rule in pinned(TOOL / "rules.json")["rules"]:
            for i, clause in enumerate(rule["disjuncts"] + rule["unselected_disjuncts"]):
                for mapping in clause["width_maps"]:
                    key = keys[len(jobs)]
                    self.assertEqual((key["rule"], key["clause"], key["mapping"]), (rule["id"], i, mapping))
                    dag = ordinary(rule, dict(mapping), clause=clause)
                    self.assertIn(canonical(dag), registry)
                    result = dict(mapping)[rule["source_json"]["w"]]
                    properties.append(obligation(dag, clause["pred_json"], result))
                    self.assertEqual(feasibility[len(jobs)]["status"],
                                     "vacuous" if impossible_guard(dag) else "proved")
                    jobs.append(dict(dag=dag))
        self.assertEqual(len(jobs), 595)
        subprocess.run(["lake", "env", "lean", "--stdin"], text=True, check=True,
                       input="\n".join(properties))
        for i in range(0, len(jobs), 16):
            batch = jobs[i:i+16]
            for job, cert in zip(batch, replay(batch, issue(batch)), strict=True):
                self.assertEqual(cert["status"], "proved")
                self.assertEqual(cert["lemma"], registry[canonical(job["dag"])])
