"""Inventory the historical search independently of deployment eligibility."""
from collections import Counter
import gzip
import json
from pathlib import Path
import sys

TOOL = Path(__file__).resolve().parents[1] / ".consumer/tools/gisel-rule-synth"
sys.path.insert(0, str(TOOL))
from girs import admission, joint, smt


def main():
    root = TOOL / "joint"
    backend = smt.Z3Backend(timeout_ms=10000)
    counts = Counter()
    with gzip.open(root / "measured/candidates.json.gz") as f:
        rules = json.load(f, object_pairs_hook=admission.unique)["rules"]
    for rule in rules:
        cand = admission.decode(rule)
        maps = [dict(p["width_map"]) for p in rule["proofs"]]
        plan = joint.plan_json(cand, joint.plan(cand), maps)
        imported = {"original_only": False, **rule["plan"]}
        if admission.canonical(plan) != admission.canonical(imported):
            raise ValueError(rule["id"])
        for m, pr in zip(maps, rule["proofs"], strict=True):
            status, fresh, _ = joint.prove(cand, joint.Limits(), backend, [m])
            evidence = "quarantined"
            if status == "valid" and (root / pr["smt2_file"]).is_file():
                admission.replay(pr, fresh[0]["smt2"], root)
                evidence = "replayed"
            counts[status, evidence] += 1
            print(json.dumps(dict(id=rule["id"], widths=m, status=status,
                                  evidence=evidence)), flush=True)
    print(len(rules), counts, file=sys.stderr)
    if len(rules) != 1187 or sum(counts.values()) != 2366:
        raise ValueError("incomplete historical snapshot")


if __name__ == "__main__":
    main()
