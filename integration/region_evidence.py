"""Materialize a completed case. Strict replay independently checks the resulting directory."""
from itertools import chain

import proof
from dependencies import search_digest
from region_core import evidence, schema
from region_core.canon import canonical, digest, sha256


def copy_certificates(files, directory, batch):
    """Copy each statement and certificate once, including certificates named only by a plan."""
    certificates, copied = set(), set()

    def copy(name):
        if name and name not in copied:
            (directory / name).write_bytes((batch / name).read_bytes())
            copied.add(name)

    composition = files.get("composition.json", {})
    for name in evidence.planned(composition or files.get("memory.json")):
        copy(evidence.statement_name(name))
        data = (batch / name).read_bytes()
        (directory / name).write_bytes(data)
        copied.add(name)
        certificates.add(sha256(data))
    instances = files.get("instances.json", {}).get("instances", [])
    for row in chain(instances, composition.get("contexts", [])):
        copy(row["rewrite"])
        copy(row["certificate"])
        if row["certificateSha256"]:
            certificates.add(row["certificateSha256"])
    return certificates


def write(case, directory, batch, transport):
    directory.mkdir(parents=True)
    certificates = copy_certificates(case.files, directory, batch)
    bound = {k: v for k, v in case.files.items() if k != "seeds.json"}
    complete = "proof-plan.json" in bound
    if not complete and not (case.selected and case.function):
        # A case outside the model has no region evidence to bind.
        bound = {k: v for k, v in bound.items() if k == "capture.json" or k.startswith(("profile.", "graph."))}
    regions = case.files["regions.json"]["regions"] if complete else []
    record = evidence.manifest(
        bound, regions, certificates, search_deps=search_digest(), checker_deps=proof.checker_digest(),
        used_budget=case.budget, identity=case.identity,
        trust=dict(transport=transport, binding="lean-checked" if {"function.json", "refutation.json"} & set(bound) else "python-checked",
                   capture=case.capture["trust"]["capture"]))
    for name, doc in {**bound, **{k: v for k, v in case.files.items() if k == "seeds.json"}}.items():
        evidence.write(directory, name, doc)
    evidence.write(directory, "manifest.json", record)
    with (directory / "attempts.jsonl").open("wb") as out:
        for row in case.attempts:
            out.write(canonical(schema.check(row, "AttemptLog/v2")) + b"\n")
    return digest(record)
