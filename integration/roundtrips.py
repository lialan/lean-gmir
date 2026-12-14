"""Replay guarded binary32 conversions on the consumer's extracted training MIR."""
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from applications import BASELINE, digest
from catalog import Graph, TOOL
from coverage_report import OUT, inventory
from replay import sample
from worker import call, canonical, checked_registry, issue, replay, require, unique

sys.path.insert(0, str(TOOL))
from eval_fp_conversions import fixture


def request(row):
    prefix, signed, floating = row["fn"].split("_")
    require(prefix == "train" and signed in ("0","1") and floating in ("0","1"), "unknown fixture")
    to_fp, from_fp = ("G_SITOFP","G_FPTOSI") if signed == "1" else ("G_UITOFP","G_FPTOUI")
    x, = row["inputs"]
    outer = row["expr"]
    inner, = outer["args"]
    fp = floating == "1"
    src, mid = ("f32","i32") if fp else ("i32","f32")
    require([x["reg"],inner["reg"],outer["reg"]] == (["%3","%4","%5"] if fp else ["%2","%3","%4"])
            and row["root"] == outer["reg"] and row["bb"] == inner["bb"] == outer["bb"] == 0 and
            x["type"] == outer["type"] == src and inner["type"] == mid and
            all(n["w"] == 32 for n in (outer,inner,x)) and
            inner["args"] == [{"in":0}] and inner["uses"] == 1 and
            outer["flags"] == inner["flags"] == [] and
            (inner["op"],outer["op"]) == ((from_fp,to_fp) if fp else (to_fp,from_fp)),
            "wrong conversion window")
    if fp:
        facts = x["fp_facts"]
        require(x["def"] == to_fp and facts["integral"] is True and
                facts["classes"] == 320 and facts["lower"] == "0x0" and
                facts["upper"] == "0x477FFF00", "missing integral input")
        guard = ["integral32"]
        good, bad = sample(32,0x477fff00), sample(32,0x80000000)  # -0 becomes +0.
    else:
        require(x["def"] == "G_AND" and int(x["zero"],16) == 0xffff0000 and
                int(x["one"],16) == 0, "missing precision bound")
        guard = ["fits32",signed == "1"]
        good, bad = sample(32,65535,0xffff0000), sample(32,2**24+1)
    a = ["in",0,32]
    expr = outer["op"],32,[(inner["op"],32,[a])]
    dag = Graph().dag([32],guard,[(expr,a)])
    return [dict(dag=dag,samples=[[good],[bad]]),dict(dag=dict(dag,guard=["true"]),samples=[[bad]])]


def collect(registry):
    with TemporaryDirectory(dir=OUT) as tmp:
        source, corpus = Path(tmp)/"train.mir", Path(tmp)/"corpus.jsonl"
        source.write_text(fixture(65535,"train"))
        subprocess.run([BASELINE,"-verify-machineinstrs","-mtriple=amdgcn-amd-amdhsa",
                        "-mcpu=gfx1100","-run-pass=gisel-synth-corpus","-gisel-synth-corpus-max-depth=2",
                        "-gisel-synth-corpus-out="+str(corpus),source,"-o","/dev/null"],check=True,timeout=30)
        rows = [json.loads(line,object_pairs_hook=unique) for line in corpus.read_bytes().splitlines()]
        windows = [r for r in rows if r["interior"] == 2 and
                   r["root"] == ("%5" if r["fn"].endswith("_1") else "%4")]
        require(sorted(r["fn"] for r in windows) == [f"train_{s}_{f}" for s in range(2) for f in range(2)],
                "missing or duplicate conversions")
        training = digest(source)
    jobs = [j for row in windows for j in request(row)]
    expected = {canonical(d) for r,ds in inventory() if r["role"] == "dnf"
                for d in ds if d["guard"][0] in ("fits32","integral32")}
    require(len(expected) == 4 and expected == {canonical(j["dag"]) for j in jobs[::2]},
            "conversion catalog mismatch")
    evidence = issue(jobs)
    certs = replay(jobs,evidence)
    for job, result, proof, mutant in zip(jobs[::2],call("evalBatch",jobs[::2]),
                                         certs[::2],certs[1::2],strict=True):
        good, bad = result["rows"]
        require(good["guard"] and good["refines"] and not bad["guard"] and not bad["refines"],
                "wrong conversion guard")
        require(proof["status"] == "proved" and proof["lemma"] == registry[canonical(job["dag"])]
                and mutant["status"] == "refuted" and mutant["witness"] == job["samples"][1]
                and mutant["observed"] == dict(bad,guard=True), "wrong conversion evidence")
    return dict(training=training,windows=windows,compiler=digest(BASELINE),evidence=evidence)


if __name__ == "__main__":
    path = OUT/"roundtrips.json"
    path.unlink(missing_ok=True)
    path.write_bytes(canonical(collect(checked_registry())))
    print("4 binary32 round trips and 4 missing-guard counterexamples replayed")
