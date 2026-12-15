"""Join fresh pre-pass analysis, independent MIR checks and replayed pilot proofs."""
from copy import deepcopy
import json
import re
import subprocess

from applications import (CASES, JOINT, LLC, ORD, OUT, ROOT, SHARED, SHARING_PROOF,
                          TEST, XOR, digest, pilot, rejected, require)
from catalog import JOINT as JOINT_ID, XOR as XOR_ID, carry, obligations
from replay import run
from pilot import check_build
from worker import canonical, digest as evidence_digest, load, unique

PILOT_PROOF = ROOT / "integration/Pilot.lean"


def proof_hashes():
    return {path.name: digest(path) for path in (PILOT_PROOF, SHARING_PROOF)}


def facts(source, joint, binary=LLC):
    path = OUT / (source.stem + ".facts.jsonl")
    path.unlink(missing_ok=True)
    triple = "amdgpu11.00" if joint else "amdgcn"
    mode, key = ("regions", "region") if joint else ("corpus", "corpus")
    prefix = "amdgpu-prelegalizer-combiner," if source == ORD else ""
    cmd = [binary, "-verify-machineinstrs", "-mtriple=" + triple + "-amd-amdhsa",
           "-mcpu=gfx1100", "-run-pass=" + prefix + "gisel-synth-" + mode, source,
           "-gisel-synth-" + key + "-out=" + str(path), "-o", "/dev/null"]
    subprocess.run(cmd, check=True, timeout=30)
    rows = [json.loads(line, object_pairs_hook=unique) for line in path.read_bytes().splitlines()]
    if not joint:
        rows = [r for r in rows if r["interior"] == 1 and r["expr"]["op"] == "G_XOR"]
    return rows


def check_xor(row, w, reverse):
    expr = row["expr"]
    a, z = row["inputs"][::(-1 if reverse else 1)]
    last = 10 if w < 32 else 7
    retained = "%3" if row["fn"] == "xor_known_zero_s16" else ("%1" if w < 32 else "%0")
    shared = row["fn"] in ("xor_shared", "xor_shared_rev")
    if row["fn"] in ("xor_frozen", "xor_frozen_rev"):
        require(a["def"] == "G_FREEZE" and a["noundef"] is True, "missing stable XOR input")
        last, retained, shared = 8, "%1", True
    else:
        require(a["def"] == ("G_TRUNC" if w < 32 else "COPY"), "wrong retained input")
    ty = "i32" if shared else f"s{w}"
    require((not shared or w == 32)
            and canonical([row["bb"],expr["bb"],row["interior"],expr["uses"]])
                == canonical([0,0,1,2 if shared else 1])
            and row["root"] == expr["reg"] == f"%{last}"
            and expr["op"] == "G_XOR" and expr["flags"] == []
            and canonical(expr["args"]) == canonical([{"in":0},{"in":1}])
            and all(x["type"] == ty and x["w"] == w for x in (expr,a,z))
            and a["reg"] == retained and z["reg"] == f"%{last-1}"
            and z["def"] == "G_AND" and int(z["zero"],16) == (1 << w)-1
            and int(z["one"],16) == 0, "wrong XOR binding or missing known bits")


def check_joint(row, fn):
    # The joint matcher uses isStableValue. The less precise ordinary
    # isGuaranteedNotToBeUndefOrPoison fact can be false on this very input.
    i = int(fn == "commuted")
    x, c = row["inputs"][i], row["inputs"][1-i]
    m, s = row["instrs"]
    md, = m["defs"]
    sd, = s["defs"]
    require(row["kind"] == "region" and row["fn"] == fn and row["args_noundef"] is True
            and canonical([row["bb"],row["chunk"],x["pos"],c["pos"],m["pos"],s["pos"]])
                == b"[0,0,2,3,4,5]"
            and x["defined"] is True and x["reg"] == "%2" and x["def"] == "G_MERGE_VALUES"
            and c["reg"] == "%3" and c["def"] == "G_CONSTANT" and int(c["const"],16) == 15
            and all(v["type"] == "i64" and v["w"] == 64 for v in (x,c,md,sd))
            and canonical([v["uses"] for v in (x,c,md,sd)]) == b"[2,1,2,1]"
            and md["reg"] == "%4" and sd["reg"] == "%5"
            and m["op"] == "G_AND" and canonical(m["args"]) == canonical([{"in":0},{"in":1}]) and m["flags"] == []
            and s["op"] == "G_SUB" and canonical(s["args"]) == canonical([{"in":i},{"node":0,"res":0}])
            and s["flags"] == (["nsw"] if fn == "flag" else []), "joint guard or frame")


def check_frame(text, fn, triple):
    module, *functions = re.split(r"^---$", text, flags=re.M)
    require(re.findall(r'^ +target triple = "(.*)"$', module, re.M) == [triple + "-amd-amdhsa"], "target")
    matches = [doc for doc in functions if re.search(r"^name: +" + re.escape(fn) + "$", doc, re.M)]
    require(len(matches) == 1, "missing or duplicate function")
    header, body, _ = matches[0].partition("\nbody:")
    require(body and re.findall(r"^name: +(.*)$", header, re.M) == [fn] and
            all(re.findall("^" + key + ": +(.*)$", header, re.M) == [val]
                for key,val in [("isSSA","true"),("legalized","false"),
                                ("tracksRegLiveness","true"),("selected","false")]), "stage or SSA")


def check_instances(check=False):
    path = OUT / "instances.json"
    if not check:
        path.unlink(missing_ok=True)
    theorems = proof_hashes()
    subprocess.run(["lake", "env", "lean", PILOT_PROOF], check=True, cwd=ROOT, timeout=90)
    certs = run(ROOT / ".build/certificates.json", False)
    build = check_build(certs)
    sharing = pilot(check)
    proofs = {(name, m[0][1], role): c for (name,m,role,d), c in
              zip(obligations(), certs[:-4], strict=True) if name in (JOINT_ID,XOR_ID)}
    require(certs[-4]["dag"] == carry(), "carry proof")
    records = []

    def record(fn, tag, triple, cert, analysis, lemmas, **details):
        before, after = [load(OUT / (t + ".json")) for t in (tag+"-pre",tag)]
        for t, r in [(tag+"-pre",before), (tag,after)]:
            path = OUT / (t + ".mir")
            require(r["binary"] == digest(LLC) and r["source"] == digest(source)
                    and r["result"] == digest(path), "stale capture")
            check_frame(path.read_text(), fn, triple)
        records.append(dict(function=fn, before=before, after=after, analysis=analysis,
                            certificate=cert, additionalLemmas=lemmas, **details))

    source = ORD
    fn = "xor_known_zero_s16"
    row, = [r for r in facts(source, False) if r["fn"] == fn]
    check_xor(row, 16, False)
    record(fn, "original", "amdgcn", proofs[XOR_ID,16,"dnf"], row,
           ["GMIR.Pilot.narrow"])
    source = XOR
    rows = facts(source, False)
    for w in (8,16,32,64):
        for rev in (False,True):
            fn = f"xor_{w}_" + ("rev" if rev else "fwd")
            row, = [r for r in rows if r["fn"] == fn]
            check_xor(row, w, rev)
            if w == 8 and not rev:
                for field, val in [("zero","0xFE"), ("reg","%1"), ("type","<1 x s8>")]:
                    bad = deepcopy(row)
                    bad["inputs"][1][field] = val
                    rejected(check_xor, bad, w, rev)
            proof = proofs[XOR_ID,w,"commuted" if rev else "dnf"]
            record(fn, "xor", "amdgcn", proof, row,
                   ["GMIR.Pilot.narrow" if w < 32 else "GMIR.Pilot.wide"])
    source = SHARED
    rows = facts(source, False)
    for fn in ("xor_shared", "xor_shared_rev", "xor_frozen", "xor_frozen_rev"):
        rev = fn.endswith("_rev")
        row, = [r for r in rows if r["fn"] == fn]
        check_xor(row, 32, rev)
        rejected(check_xor, dict(row, expr=dict(row["expr"], uses=1)), 32, rev)
        frozen = fn.startswith("xor_frozen")
        if frozen:
            bad = deepcopy(row)
            bad["inputs"][int(rev)]["noundef"] = False
            rejected(check_xor, bad, 32, rev)
        proof = proofs[XOR_ID,32,"commuted" if rev else "dnf"]
        if frozen:
            record(fn, "shared", "amdgcn", proof, row,
                   ["GMIR.Pilot.frozen", "GMIR.XorSharing.check_iff"], freezeSites=sharing[fn])
        else:
            record(fn, "shared", "amdgcn", proof, row, ["GMIR.Pilot.shared"])
    for source, tag, names in [(JOINT,"joint",["and_sub"]),
                               (CASES/"joint.before.mir","extra",["commuted","flag","swapped_users"])]:
        rows = facts(source, True)
        for fn in names:
            row, = [r for r in rows if r["fn"] == fn]
            check_joint(row, fn)
            record(fn, tag, "amdgpu11.00", proofs[JOINT_ID,64,"joint"], row,
                   ["GMIR.Pilot.jointReturns"])
        if source == JOINT:
            neg, = [r for r in rows if r["fn"] == "and_sub_not_noundef"]
            rejected(check_joint, neg, "and_sub")
            require(neg["inputs"][0]["defined"] is False, "negative guard fired")
    pre = (OUT / "xor-pre.mir").read_text()
    rejected(check_frame, pre, "xor_8_fwd", "aarch64")
    rejected(check_frame, pre.replace("tracksRegLiveness: true", "tracksRegLiveness: false"),
             "xor_8_fwd", "amdgcn")
    source = TEST / "AMDGPU/egraph-combiner-uaddo.mir"
    record("add_cmp_both", "uaddo", "amdgpu9.00", certs[-4], None, ["GMIR.Pilot.carryReturns"])
    require(check_build(certs) == build, "pilot changed during capture")
    require(proof_hashes() == theorems, "changed instance theorem")
    evidence = dict(scope="pilot-only", build=build, instances=records, proofs=theorems)
    data = canonical(evidence)
    if check:
        require(path.read_bytes() == data, "changed instance evidence")
    else:
        path.write_bytes(data)
    print(len(records), "pilot instances checked")
    return evidence_digest(evidence)


if __name__ == "__main__":
    check_instances()
