"""Bind complete scalable inserts, including slide masks, policies and result slots."""
import json
import os
from pathlib import Path
import subprocess
import sys

examples = Path(__file__).resolve().parents[2] / "examples"
mask = (examples / "mask-insert.mir").read_text()
slide = (examples / "slide-insert.mir").read_text()
zero = slide.split("%vl:")[0].replace(", %i:_(i32)", "").replace(
    "%x, %i", "%x, i32 0") + "ret %tmp\n"
active = slide.replace("G_SPLAT_VECTOR i1 1", "G_VMSET_VL i32 2", 1).replace(
    "G_SPLAT_VECTOR i1 1", "G_VMSET_VL %vl").replace(
    "%a:_", "%tail:_(<vscale x 4 x i32>) = G_IMPLICIT_DEF\n%a:_").replace(
    "%words, %words", "%tail, %words").replace("%a, %a", "%tail, %a").replace(
    "%mask, %vl", "%mask, %vl, i32 2")
source = mask.split("=>")[0].replace("i32", "i64")
identity = source + "=>\n" + source.split("\n", 1)[1]


def run(*args, code=0):
    p = subprocess.run([".lake/build/bin/gmir", *args], text=True, capture_output=True,
                       env=dict(os.environ, GMIR_MIR_ENGINE="native"))
    assert p.returncode == code, (args, p.stdout, p.stderr)
    if code == 2:
        assert "REPLAY_REJECTED" in p.stderr
        return
    return json.loads(p.stdout)


def check():
    path = Path("rvv-input.mir")
    # Both slides read the undefined tail, and LLVM can give each use another value.
    path.write_text(active)
    result = run("check", path, code=3)
    assert result["status"] == "UNSUPPORTED" and "%tail depends on a register without a value" in result["reason"], result
    for text in (mask, slide, identity, zero, mask.replace("i32", "i64")):
        path.write_text(text)
        result = run("check", path)
        assert result["dag"]["model"] == "scalableInsert"
        assert ("laneCountLessThan" in result["layout"]) == (text == slide)
    for text, old, new in (
        (mask, "i8 1", "i8 2"), (mask, "intpred(ne)", "intpred(eq)"),
        (mask, "%elt, %i", "%elt, i32 0"),
        (slide, "%lo, %m", "%hi, %m"), (slide, "i32 2", "i32 1"),
        (slide, "%vl:_(i32) = G_ADD", "%vl:_(i32) = nuw G_ADD"),
        (slide, "%tmp, %i", "%tmp, i32 0"), (slide, "G_SPLAT_VECTOR i1 1", "G_SPLAT_VECTOR i1 0"),
        (active, "%vl, i32 2", "%vl, 1"), (active, "G_VMSET_VL %vl", "G_VMSET_VL %i"),
        (zero, "%a, %a", "%words, %a"),
    ):
        assert old in text
        path.write_text(text.replace(old, new, 1))
        assert run("check", path, code=3)["status"] == "UNSUPPORTED", text


if sys.argv[1] == "check":
    check()
    sys.exit()

if sys.argv[1] == "prove":
    check()
for name, text, theorem in (("mask", mask, "insertMask"), ("slide", slide, "slideRV32"),
                            ("zero", zero, "slideZero"), ("self", identity, "insertSelf")):
    path = Path(f"rvv-{name}.mir")
    cert = path.with_suffix(".cert")
    if sys.argv[1] == "prove":
        path.write_text(text)
        result = run("prove", path, "--strict-ci", "--certificate", cert)
        assert "Legalizer." + theorem in json.loads(cert.read_bytes())["claim"]
    else:
        result = run("replay", "--strict", "--rewrite", path, cert)
    assert result["status"] == "PROVED" and result["scope"] == "Rewrite"
    assert result["direction"] == "new_refines_old" and result["replay"] == "ACCEPTED"
    if name == "slide":
        assert result["layout"]["laneCountLessThan"] == "2^32"
        if sys.argv[1] == "replay":
            bad = json.loads(cert.read_bytes())
            del bad["binding"]["layout"]["laneCountLessThan"]
            Path("rvv-bad.cert").write_text(json.dumps(bad, sort_keys=True, separators=(",", ":")) + "\n")
            run("replay", "--strict", "rvv-bad.cert", code=2)
