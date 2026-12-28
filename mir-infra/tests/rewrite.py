"""Exercise standalone rewrites via the public CLI in the bridge-only tree."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys

examples = Path(__file__).resolve().parents[2] / "examples"
gmir = Path(".lake/build/bin/gmir").resolve()
env = dict(os.environ, GMIR_MIR_ENGINE="native")


def run(*args, code=0):
    p = subprocess.run([gmir, *args], capture_output=True, env=env, text=True)
    assert p.returncode == code, (args, p.returncode, p.stdout, p.stderr)
    if code in (0, 3, 4, 5) or (code == 2 and p.stdout):
        return json.loads(p.stdout)
    return p.stderr


def check_inputs():
    rule = examples / "add-nuw.mir"
    args = Path("inputs.json")
    args.write_text('{"%x":"ff"}')
    result = run("eval", rule, "--inputs", args)
    assert result["outputs"] == [["00", "poison"]] and not result["refines"]
    for bad in ('{"%x":"ff","%x":"00"}', '{}', '{"%x":"00","%y":"00"}'):
        args.write_text(bad)
        assert "bindings" in run("eval", rule, "--inputs", args, code=2)
    assert run("check", examples / "knownbits.mir")["dag"]["guard"] == [
        "knownbits", 8, 0, "84", "48"]
    intrinsic = (examples / "amdgcn.mir").read_text()
    malformed = Path("bad-input.mir")
    for bad in ("gfx900", "gfx1101"):
        malformed.write_text(intrinsic.replace("gfx1100", bad))
        assert run("check", malformed, code=3)["status"] == "UNSUPPORTED"
    malformed.write_text(intrinsic.replace("ieee-preserve", "flush"))
    assert run("check", malformed, code=3)["status"] == "UNSUPPORTED"
    malformed.write_text(intrinsic.replace("mulhi.i24), %x, %y", "rcp), %x"))
    assert run("check", malformed, code=3)["reason"] == "unsupported intrinsic"
    malformed.write_text(intrinsic.replace("), %x, %y", "), %x"))
    assert run("check", malformed, code=2) == {
        "status": "INVALID_INPUT", "reason": "intrinsic signature"}
    Path("wrong-sign.mir").write_text(intrinsic.replace("mulhi.i24", "mulhi.u24"))
    for text, reason in (
        (intrinsic.split("\n", 1)[1], "missing target"),
        (intrinsic.replace("target ", "target x\ntarget "), "invalid target"),
        (rule.read_text().replace("nuw", "nuw nuw"), "duplicate"),
        (rule.read_text().replace("ret %r", "ret %x"), "dead definition"),
        (rule.read_text().replace("i8 1", "i8 256"), "literal"),
        (rule.read_text().replace("=>", ""), "expected =>"),
        (rule.read_text().replace("inputs %x:_(i8)", "inputs %x:_(i8)\npre urange(%x,4,1)"), "empty range"),
        ((examples / "nan.mir").read_text().replace("f16", "s16"), "ambiguous"),
    ):
        malformed.write_text(text)
        assert reason in run("check", malformed, code=2), text


def tamper(original, path, replacement):
    evidence = json.loads(original.read_bytes())
    obj = evidence
    for key in path[:-1]:
        obj = obj[key]
    assert obj[path[-1]] != replacement
    obj[path[-1]] = replacement
    bad = Path("bad-cert.json")
    bad.write_text(json.dumps(evidence, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n")
    assert "REPLAY_REJECTED" in run("replay", "--strict", bad, code=2)


if sys.argv[1] == "prove":
    check_inputs()
    Path("changed.mir").write_text((examples / "convert.mir").read_text().replace(
        "ret %signed, %unsigned,", "ret %signed, %signed,"))
    head, body = (examples / "nan.mir").read_text().split("\n", 1)
    old, new = body.split("\n=>\n")
    Path("reverse.mir").write_text(f"{head}{new}\n=>\n{old}\n")
    # The first mismatch can be explained by a permitted NaN payload.
    # The independent second output still refutes the rewrite.
    Path("mixed-nan.mir").write_text(
        f"{head}\npre %x KnownBits:0111110000000001\n{old.rstrip()}, %x\n=>\nret %x, i16 0\n")
    shared = "%a:_(f32) = G_FPEXT %x\nret %a, %a"
    split = "%a:_(f32) = G_FPEXT %x\n%b:_(f32) = G_FPEXT %x\nret %a, %b"
    Path("merged.mir").write_text(f"{head}\n{split}\n=>\n{shared}\n")
    Path("split.mir").write_text(f"{head}\n{shared}\n=>\n{split}\n")
    for path in (examples / "nan.mir", Path("split.mir")):
        cert = path.with_suffix(".unknown").name
        result = run("prove", path, "--strict-ci", "--certificate", cert, code=5)
        assert result["status"] == "UNKNOWN" and not Path(cert).exists(), result
        if path.stem == "split":
            assert "target NaN choices" in result["failures"][0]["response"]


def check_case(case):
    name, slot, witness = case
    source = Path(name + ".mir")
    if name not in ("changed", "reverse", "mixed-nan", "merged", "wrong-sign"):
        source = examples / source
    cert = Path(name + ".cert")
    if sys.argv[1] == "prove":
        result = run("prove", source, "--strict-ci", "--certificate", cert,
                     code=4 if witness else 0)
    else:
        result = run("replay", "--strict", "--rewrite", source, cert)
        assert result["replay"] == "ACCEPTED"
        assert "samples.find?" not in json.loads(cert.read_bytes())["claim"]
    assert result["status"] == ("REFUTED" if witness else "PROVED"), result
    assert result["scope"] == "Rewrite" and result["direction"] == "new_refines_old"
    assert result.get("output") == slot and result.get("witness") == witness, result
    print(name, result["status"], result.get("replay", ""), flush=True)


cases = [
    ("amdgcn", None, None),
    ("mulhi", None, None),
    ("bfe-width", None, None),
    ("wrong-sign", 0, [[2147483647, 2147483647], [[0, 65535]]]),
    ("convert", None, None),
    ("changed", 1, [[255], [[48128, 48128], [23544, 48128], [23544, 23544]]]),
    ("reverse", 0, [[31745], [[31745, 32257]]]),
    ("mixed-nan", 1, [[31745], [[32257, 31745], [31745, 0]]]),
    ("merged", None, None),
    ("knownbits", None, None),
    ("normal-bits", None, None),
    ("ubfx-mask", None, None),
    ("wordsym-guard", None, None),
]
with ThreadPoolExecutor(max_workers=5) as pool:
    list(pool.map(check_case, cases))
if sys.argv[1] == "replay":
    tamper(Path("amdgcn.cert"), ["model", "sources", "AMDGCN.lean"], "0")
    tamper(Path("amdgcn.cert"), ["binding", "target"], "amdgcn-amd-amdhsa gfx900 ieee-preserve")
    tamper(Path("amdgcn.cert"), ["binding", "dag", "nodes", 0, 0], "G_MUL")
    tamper(Path("mixed-nan.cert"), ["binding", "conversionGroups", 0], [])
    tamper(Path("mixed-nan.cert"), ["result", "output"], 0)
    tamper(Path("changed.cert"), ["result", "witness", 0, 0], 0)
    tamper(Path("knownbits.cert"), ["binding", "dag", "guard"], ["true"])
    tamper(Path("convert.cert"), ["claim"], "theorem forged : False := by sorry")
    tamper(Path("convert.cert"), ["binding", "dag", "outputs", 1], [])
    tamper(Path("convert.cert"), ["model", "sources", "GMIR.lean"], "0")
    assert "rewrite differs" in run("replay", "--strict", "--rewrite", "changed.mir",
                                    "convert.cert", code=2)
