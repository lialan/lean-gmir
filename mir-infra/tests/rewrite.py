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


def import_tracking():
    facts = Path("tracking.txt")
    source = examples / "ctlz-nonzero.mir"
    with facts.open("wb") as stream:
        subprocess.run([".build/mir/mir-llc", "-mtriple=aarch64",
                        "-passes=print<gisel-value-tracking>", examples / "value-tracking.mir",
                        "-o", "canonical.mir"], check=True, stderr=stream)
    guarded = subprocess.check_output([gmir, "analyze", "canonical.mir", facts,
                                       "--rewrite", source], env=env)
    assert b"IsKnownNeverZero:1" in guarded
    Path("tracked.mir").write_bytes(guarded)


def check_inputs():
    rule = examples / "add-nuw.mir"
    args = Path("inputs.json")
    args.write_text('{"%x":"ff"}')
    result = run("eval", rule, "--inputs", args)
    assert result["outputs"] == [["00", "poison"]] and not result["refines"]
    for bad in ('{"%x":"ff","%x":"00"}', '{}', '{"%x":"00","%y":"00"}'):
        args.write_text(bad)
        result = run("eval", rule, "--inputs", args, code=2)
        assert result["status"] == "INVALID_INPUT" and "bindings" in result["reason"]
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
    orc = (examples / "orc-b.mir").read_text()
    assert run("check", examples / "orc-b.mir")["dag"]["nodes"][0] == [
        "G_ORC_B", [32], [["in", 0, 32]]]
    Path("wrong-byte.mir").write_text(orc.replace("0000ff00", "00000000"))
    Path("wrong-sign.mir").write_text(intrinsic.replace("mulhi.i24", "mulhi.u24"))
    for text, reason in (
        (intrinsic.split("\n", 1)[0] + "\n" + orc, "invalid ORC.B type or target"),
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
        result = run("check", malformed, code=2)
        assert result["status"] == "INVALID_INPUT" and reason in result["reason"], text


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


def pointer_inputs():
    result = run("eval", examples / "ptr.mir", "--inputs", examples / "ptr-inputs.json")
    assert result["outputs"] == [["0000000000001010"] * 2, ["poison", "0000000000001014"]]
    side = "%r:_(p0) = G_PTR_ADD %p(p0), i64 1\nret %r\n"
    Path("added.mir").write_text(side + "=>\n" + side.replace("G_PTR", "inbounds G_PTR"))
    path = Path("bad-pointer.mir")
    split = "%a:_(i64), %b:_(p0) = G_UNMERGE_VALUES %x(i128)\nret %a, %b\n"
    path.write_text(split + "=>\n" + split)
    assert run("check", path, code=2)["status"] == "INVALID_INPUT"
    path.write_text("inputs %i:_(i64)\n%p:_(p0) = G_INTTOPTR %i\n"
                    "%r:_(p0) = inbounds G_PTR_ADD %p, i64 1\nret %r\n"
                    "=>\n%p:_(p0) = G_INTTOPTR %i\nret %p\n")
    assert run("check", path, code=3)["status"] == "UNSUPPORTED"


def buffer_inputs():
    text = (examples / "ptrmask-index.mir").read_text()
    bad = Path("bad-buffer.mir")
    for unsupported in (
        text.split("\n", 1)[1],
        text.replace("-281474976710656", "0"),
        text.replace("ret %r\n=>", "ret %r, i64 0\n=>").rstrip() + ", %ext",
        text.replace("G_AND %lo, %mask", "G_AND %ext, %mask"),
    ):
        bad.write_text(unsupported)
        assert run("check", bad, code=3)["status"] == "UNSUPPORTED"
    bad.write_text(text.replace("i48", "i47"))
    assert run("check", bad, code=2)["status"] == "INVALID_INPUT"
    wide = (examples / "ptrmask-p8.mir").read_text()
    Path("bad-mask.mir").write_text(wide.replace("-281474976710656", "0"))
    args = Path("inputs.json")
    descriptor = "123456789abcdef0fedcba9876543210"
    args.write_text(json.dumps({"%p": descriptor, "%m": "000000000000"}))
    masked = descriptor[:20] + "0" * 12
    result = run("eval", examples / "ptrmask-index.mir", "--inputs", args)
    assert result["outputs"] == [[masked, masked]]


def freeze_inputs():
    text = (examples / "freeze-shuffle.mir").read_text()
    Path("wrong-lane.mir").write_text(text.replace("%v, i32 1", "%v, i32 0"))
    Path("split-choice.mir").write_text(text.replace("G_FREEZE %a", "G_FREEZE %x"))
    wide = Path("wide.mir")
    wide.write_text(text.replace("i32)", "i1024)").replace("x i32>", "x i1024>"))
    dag = run("check", wide)["dag"]
    assert dag["freeze"] == 1024 and dag["outputs"] == [[[1, 1], [1, 0]]] * 2

    invalid = Path("invalid-freeze.mir")
    lanes = (examples / "freeze-lanes.mir").read_text()
    invalid.write_text(lanes.replace("%y:_(s1024) = G_IMPLICIT_DEF\n", "").replace(
        "G_FREEZE %y", "G_FREEZE %x"))
    assert "ambiguous-undefined-value" in run("check", invalid, code=3)["reason"]
    trunc = (examples / "freeze-trunc.mir").read_text()
    invalid.write_text(trunc.replace("%a:_(i96) = G_FREEZE %x\n%t:_(i32) = G_TRUNC %a",
                                     "%t:_(i32) = G_TRUNC %x"))
    assert "truncation" in run("check", invalid, code=3)["reason"]


def scale_inputs():
    split = (examples / "frexp-sext.mir").read_text()
    scale = (examples / "ldexp-sext.mir").read_text()
    Path("bad-exp.mir").write_text(split.replace("G_SEXT", "G_ZEXT"))
    Path("bad-slot.mir").write_text(split.replace("G_SEXT %wide", "G_SEXT %r"))
    Path("bad-scale.mir").write_text(scale.replace("G_SEXT", "G_ZEXT"))
    args = Path("inputs.json")
    for bits, mantissa, exponent in (
        ("8000", "8000", "0000000000000000"),
        ("0001", "3800", "ffffffffffffffe9"),
        ("bc00", "b800", "0000000000000001"),
        ("poison", "poison", "poison"),
    ):
        args.write_text(json.dumps({"%x": bits}))
        result = run("eval", examples / "frexp-sext.mir", "--inputs", args)
        assert result["outputs"] == [[mantissa] * 2, [exponent] * 2], result
    args.write_text(json.dumps({"%x": "ff800001", "%s": "ffff"}))
    result = run("eval", examples / "ldexp-sext.mir", "--inputs", args)
    assert result["outputs"] == [["ff800001"] * 2], result
    for invalid in (scale.replace("i16", "f16"), split.replace("f16", "s16")):
        Path("invalid-scale.mir").write_text(invalid)
        assert run("check", "invalid-scale.mir", code=2)["status"] == "INVALID_INPUT"

    # Two independent target choices cannot both match a repeated exponent.
    site = "%m:_(f16), %e:_(i16) = G_FFREXP %x"
    Path("split-exp.mir").write_text(
        f"inputs %x:_(f16)\n{site}\nret %e, %e\n=>\n{site}\n"
        "%n:_(f16), %f:_(i16) = G_FFREXP %x\nret %e, %f\n")
    # The evaluator's representative zero cannot refute another permitted
    # exponent on infinity or NaN.
    for name, bits in (("inf-exp", "0111110000000000"), ("nan-exp", "0111110000000001")):
        Path(name + ".mir").write_text(
            f"inputs %x:_(f16)\npre %x KnownBits:{bits}\n{site}\nret %e\n=>\nret i16 1\n")


def vector_inputs():
    args = Path("inputs.json")
    guard = Path("guard.mir")
    guard.write_text((examples / "xor.mir").read_text().replace("i8", "<4 x i8>"))
    for last in ("00", "01"):
        masks = [["00", "ff", "00"]] * 3 + [[last, "ff" if last == "00" else "fe", last]]
        args.write_text(json.dumps({"%x": ["01"] * 4, "%y": masks}))
        assert run("eval", guard, "--inputs", args)["guard"] == (last == "00")
    Path("dynamic.mir").write_text("""inputs %x:_(<2 x i8>), %y:_(i8), %i:_(i64)
%v:_(<2 x i8>) = G_INSERT_VECTOR_ELT %x, %y, %i
%a:_(i8) = G_EXTRACT_VECTOR_ELT %v, %i
ret %v, %a
=>
%v:_(<2 x i8>) = G_INSERT_VECTOR_ELT %x, %y, %i
ret %v, %y
""")
    for index in ("0000000100000000", "poison"):
        args.write_text(json.dumps({"%x": ["01", "02"], "%y": "fe", "%i": index}))
        result = run("eval", "dynamic.mir", "--inputs", args)
        assert result["outputs"] == [["poison", "poison"]] * 2 + [["poison", "fe"]]
    pack = """inputs %v:_(<2 x i16>), %x:_(i16), %i:_(i32)
%a:_(<2 x i16>) = G_INSERT_VECTOR_ELT %v, %x, %i
ret %a
=>
%b:_(<4 x i8>) = G_BITCAST %v
%lo:_(i8), %hi:_(i8) = G_UNMERGE_VALUES %x
%j:_(i32) = G_MUL %i, i32 2
%k:_(i32) = G_ADD %j, i32 1
%c:_(<4 x i8>) = G_INSERT_VECTOR_ELT %b, %lo, %j
%d:_(<4 x i8>) = G_INSERT_VECTOR_ELT %c, %hi, %k
%e:_(<2 x i16>) = G_BITCAST %d
ret %e
"""
    Path("pack.mir").write_text(pack)
    Path("swapped.mir").write_text(pack.replace("%lo, %j", "%hi, %j").replace("%hi, %k", "%lo, %k"))
    for index, expected in (
        ("80000000", [["poison", "4321"], ["poison", "ffff"]]),
        ("00000001", [["0000", "0000"], ["4321", "4321"]]),
    ):
        args.write_text(json.dumps({"%v": ["0000", "ffff"], "%x": "4321", "%i": index}))
        assert run("eval", "pack.mir", "--inputs", args)["outputs"] == expected
    for ty in ("<2 x i16>", "<3 x i8>"):
        side = f"%a:_({ty}) = G_BITCAST %v\nret %a\n"
        Path("invalid-cast.mir").write_text("inputs %v:_(<2 x i16>)\n" + side + "=>\n" + side)
        assert run("check", "invalid-cast.mir", code=2)["status"] == "INVALID_INPUT"
    shuffle = (examples / "shuffle.mir").read_text()
    Path("flipped.mir").write_text(shuffle.replace("5, 3)", "4, 3)"))
    bad = Path("bad-shuffle.mir")
    bad.write_text(shuffle.replace("5, 3)", "undef, 3)"))
    args.write_text(json.dumps({"%x": ["00"] * 4, "%y": ["01"] * 4}))
    result = run("eval", bad, "--inputs", args)
    assert result["outputs"][2] == ["01", "poison"] and not result["refines"]
    for mask in ("8, 3)", "5)"):
        bad.write_text(shuffle.replace("5, 3)", mask))
        assert run("check", bad, code=2)["status"] == "INVALID_INPUT"


if sys.argv[1] == "prove":
    import_tracking()
    check_inputs()
    pointer_inputs()
    buffer_inputs()
    vector_inputs()
    freeze_inputs()
    scale_inputs()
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
    for path in (examples / "nan.mir", Path("split.mir"), Path("split-exp.mir"),
                 Path("inf-exp.mir"), Path("nan-exp.mir")):
        cert = path.with_suffix(".unknown").name
        result = run("prove", path, "--strict-ci", "--certificate", cert, code=5)
        assert result["status"] == "UNKNOWN" and not Path(cert).exists(), result
        if path.stem in ("split", "split-exp"):
            assert "target NaN choices" in result["failures"][0]["response"]


def check_case(case):
    name, slot, witness = case
    source = Path(name + ".mir")
    if name not in ("added", "bad-mask", "changed", "reverse", "mixed-nan", "merged", "wrong-sign",
                    "guard", "dynamic", "flipped", "pack", "swapped", "tracked", "wrong-byte",
                    "bad-exp", "bad-scale", "bad-slot", "wrong-lane", "split-choice"):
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
    if name == "split-choice":
        assert result["indices"] == [0, 1]
    if name == "wrong-lane":
        assert result["indices"] == [0]
    if name == "freeze-trunc":
        assert "Projected 96 32 outputs" in json.loads(cert.read_bytes())["claim"]
    print(name, result["status"], result.get("replay", ""), flush=True)


cases = [
    ("freeze-lanes", None, None),
    ("freeze-trunc", None, None),
    ("freeze-shuffle", None, None),
    ("wrong-lane", None, [[0, 1], [[1, 0]]]),
    ("split-choice", None, [["poison", "poison"], [[{"choice": 1}, 0], [{"choice": 1}, 1]]]),
    ("ptr", None, None),
    ("ptrmask-p8", None, None),
    ("ptrmask-index", None, None),
    ("bad-mask", 0, [[0xffffffffffffffff, 0], [[0xffff000000000000, 0]]]),
    ("added", 0, [[1, 0, 0], [[2, None]]]),
    ("tracked", None, None),
    ("ctlz-nonzero", 0, [[0], [[32, None]]]),
    ("pack", None, None),
    ("swapped", 0, [[0, 0, 1, 0], [[1, 256], [0, 0]]]),
    ("shuffle", None, None),
    ("vector", None, None),
    ("guard", None, None),
    ("dynamic", None, None),
    ("flipped", 2, [[0, 0, 0, 0, 1, 0, 0, 0], [[0, 0], [0, 0], [0, 1], [0, 0]]]),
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
    ("orc-b", None, None),
    ("wrong-byte", 0, [[1024], [[65280, 0]]]),
    ("frexp-sext", None, None),
    ("frexp-trunc", None, None),
    ("ldexp-sext", None, None),
    ("bad-exp", 1, [[1], [[0x3800, 0x3800], [0xffffffffffffffe9, 0xffe9]]]),
    ("bad-slot", 1, [[1], [[0x3800, 0x3800], [0xffffffffffffffe9, 0x3800]]]),
    ("bad-scale", 0, [[0xffff, 0xffff], [[0x8000, 0x7f800000]]]),
    ("normal-bits", None, None),
    ("ubfx-mask", None, None),
    ("wordsym-guard", None, None),
]
with ThreadPoolExecutor(max_workers=5) as pool:
    list(pool.map(check_case, cases))
if sys.argv[1] == "replay":
    tamper(Path("freeze-shuffle.cert"), ["binding", "dag", "outputs", 1, 1, 1], 1)
    tamper(Path("freeze-trunc.cert"), ["binding", "dag", "low"], 31)
    tamper(Path("split-choice.cert"), ["result", "indices"], [0])
    tamper(Path("ptrmask-index.cert"), ["binding", "layout", "pointer_layout"], "p8:128:128:128:64")
    tamper(Path("ptr.cert"), ["binding", "layout", "pointer_outputs"], [])
    tamper(Path("added.cert"), ["binding", "dag", "nodes", 1, 2, 2], ["in", 2, 64])
    tamper(Path("swapped.cert"), ["result", "witness", 0, 3], 1)
    tamper(Path("shuffle.cert"), ["binding", "layout", "outputs"], [[2, 8], [2, 8]])
    tamper(Path("guard.cert"), ["binding", "dag", "guard", 2], ["true"])
    tamper(Path("flipped.cert"), ["result", "output"], 1)
    tamper(Path("amdgcn.cert"), ["model", "sources", "AMDGCN.lean"], "0")
    tamper(Path("amdgcn.cert"), ["binding", "target"], "amdgcn-amd-amdhsa gfx900 ieee-preserve")
    tamper(Path("amdgcn.cert"), ["binding", "dag", "nodes", 0, 0], "G_MUL")
    tamper(Path("mixed-nan.cert"), ["binding", "conversionGroups", 0], [])
    tamper(Path("mixed-nan.cert"), ["result", "output"], 0)
    tamper(Path("frexp-sext.cert"), ["binding", "frexpResizes", 0, 1], 32)
    tamper(Path("bad-exp.cert"), ["binding", "finiteOperands"], [])
    tamper(Path("bad-slot.cert"), ["result", "output"], 0)
    tamper(Path("changed.cert"), ["result", "witness", 0, 0], 0)
    tamper(Path("knownbits.cert"), ["binding", "dag", "guard"], ["true"])
    tamper(Path("convert.cert"), ["claim"], "theorem forged : False := by sorry")
    tamper(Path("convert.cert"), ["binding", "dag", "outputs", 1], [])
    tamper(Path("convert.cert"), ["model", "sources", "GMIR.lean"], "0")
    assert "rewrite differs" in run("replay", "--strict", "--rewrite", "changed.mir",
                                    "convert.cert", code=2)
