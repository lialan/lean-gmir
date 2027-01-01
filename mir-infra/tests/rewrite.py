"""Exercise standalone rewrites via the public CLI in the bridge-only tree."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys

examples = Path(__file__).resolve().parents[2] / "examples"
gmir = Path(".lake/build/bin/gmir").resolve()
env = os.environ.copy()
env.pop("GMIR_MIR_ENGINE", None)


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
                                       "--rewrite", source], env=dict(env, GMIR_MIR_ENGINE="native"))
    assert b"IsKnownNeverZero:1" in guarded
    Path("tracked.mir").write_bytes(guarded)


def json_inputs():
    rule = Path("carry-json.mir")
    original = json.dumps(dict(
        inputs=[["%x", 32], ["%y", 32]], guard=["true"],
        source=[["%s", "G_ADD", [32], ["%x", "%y"]],
                ["%c", "G_ICMP:ult", [1], ["%s", "%x"]]],
        target=[["%pair", "G_UADDO", [32, 1], ["%x", "%y"]]],
        outputs=[["%s", "%pair.0"], ["%c", "%pair.1"]]))
    bad = Path("invalid-json.mir")
    for before, after in [('"inputs":', '"inputs": [], "inputs":'),
                          ("[32]", "[32.0]"), ("[32]", "[032]"),
                          ("%pair.1", "%pair.01"), ("%pair.1", "%pair.2"),
                          ("%pair.0", "%s"), ('"%s", "%x"', '"%c", "%x"')]:
        bad.write_text(original.replace(before, after))
        assert run("check", bad, code=2)["status"] == "INVALID_INPUT"
    rule.write_text(original)
    assert run("check", rule) == run("check", examples / "carry.mir")
    args = Path("carry-inputs.json")
    args.write_text(json.dumps({"%x": "ffffffff", "%y": "00000001"}))
    assert run("eval", rule, "--inputs", args)["outputs"] == [
        ["00000000", "00000000"], ["1", "1"]]


def lane_inputs():
    cases = [
        ("regroup", """%a:_(<2 x i16>) = G_BITCAST %x(<4 x i8>)
%b:_(i16), %c:_(i16) = G_UNMERGE_VALUES %a
ret %b, %c
=>
%b:_(i16), %c:_(i16) = G_UNMERGE_VALUES %x
ret %b, %c
""", {"%x": ["11", "22", "poison", "ff"]}, ["2211", "poison"]),
        ("subvector", """%a:_(<4 x i8>) = G_INSERT_SUBVECTOR %x(<4 x i8>), %y(<2 x i8>), 2
%r:_(<2 x i8>) = G_EXTRACT_SUBVECTOR %a, 2
ret %r
=>
ret %y
""", {"%x": ["aa", "bb", "cc", "dd"], "%y": ["11", "poison"]}, ["11", "poison"]),
        ("lane-sign", """%a:_(<2 x f32>) = G_FNEG %x(<2 x f32>)
%r:_(<2 x f32>) = G_FABS %a
ret %r
=>
%r:_(<2 x f32>) = G_FABS %x
ret %r
""", {"%x": ["ff800001", "80000000"]}, ["7f800001", "00000000"]),
    ]
    args = Path("lane-inputs.json")
    for name, text, inputs, expected in cases:
        rule = Path(name + ".mir")
        rule.write_text(text)
        args.write_text(json.dumps(inputs))
        assert run("eval", rule, "--inputs", args)["outputs"] == [[x, x] for x in expected]
    bad = Path("invalid-subvector.mir")
    for offset in ("1", "4", "-2"):
        bad.write_text(Path("subvector.mir").read_text().replace("%a, 2", "%a, " + offset))
        assert run("check", bad, code=2)["status"] == "INVALID_INPUT"
    bad.write_text(Path("subvector.mir").read_text().replace("4 x", "2 x").replace(", 2", ", 0"))
    assert run("check", bad)["status"] == "CHECKED"


def widening_inputs():
    text = """%r:_(<2 x i16>) = G_UMULL %x(<2 x i8>), %x
ret %r
=>
%r:_(<2 x i16>) = G_SMULL %x, %x
ret %r
"""
    rule = Path("wrong-product.mir")
    rule.write_text(text)
    args = Path("product-inputs.json")
    args.write_text('{"%x":["ff","poison"]}')
    assert run("eval", rule, "--inputs", args)["outputs"] == [
        ["fe01", "0001"], ["poison", "poison"]]
    bad = Path("invalid-product.mir")
    # The verifier of LLVM checks the number of operands, and not their types.
    for before, after, code, status in (
            ("i16", "i32", 3, "UNSUPPORTED"), ("2 x i8", "4 x i8", 3, "UNSUPPORTED"),
            ("i8", "s8", 3, "UNSUPPORTED"), ("i16", "s16", 3, "UNSUPPORTED"),
            (", %x", "", 2, "INVALID_INPUT")):
        bad.write_text(text.replace(before, after))
        assert run("check", bad, code=code)["status"] == status
    Path("signed-product.mir").write_text("""%r:_(i16) = G_SMULL i8 -2, %gmirext0(s8)
ret %r
=>
%a:_(i16) = G_SEXT %gmirext0
%r:_(i16) = G_MUL i16 -2, %a
ret %r
""")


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
    assert run("check", malformed, code=3)["reason"] == (
        "unsupported intrinsic: G_INTRINSIC @llvm.amdgcn.rcp with operand type i32 "
        "and result type i32 at line 10")
    malformed.write_text(intrinsic.replace("), %x, %y", "), %x"))
    assert run("check", malformed, code=3) == {
        "status": "UNSUPPORTED",
        "reason": "unsupported intrinsic signature: G_INTRINSIC @llvm.amdgcn.mul.i24 "
                  "with operand type i32 and result type i64 at line 4"}
    orc = (examples / "orc-b.mir").read_text()
    assert run("check", examples / "orc-b.mir")["dag"]["nodes"][0] == [
        "G_ORC_B", [32], [["in", 0, 32]]]
    Path("wrong-byte.mir").write_text(orc.replace("0000ff00", "00000000"))
    Path("wrong-sign.mir").write_text(intrinsic.replace("mulhi.i24", "mulhi.u24"))
    malformed.write_text(intrinsic.split("\n", 1)[0] + "\n" + orc)
    result = run("check", malformed, code=3)
    assert result["status"] == "UNSUPPORTED" and "unsupported ORC.B type or target" in result["reason"]
    for text, reason in (
        (intrinsic.split("\n", 1)[1], "missing target"),
        (intrinsic.replace("target ", "target x\ntarget "), "invalid target"),
        (rule.read_text().replace("nuw", "nuw nuw"), "duplicate"),
        (rule.read_text().replace("ret %r", "ret %x"), "dead definition"),
        (rule.read_text().replace("i8 1", "i8 256"), "literal"),
        (rule.read_text().replace("=>", ""), "expected =>"),
        (rule.read_text().replace("inputs %x:_(i8)", "inputs %x:_(i8)\npre urange(%x,4,1)"), "empty range"),
    ):
        malformed.write_text(text)
        result = run("check", malformed, code=2)
        assert result["status"] == "INVALID_INPUT" and reason in result["reason"], text
    # LLVM accepts s16 for a floating-point value, but this tool needs a format.
    malformed.write_text((examples / "nan.mir").read_text().replace("f16", "s16"))
    result = run("check", malformed, code=3)
    assert result["status"] == "UNSUPPORTED" and "needs the type f16 and not s16" in result["reason"], result


def tamper(original, path, replacement):
    evidence = json.loads(original.read_bytes())
    obj = evidence
    for key in path[:-1]:
        obj = obj[key]
    if callable(replacement):
        replacement = replacement(obj[path[-1]])
    assert obj[path[-1]] != replacement
    obj[path[-1]] = replacement
    bad = Path("bad-cert.json")
    bad.write_text(json.dumps(evidence, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n")
    assert "REPLAY_REJECTED" in run("replay", "--strict", bad, code=2)


def rotate_inputs():
    rtl = (examples / "widen-rotr.mir").read_text()
    left = """inputs %word:_(i32), %count:_(i32)
%v:_(i8) = G_TRUNC %word
%amt:_(i8) = G_TRUNC %count
%r:_(i8) = G_ROTL %v, %amt
ret %r
=>
%lo:_(i32) = G_AND %word, i32 255
%hi:_(i32) = G_SHL %word, i64 8
%pair:_(i32) = G_OR %lo, %hi
%low:_(i32) = G_AND %pair, i32 65535
%high:_(i32) = G_SHL %pair, i64 16
%rep:_(i32) = G_OR %low, %high
%neg:_(i32) = G_SUB i32 0, %count
%ext:_(i64) = G_ANYEXT %neg
%rot:_(i32) = G_ROTR %rep, %ext
%r:_(i8) = G_TRUNC %rot
ret %r
"""
    Path("truncate-rotl.mir").write_text(left)
    bad = Path("bad-rotate.mir")
    for text in (rtl.replace("65535", "65534"), rtl.replace("G_ANYEXT %a", "G_ANYEXT %x"),
                 rtl.replace("ret %r", "ret %r, %x"), left.replace("i64 8", "i64 9"),
                 left.replace("G_ANYEXT %neg", "G_ANYEXT %count").replace(
                     "%neg:_(i32) = G_SUB i32 0, %count\n", ""),
                 left.replace("G_SHL %pair", "G_SHL %word")):
        bad.write_text(text)
        assert run("check", bad, code=3)["status"] == "UNSUPPORTED"


def amdgpu_inputs():
    lane = (examples / "readanylane.mir").read_text()
    packed = (examples / "packed-fp8.mir").read_text()
    path = Path("amdgpu.mir")
    path.write_text(lane.replace("%x", "%src"))
    assert run("check", path)["dag"]["guard"] == ["uniform", 0]
    for fmt in ("fp8", "bf8"):
        for sel in (0, 1, -1):
            for old in (0, -1):
                mask = 65535 if bool(sel) != bool(old) else -65536
                text = packed.replace("fp8", fmt).replace("i32 0, i32 0", f"i32 {old}, i32 {sel}")
                if old:
                    text = text.replace("G_AND", "G_OR").replace("G_OR %z, i32", "G_AND %z, i32")
                path.write_text(text.replace("-65536", str(mask)))
                assert run("check", path)["dag"]["model"] == "packedMask"
    Path("packed-bf8.mir").write_text(path.read_text())
    for text in (lane.replace("pre uniform(%x)\n", ""),
                 lane.replace("uniform(%x)", "uniform(%y)"),
                 lane.replace("readfirstlane", "readlane"),
                 lane.replace("gfx1100", "gfx1101"),
                 packed.replace("fp8", "bf8", 1),
                 packed.replace("-65536", "-65535"),
                 packed.replace("i32 0, i32 0", "i32 0, i32 1"),
                 packed.replace("i32 0, i32 0", "i32 0, i32 2"),
                 packed.replace("%x, %y", "%y, %x", 1),
                 packed.replace("%x:_(f32)", "%x:_(i32)")):
        path.write_text(text)
        assert run("check", path, code=3)["status"] == "UNSUPPORTED"


amdgpu_terms = {
    "readanylane": "Legalizer.readFirstUniform",
    "packed-fp8": "AMDGPU.packedMask false false",
    "packed-bf8": "AMDGPU.packedMask true true",
}


def bfloat_inputs():
    generic = (examples / "bf16-add.mir").read_text()
    arm = (examples / "bf16-aarch64.mir").read_text()
    signed = (examples / "itobf16.mir").read_text()
    wide = (examples / "si64-bf16.mir").read_text()
    unsigned = signed.replace("G_SITOFP", "G_UITOFP").replace(
        "%mag:_(i32) = G_ADD %x, i32 16777216\n", "").replace("%mag, i32 33554431", "%x, i32 16777215")
    Path("ui32-bf16.mir").write_text(unsigned)
    path = Path("binary-bf16.mir")
    for op in ("G_FADD", "G_FSUB", "G_FMUL", "G_FDIV"):
        for text, guard in ((generic, ["quietpayload", 0, 1]), (arm, ["true"])):
            path.write_text(text.replace("G_FADD", op).replace("%x", "%lhs"))
            assert run("check", path)["dag"]["guard"] == guard
    for text in (generic.replace("pre quietpayload(%x, %y)\n", ""),
                 generic.replace("quietpayload(%x, %y)", "quietpayload(%x, %x)"),
                 generic.replace("32767", "32768"), arm.replace("G_FADD", "G_FSUB", 1),
                 arm.replace("ieee-preserve", "flush"), signed.replace("33554431", "33554432"),
                 signed.replace("G_SITOFP", "G_UITOFP", 1), wide.replace("gfx1100", "gfx900"),
                 wide.replace("G_UMIN i32 1", "G_UMIN i32 2"),
                 wide.replace("G_SUB i32 32", "G_SUB i32 31")):
        path.write_text(text)
        assert run("check", path, code=3)["status"] == "UNSUPPORTED"


bfloat_terms = {
    "itobf16": "BFloat.roundToOdd32 true",
    "ui32-bf16": "BFloat.roundToOdd32 false",
    "si64-bf16": "BFloat.roundToOdd64 true",
    "ui64-bf16": "BFloat.roundToOdd64 false",
    "bf16-add": "BFloat.arithmeticBits",
    "bf16-aarch64": 'AArch64.roundBinary "FADD"',
}


def half_inputs():
    three = (examples / "pack-bf16.mir").read_text()
    five = (examples / "pack-f16.mir").read_text()
    cast = (examples / "bitcast-bf16.mir").read_text()
    path = Path("half.mir")
    for text, count, model in ((three, 3, "packThree"), (five, 5, "packFive")):
        path.write_text(text.replace("%in0", "%payload"))
        checked = run("check", path)
        assert checked["layout"] == {"inputs": [["%payload", count, 32]],
                                     "outputs": [[1, 16 * (count + 1)]]}
        assert checked["dag"]["model"] == model
    for text in (three.replace("i32 65535", "i32 65534"),
                 three.replace("G_SHL %vAND1", "G_SHL %vAND").replace(
                     "G_OR %vAND,", "G_OR %vAND1,"),
                 three.replace("i32 16", "i32 17"),
                 five.replace("%vMV1(i64), %vDEF(i64)", "%vDEF(i64), %vMV1(i64)"),
                 five.replace("ret %v4", "ret %v4, %in0").replace(
                     "ret %vTRUNC", "ret %vTRUNC, %in0"),
                 cast.replace("G_BITCAST %a0", "G_FPTOSI %a0")):
        path.write_text(text)
        assert run("check", path, code=3)["status"] == "UNSUPPORTED"


def fixed_inputs():
    signed = (examples / "sdivfix.mir").read_text()
    short = (examples / "sdivfix16.mir").read_text()
    sext = (examples / "sdivfix-sext.mir").read_text()
    constant = (examples / "sdivfix-constant.mir").read_text()
    unsigned = (examples / "udivfixsat.mir").read_text().replace("i32", "i8").replace("i64", "i16")
    plain = unsigned.replace("G_UDIVFIXSAT", "G_UDIVFIX").replace("G_TRUNC_USAT_U", "G_TRUNC")
    small = plain.replace(" 8\n", " 3\n").replace("%x", "%v").replace("inputs %v", "inputs %x")
    mask = "%v:_(i8) = G_AND %x, i8 31\n"
    small = small.replace("\n", "\n" + mask, 1).replace("=>\n", "=>\n" + mask)
    Path("small-quotient.mir").write_text(small)
    clamped = short.replace("G_TRUNC_SSAT_S %floor", "G_TRUNC %bounded").replace(
        "%r:_(i16) = G_TRUNC", """%low:_(i1) = G_ICMP intpred(slt), %floor, i32 32767
%upper:_(i32) = G_SELECT %low, %floor, i32 32767
%high:_(i1) = G_ICMP intpred(sgt), %upper, i32 -32768
%bounded:_(i32) = G_SELECT %high, %upper, i32 -32768
%r:_(i16) = G_TRUNC""")
    Path("signed-clamp.mir").write_text(clamped)
    capped = unsigned.replace("%r:_(i8) = G_TRUNC_USAT_U %q", """%low:_(i1) = G_ICMP intpred(ult), %q, i16 255
%bounded:_(i16) = G_SELECT %low, %q, i16 255
%r:_(i8) = G_TRUNC %bounded""")
    Path("unsigned-clamp.mir").write_text(capped)
    zero = short.replace("%x, %y, 15", "%x, %y, 0").replace(
        "%n:_(i32) = G_SHL %a, i32 15\n", "").replace("%n,", "%a,").replace(
        "%rem:_(i32) = G_SREM %a, %b",
        "%prod:_(i32) = G_MUL %q, %b\n%rem:_(i32) = G_SUB %a, %prod")
    Path("zero-expanded.mir").write_text(zero)
    bad = Path("bad-quotient.mir")
    for text in (plain, small.replace("i8 31", "i8 32"),
                 short.replace("DIVFIXSAT", "DIVFIX").replace("G_TRUNC_SSAT_S", "G_TRUNC"),
                 signed.replace("8388607", "16777215"), sext.replace("%x, 16", "%x, 24"),
                 constant.replace("i32 768", "i32 -256").replace("i32 3", "i32 -1")):
        bad.write_text(text)
        result = run("prove", bad, "--certificate", "bad-quotient.cert", code=3)
        assert "unspecified-result" in result["reason"] and not Path("bad-quotient.cert").exists(), result
    for text in (short.replace("i32", "i31"), short.replace("G_SEXT", "G_ZEXT"),
                 unsigned.replace("i16", "i15"), unsigned.replace("G_TRUNC_USAT_U", "G_TRUNC"),
                 signed.replace("i64 8", "i64 7"), signed.replace("intpred(slt)", "intpred(sgt)"),
                 signed.replace("G_SDIV %n", "exact G_SDIV %n"),
                 signed.replace("G_SREM %n, %b", "G_SREM %b, %n"),
                 zero.replace("G_MUL %q, %b", "G_MUL %q, %a"),
                 clamped.replace("-32768", "-32767"), capped.replace("ult", "slt"),
                 constant.replace("i32 768", "i32 769"), constant.replace("i32 3", "i32 4")):
        bad.write_text(text)
        assert run("check", bad, code=3)["status"] == "UNSUPPORTED", text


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
    assert run("check", bad, code=3)["status"] == "UNSUPPORTED"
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
    trunc = (examples / "freeze-trunc.mir").read_text()
    invalid.write_text(trunc.replace("%a:_(i96) = G_FREEZE %x\n%t:_(i32) = G_TRUNC %a",
                                     "%t:_(i32) = G_TRUNC %x"))
    assert "truncation" in run("check", invalid, code=3)["reason"]


def median_inputs():
    rule = examples / "med3-nnan.mir"
    args = Path("inputs.json")
    for bits, expected in (("7fc00000", ["poison", "40000000"]),
                           ("80000000", ["40000000"] * 2),
                           ("00000001", ["40000000"] * 2),
                           ("40400000", ["40400000"] * 2),
                           ("7f800000", ["40800000"] * 2)):
        args.write_text(json.dumps({"%x": bits}))
        assert run("eval", rule, "--inputs", args)["outputs"] == [expected]
    bad = Path("bad-median.mir")
    for text, reason in (
        (rule.read_text().replace("nnan ", ""), "unresolved signaling NaN input: G_FMINNUM "
         "with operand types f32, f32 and result type f32 at line 2"),
        (rule.read_text().replace("0x40000000", "0x80000000"), "expected positive normal floating bounds: "
         "G_FMAXNUM with operand types f32, f32 and result type f32 at line 3"),
        (rule.read_text().replace("0x40000000", "0x41000000"), "expected positive normal floating bounds: "
         "G_AMDGPU_FMED3 with operand types f32, f32, f32 and result type f32 at line 6"),
        ("""inputs %x:_(<2 x f16>), %y:_(<2 x f16>), %z:_(<2 x f16>)
ret %x
=>
%a:_(<2 x f16>) = G_AMDGPU_FMED3 %x, %y, %z
ret %a
""", "unsupported vector operation: G_AMDGPU_FMED3 with operand types <2 x f16>, <2 x f16>, "
         "<2 x f16> and result type <2 x f16> at line 4"),
    ):
        bad.write_text(text)
        assert run("check", bad, code=3)["reason"] == reason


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
    # The verifier of LLVM accepts an exponent of a floating-point type. Only this tool needs a format for s16.
    for text in scale.replace("i16", "f16"), split.replace("f16", "s16"):
        Path("invalid-scale.mir").write_text(text)
        assert run("check", "invalid-scale.mir", code=3)["status"] == "UNSUPPORTED"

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


def scalable_inputs():
    args = Path("scalable.json")
    source = examples / "scalable.mir"
    data = json.loads((examples / "scalable-inputs.json").read_text())
    args.write_text(json.dumps(data))
    result = run("eval", source, "--inputs", args)
    assert result["vscale"] == 2 and result["refines"] and result["guard"]
    assert result["layout"]["inputs"] == [
        ["%stride", 1, 64], ["%index", "vscale x 2", 64], ["%base", "vscale x 2", 64]]
    assert result["outputs"] == [["0000000000001000"] * 2, ["0000000000002004"] * 2,
                                 ["poison", "0000000000002ffc"], ["poison"] * 2]
    for n in (0, 2, 3):
        args.write_text(json.dumps(dict(data, **{"%index": data["%index"][:n]})))
        assert run("eval", source, "--inputs", args, code=2)["status"] == "INVALID_INPUT"
    guarded = Path("scalable-guard.mir")
    guarded.write_text("""%r:_(<vscale x 1 x s8>) = G_XOR %x(<vscale x 1 x s8>), %y(<vscale x 1 x s8>) KnownBits:00000000
ret %r
=>
ret %x
""")
    args.write_text(json.dumps({"%x": ["02"] * 129, "%y": [["00", "00000000"]] * 128 + ["01"]}))
    result = run("eval", guarded, "--inputs", args)
    assert result["vscale"] == 129 and not result["guard"] and not result["refines"]
    assert result["outputs"] == [["02", "02"]] * 128 + [["03", "02"]]
    multi = Path("scalable-overflow.mir")
    multi.write_text("""%r:_(<vscale x 2 x i8>) = G_ADD %a(<vscale x 2 x i8>), %b(<vscale x 2 x i8>)
ret %a, %r
=>
%r:_(<vscale x 2 x i8>) = nuw G_ADD %a, %b
ret %a, %r
""")
    args.write_text(json.dumps({"%a": ["ff", "00"], "%b": ["01", "01"]}))
    result = run("eval", multi, "--inputs", args)
    assert result["outputs"] == [["ff", "ff"], ["00", "00"], ["00", "poison"], ["01", "01"]]
    bad = Path("mixed-scale.mir")
    bad.write_text(multi.read_text().replace("%b(<vscale x 2", "%b(<vscale x 4"))
    assert run("check", bad, code=3)["reason"] == (
        "mixed scalable factors 2 and 4 at line 1: "
        "%r:_(<vscale x 2 x i8>) = G_ADD %a(<vscale x 2 x i8>), %b(<vscale x 4 x i8>)")


flag_cases = [
    ("nuw G_TRUNC", "i4"),
    ("nsw G_TRUNC", "i4"),
    ("nsw nuw G_TRUNC", "i4"),
    ("nneg G_ZEXT", "i16"),
    ("nneg G_UITOFP", "f32"),
]


def flag_inputs():
    args = Path("flag-inputs.json")
    for op, ty in flag_cases:
        rule = Path(op.replace(" ", "-") + ".mir")
        rule.write_text(f"%r:_({ty}) = {op.split()[-1]} %x(i8)\nret %r\n=>\n"
                        f"%r:_({ty}) = {op} %x(i8)\nret %r\n")
        # Expected unsigned truncation, signed truncation and nneg results.
        for x, unsigned, signed, nonnegative in (
            (0, True, True, True), (7, True, True, True),
            (8, True, False, True), (15, True, False, True),
            (16, False, False, True), (127, False, False, True),
            (128, False, False, False), (248, False, True, False), (255, False, True, False),
        ):
            args.write_text(json.dumps({"%x": f"{x:02x}"}))
            result = run("eval", rule, "--inputs", args)
            fits = (("nuw" not in op or unsigned) and ("nsw" not in op or signed)
                    and ("nneg" not in op or nonnegative))
            (old, new), = result["outputs"]
            assert new == (old if fits else "poison") and result["refines"] == fits, (op, x, result)


if sys.argv[1] == "prove":
    json_inputs()
    lane_inputs()
    widening_inputs()
    flag_inputs()
    scalable_inputs()
    import_tracking()
    check_inputs()
    rotate_inputs()
    amdgpu_inputs()
    bfloat_inputs()
    half_inputs()
    fixed_inputs()
    pointer_inputs()
    buffer_inputs()
    vector_inputs()
    freeze_inputs()
    median_inputs()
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
    # The rewrite path has one representative NaN. The function path states each permitted NaN.
    for path, status, code in ((examples / "nan.mir", "PROVED", 0), (Path("split.mir"), "REFUTED", 4)):
        result = run("prove", path, "--strict-ci", code=code)
        assert (result["status"], result["path"]) == (status, "function"), result
    for path in (Path("split-exp.mir"), Path("inf-exp.mir"), Path("nan-exp.mir")):
        cert = path.with_suffix(".unknown").name
        result = run("prove", path, "--strict-ci", "--certificate", cert, code=5)
        assert result["status"] == "UNKNOWN" and not Path(cert).exists(), result
        if path.stem == "split-exp":
            assert "target NaN choices" in result["failures"][0]["response"]


class Form:
    """A refuted rewrite with more than one counterexample: the width of each input and the number of the outputs.

    An input <vscale x N x iW> has the width (N, W)."""
    def __init__(self, widths, outputs):
        self.widths, self.outputs = widths, outputs

    def check(self, witness, slot):
        inputs, pairs = witness
        assert len(inputs) == len(self.widths) and len(pairs) == self.outputs, witness
        for value, width in zip(inputs, self.widths):
            lanes, width = width if isinstance(width, tuple) else (1, width)
            for lane in value if lanes > 1 else [value]:
                # A poison input has its known bits.
                assert (lane[0] == "poison" if isinstance(lane, list) else 0 <= int(lane) < 1 << width), witness
            assert lanes == 1 or len(value) == lanes, witness
        old, new = pairs[slot]
        assert old is not None and old != new, witness


def check_case(case):
    name, slot, witness = case
    source = Path(name + ".mir")
    if not name.endswith(("-G_TRUNC", "-G_ZEXT", "-G_UITOFP")) and name not in (
                    "scalable-overflow", "scalable-guard", "packed-bf8", "ui32-bf16", "truncate-rotl", "small-quotient", "signed-clamp", "unsigned-clamp", "zero-expanded",
                    "added", "bad-mask", "changed", "reverse", "mixed-nan", "merged", "wrong-sign",
                    "guard", "dynamic", "flipped", "pack", "swapped", "tracked", "wrong-byte",
                    "bad-exp", "bad-scale", "bad-slot", "wrong-lane", "split-choice", "carry-json",
                    "signed-product", "wrong-product", "regroup", "subvector", "lane-sign"):
        source = examples / source
    cert = Path(name + ".cert")
    if sys.argv[1] == "prove" and name == "split-choice":
        result = run("prove", source, "--strict-ci", code=4)
        evidence = result["certificate"]
        assert evidence["rewrite"] == source.read_text()
        cert.write_text(json.dumps(evidence, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n")
    elif sys.argv[1] == "prove":
        result = run("prove", source, "--strict-ci", "--certificate", cert,
                     code=4 if witness else 0)
    else:
        result = run("replay", "--strict", "--rewrite", source, cert)
        assert result["replay"] == "ACCEPTED"
        assert "samples.find?" not in json.loads(cert.read_bytes())["claim"]
    assert result["status"] == ("REFUTED" if witness else "PROVED"), result
    assert result["scope"] == "Rewrite" and result["direction"] == "new_refines_old"
    # Two lanes of some cases can be wrong, and the first wrong output has the counterexample.
    slots = slot if isinstance(slot, tuple) else (slot,)
    assert result.get("output") in slots, result
    if isinstance(witness, Form):
        slot = result["output"]
        witness.check(result["witness"], slot)
    else:
        assert result.get("witness") == witness, result
    if slot is not None:
        counter = result["counterexample"]
        assert counter["output"] == slot
        inputs = Path(name + ".inputs")
        inputs.write_text(json.dumps(counter["witness"]))
        evaluated = run("eval", source, "--inputs", inputs)
        assert evaluated["guard"] and not evaluated["refines"], evaluated
        keys = ("guard", "refines", "outputs") + (("vscale",) if "vscale" in evaluated else ())
        assert counter["observed"] == {k: evaluated[k] for k in keys}, name
    if name in ("sdivfix", "sdivfix-zero", "sdivfix-constant", "sdivfix-sext", "udivfix-zero", "small-quotient"):
        assert "Both " in json.loads(cert.read_bytes())["claim"]
    if name in ("signed-clamp", "unsigned-clamp"):
        assert "Clamp " in json.loads(cert.read_bytes())["claim"]
    if name in ("widen-rotr", "truncate-rotl"):
        term = "widenRotate 16 (by decide) false" if name == "widen-rotr" else "truncateRotate 8 (by decide) true"
        assert term in json.loads(cert.read_bytes())["claim"]
    if name in ("pack-bf16", "pack-f16"):
        term = "HalfPack.three" if name == "pack-bf16" else "HalfPack.five"
        assert term in json.loads(cert.read_bytes())["claim"]
    if name in amdgpu_terms:
        assert amdgpu_terms[name] in json.loads(cert.read_bytes())["claim"]
    if name in bfloat_terms:
        assert bfloat_terms[name] in json.loads(cert.read_bytes())["claim"]
    if "scalable" in result.get("layout", {}):
        factor = result["layout"]["scalable"]
        assert f"rewrite.ScalableValid {factor}" in json.loads(cert.read_bytes())["claim"]
        if witness:
            assert result["vscale"] == 1
    if name == "split-choice":
        assert result["indices"] == [0, 1]
    if name == "wrong-lane":
        assert result["indices"] == [0]
    if name == "freeze-trunc":
        assert "Projected 96 32 outputs" in json.loads(cert.read_bytes())["claim"]
    print(name, result["status"], result.get("replay", ""), flush=True)


# Name, failing output and witness. A fixed witness is the only one, or the driver writes it without a search.
cases = [
    *((op.replace(" ", "-"), 0, Form([8], 1)) for op, _ in flag_cases),
    ("carry-json", None, None),
    ("regroup", None, None),
    ("subvector", None, None),
    ("lane-sign", None, None),
    ("signed-product", None, None),
    ("wrong-product", (0, 1), Form([8] * 2, 2)),
    ("scalable", None, None),
    ("scalable-gep", None, None),
    ("splat-class", None, None),
    ("scalable-guard", None, None),
    ("scalable-overflow", 2, Form([(2, 8)] * 2, 4)),
    *((name, None, None) for name in amdgpu_terms),
    *((name, None, None) for name in bfloat_terms),
    ("pack-bf16", None, None),
    ("pack-f16", None, None),
    ("bitcast-bf16", None, None),
    ("widen-rotr", None, None),
    ("truncate-rotl", None, None),
    ("sdivfix", None, None),
    ("sdivfix-zero", None, None),
    ("sdivfix16", None, None),
    ("sdivfix-sext", None, None),
    ("sdivfix-constant", None, None),
    ("udivfix-zero", None, None),
    ("udivfixsat", None, None),
    ("small-quotient", None, None),
    ("signed-clamp", None, None),
    ("unsigned-clamp", None, None),
    ("zero-expanded", None, None),
    ("freeze-lanes", None, None),
    ("freeze-trunc", None, None),
    ("freeze-shuffle", None, None),
    ("wrong-lane", None, [[0, 1], [[1, 0]]]),
    ("split-choice", None, [["poison", "poison"], [[{"choice": 1}, 0], [{"choice": 1}, 1]]]),
    ("ptr", None, None),
    ("ptrmask-p8", None, None),
    ("ptrmask-index", None, None),
    ("bad-mask", 0, Form([128, 64], 1)),
    ("added", 0, Form([64] * 3, 1)),
    ("tracked", None, None),
    ("ctlz-nonzero", 0, [[0], [[32, None]]]),
    ("pack", None, None),
    ("swapped", (0, 1), Form([16, 16, 16, 32], 2)),
    ("shuffle", None, None),
    ("vector", None, None),
    ("guard", None, None),
    ("dynamic", None, None),
    ("flipped", 2, Form([8] * 8, 4)),
    ("amdgcn", None, None),
    ("mulhi", None, None),
    ("bfe-width", None, None),
    ("wrong-sign", 0, Form([32] * 2, 1)),
    ("convert", None, None),
    ("changed", 1, Form([8], 3)),
    ("reverse", 0, Form([16], 1)),
    ("mixed-nan", 1, [[31745], [[32257, 31745], [31745, 0]]]),
    ("merged", None, None),
    ("knownbits", None, None),
    ("orc-b", None, None),
    ("wrong-byte", 0, Form([32], 1)),
    ("frexp-sext", None, None),
    ("frexp-trunc", None, None),
    ("ldexp-sext", None, None),
    ("med3-nnan", None, None),
    ("bad-exp", 1, Form([16], 2)),
    ("bad-slot", 1, Form([16], 2)),
    ("bad-scale", 0, Form([32, 16], 1)),
    ("normal-bits", None, None),
    ("ubfx-mask", None, None),
    ("wordsym-guard", None, None),
]
with ThreadPoolExecutor(max_workers=5) as pool:
    list(pool.map(check_case, cases))
if sys.argv[1] == "replay":
    tamper(Path("wrong-product.cert"), ["binding", "dag", "nodes", 2, 0], "G_ZEXT")
    tamper(Path("carry-json.cert"), ["binding", "dag", "outputs", 1, 1, 2], 0)
    tamper(Path("nsw-G_TRUNC.cert"), ["binding", "dag", "nodes", 1, 0], "G_ZEXT")
    tamper(Path("scalable.cert"), ["binding", "layout", "scalable"], 4)
    tamper(Path("scalable-gep.cert"), ["claim"], json.loads(Path("scalable.cert").read_bytes())["claim"])
    tamper(Path("scalable-overflow.cert"), ["result", "witness", 0, 0, 1], lambda lane: lane ^ 1)
    tamper(Path("scalable-overflow.cert"), ["result", "witness", 1, 3, 1], 254)
    tamper(Path("scalable-overflow.cert"), ["result", "output"], 1)
    tamper(Path("scalable-overflow.cert"), ["result", "vscale"], 2)
    tamper(Path("readanylane.cert"), ["binding", "dag", "guard"], ["true"])
    tamper(Path("packed-fp8.cert"), ["binding", "dag", "nodes", 1, 2, 3, 2], "00000001")
    tamper(Path("packed-bf8.cert"), ["claim"], json.loads(Path("packed-fp8.cert").read_bytes())["claim"])
    tamper(Path("bf16-add.cert"), ["binding", "dag", "guard"], ["true"])
    tamper(Path("bf16-aarch64.cert"), ["binding", "dag", "model"], "quietPayload")
    tamper(Path("si64-bf16.cert"), ["claim"], json.loads(Path("ui64-bf16.cert").read_bytes())["claim"])
    tamper(Path("pack-bf16.cert"), ["binding", "layout", "inputs", 0, 1], 5)
    tamper(Path("pack-f16.cert"), ["binding", "dag", "nodes", 21, 0], "G_CONSTANT")
    tamper(Path("widen-rotr.cert"), ["binding", "dag", "model"], "truncateRotate")
    tamper(Path("truncate-rotl.cert"), ["claim"], json.loads(Path("widen-rotr.cert").read_bytes())["claim"])
    tamper(Path("sdivfix.cert"), ["binding", "dag", "nodes", 1, 2, 2, 2], "00000007")
    tamper(Path("sdivfix.cert"), ["claim"], json.loads(Path("sdivfix16.cert").read_bytes())["claim"])
    tamper(Path("freeze-shuffle.cert"), ["binding", "dag", "outputs", 1, 1, 1], 1)
    tamper(Path("freeze-trunc.cert"), ["binding", "dag", "low"], 31)
    tamper(Path("split-choice.cert"), ["result", "indices"], [0])
    tamper(Path("ptrmask-index.cert"), ["binding", "layout", "pointer_layout"], "p8:128:128:128:64")
    tamper(Path("ptr.cert"), ["binding", "layout", "pointer_outputs"], [])
    tamper(Path("added.cert"), ["binding", "dag", "nodes", 1, 2, 2], ["in", 2, 64])
    tamper(Path("swapped.cert"), ["result", "witness", 0, 3], lambda index: index ^ 1)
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
