"""Check IRTranslator output without analysis Python or search on replay."""
import json
from pathlib import Path
import re
import subprocess
import sys

LLVM = Path(__file__).resolve().parents[2] / ".build/llvm"
SOURCE = LLVM / "src/llvm/test/CodeGen/AArch64/GlobalISel/irtranslator-nneg-disjoint.ll"


def run(*args, code=0, error=None):
    result = subprocess.run([".lake/build/bin/gmir", *args], capture_output=True, timeout=2400)
    if error:
        assert result.returncode and error in result.stderr, (args, result.stderr)
        return
    assert result.returncode == code, (args, result.returncode, result.stderr[-2000:])
    return json.loads(result.stdout)


def translate(source, dump):
    subprocess.run([LLVM / "out/bin/llc", "-mtriple=aarch64-linux-gnu", "-O0",
                    "-stop-after=ir-translator", "-global-isel", source, "-o", dump], check=True)


def prove():
    dump = Path("translated.mir")
    translate(SOURCE, dump)
    report = run("validate", SOURCE, dump, "--strict-ci", "--output", "translated")
    assert report["counts"] == {"PROVED": 9}, report
    names = {"call_add"} | {"call_" + neg + flag + suffix
                           for neg in ("", "not_") for flag in ("disjoint", "nneg")
                           for suffix in ("", "_vector")}
    assert set(report["functions"]) == names
    for name, row in report["functions"].items():
        for direction in ("forward", "reverse"):
            assert row[direction]["status"] == "PROVED" and row[direction]["replay"] == "ACCEPTED"
        text = (Path("translated") / row["rewrite"]).read_text()
        for flag in ("disjoint", "nneg"):
            assert text.count(flag + " ") == (2 if name.startswith("call_" + flag) else 0)

    trunc = SOURCE.with_name("irtranslator-trunc.ll")
    translate(trunc, dump)
    report = run("validate", trunc, dump, "--strict-ci", "--output", "trunc")
    assert report["counts"] == {"PROVED": 6}, report
    for name, flags in {"no_flags": "", "nsw_flags": "nsw ", "nuw_flags": "nuw ",
                        "all_flags": "nuw nsw ", "noop_signed_vector": "nsw ",
                        "noop_unsigned_vector": "nuw "}.items():
        row = report["functions"]["call_trunc_" + name]
        text = (Path("trunc") / row["rewrite"]).read_text()
        assert text.count(" = " + flags + "G_TRUNC ") == 2, text
        for direction in ("forward", "reverse"):
            assert row[direction]["status"] == "PROVED" and row[direction]["replay"] == "ACCEPTED"

    source = Path("promise.ll")
    source.write_text("""define i32 @unsigned(i64 %input) {
  %result = trunc nuw i64 %input to i32
  ret i32 %result
}
define i32 @plain(i64 %input) {
  %result = trunc i64 %input to i32
  ret i32 %result
}
""")
    translate(source, dump)
    text = dump.read_text().replace(" = G_TRUNC ", " = nsw G_TRUNC ")
    dump.write_text(text.replace(" = nuw G_TRUNC ", " = G_TRUNC "))
    report = run("validate", source, dump, "--output", "bad-trunc", "--strict-ci", code=4)
    assert report["counts"] == {"REFUTED": 2}, report
    for name, proved, refuted in (("unsigned", "forward", "reverse"), ("plain", "reverse", "forward")):
        row = report["functions"][name]
        assert row[proved]["status"] == "PROVED" and row[refuted]["status"] == "REFUTED"
        assert row[proved]["replay"] == row[refuted]["replay"] == "ACCEPTED"
        _, [(old, new)] = row[refuted]["witness"]
        # The flag makes only the new result poison.
        assert old is not None and new is None
    source.unlink()

    gep = SOURCE.with_name("translate-gep.ll")
    translate(gep, dump)
    report = run("validate", gep, dump, "--strict-ci", "--output", "gep")
    assert report["counts"] == {"PROVED": 9}, report
    for row in report["functions"].values():
        for direction in ("forward", "reverse"):
            assert row[direction]["status"] == "PROVED" and row[direction]["replay"] == "ACCEPTED"
    row = report["functions"]["vec_gep_scalar_base"]
    text = (Path("gep") / row["rewrite"]).read_text()
    assert text.count("nusw inbounds G_PTR_ADD") == text.count("nsw G_MUL") == 2
    for direction in ("forward", "reverse"):
        layout = row[direction]["layout"]
        base, = layout["pointer_inputs"]
        assert layout["inputs"][1:] == [[base + suffix, 1, 64] for suffix in ("", ".lo", ".hi")]
    row = report["functions"]["vector_gep_v4i32"]
    for direction in ("forward", "reverse"):
        check = row[direction]
        assert check["status"] == "PROVED" and check["replay"] == "ACCEPTED"
        assert check["layout"]["outputs"] == [[4, 64]]

    source = Path("global.ll")
    source.write_text("@base = external global [8 x i32]\n@other = external global [8 x i32]\n" + "".join(
        f"""define ptr @{name}(i64 %x) {{
  %p = getelementptr inbounds [8 x i32], ptr @base, i64 {index}, i64 %x
  ret ptr %p
}}
""" for name, index in (("different", 0), ("offset", 0), ("nonzero", 1))))
    translate(source, dump)
    text = dump.read_text().replace("G_GLOBAL_VALUE @base", "G_GLOBAL_VALUE @other", 1)
    dump.write_text(text.replace("G_GLOBAL_VALUE @base", "G_GLOBAL_VALUE @base + 4", 1))
    report = run("validate", source, dump, "--strict-ci", "--output", "bad-global", code=3)
    assert report["counts"] == {"UNSUPPORTED": 3}, report
    for name in ("different", "offset"):
        assert report["functions"][name]["reason"] == "unmatched global address"
    assert report["functions"]["nonzero"]["reason"] == "unsupported GEP"
    source.unlink()

    source = Path("split.ll")
    source.write_text("""define <4 x i64> @wide(<4 x i64> %x, <4 x i64> %y) {
  %val = xor <4 x i64> %x, %y
  ret <4 x i64> %val
}
define <8 x i32> @words(<8 x i32> %x) {
  ret <8 x i32> %x
}
""")
    translate(source, dump)
    text, changed = re.subn(
        r"(\$q0 = COPY )(%[0-9]+)(\(<2 x i64>\)\s+\$q1 = COPY )(%[0-9]+)",
        r"\1\4\3\2", dump.read_text())
    assert changed == 1
    dump.write_text(text)
    report = run("validate", source, dump, "--output", "bad-split", "--strict-ci", code=4)
    assert report["counts"] == {"REFUTED": 1, "PROVED": 1}, report
    for direction in ("forward", "reverse"):
        assert report["functions"]["words"][direction]["status"] == "PROVED"
        check = report["functions"]["wide"][direction]
        assert check["status"] == "REFUTED" and check["replay"] == "ACCEPTED"
        inputs, outputs = check["witness"]
        lanes = [x ^ y for x, y in zip(inputs[:4], inputs[4:])]
        swapped = lanes[2:] + lanes[:2]
        assert lanes != swapped
        if direction == "reverse":
            lanes, swapped = swapped, lanes
        assert outputs == [[x, y] for x, y in zip(lanes, swapped)]
    source.unlink()

    source = Path("stride.ll")
    source.write_text("""define <vscale x 2 x ptr> @stride(<vscale x 2 x ptr> %p) {
  %q = getelementptr {i8, i64}, <vscale x 2 x ptr> %p, i64 1
  ret <vscale x 2 x ptr> %q
}
""")
    dump.write_text("""--- |
  target triple = "aarch64"
  target datalayout = "e-i64:64"
...
---
name: stride
body: |
  bb.0:
    %0:_(<vscale x 2 x p0>) = COPY $z0
    %1:_(i64) = G_CONSTANT i64 12
    %2:_(<vscale x 2 x i64>) = G_SPLAT_VECTOR %1(i64)
    %3:_(<vscale x 2 x p0>) = G_PTR_ADD %0, %2
    $z0 = COPY %3(<vscale x 2 x p0>)
    RET_ReallyLR implicit $z0
...
""")
    report = run("validate", source, dump, "--output", "bad-stride", "--strict-ci", code=4)
    assert report["counts"] == {"REFUTED": 1}
    row = report["functions"]["stride"]
    for direction in ("forward", "reverse"):
        assert row[direction]["status"] == "REFUTED" and row[direction]["replay"] == "ACCEPTED"
        assert row[direction]["witness"]
    # With this alignment the size of the struct is 12. LLVM gives i64 the alignment of 8 bytes for the triple.
    dump.write_text(dump.read_text().replace("e-i64:64", "e-i64:32"))
    row = run("validate", source, dump, "--output", "bad-alignment", "--strict-ci", code=3)["functions"]["stride"]
    assert row == {"status": "UNSUPPORTED", "reason":
                   "the data layout of the file contradicts the target triple: the alignment of a type"}, row
    source.unlink()
    dump.unlink()


def replay():
    assert not Path(".build/mir/mir").exists()
    for name in ("translated", "trunc", "bad-trunc", "gep", "bad-split", "bad-stride"):
        args = ["replay", "--strict", "--evidence", name]
        report = run(*args)
        assert report["status"] == "ACCEPTED" and report["libraryChecks"] == 1
    report = run("replay", "--strict", "--evidence", "bad-global")
    assert report["status"] == "ACCEPTED" and report["summary"]["unsupported"] == 3
    assert report["libraryChecks"] == 0
    path = Path("bad-stride/target.mir")
    original = path.read_text()
    path.write_text(original.replace("i64 12", "i64 16"))
    run(*args, error=b"mismatched request.json")
    path.write_text(original)
    cert = next(path.parent.glob("*.gmir"))
    text = cert.read_text()
    digest = json.loads(text)["forward"]["rewriteHash"]
    cert.write_text(text.replace(digest, "0" * 64, 1))
    run(*args, error=b"rewrite binding, source or model mismatch")


if sys.argv[1] == "prove":
    prove()
else:
    replay()
