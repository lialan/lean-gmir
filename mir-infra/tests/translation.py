"""Check IRTranslator output without analysis Python or search on replay."""
import json
from pathlib import Path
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
        inputs, outputs = row[refuted]["witness"]
        assert outputs == [[inputs[0] & 0xffffffff, None]]
    source.unlink()

    gep = SOURCE.with_name("translate-gep.ll")
    translate(gep, dump)
    report = run("validate", gep, dump, "--output", "gep")
    assert report["functions"]["translate_element_size1"]["status"] == "PROVED"
    assert report["summary"]["discovered"] == 9 and report["summary"]["proven"] >= 7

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
    source.unlink()
    dump.unlink()


def replay():
    assert not Path(".build/mir/mir").exists()
    for name in ("translated", "trunc", "bad-trunc", "gep", "bad-stride"):
        args = ["replay", "--strict", "--evidence", name]
        report = run(*args)
        assert report["status"] == "ACCEPTED" and report["libraryChecks"] == 1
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
