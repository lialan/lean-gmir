"""Check that a function with a scalable vector has the status UNSUPPORTED and that the other functions of the file keep their answers."""
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
llc = root / ".build/llvm/out/bin/llc"
gm = ".lake/build/bin/gmir"
evidence = Path("scalable-evidence")

# LLVM reads each function. Its value tracking stops the process on the first two.
FACTS = """--- |
  target triple = "aarch64"
  define void @parts() { ret void }
  define void @cast() { ret void }
  define void @scalar() { ret void }
  define void @vector() { ret void }
...
---
name: parts
jumpTable:
  kind: block-address
  entries:
    - id: 0
      blocks: [ '%bb.1', '%bb.2' ]
body: |
  bb.0:
    %0:_(<vscale x 4 x s32>) = G_IMPLICIT_DEF
    %1:_(<vscale x 2 x s32>), %2:_(<vscale x 2 x s32>) = G_UNMERGE_VALUES %0(<vscale x 4 x s32>)
    %3:_(<vscale x 2 x s32>) = G_ADD %1, %2
    G_BR %bb.1

  bb.1:
    G_BR %bb.2

  bb.2:
    RET_ReallyLR
...
---
name: cast
body: |
  bb.0:
    %0:_(<vscale x 4 x s16>) = G_IMPLICIT_DEF
    %wide:_(<vscale x 4 x s32>) = G_ZEXT %0(<vscale x 4 x s16>)
    RET_ReallyLR
...
---
name: scalar
body: |
  bb.0:
    liveins: $w0
    %0:_(s32) = COPY $w0
    %1:_(s32) = G_CONSTANT i32 15
    %2:_(s32) = G_AND %0, %1
    $w0 = COPY %2(s32)
    RET_ReallyLR implicit $w0
...
---
name: vector
body: |
  bb.0:
    %0:_(<vscale x 4 x s32>) = G_IMPLICIT_DEF
    %1:_(s32) = G_CONSTANT i32 15
    %2:_(<vscale x 4 x s32>) = G_SPLAT_VECTOR %1(s32)
    %3:_(<vscale x 4 x s32>) = G_AND %0, %2
    RET_ReallyLR
...
"""
PARTS = "LLVM cannot track the value of %1 through G_UNMERGE_VALUES with the scalable type <vscale x 4 x s32>"
CAST = "LLVM cannot track the value of %wide through G_ZEXT with the scalable type <vscale x 4 x s16>"
LOW = "0" * 28 + "????"
V = "<vscale x 4 x s32>"


def function(name, result, *body):
    register = "$x0" if "$x0" in body[0] else "$w0"
    return "\n".join(["---", f"name: {name}", "body: |", "  bb.0:", f"    liveins: {register}", *(f"    {line}" for line in body),
                      f"    $w0 = COPY {result}(s32)", "    RET_ReallyLR implicit $w0", "...", ""])


def program(new):
    first, second = ("%2", "%4") if new else ("%4", "%2")
    return """--- |
  target triple = "aarch64"
  define i32 @add(i32 %x) #0 { ret i32 %x }
  define i32 @split(i32 %x) #0 { ret i32 %x }
  define i32 @load(ptr %x) #0 { ret i32 0 }
  define i32 @scalar(i32 %x) { ret i32 %x }
  attributes #0 = { "target-features"="+sve" }
...
""" + function(
        "add", "%e", "%0:_(s32) = COPY $w0", f"%2:_({V}) = G_SPLAT_VECTOR %0(s32)", f"%4:_({V}) = G_IMPLICIT_DEF",
        f"%5:_({V}) = G_ADD {first}, {second}", "%i:_(s64) = G_CONSTANT i64 0", f"%e:_(s32) = G_EXTRACT_VECTOR_ELT %5({V}), %i(s64)"
    ) + function(
        "split", "%e", "%0:_(s32) = COPY $w0", f"%2:_({V}) = G_SPLAT_VECTOR %0(s32)",
        f"%3:_(<vscale x 2 x s32>), %4:_(<vscale x 2 x s32>) = G_UNMERGE_VALUES %2({V})", "%i:_(s64) = G_CONSTANT i64 0",
        f"%e:_(s32) = G_EXTRACT_VECTOR_ELT {'%4' if new else '%3'}(<vscale x 2 x s32>), %i(s64)"
    ) + function(
        "load", "%r", "%0:_(p0) = COPY $x0", f"%2:_({V}) = G_LOAD %0(p0) :: (load ({V}))", "%i:_(s64) = G_CONSTANT i64 0",
        f"%e:_(s32) = G_EXTRACT_VECTOR_ELT %2({V}), %i(s64)", f"%o:_(s32) = G_CONSTANT i32 {int(new)}", "%r:_(s32) = G_OR %e, %o"
    ) + function(
        "scalar", "%1", "%0:_(s32) = COPY $w0", "%o:_(s32) = G_CONSTANT i32 1",
        "%1:_(s32) = " + ("G_SHL %0, %o(s32)" if new else "G_ADD %0, %0"))


def run(*args, code):
    result = subprocess.run([gm, *args], capture_output=True, text=True)
    assert result.returncode == code, (args, result.returncode, result.stdout[:2000], result.stderr[:2000])
    return json.loads(result.stdout)


def analyze(*options, code):
    report = run("analyze", "facts.mir", "--llc", llc, "--mattr", "+sve", *options, code=code)
    assert report["status"] == ("UNSUPPORTED" if code else "ANALYZED"), report
    return report


if __name__ == "__main__" and sys.argv[1] == "prove":
    Path("facts.mir").write_text(FACTS)
    # Only the floating-point facts look through a cast.
    for options, unsupported in (((), {"parts": PARTS, "cast": CAST}), (("--integer-only",), {"parts": PARTS})):
        functions = analyze(*options, code=3)["functions"]
        assert functions.keys() == {"parts", "cast", "scalar", "vector"}
        assert {name: item["reason"] for name, item in functions.items() if item.get("status") == "UNSUPPORTED"} == unsupported
        assert functions["scalar"]["registers"]["%2"]["KnownBits"] == functions["vector"]["registers"]["%3"]["KnownBits"] == LOW
    # The exit code is about the selected function.
    assert analyze("--function", "scalar", code=0)["functions"].keys() == {"scalar"}
    Path("rewrite.mir").write_text("%r:_(s32) = G_ADD %x(s32), i32 0\nret %r\n=>\nret %x\n")
    assert analyze("--function", "cast", "--rewrite", "rewrite.mir", code=3)["reason"] == CAST

    Path("scalable-before.mir").write_text(program(False))
    Path("scalable-after.mir").write_text(program(True))
    rows = run("diff", "scalable-before.mir", "scalable-after.mir", "--output", evidence, code=0)["runs"][0]["functions"]
    assert {name: (row["status"], row.get("reason")) for name, row in rows.items()} == {
        "add": ("UNSUPPORTED", f"G_SPLAT_VECTOR: the scalable type {V} has no model"),
        "split": ("UNSUPPORTED", f"G_SPLAT_VECTOR: the scalable type {V} has no model"),
        "load": ("UNSUPPORTED", f"G_LOAD: the scalable type {V} has no model"),
        "scalar": ("PROVED", None)}, rows
elif __name__ == "__main__":
    assert run("replay", "--strict", "--evidence", evidence, code=0)["status"] == "ACCEPTED"
