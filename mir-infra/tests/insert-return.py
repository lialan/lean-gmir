"""Check scalable insert returns, including lane bounds and implicit-def choices."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
evidence = Path("insert-return")


def program(new):
    bodies = []
    for name, lane in (("legalized", 0), ("changed", 1), ("outside", -1), ("extra", 0), ("copied", 0), ("split", 0)):
        value = "true" if new else "false"
        operand = f"G_CONSTANT i1 {value}"
        if name == "legalized" and new:
            operand = "G_TRUNC %4"
        extra = ""
        if name == "extra" and new:
            extra = "    %5:_(<vscale x 1 x s1>) = G_IMPLICIT_DEF\n"
        # The registers have no fixed shape. The report must have a reason, not a crash.
        if name == "copied":
            extra = "    %5:_(<vscale x 1 x s1>) = COPY %0\n"
        if name == "split":
            extra = "    %5:_(<vscale x 1 x s1>) = G_UNMERGE_VALUES %0(<vscale x 1 x s1>)\n"
        bodies.append(f"""---
name: {name}
tracksRegLiveness: true
body: |
  bb.0:
    %0:_(<vscale x 1 x s1>) = G_IMPLICIT_DEF
{extra}    %4:_(s64) = G_CONSTANT i64 0
    %1:_(s1) = {operand}
    %2:_(s64) = G_CONSTANT i64 {lane}
    %3:_(<vscale x 1 x s1>) = G_INSERT_VECTOR_ELT %0, %1, %2
    $v0 = COPY %3
    PseudoRET implicit $v0
...
""")
    return """--- |
  target triple = "riscv64"
  define void @legalized() #0 { unreachable }
  define void @changed() #0 { unreachable }
  define void @outside() #0 { unreachable }
  define void @extra() #0 { unreachable }
  define void @copied() #0 { unreachable }
  define void @split() #0 { unreachable }
  attributes #0 = { "target-features"="+v" }
...
""" + "".join(bodies)


if sys.argv[1] == "prove":
    before, after = Path("insert-before.mir"), Path("insert-after.mir")
    before.write_text(program(False))
    after.write_text(program(True))
    run = subprocess.run([gm, "diff", before, after, "--forward", "--strict-ci",
                          "--output", evidence], capture_output=True)
    assert run.returncode == 4, (run.stdout, run.stderr)
    rows = json.loads(run.stdout)["runs"][0]["functions"]
    assert rows["legalized"]["status"] == "PROVED"
    assert rows["extra"]["status"] == "UNSUPPORTED"
    for name in ("copied", "split"):
        assert rows[name]["status"] == "UNSUPPORTED"
        assert rows[name]["reason"] == "unsupported scalable insert operand"
    # A scalar difference alone cannot refute the whole returned vector.
    assert rows["outside"]["status"] == "UNKNOWN"
    row = rows["changed"]
    assert row["status"] == "REFUTED" and row["scope"] == "Function"
    assert row["composition"] == "scalable-insert" and row["exit"] == "V0"
    assert row["insert"] == {"factor": 1, "element": 1, "index": 64}
    assert row["vscale"] == 2 and row["lane"] == 1
    assert row["witness"] == [[], [[0, 1], [1, 1]]]
else:
    replay = [gm, "replay", "--strict", "--evidence", evidence]
    result = json.loads(subprocess.check_output(replay, stderr=subprocess.PIPE))
    assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
    report = json.loads((evidence / "report.json").read_bytes())
    index = report["runs"][0]["functions"]["changed"]["index"]
    path = evidence / f"binding-{index}.json"
    original = path.read_text()
    assert '"factor":1' in original
    path.write_text(original.replace('"factor":1', '"factor":2'))
    try:
        rejected = subprocess.run(replay, capture_output=True)
        assert rejected.returncode == 2 and b"binding" in rejected.stderr
    finally:
        path.write_text(original)
