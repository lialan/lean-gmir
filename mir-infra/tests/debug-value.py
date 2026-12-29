"""Check debug markers, original instruction indices and executable observations."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
source = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/AArch64/GlobalISel"
positive = Path("debug-pass")
negative = Path("debug-counterexample")

if sys.argv[1] == "prove":
    result = json.loads(subprocess.check_output(
        [gm, "pass", source / "combine-inttoptr-ptrtoint.mir", "--strict-ci",
         "--output", positive]))
    assert result["counts"] == {"PROVED": 2}
    for run in result["runs"]:
        row = run["functions"]["test_combine_inttoptr_same_addressspace"]
        assert row["scope"] == "Function" and row["pairCheck"] == "pass"
        assert row["direction"] == "new_refines_old" and row["status"] == "PROVED"
    debug = positive / "run-1"
    binding = json.loads((debug / "binding-0.json").read_text())
    analysis = json.loads((debug / "machine.json").read_text())["pairs"][0]["analysis"]
    for index, side in enumerate(("old", "new")):
        owners = analysis[side]["owner"]
        markers = [i for i, owner in enumerate(owners) if owner == "debug"]
        assert len(markers) == 4 and markers[-1] == len(owners) - 1
        assert [entry[0] for entry in binding["sourceMap"][index]] == list(range(len(owners)))
        assert [entry[0] for entry in binding["sourceMap"][index] if entry[1] == "debug"] == markers
        program = binding["programs"][index]
        assert program["terminal"] == "fallthrough"
        assert [op[0] for op in program["insts"]] == [i for i in range(len(owners)) if i not in markers]

    # Include a physical debug read between the output COPY and the return.
    before, after = Path("debug-before.mir"), Path("debug-after.mir")
    Path("debug-input.mir").write_text("""--- |
  target triple = "aarch64"
  define void @changed() { ret void }
...
---
name: changed
body: |
  bb.0:
    liveins: $w0
    %0:_(i32) = COPY $w0
    %1:_(i32) = G_CONSTANT i32 3
    %2:_(i32) = G_ADD %0, %1
    $w0 = COPY %2
    RET_ReallyLR implicit $w0
...
""")
    subprocess.run([".build/mir/mir-llc", "-debugify-and-strip-all-safe=0",
                    "-run-pass=mir-debugify", "-verify-machineinstrs", "debug-input.mir",
                    "-o", before], check=True)
    text = before.read_text()
    assert "DBG_VALUE $w0" in text
    after.write_text(text.replace("G_CONSTANT i32 3", "G_CONSTANT i32 4"))
    run = subprocess.run([gm, "diff", before, after, "--forward", "--strict-ci",
                          "--output", negative], stdout=subprocess.PIPE)
    assert run.returncode == 4, run.stdout
    row = json.loads(run.stdout)["runs"][0]["functions"]["changed"]
    assert row["status"] == "REFUTED" and row["scope"] == "Function"
    assert row["direction"] == "new_refines_old"
    (value,), ((old, new),) = row["witness"]
    assert old == (value + 3) % 2**32 and new == (value + 4) % 2**32
else:
    for path, verdict in ((positive, "PROVED"), (negative, "REFUTED")):
        result = json.loads(subprocess.check_output(
            [gm, "replay", "--strict", "--evidence", path]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
        assert result["summary"]["verdict"] == verdict
