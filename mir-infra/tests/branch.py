"""A branch inversion must preserve the active lanes at each ballot."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
out = Path("branch")
predicates = {"eq": "ne", "slt": "sge", "sle": "sgt", "ult": "uge", "ule": "ugt"}


def program(name, pred, taken, other, vote="%vote", result="%late"):
    return f"""---
name: {name}
body: |
  bb.0:
    successors: %bb.1, %bb.2
    liveins: $vgpr0, $vgpr1
    %x:_(i32) = COPY $vgpr0
    %y:_(i32) = COPY $vgpr1
    %vote:_(i1) = G_TRUNC %x(i32)
    %early:_(i64) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.ballot), %vote(i1)
    %guard:_(i1) = G_ICMP intpred({pred}), %x(i32), %y
    G_BRCOND %guard(i1), %bb.{taken}
    G_BR %bb.{other}

  bb.1:
    %late:_(i64) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.ballot), {vote}(i1)
    S_ENDPGM 0, implicit {result}(i64)

  bb.2:
    S_ENDPGM 0, implicit %early(i64)
...
"""


def module(bodies):
    decls = "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in bodies)
    return ('--- |\n  target triple = "amdgcn-amd-amdhsa"\n' + decls +
            '  attributes #0 = { "target-cpu"="gfx900" }\n...\n' + "".join(bodies.values()))


if sys.argv[1] == "prove":
    old, new = Path("branch-old.mir"), Path("branch-new.mir")
    old.write_text(module({p: program(p, p, 1, 2) for p in predicates}))
    new.write_text(module({p: program(p, q, 2, 1) for p, q in predicates.items()}))
    cmd = [gm, "diff", old, new]
    report = json.loads(subprocess.check_output(cmd + ["--strict-ci", "--output", out]))
    assert report["counts"] == {"PROVED": len(predicates)}, report
    for p, q in predicates.items():
        row = report["runs"][0]["functions"][p]
        assert row["basis"] == "two-function-theorems" and row["scope"] == "Function"
        assert row["composition"] == "branch-context"
        assert row["old"] == [p, 1, 2] and row["new"] == [q, 2, 1]
    invalid = {"reuse": program("reuse", "ne", 2, 1, vote="%guard"),
               "wrong": program("wrong", "ne", 1, 2),
               "predicate": program("predicate", "sge", 2, 1),
               "ballot": program("ballot", "ne", 2, 1, result="%early")}
    old.write_text(module({n: program(n, "eq", 1, 2, vote="%guard" if n == "reuse" else "%vote")
                           for n in invalid}))
    new.write_text(module(invalid))
    subprocess.check_call(cmd + ["--diff-only", "--output", "unsafe"], stdout=subprocess.DEVNULL)
    for i in range(len(invalid)):
        assert json.loads(Path(f"unsafe/binding-{i}.json").read_text())["kind"] == "UNSUPPORTED"
else:
    replay = [gm, "replay", "--strict", "--evidence", out]
    report = json.loads(subprocess.check_output(replay))
    assert report["status"] == "ACCEPTED" and report["libraryChecks"] == 1
    binding = out / "binding-0.json"
    original = binding.read_text()
    forged = json.loads(original)
    forged["new"][1:] = [1, 2]
    binding.write_text(json.dumps(forged))
    bad = subprocess.run(replay, capture_output=True)
    binding.write_text(original)
    assert bad.returncode != 0 and b"binding-0.json" in bad.stderr, bad
