"""Check mixed AArch64 GPR constraints without losing select conditions."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
source = (Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen"
          / "AArch64/GlobalISel/prelegalizercombiner-select.mir")
output = "aarch64-select"

if sys.argv[1] == "prove":
    # Keep the upstream controls. In the extra case the two arms differ,
    # so replacing the select with its true arm is observable.
    text = source.read_text()
    start = text.index("---\nname:")
    first = text[start:text.index("...", start)]
    assert first.count("= G_SELECT") == 1
    first = first.replace("self", "different").replace(", %a, %a", ", %a, %cond_wide")
    text = text.replace("\n...", "\n  define void @different() { ret void }\n...", 1)
    test = Path("select.mir")
    test.write_text(text + "\n" + first + "...\n")
    run = subprocess.run([gm, "verify", "--mir-checks", test, "--strict-ci",
                          "--output", output], stdout=subprocess.PIPE)
    assert run.returncode == 4, run.stdout
    report = json.loads(run.stdout)
    assert report["counts"] == {"PROVED": 4, "REFUTED": 1}
    assert report["runs"][0]["unchangedFunctions"] == [
        "self_not_equivalent_overwrite_w0", "self_not_equivalent_overwrite_w0_implicit"]
    rows = report["runs"][0]["functions"]
    assert rows["different"]["basis"] == "function-refutation"
    assert rows["different"]["witness"] == [[1, 0], [[0, 1]]]
    for name in ("self", "self_with_copy", "self_not_equivalent_different_copies",
                 "self_with_assert_zext"):
        assert rows[name]["theorem"] == "programVerified"
        assert rows[name]["scope"] == "Function"
    test.write_text(test.read_text().replace(":gpr(i32)", ":fpr(i32)"))
    subprocess.check_call([gm, "verify", "--mir-checks", test, "--diff-only",
                           "--output", "select-fpr"], stdout=subprocess.DEVNULL)
    assert json.loads(Path("select-fpr/binding-0.json").read_text())["kind"] == "UNSUPPORTED"
else:
    result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", output]))
    assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
