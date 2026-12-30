"""Only accept inert defaults for newer target-specific MIR fields."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
for arch, defaults in (
    ("aarch64", {"hasExplicitWinCFIRanges": "false"}),
    ("x86_64", {"aceProgModel": "None", "hasVAStartSaveXMMRegs": "false"}),
):
    if sys.argv[1] == "replay":
        result = subprocess.check_output([gm, "replay", "--strict", "--evidence", arch])
        assert json.loads(result)["status"] == "ACCEPTED"
        continue
    for key in (None, *defaults, "unrecognizedField"):
        fields = defaults.copy()
        if key:
            fields[key] = "Unknown" if key == "aceProgModel" else "true"
        info = "".join(f"  {k}: {v}\n" for k, v in fields.items())
        name = f"{arch}-{key}" if key else arch
        path = Path(name + ".mir")
        path.write_text(f"""--- |
  target triple = "{arch}-unknown-linux-gnu"
  define void @probe() {{ ret void }}
...
---
name: probe
machineFunctionInfo:
{info}body: |
  bb.0:
    %0:_(s32) = G_CONSTANT i32 1
...
""")
        result = subprocess.run([gm, "diff", path, path, "--diff-only", "--output", name],
                                capture_output=True, text=True)
        if key:
            assert result.returncode == 2 and "LLVM_YAML_INPUT" in result.stderr, result
        else:
            assert result.returncode == 0, result
            assert json.loads(result.stdout)["counts"] == {"NO_GMIR_CHANGE": 1}
