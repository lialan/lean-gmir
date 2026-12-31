"""Check a load that becomes wider inside an aligned block.

AMDGPU makes this change: `shouldWidenLoad` (AMDGPULegalizerInfo.cpp) and `WidenMMOToS32` (AMDGPURegBankLegalizeRules.cpp).
So the bytes that only the new side reads are no counterexample, if the new load is one that these two places can make. A
wrong value stays a counterexample, and so does each load outside this rule."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
evidence = Path("wide-load-evidence")
P, R, N = "PROVED", "REFUTED", "UNKNOWN"
REASON = ("no proof, and no counterexample in which the new side can read the aligned block of a load: AMDGPU can read more bytes "
          "than the old side reads")
HEAD = """--- |
  target datalayout = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-n32:64-S32-A5-G1"
  target triple = "amdgcn-amd-amdhsa"
"""
TAIL = """  attributes #0 = { "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }
...
"""


def load(bits, align, space=1):
    return f"%a:_(i{bits}) = G_LOAD %p(p{space}) :: (load (s{bits}), align {align}, addrspace {space})"


def low(bits, wide=None):
    """The low bits of %a, or of the wider %a that the new side loads."""
    if wide == 64:
        return ["%t:_(i32) = G_TRUNC %a(i64)", "%r:_(i32) = COPY %t(i32)"] if bits >= 32 else ["%t:_(i16) = G_TRUNC %a(i64)", "%r:_(i32) = G_ZEXT %t(i16)"]
    if wide == 32:
        return [f"%m:_(i32) = G_CONSTANT i32 {2 ** bits - 1}", "%r:_(i32) = G_AND %a, %m"]
    return [f"%r:_(i32) = G_ZEXT %a(i{bits})"] if bits < 32 else [f"%r:_(i32) = G_TRUNC %a(i{wide or bits})"]


WORD = [load(32, 4), *low(16, 32)]
STORE = "G_STORE %x(i32), %q(p1) :: (store (s32), addrspace 1)"
# The old side, the new side, the address space, the status and the end of the new side in the counterexample.
CASES = {
    # LLVM makes these changes.
    "byte": ([load(8, 4), *low(8)], [load(32, 4), *low(8, 32)], 1, N, None),
    "half": ([load(16, 4), *low(16)], WORD, 1, N, None),
    "constant": ([load(16, 4, 4), *low(16)], [load(32, 4, 4), *low(16, 32)], 4, N, None),
    "three": ([load(24, 4), *low(24)], [load(32, 4), *low(24, 32)], 1, N, None),
    "local": ([load(24, 4, 3), *low(24)], [load(32, 4, 3), *low(24, 32)], 3, N, None),
    "six": ([load(48, 8), *low(48)], [load(64, 8), *low(48, 64)], 1, N, None),
    "private": ([load(24, 4, 5), *low(24)], [load(32, 4, 5), *low(24, 32)], 5, N, None),
    "stored": ([load(16, 4), STORE, *low(16)], [load(32, 4), STORE, *low(16, 32)], 1, N, None),
    # The value is wrong for a memory in which each side can read all its bytes.
    "value": ([load(16, 4), *low(16)], [load(32, 4), "%r:_(i32) = COPY %a(i32)"], 1, R, "returns"),
    "stored_value": ([load(16, 4), STORE, *low(16)], [load(32, 4), STORE, "%r:_(i32) = COPY %a(i32)"], 1, R, "returns"),
    # The alignment is smaller than the new size.
    "unaligned": ([load(16, 2), *low(16)], [load(32, 2), *low(16, 32)], 1, R, "undefined"),
    "six_unaligned": ([load(48, 4), *low(48)], [load(64, 4), *low(48, 64)], 1, R, "undefined"),
    # The new load needs a larger alignment.
    "stronger": ([load(16, 4), *low(16)], [load(32, 8), *low(16, 32)], 1, R, "undefined"),
    # LLVM does not make a load of local memory wider if its size is a power of two.
    "local_half": ([load(16, 4, 3), *low(16)], [load(32, 4, 3), *low(16, 32)], 3, R, "undefined"),
    # A subtarget with a load of 16 bytes in these two address spaces also has a load of 12 bytes, so LLVM keeps it.
    "local_twelve": ([load(96, 16, 3), *low(96)], [load(128, 16, 3), *low(96, 128)], 3, R, "undefined"),
    "flat_twelve": ([load(96, 16, 0), *low(96)], [load(128, 16, 0), *low(96, 128)], 0, R, "undefined"),
    # The new load is wider than the next power of two.
    "too_wide": ([load(16, 16), *low(16)], [load(64, 16), *low(16, 64)], 1, R, "undefined"),
    # The new side reads fewer bytes. Its other direction is "half".
    "narrower": (WORD, [load(16, 4), *low(16)], 1, P, None),
}


def module(side):
    names = "".join(f"  define void @{name}() #0 {{\n    unreachable\n  }}\n" for name in CASES)
    text = HEAD + names + TAIL
    for name, case in CASES.items():
        register = "$vgpr0" if case[2] in (3, 5) else "$vgpr0_vgpr1"
        live = [f"%p:_(p{case[2]}) = COPY {register}"]
        if STORE in case[side]:
            live += ["%x:_(i32) = COPY $vgpr3", "%q:_(p1) = COPY $vgpr4_vgpr5"]
        body = ["liveins: " + ", ".join(line.split("COPY ")[1] for line in live), *live, *case[side], "$vgpr2 = COPY %r(i32)",
                "S_ENDPGM 0, implicit $vgpr2"]
        text += f"---\nname: {name}\ntracksRegLiveness: true\nbody: |\n  bb.0:\n" + "".join(f"    {line}\n" for line in body) + "...\n"
    return text


def run(*args, code):
    result = subprocess.run([gm, *args], capture_output=True, text=True)
    assert result.returncode == code, (args, result.returncode, result.stdout[:3000], result.stderr[:3000])
    return json.loads(result.stdout) if result.stdout else result.stderr


if __name__ == "__main__" and sys.argv[1] == "prove":
    for name, side in (("wide-old.mir", 0), ("wide-new.mir", 1)):
        Path(name).write_text(module(side))
    report = run("diff", "wide-old.mir", "wide-new.mir", "--strict-ci", "--output", evidence, code=4)
    rows = report["runs"][0]["functions"]
    assert set(rows) == set(CASES), rows
    for name, (_, _, _, status, end) in CASES.items():
        row = rows[name]
        assert row["forwardStatus"] == status, (name, row)
        # Only "narrower" has a wider load in the other direction.
        if name == "narrower":
            assert (row["reverse"]["status"], row["reverse"]["reason"]) == (N, REASON), row
        elif end != "returns":
            assert row["reverse"]["status"] in (P, N), row
        if status == N:
            assert row["reason"] == REASON, row
        if status == R:
            assert row["ends"] == {"old": "returns", "new": end}, row
            assert row["witness"], row

if __name__ == "__main__" and sys.argv[1] == "replay":
    report = run("replay", "--strict", "--evidence", evidence, code=0)
    assert (report["status"], report["summary"]["verdict"]) == ("ACCEPTED", "REFUTED"), report
    # The rule comes from the target, so the evidence cannot lose it.
    binding = min(path for path in evidence.glob("binding-*.json") if '"alignedBlocks":true' in path.read_text())
    text = binding.read_text()
    changed = json.loads(text)
    del changed["alignedBlocks"]
    binding.write_text(json.dumps(changed, sort_keys=True, separators=(",", ":")) + "\n")
    run("replay", "--strict", "--evidence", evidence, code=2)
    binding.write_text(text)
