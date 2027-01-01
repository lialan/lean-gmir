"""Check functions before and after AArch64 register bank selection."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
evidence = Path("aarch64-banks")
P, R, U = "PROVED", "REFUTED", "UNSUPPORTED"
BEFORE, AFTER = {"legalized": "true"}, {"legalized": "true", "regBankSelected": "true"}
PROPERTIES = "the two sides have different machine function properties"
BANK = "requires integer LLT and modeled bank"
TWO = ["%0:_(i32) = COPY $w0", "%1:_(i32) = COPY $w1"]
ADD = [*TWO, "%2:_(i32) = G_ADD %0, %1", "$w0 = COPY %2(i32)"]
BYTE = ["%0:_(i8) = G_CONSTANT i8 {}", "%1:_(i32) = G_ZEXT %0(i8)", "$w0 = COPY %1(i32)"]
WORD = ["%2:_(i32) = G_CONSTANT i32 {}", "%0:_(i8) = G_TRUNC %2(i32)", *BYTE[1:]]
CAST = [*TWO, "%2:_(f32) = G_BITCAST %0(i32)", "$s0 = COPY %2(f32)"]
CROSS = [*TWO, "%3:fpr(i32) = COPY %{}(i32)", "%2:fpr(f32) = G_BITCAST %3(i32)", "$s0 = COPY %2(f32)"]
LANES = ["%0:_(<4 x i32>) = COPY $q0", "%1:_(<4 x i32>) = COPY $q1", "%2:_(<4 x i32>) = G_{} %0, %1", "$q0 = COPY %2(<4 x i32>)"]
POINTER = ["%0:_(p0) = COPY $x0", "$x0 = COPY %0(p0)"]
MOVE = ["%0:gpr(p0) = COPY $x0", "%1:fpr(p0) = COPY %0(p0)", "$x0 = COPY %1(p0)"]
STORE = ["%0:_(p0) = COPY $x0", "%1:_(i64) = COPY $x1", "G_STORE %1(i64), %0(p0) :: (store (i64))"]
SPILL = ["%0:gpr(p0) = COPY $x0", "%1:gpr(i64) = COPY $x1", "%2:fpr(i64) = COPY %{}(i64)", "G_STORE %2(i64), %0(p0) :: (store (i64))"]
WIDE = ["%0:_(i64) = COPY $x0", "%1:_(i128) = G_ANYEXT %0(i64)", "%2:_(i64) = G_TRUNC %1(i128)", "$x0 = COPY %2(i64)"]


def bank(lines, name="gpr"):
    return [line.replace(":_(", f":{name}(") for line in lines]


def fill(lines, value):
    return [line.format(value) for line in lines]


def change(lines, old, new):
    assert sum(old in line for line in lines) == 1, (lines, old)
    return [line.replace(old, new) for line in lines]


# name: the code of both sides, the properties of both sides, the status and the reason.
CASES = {
    # The pass changes only the banks, or also adds a copy or a wider constant.
    "add": (ADD, bank(ADD), BEFORE, AFTER, P, None),
    "constant": (fill(BYTE, 7), bank(fill(WORD, 7)), BEFORE, AFTER, P, None),
    "cross": (CAST, bank(fill(CROSS, 0)), BEFORE, AFTER, P, None),
    "lanes": (fill(LANES, "ADD"), bank(fill(LANES, "ADD"), "fpr"), BEFORE, AFTER, P, None),
    "pointer": (POINTER, MOVE, BEFORE, AFTER, P, None),
    "store": (STORE, fill(SPILL, 1), BEFORE, AFTER, P, None),
    # A bank on both sides, and a bank on one side before the pass.
    "banks": (bank(ADD), change(bank(ADD), "%0, %1", "%1, %0"), AFTER, AFTER, P, None),
    "constrained": (bank(CAST[:2]) + CAST[2:], bank(fill(CROSS, 0)), BEFORE, AFTER, P, None),
    # A wrong change next to the banks.
    "wrong_opcode": (ADD, change(bank(ADD), "G_ADD", "G_SUB"), BEFORE, AFTER, R, None),
    "wrong_operand": (ADD, change(bank(ADD), "%0, %1", "%0, %0"), BEFORE, AFTER, R, None),
    "wrong_constant": (fill(BYTE, 7), bank(fill(WORD, 8)), BEFORE, AFTER, R, None),
    "wrong_copy": (CAST, bank(fill(CROSS, 1)), BEFORE, AFTER, R, None),
    "wrong_lanes": (fill(LANES, "ADD"), bank(fill(LANES, "SUB"), "fpr"), BEFORE, AFTER, R, None),
    "wrong_store": (STORE, [*SPILL[:2], "%2:gpr(i64) = G_CONSTANT i64 1", SPILL[3]], BEFORE, AFTER, R, None),
    # Each other difference of the properties.
    "only_old": (bank(ADD), bank(ADD), AFTER, BEFORE, U, PROPERTIES),
    "not_legalized": (ADD, bank(ADD), {}, {"regBankSelected": "true"}, U, PROPERTIES),
    "new_legalized": (ADD, bank(ADD), {}, AFTER, U, PROPERTIES),
    "failed": (ADD, bank(ADD), BEFORE, AFTER | {"failedISel": "true"}, U, PROPERTIES),
    "liveness": (ADD, bank(ADD), BEFORE, AFTER | {"tracksRegLiveness": "false"}, U, PROPERTIES),
    # A bank without a model, and a value that is too wide for the model of the bank.
    "flags": (ADD, change(bank(ADD), "%2:gpr", "%2:cc"), BEFORE, AFTER, U, BANK),
    "wide": (WIDE, bank(WIDE), BEFORE, AFTER, U, BANK),
}


def write():
    paths = Path("banks-old.mir"), Path("banks-new.mir")
    for side, path in enumerate(paths):
        text = '--- |\n  target triple = "aarch64"\n' + "".join(f"  define void @{name}() {{ ret void }}\n" for name in CASES) + "...\n"
        for name, case in CASES.items():
            code, properties = case[side], {"tracksRegLiveness": "true"} | case[2 + side]
            live = [line.split("COPY ")[1] for line in code if "= COPY $" in line]
            entry = f"    liveins: {', '.join(live)}\n" if live else ""
            result = next((f" implicit {line.split(' ')[0]}" for line in code if line.startswith("$")), "")
            text += f"---\nname: {name}\n" + "".join(f"{key}: {value}\n" for key, value in properties.items())
            text += f"body: |\n  bb.0:\n{entry}" + "".join(f"    {line}\n" for line in code) + f"    RET_ReallyLR{result}\n...\n"
        path.write_text(text)
    return paths


def check(report):
    rows = report["runs"][0]["functions"]
    assert rows.keys() == CASES.keys(), rows
    for name, (*_, status, reason) in CASES.items():
        row = rows[name]
        assert (row["status"], row.get("reason")) == (status, reason), (name, row)
        assert row["direction"] == "new_refines_old", (name, row)
        assert bool(row.get("witness")) == (status == R), (name, row)


if __name__ == "__main__":
    if sys.argv[1] == "prove":
        result = subprocess.run([gm, "diff", *write(), "--forward", "--strict-ci", "--no-cache", "--output", evidence], stdout=subprocess.PIPE)
        assert result.returncode == 4, result.stdout
        check(json.loads(result.stdout))
    else:
        result = subprocess.run([gm, "replay", "--strict", "--evidence", evidence], stdout=subprocess.PIPE)
        assert result.returncode == 0 and json.loads(result.stdout)["status"] == "ACCEPTED", result.stdout
