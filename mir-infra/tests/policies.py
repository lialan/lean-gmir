"""Exercise explicit policy projections with only the Lean process bridge."""

from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys

examples = Path(__file__).resolve().parents[2] / "examples"
gmir = Path(".lake/build/bin/gmir").resolve()
env = dict(os.environ, GMIR_MIR_ENGINE="native")
out = Path("policies")
targets = {
    "ds-constant": "constantGDS",
    "ds-gds": "gds",
    "ds-lds": "lds",
    "mips-fold": "mipsWord",
    "mips-load": "mipsWord",
    "mips-store": "mipsWord",
    "phi-users": "constantBank",
    "pinsrb": "buildBytes",
    "pinsrb-undef": "buildBytes",
    "x86-abs": "x86Vector",
    "x86-mulh": "x86Vector",
}
models = {
    **targets,
    "debug-be": "salvage",
    "debug-le": "salvage",
    "policy-mips-load": "mipsBank",
    "policy-mips-store": "mipsBank",
    "splat": "splat",
    "stack": "stack",
    "st2": "shuffleMismatch",
    "st3": "shuffle",
    "volatile": "splitLoad",
    "wave": "maskPhi",
}


def run(*args, code=0):
    p = subprocess.run([gmir, *args], capture_output=True, env=env, text=True)
    assert p.returncode == code, (args, p.returncode, p.stdout, p.stderr)
    return json.loads(p.stdout) if code != 2 else p.stderr


def source(name):
    prefix = "" if name in targets or name.startswith("policy-") else "policy-"
    return examples / f"{prefix}{name}.mir"


def invalid():
    for name, before, after in (
        ("ds-constant", "1052672", "16"),
        ("ds-constant", "p2 16", "p2 65552"),
        ("ds-gds", "0, 1", "4, 1"),
        ("ds-gds", "0, 1", "0, 0"),
        ("ds-gds", "addr, 16", "addr, 15"),
        ("ds-gds", "4096", "65536"),
        ("ds-gds", "aligned-u16", "s32"),
        ("ds-gds", "%packed", "%hi"),
        ("ds-gds", "COPY %packed", "COPY %hi"),
        ("ds-lds", "65532", "6"),
        ("ds-lds", " init-m0", ""),
        ("ds-lds", "p3", "p2"),
        ("ds-lds", "65532, 0", "0, 0"),
        ("ds-lds", "APPEND", "CONSUME"),
        ("mips-load", "3, %DEF", "3, %LWL"),
        ("mips-load", "%addr, 0", "%p, 0"),
        ("mips-load", "48019", "32764"),
        ("mips-load", "%LWL:", "%DEF:"),
        ("mips-load", "COPY %v", "COPY %LWL"),
        ("mips-store", "BE", "LE"),
        ("mips-store", "SWL", "SWR"),
        ("mips-store", "-872", "-32769"),
        ("mips-fold", "159", "160"),
        ("mips-fold", "align 1", "align 4"),
        ("phi-users", "vgpr", "sgpr"),
        ("phi-users", "uses %c", "uses %missing"),
        ("phi-users", "i32 1", "bits32 1"),
        ("phi-users", "i32 1", "i32 4294967296"),
        ("phi-users", "i32 1", "i32 -2147483649"),
        ("phi-users", "divergent G_PHI,", "uniform G_PHI,"),
        ("phi-users", "divergent G_PHI,", "other,"),
        ("pinsrb", "base 0", "base %x"),
        ("pinsrb", "base 0", "base 1"),
        ("pinsrb", "PINSRB anyext %x, 1", "G_PINSR anyext %y, 1"),
        ("pinsrb", "15", "256"),
        ("pinsrb-undef", "anyext %x, 1", "anyext %x, 16"),
        ("pinsrb-undef", "PINSRB anyext %x, 1", ""),
        ("x86-abs", "avx512vl", "avx512f"),
        ("x86-abs", "avx512vl", "avx512bw"),
        ("x86-abs", "legal", "pad"),
        ("x86-mulh", "16 x", "8 x"),
        ("x86-mulh", "s16", "s32"),
        ("debug-be", "24, 16", "8, 16"),
        ("debug-le", "24, 5", "24, 16"),
        ("debug-le", "LE", "BE"),
        ("policy-mips-load", "COPY %hint", "COPY %copy"),
        ("policy-mips-load", "use %copy gpr", "use %copy fpr"),
        ("policy-mips-load", "use %copy gpr", "use %hint gpr"),
        ("policy-mips-load", "48", "64"),
        ("policy-mips-store", "ALIGN %in, 4", "ALIGN %in, 3"),
        ("policy-mips-store", "=> gpr", "=> fpr"),
        ("policy-mips-store", "def %in", "def %other"),
        ("splat", "false", "true"),
        ("stack", "access 4", "access 8"),
        ("st2", "reject", "compatible"),
        ("st2", "3, 1", "3, 4"),
        ("st3", "undef", "3"),
        ("volatile", "at 2", "at 4"),
        ("wave", "SI_LOOP %mask", "SI_LOOP %missing"),
        ("wave", "bb.1 %mask:i64", "bb.2 %mask:i64"),
        ("wave", "%saved %bb.2", "%saved %bb.1"),
        ("wave", "bb.1 SI_LOOP %mask\n", ""),
        ("wave", "%mask:i64", "%break:i64"),
    ):
        text = source(name).read_text()
        assert before in text
        bad = Path("bad-policy.mir")
        bad.write_text(text.replace(before, after))
        assert run("check", bad, code=3)["status"] == "UNSUPPORTED", (name, after)
    for width, x, k, result in (
        (8, -128, -128, True),
        (8, 255, -1, True),
        (65, 1 << 63, 0, False),
        (1024, (1 << 1024) - 1, -1, True),
        (64, 1 << 63, -(1 << 63), True),
        (8, -129, 127, None),
        (8, 256, 0, None),
        (65, 0, 1 << 63, None),
    ):
        bad.write_text(
            f"policy splat i{width} {x} == {k}\n=> {str(result is not False).lower()}\n"
        )
        run("check", bad, code=3 if result is None else 0)


def wave(row):
    assert row["goal"] == "equivalence" and row["status"] == "UNSUPPORTED"
    assert (
        row["forward"]["status"] == "PROVED" and row["forward"]["replay"] == "ACCEPTED"
    )
    assert row["reverse"]["status"] == "UNSUPPORTED" and "replay" not in row["reverse"]


def replay(row):
    cert = out / row["certificate"]
    saved = json.loads(cert.read_bytes())
    result = run("replay", "--strict", "--rewrite", row["file"], cert)
    assert result["status"] == "PROVED" and result["replay"] == "ACCEPTED"
    assert result["scope"] == "Policy" and result["model"] == row["model"]
    if row["model"] == "shuffleMismatch":
        assert " 0 2 0 (by decide)" in saved["claim"]
        saved["binding"]["dag"]["mir"]["policy"][-1] = "=> compatible"
    elif row["model"] == "maskPhi":
        assert "[.loop, .savedElse]" in saved["claim"]
        saved["claim"] = saved["claim"].replace(".loop", ".savedIf")
    elif row["model"] in targets.values():
        lines = next(iter(saved["binding"]["dag"]["mir"].values()))
        lines[-1] += " extra"
    else:
        return
    forged = out / (cert.name + ".bad")
    forged.write_text(
        json.dumps(saved, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
        + "\n"
    )
    assert "REPLAY_REJECTED" in run("replay", "--strict", forged, code=2)


if sys.argv[1] == "prove":
    invalid()
    report = run("verify", *map(source, models), "--strict-ci", "--output", out)
    assert report["summary"]["proven"] == len(models)
    for name, row in zip(models, report["results"], strict=True):
        assert row["model"] == models[name] and row["scope"] == "Policy"
        assert row["status"] == "PROVED" and row["replay"] == "ACCEPTED"
    wave(
        run(
            "prove",
            source("wave"),
            "--equiv",
            "--certificate",
            out / "wave.cert",
            code=3,
        )
    )
else:
    wave(run("replay", "--strict", "--rewrite", source("wave"), out / "wave.cert"))
    rows = json.loads((out / "report.json").read_bytes())["results"]
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(replay, rows))
