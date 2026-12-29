"""Exercise explicit policy projections with only the Lean process bridge."""

from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys

examples = Path(__file__).resolve().parents[2] / "examples"
gmir = Path(".lake/build/bin/gmir").resolve()
env = os.environ.copy()
env.pop("GMIR_MIR_ENGINE", None)
out = Path("policies")
targets = {
    "wave-counter": "countedMask",
    "wave-exit": "waveExit",
    "wave-temporal": "classifyExit",
    "asm-half": "asmGlue",
    "stack-capture": "stackCapture",
    "volatile-no-widen": "forbidWiden",
    "volatile-v3i16": "volatileResult",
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
        ("wave-counter", "uniform %8", "uniform %9"),
        ("wave-counter", "G_ADD %2", "G_ADD %1"),
        ("wave-counter", "SI_LOOP %3", "SI_LOOP %4"),
        ("wave-counter", "%10", "%0"),
        ("wave-counter", "wave 64", "wave 32"),
        ("wave-counter", "i32 1", "i32 2"),
        ("wave-counter", "G_PHI %4(i32), %bb.1", "G_PHI %4(i32), %bb.2"),
        ("wave-temporal", "temporal %9", "temporal %8"),
        ("wave-temporal", "G_PHI %6", "G_PHI %1"),
        ("wave-exit", "bb.0", "bb.1"),
        ("wave-exit", "G_BR %bb.2", "G_BR %bb.0"),
        ("wave-exit", "G_PHI %copy", "G_PHI %counter"),
        ("wave-exit", "SI_LOOP %next", "SI_LOOP %acc"),
        ("wave-exit", "COPY %next", "COPY %zero"),
        ("wave-exit", "%bb.1, %zero", "%bb.2, %zero"),
        ("wave-exit", "uniform %exit", "uniform %acc"),
        ("wave-exit", "i64 0", "i64 1"),
        ("wave-exit", "%copy:", "%next:"),
        ("wave-exit", "implicit-def $scc, ", ""),
        ("wave-exit", "%next(i64), %bb.1", "%acc(i64), %bb.1"),
        ("asm-half", "INLINEASM", "INLINEASM_BR"),
        ("asm-half", "=v,v", "=s,v"),
        ("asm-half", "VGPR", "SGPR"),
        ("asm-half", "sideeffect attdialect", "attdialect"),
        ("asm-half", "COPY %15", "COPY %14"),
        ("asm-half", "G_ANYEXT", "G_ZEXT"),
        ("asm-half", "%bits(i16)", "%x(f16)"),
        ("asm-half", "%low:_(i16)", "%low:_(f16)"),
        ("asm-half", "%x(f16)", "%x(bf16)"),
        ("asm-half", "G_TRUNC", "G_FPTRUNC"),
        ("stack-capture", "COPY %captured", "COPY $sp"),
        ("stack-capture", "ADDRESS %captured", "ADDRESS %after"),
        ("stack-capture", "%captured", "%after"),
        ("stack-capture", "%saved", "%captured"),
        ("stack-capture", "%saved", "%after"),
        ("volatile-no-widen", "forbid", "allow"),
        ("volatile-no-widen", "align 8", "align 4"),
        ("volatile-no-widen", "align 8", "align 7"),
        ("volatile-no-widen", "4 x", "3 x"),
        ("volatile-no-widen", "3 x", "4 x"),
        ("volatile-no-widen", "4 x i16", "4 x i8"),
        ("volatile-v3i16", "v3i16-as-halfwords", "v3i16"),
        ("volatile-v3i16", "align 2", "align 4"),
        ("volatile-v3i16", "i64 4", "i64 6"),
        ("volatile-v3i16", "<3 x", "<4 x"),
        ("volatile-v3i16", "%2(i16), %5(i16)", "%5(i16), %2(i16)"),
        ("volatile-v3i16", "G_LOAD %4", "G_LOAD %0"),
        ("volatile-v3i16", "%8", "%2"),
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
    asm = source("asm-half").read_text()
    bad.write_text(asm.replace("; use", "; other", 1))
    assert run("check", bad, code=3)["status"] == "UNSUPPORTED"
    capture = source("stack-capture").read_text()
    flat = capture.replace("wave64", "flat").replace("restore %saved", "restore %captured")
    loop = source("wave-exit").read_text().replace("64", "32")
    renamed = loop.replace("bb.0", "bb.8").replace("bb.1", "bb.11").replace("bb.2", "bb.23")
    renamed = renamed.replace("%next(i32), %bb.11, %zero(i32), %bb.8",
                              "%zero(i32), %bb.8, %copy(i32), %bb.11")
    for text in (
        source("wave-temporal").read_text().replace("64", "32"),
        renamed.replace("%bb.23, %bb.11", "%bb.11, %bb.23"),
        loop.replace("SI_LOOP %next", "SI_LOOP %copy"),
        loop.replace("  %copy:_(i32) = COPY %next(i32)\n", "").replace("%copy", "%next"),
        asm.replace("f16", "bf16"),
        asm.replace("; use", "; other"),
        capture.replace("wave64", "wave32"),
        "\n".join(line for line in flat.splitlines() if "WAVE_ADDRESS" not in line),
        "volatile load <7 x i8> align 8\n=> forbid widening to <8 x i8>",
        source("volatile-v3i16").read_text().replace("%5", "%middle"),
    ):
        bad.write_text(text)
        assert run("check", bad)["status"] == "CHECKED"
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
