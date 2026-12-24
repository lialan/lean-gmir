"""29D13 resource measurements. Run after the comparison capture, with a fresh output path."""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "phase26"))
from measure import Runs  # noqa: E402


def measure(inputs, prior, out):
    from float_verdicts import illegal

    run = Runs(Path.cwd(), out)
    small = json.loads((prior / "runs.json").read_bytes())["runs"]["small-0"]
    print("Previous integer proof", small, flush=True)
    if small["code"] or small["counts"] != {"PROVED": 1}:
        raise ValueError(small)
    before = inputs / "scalar.before.mir"
    partial = run.out / "partial.mir"
    text = before.read_text()
    if text.count("contract G_FMUL") != 1:
        raise ValueError(before)
    partial.write_text(text.replace("contract G_FMUL", "G_FMUL"))
    if reason := illegal(partial.read_text()):
        raise ValueError(reason)
    env = {"GMIR_CHUNK_CACHE": str(run.out / "chunks"), "GMIR_CACHE": str(run.out / "cache")}
    for name, lhs, rhs, counts in [
        ("small", prior / "small.before.mir", prior / "small.after.mir", small["counts"]),
        ("cold", before, inputs / "scalar.after.mir", {"PROVED": 2, "REFUTED": 2}),
        ("warm", before, inputs / "scalar.after.mir", {"PROVED": 2, "REFUTED": 2}),
        ("partial", partial, inputs / "scalar.after.mir", {"PROVED": 1, "REFUTED": 3}),
    ]:
        row = run(name, "diff", lhs, rhs, "--forward", env=env if name != "small" else {})
        if row["code"] or row["counts"] != counts:
            raise ValueError((name, row))
        again = run(name + "-replay", "replay", "--evidence", run.out / name, "--strict", output=False)
        if again["code"] or again["replay"] != "ACCEPTED":
            raise ValueError((name, again))
    run.finish(kind="perf", previousInteger=small)


if __name__ == "__main__":
    measure(*map(Path, sys.argv[1:]))
