"""Check bounded witness search and concrete kernel replay without search."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import counterexample

gmir = Path(".lake/build/bin/gmir").resolve()
directory = Path("witness-batch")
mask = """inputs %x:_(i8)
%a:_(i8) = G_LSHR %x, i8 1
%b:_(i8) = G_AND %a, %x
%c:_(i8) = G_XOR %b, %x
%d:_(i8) = G_AND %c, i8 8
%e:_(i16) = G_ZEXT %d
%f:_(i16) = G_SHL %e, i16 1
ret %f
=>
ret i16 0
"""


def guarded(fact):
    return mask.replace("\n", f"\npre {fact}\n", 1)


cases = {
    "mask": mask,
    "nonzero": guarded("%x nonzero"),
    "range": guarded("urange(%x, 200, 210)"),
    "tuple": """inputs %x:_(i4), %y:_(i4)
%a:_(i1) = G_ICMP intpred(eq), %x, i4 11
%b:_(i1) = G_ICMP intpred(eq), %y, i4 9
%r:_(i1) = G_AND %a, %b
ret %x, %r
=>
ret %x, i1 0
""",
    "wide": """inputs %x:_(i128)
%a:_(i128) = G_LSHR %x, i128 101
%r:_(i1) = G_TRUNC %a
ret %r
=>
ret i1 0
""",
    "excluded": guarded("urange(%x, 0, 7)"),
}
paths = [Path(f"witness-{name}.mir") for name in cases]


def run(*args, code=0):
    p = subprocess.run([gmir, *args], capture_output=True, text=True)
    assert p.returncode == code, (args, p.returncode, p.stdout, p.stderr)
    if code == 2:
        assert "REPLAY_REJECTED" in p.stderr, p.stderr
        return
    return json.loads(p.stdout)


if sys.argv[1] == "prove":
    for path, text in zip(paths, cases.values(), strict=True):
        path.write_text(text)
    rows = run("verify", *paths, "--strict-ci", "--output", directory, code=4)["results"]
    assert [row["status"] for row in rows] == ["REFUTED"] * 5 + ["UNKNOWN"], rows
    assert "certificate" not in rows[-1] and "replay" not in rows[-1]
    for row, width in zip(rows, (8, 8, 8, None, 128)):
        if width:
            counterexample(row, [width], 1)
    # The guard permits this range, and only one pair of values passes the two comparisons.
    assert 200 <= rows[2]["witness"][0][0] < 210
    assert rows[3]["witness"] == [[11, 9], [[11, 11], [1, 0]]]
    # The rewrite reads only this bit, so each witness has it.
    assert int(rows[4]["witness"][0][0]) & (1 << 101)
    for i, row in enumerate(rows[:-1]):
        assert row["output"] == int(i == 3) and row["replay"] == "ACCEPTED"
        counter = row["counterexample"]
        args = Path("witness-inputs.json")
        args.write_text(json.dumps(counter["witness"]))
        observed = run("eval", paths[i], "--inputs", args)
        assert observed.pop("status") == "EVALUATED" and observed == counter["observed"]
        if i < 3:
            assert observed["outputs"] == [["0010", "0000"]]
else:
    rows = json.loads((directory / "report.json").read_bytes())["results"]
    for row in rows[:-1]:
        cert = directory / row["certificate"]
        evidence = json.loads(cert.read_bytes())
        assert "def samples" not in evidence["claim"]
        result = run("replay", "--strict", "--rewrite", row["file"], cert)
        assert result["status"] == "REFUTED" and result["replay"] == "ACCEPTED"
        assert result["witness"] == row["witness"]
    saved = json.loads((directory / rows[3]["certificate"]).read_bytes())
    saved["result"]["witness"][0][1] = 8
    forged = Path("forged-witness.gmir")
    forged.write_text(json.dumps(saved, sort_keys=True, separators=(",", ":")) + "\n")
    run("replay", "--strict", forged, code=2)
