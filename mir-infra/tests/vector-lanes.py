"""Check fixed vectors with 16 lanes or more. Equal lanes share one value proof, and each lane keeps its own poison."""
import json
from pathlib import Path
import re
import subprocess
import sys

gm = ".lake/build/bin/gmir"
right, wrong = Path("lanes-right"), Path("lanes-wrong")


def constant(name, n, w, values):
    made = [f"%{name}{v}:_(s{w}) = G_CONSTANT i{w} {v}" for v in sorted(set(values))]
    return [*made, f"%{name}:_(<{n} x s{w}>) = G_BUILD_VECTOR " + ", ".join(f"%{name}{v}" for v in values)]


def binary(op, second="%y"):
    return lambda n, w: [f"%r:_(<{n} x s{w}>) = {op} %x, {second}"]


def compare_select(n, w):
    return [f"%c:_(<{n} x s1>) = G_ICMP intpred(sgt), %x(<{n} x s{w}>), %y",
            f"%r:_(<{n} x s{w}>) = G_SELECT %c(<{n} x s1>), %x, %y"]


def low_half(n, w):
    return [f"%h:_(<{n} x s{w // 2}>) = G_TRUNC %x(<{n} x s{w}>)", f"%r:_(<{n} x s{w}>) = G_ZEXT %h(<{n} x s{w // 2}>)"]


def mask_half(n, w):
    return [*constant("k", n, w, [2 ** (w // 2) - 1] * n), *binary("G_AND", "%k")(n, w)]


def per_lane(n, w):
    parts = [", ".join(f"%{v}{i}:_(s{w})" for i in range(n)) + f" = G_UNMERGE_VALUES %{v}(<{n} x s{w}>)" for v in "xy"]
    return [*parts, *(f"%r{i}:_(s{w}) = G_SUB %x{i}, %y{i}" for i in range(n)),
            f"%r:_(<{n} x s{w}>) = G_BUILD_VECTOR " + ", ".join(f"%r{i}" for i in range(n))]


def shuffle(name, source, n, w, mask):
    return f"%{name}:_(<{n} x s{w}>) = G_SHUFFLE_VECTOR %{source}(<{n} x s{w}>), %y, shufflemask({', '.join(map(str, mask))})"


def reverse_twice(n, w):
    order = list(range(n))[::-1]
    return [shuffle("a", "x", n, w, order), shuffle("r", "a", n, w, order)]


def move_last(n, w):
    return [f"%k:_(s64) = G_CONSTANT i64 {n - 1}", f"%e:_(s{w}) = G_EXTRACT_VECTOR_ELT %y(<{n} x s{w}>), %k(s64)",
            f"%r:_(<{n} x s{w}>) = G_INSERT_VECTOR_ELT %x, %e(s{w}), %k(s64)"]


def blend_last(n, w):
    return [shuffle("r", "x", n, w, [*range(n - 1), 2 * n - 1])]


def exchange(n, w):
    order = list(range(n))
    order[2], order[13] = 13, 2
    return [shuffle("r", "x", n, w, order)]


def copy(n, w):
    return [f"%r:_(<{n} x s{w}>) = COPY %x(<{n} x s{w}>)"]


def add_one(n, w):
    return [*constant("k", n, w, [1] * n), *binary("G_ADD", "%k")(n, w)]


def add_two_in_lane_13(n, w):
    return [*constant("k", n, w, [1 + (i == 13) for i in range(n)]), *binary("G_ADD", "%k")(n, w)]


def packed_copy(n, w):
    """The words are strict in all their bytes, so one poison byte also changes its three neighbors."""
    words = f"<{n * w // 32} x s32>"
    return [f"%a:_({words}) = G_BITCAST %x(<{n} x s{w}>)", f"%r:_(<{n} x s{w}>) = G_BITCAST %a({words})"]


def split_copy(n, w):
    return [f"%a:_(<{2 * n} x s{w // 2}>) = G_BITCAST %x(<{n} x s{w}>)", f"%r:_(<{n} x s{w}>) = G_BITCAST %a(<{2 * n} x s{w // 2}>)"]


RIGHT = {
    "smax_16x8": (16, 8, compare_select, binary("G_SMAX")),
    "smax_32x8": (32, 8, compare_select, binary("G_SMAX")),
    "smax_16x32": (16, 32, compare_select, binary("G_SMAX")),
    "smax_8x64": (8, 64, compare_select, binary("G_SMAX")),
    "smax_64x8": (64, 8, compare_select, binary("G_SMAX")),
    "zext_32x8": (32, 8, low_half, mask_half),
    "scalarize_32x8": (32, 8, binary("G_SUB"), per_lane),
    "drop_nuw_16x8": (16, 8, binary("nuw G_ADD"), binary("G_ADD")),
    "reverse_16x8": (16, 8, reverse_twice, copy),
    "blend_16x8": (16, 8, move_last, blend_last),
    "blend_32x8": (32, 8, move_last, blend_last),
    "split_16x16": (16, 16, copy, split_copy),
}
WRONG = {
    "lane_13_of_16x8": (16, 8, add_one, add_two_in_lane_13),
    "lane_13_of_32x8": (32, 8, add_one, add_two_in_lane_13),
    "add_nuw_16x8": (16, 8, binary("G_ADD"), binary("nuw G_ADD")),
    "add_nuw_32x8": (32, 8, binary("G_ADD"), binary("nuw G_ADD")),
    "exchange_16x8": (16, 8, copy, exchange),
    "pack_16x8": (16, 8, copy, packed_copy),
    "add_nuw_64x8": (64, 8, binary("G_ADD"), binary("nuw G_ADD")),
}


# A division can trap in each lane, so its lanes have no common proof.
OPEN = {"udiv_32x8": (32, 8, lambda n, w: [*constant("k", n, w, [4] * n), *binary("G_UDIV", "%k")(n, w)],
                      lambda n, w: [*constant("k", n, w, [2] * n), *binary("G_LSHR", "%k")(n, w)])}


def function(name, n, w, body):
    """The operands %x and %y come from NEON registers, and the result %r goes to them."""
    q = n * w // 128
    piece = f"<{128 // w} x s{w}>"
    lines = ["liveins: " + ", ".join(f"$q{i}" for i in range(2 * q))]
    for k, v in enumerate("xy"):
        lines += [f"%{v}_{i}:_({piece}) = COPY $q{k * q + i}" for i in range(q)]
        lines.append(f"%{v}:_(<{n} x s{w}>) = " + (f"COPY %{v}_0({piece})" if q == 1 else "G_CONCAT_VECTORS "
                     + ", ".join(f"%{v}_{i}({piece})" for i in range(q))))
    lines += body(n, w)
    if q == 1:
        lines.append(f"$q0 = COPY %r(<{n} x s{w}>)")
    else:
        lines.append(", ".join(f"%o_{i}:_({piece})" for i in range(q)) + f" = G_UNMERGE_VALUES %r(<{n} x s{w}>)")
        lines += [f"$q{i} = COPY %o_{i}({piece})" for i in range(q)]
    lines.append("RET_ReallyLR " + ", ".join(f"implicit $q{i}" for i in range(q)))
    return f"---\nname: {name}\nbody: |\n  bb.0:\n" + "".join(f"    {line}\n" for line in lines) + "...\n"


def diff(cases, out, code):
    paths = []
    for side in (0, 1):
        text = '--- |\n  target triple = "aarch64"\n' + "".join(f"  define void @{n}() {{ ret void }}\n" for n in cases) + "...\n"
        text += "".join(function(name, n, w, bodies[side]) for name, (n, w, *bodies) in cases.items())
        paths.append(Path(f"{out}-{side}.mir"))
        paths[-1].write_text(text)
    proc = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci", "--output", out], capture_output=True, text=True)
    assert proc.returncode == code, (proc.returncode, proc.stdout, proc.stderr)
    run, = json.loads(proc.stdout)["runs"]
    assert set(run["functions"]) == set(cases)
    for row in run["functions"].values():
        assert row["direction"] == "new_refines_old", row
        assert code == 5 or (row["scope"], row["theorem"]) == ("Function", "programVerified"), row
    return run["functions"]


def claim(out, row):
    return (out / row["claim"]).read_text()


def check_right(rows):
    for name, row in rows.items():
        assert row["status"] == "PROVED", (name, row)
        n = RIGHT[name][0]
        text = claim(right, row)
        # The kernel compares each output of both programs with the rule of a lane.
        assert "theorem verified : rewrite.Valid := Lane.verified.lanes rfl lanes rfl" in text, name
        assert "theorem link : regionRule beforeInsts afterInsts ins [] [] outs = rewrite" in text, name
        lanes = text.split("def lanes : List (Nat × List Nat) := [\n")[1].split("]\ndef")[0]
        assert len(re.findall(r"^\(", lanes, re.M)) == n, name
        # Lane-wise operations have one statement for all lanes.
        if name.startswith(("smax", "zext", "scalarize", "drop")):
            assert set(re.findall(r"^\((\d+)", lanes, re.M)) == {"0"}, name


def failures(row):
    inputs, outputs = row["witness"]
    return inputs, [k for k, (old, new) in enumerate(outputs) if old is not None and old != new], outputs


def check_wrong(rows):
    for name, row in rows.items():
        assert row["status"] == "REFUTED", (name, row)
        assert "theorem programVerified : ¬beforeP.Refines afterP" in claim(wrong, row), name
        n, w = WRONG[name][:2]
        inputs, bad, outputs = failures(row)
        assert len(inputs) == 2 * n and len(outputs) == n, name
        if name.startswith("lane_13"):
            old, new = outputs[13]
            assert bad == [13] and (old + 1) % 2 ** w == new, (name, row["witness"])
        elif name.startswith("add_nuw"):
            lane, = bad
            assert inputs[lane] + inputs[n + lane] >= 2 ** w, (name, row["witness"])
            assert outputs[lane] == [(inputs[lane] + inputs[n + lane]) % 2 ** w, None], (name, row["witness"])
            assert all(value is not None for k, pair in enumerate(outputs) if k != lane for value in pair), name
        elif name.startswith("exchange"):
            assert bad and set(bad) <= {2, 13}, (name, row["witness"])
        else:
            # The poison byte is poison on both sides. The other bytes of its word are poison only after the pack.
            word, = {k // 4 for k, value in enumerate(inputs[:n]) if value is None}
            assert bad and {k // 4 for k in bad} == {word}, (name, row["witness"])
            assert all(outputs[k][1] is None for k in bad), (name, row["witness"])


if sys.argv[1] == "prove":
    check_right(diff(RIGHT, right, 0))
    check_wrong(diff(WRONG, wrong, 4))
    row, = diff(OPEN, Path("lanes-open"), 5).values()
    assert row["status"] == "UNKNOWN" and row["reason"] == "rule interface limit", row
else:
    for path in (right, wrong):
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", path]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
