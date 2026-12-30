"""Check the value opcodes that whole-function binding accepts from the shared opcode table."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
V4 = "<4 x i32>"
# The two sides calculate %n in a different order, so equal results still need a proof.
SWAPPED = [("%u:_(i32) = G_AND %x, %y", "%v:_(i32) = G_XOR %x, %y"),
           ("%v:_(i32) = G_XOR %x, %y", "%u:_(i32) = G_AND %x, %y")]

# Name: input type, body of the correct function, body of the wrong function.
SCALAR = {
    "abs": ("%r:_(i32) = G_ABS %x", "%r:_(i32) = COPY %x"),
    "scmp": ("%r:_(i32) = G_SCMP %x(i32), %y", "%r:_(i32) = G_UCMP %x(i32), %y"),
    "ucmp": ("%r:_(i32) = G_UCMP %x(i32), %y", "%r:_(i32) = G_SCMP %x(i32), %y"),
    "ssat_s": ("%t:_(i8) = G_TRUNC_SSAT_S %x\n%r:_(i32) = G_ZEXT %t", "%t:_(i8) = G_TRUNC %x\n%r:_(i32) = G_ZEXT %t"),
    "ssat_u": ("%t:_(i8) = G_TRUNC_SSAT_U %x\n%r:_(i32) = G_ZEXT %t", "%t:_(i8) = G_TRUNC_USAT_U %x\n%r:_(i32) = G_ZEXT %t"),
    "usat_u": ("%t:_(i8) = G_TRUNC_USAT_U %x\n%r:_(i32) = G_ZEXT %t", "%t:_(i8) = G_TRUNC_SSAT_U %x\n%r:_(i32) = G_ZEXT %t"),
    "smulfixsat": ("%r:_(i32) = G_SMULFIXSAT %x, %y, 0", "%r:_(i32) = G_UMULFIXSAT %x, %y, 0"),
    "umulfixsat": ("%r:_(i32) = G_UMULFIXSAT %x, %y, 0", "%r:_(i32) = G_MUL %x, %y"),
    # The result width of a three-way comparison is independent of the operand width.
    "scmp_narrow": ("%t:_(i8) = G_SCMP %x(i32), %y\n%r:_(i32) = G_SEXT %t", "%t:_(i8) = G_UCMP %x(i32), %y\n%r:_(i32) = G_SEXT %t"),
    "ucmp_narrow": ("%t:_(i2) = G_UCMP %x(i32), %y\n%r:_(i32) = G_SEXT %t", "%t:_(i2) = G_UCMP %x(i32), %y\n%r:_(i32) = G_ZEXT %t"),
    # The absolute value of the minimum is the minimum.
    "abs_minimum": ("%k:_(i32) = G_CONSTANT i32 -2147483648\n%r:_(i32) = G_ABS %k", "%r:_(i32) = G_CONSTANT i32 2147483647"),
}
VECTOR = {
    "abs_lanes": (f"%r:_({V4}) = G_ABS %x", f"%r:_({V4}) = COPY %x"),
    "scmp_lanes": (f"%r:_({V4}) = G_SCMP %x({V4}), %y", f"%r:_({V4}) = G_UCMP %x({V4}), %y"),
    "ssat_lanes": (f"%t:_(<4 x i16>) = G_TRUNC_SSAT_S %x\n%r:_({V4}) = G_SEXT %t",
                   f"%t:_(<4 x i16>) = G_TRUNC %x\n%r:_({V4}) = G_SEXT %t"),
    "ucmp_lanes": (f"%r:_({V4}) = G_UCMP %x({V4}), %y", f"%r:_({V4}) = G_SCMP %x({V4}), %y"),
    "ssat_u_lanes": (f"%t:_(<4 x i16>) = G_TRUNC_SSAT_U %x\n%r:_({V4}) = G_ZEXT %t",
                     f"%t:_(<4 x i16>) = G_TRUNC_USAT_U %x\n%r:_({V4}) = G_ZEXT %t"),
    "usat_u_lanes": (f"%t:_(<4 x i16>) = G_TRUNC_USAT_U %x\n%r:_({V4}) = G_ZEXT %t",
                     f"%t:_(<4 x i16>) = G_TRUNC_SSAT_U %x\n%r:_({V4}) = G_ZEXT %t"),
    "smulfixsat_lanes": (f"%r:_({V4}) = G_SMULFIXSAT %x, %y, 0", f"%r:_({V4}) = G_UMULFIXSAT %x, %y, 0"),
    "umulfixsat_lanes": (f"%r:_({V4}) = G_UMULFIXSAT %x, %y, 0", f"%r:_({V4}) = G_MUL %x, %y"),
}
REDUCTIONS = "ADD MUL AND OR XOR SMAX SMIN UMAX UMIN".split()
# These opcodes have an outcome that a pure value does not describe.
UNSUPPORTED = {
    "sdivfix": ("G_SDIVFIX", 2, "division trap and unspecified rounding"),
    "udivfix": ("G_UDIVFIX", 2, "division trap and unspecified rounding"),
    "sdivfixsat": ("G_SDIVFIXSAT", 2, "division trap and unspecified rounding"),
    "udivfixsat": ("G_UDIVFIXSAT", 2, "division trap and unspecified rounding"),
    "smulfix": ("G_SMULFIX", 0, "unspecified rounding or overflow"),
    "umulfix": ("G_UMULFIX", 0, "unspecified rounding or overflow"),
    "smulfixsat_scaled": ("G_SMULFIXSAT", 2, "unspecified rounding or overflow"),
    "umulfixsat_scaled": ("G_UMULFIXSAT", 2, "unspecified rounding or overflow"),
}
# No flag has a meaning on these opcodes. An exact product is refused for the flag and not for a rounding.
FLAGS = {
    "abs_flag": ("%r:_(i32) = nsw G_ABS %x", "unsupported G_ABS: instruction flags"),
    "smulfixsat_flag": ("%r:_(i32) = nsw G_SMULFIXSAT %x, %y, 0", "unsupported G_SMULFIXSAT: instruction flags"),
    "umulfixsat_flag": ("%r:_(i32) = nuw G_UMULFIXSAT %x, %y, 0", "unsupported G_UMULFIXSAT: instruction flags"),
}


def function(body, ty="i32", result="i32", extra=False):
    """The entry copies, the body and the return of one function."""
    size = {"i32": "$w", V4: "$q"}
    lines = [f"liveins: {size[ty]}0, {size[ty]}1", f"%x:_({ty}) = COPY {size[ty]}0", f"%y:_({ty}) = COPY {size[ty]}1",
             *body.split("\n")]
    out = [f"{size[result]}0"]
    lines.append(f"{out[0]} = COPY %r({result})")
    if extra:
        out.append("$w1")
        lines.append("$w1 = COPY %n(i32)")
    return [*lines, "RET_ReallyLR " + ", ".join(f"implicit {r}" for r in out)]


def reduced(op):
    return f"%r:_(i32) = G_VECREDUCE_{op} %x({V4})"


def chain(op, order="abcd"):
    """One scalar operation for each lane after the first, in the given order. "abcd" is the order of the driver."""
    first, second, third, last = order
    return ("%a:_(i32), %b:_(i32), %c:_(i32), %d:_(i32) = G_UNMERGE_VALUES %x\n"
            f"%p:_(i32) = G_{op} %{first}, %{second}\n%q:_(i32) = G_{op} %p, %{third}\n%r:_(i32) = G_{op} %q, %{last}")


def cases():
    """Name: (first function, second function), in the groups PROVED, REFUTED and UNSUPPORTED."""
    good, bad, gaps = {}, {}, {}
    for name, (body, wrong) in SCALAR.items():
        good[name] = tuple(function("\n".join([*pair, body, "%n:_(i32) = G_OR %u, %v"]), extra=True) for pair in SWAPPED)
        bad[name] = function(body), function(wrong)
    for name, (body, wrong) in VECTOR.items():
        # The function changes one operand order. A lane keeps its own value.
        both = [f"%m:_({V4}) = G_XOR {args}\n{body.replace('%x', '%m')}" for args in ("%x, %y", "%y, %x")]
        good[name] = tuple(function(text, V4, V4) for text in both)
        bad[name] = function(body, V4, V4), function(wrong, V4, V4)
    for op, other in zip(REDUCTIONS, REDUCTIONS[1:] + REDUCTIONS[:1], strict=True):
        name = f"reduce_{op.lower()}"
        good[name] = function(reduced(op), V4), function(chain(op), V4)
        bad[name] = function(reduced(op), V4), function(chain(other), V4)
    good["reduce_order"] = function(reduced("ADD"), V4), function(chain("ADD", "dbca"), V4)
    # A barrier is transparent, also for a constant that another opcode needs.
    good["barrier"] = function("%r:_(i32) = G_CONSTANT_FOLD_BARRIER %x"), function("%r:_(i32) = COPY %x")
    bad["barrier"] = good["barrier"][0], function("%r:_(i32) = COPY %y")
    good["barrier_lanes"] = function(f"%r:_({V4}) = G_CONSTANT_FOLD_BARRIER %x", V4, V4), function(f"%r:_({V4}) = COPY %x", V4, V4)
    field = "%k:_(i32) = G_CONSTANT i32 4\n%l:_(i32) = {} %k\n%s:_(i32) = G_CONSTANT i32 8\n%r:_(i32) = G_UBFX %x, %l, %s"
    good["barrier_field"] = function(field.format("G_CONSTANT_FOLD_BARRIER")), function(field.format("COPY"))
    for name, (op, scale, _) in UNSUPPORTED.items():
        gaps[name] = tuple(function(f"{pair[0]}\n{pair[1]}\n%r:_(i32) = {op} %x, %y, {scale}\n%n:_(i32) = G_OR %u, %v", extra=True)
                           for pair in SWAPPED)
    for name, (body, _) in FLAGS.items():
        gaps[name] = tuple(function(f"{pair[0]}\n{pair[1]}\n{body}\n%n:_(i32) = G_OR %u, %v", extra=True) for pair in SWAPPED)
    wide = "%t:_(<8 x i16>) = G_BITCAST %x\n%r:_(i32) = G_VECREDUCE_ADD %t(<8 x i16>)\n%m:_(<4 x i32>) = G_XOR {}\n%n:_(i32) = G_VECREDUCE_ADD %m"
    gaps["reduce_wide"] = tuple(function(wide.format(args), V4, extra=True) for args in ("%x, %y", "%y, %x"))
    return good, bad, gaps


def check(group, code, output):
    paths = [Path(f"{output}-old.mir"), Path(f"{output}-new.mir")]
    for side, path in enumerate(paths):
        text = '--- |\n  target datalayout = "e-p:64:64"\n  target triple = "aarch64"\n'
        text += "".join(f"  define void @{name}() {{ ret void }}\n" for name in group) + "...\n"
        for name, sides in group.items():
            body = "".join(f"    {line}\n" for line in sides[side])
            text += f"---\nname: {name}\nbody: |\n  bb.0:\n{body}...\n"
        path.write_text(text)
    result = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci", "--output", output], stdout=subprocess.PIPE)
    assert result.returncode == code, result.stdout
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    assert set(rows) == set(group), rows
    return rows


if sys.argv[1] == "prove":
    good, bad, gaps = cases()
    for name, row in check(good, 0, "value-proofs").items():
        assert row["status"] == "PROVED" and row["scope"] == "Function", (name, row)
        assert row["basis"] == "function-theorem" and row["direction"] == "new_refines_old", (name, row)
    for name, row in check(bad, 4, "value-wrong").items():
        assert row["status"] == "REFUTED" and row["scope"] == "Function", (name, row)
        assert row["basis"] == "function-refutation" and row["witness"], (name, row)
    for name, row in check(gaps, 3, "value-gaps").items():
        assert row["status"] == "UNSUPPORTED", (name, row)
        if name in FLAGS:
            reason = FLAGS[name][1]
        else:
            op, _, why = UNSUPPORTED.get(name, (None, None, None))
            reason = f"unsupported {op}: {why}" if op else "unsupported G_VECREDUCE_ADD operand shape"
        assert row["reason"] == reason, (name, row)
else:
    for path in ("value-proofs", "value-wrong"):
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", path]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
