"""MIR pairs for objects, alignment facts and casts as the legalizer writes them (28A01, 28A04, 28A07, 28A08).

Each entry is (source, target, expectation), and the expectations were written before the first run. OPEN means
that the function must get no verdict. A line `stack: ...` declares a frame object of its function, and
`GLOBALS` are the declarations of each module. The outputs are address bits. No pair reads memory.
Each function is a kernel, except a `Side` with another `convention`. The IR of the two functions of a pair uses the
same globals, as in two captures of one input, except where the pair says something else.
The name `x_back` is the pair `x` with its sides exchanged. `llc_*` are pairs in the printed form of llc.
"""
import re

import legal_pairs
import region_fixtures as fx
from flag_cases import OPEN, PROVED, REFUTED

PLACE = {0: "$vgpr0_vgpr1", 1: "$vgpr0_vgpr1", 3: "$vgpr0", 4: "$vgpr0_vgpr1", 5: "$vgpr0"}
GLOBALS = """%pair = type { i32, i32 }
@a = protected addrspace(1) global [16 x i32] zeroinitializer, align 16
@b = internal addrspace(1) global i64 0, align 8
@w = weak addrspace(1) global i64 0, align 8
@e = external addrspace(1) global i64, align 8
@m = private unnamed_addr addrspace(4) constant i64 7, align 8
@n = private unnamed_addr addrspace(4) constant i64 7, align 8
@c = internal addrspace(4) constant [4 x i64] zeroinitializer, align 32
@l = internal addrspace(3) global i32 undef, align 4
@s = internal addrspace(1) global i64 0, align 8, !absolute_symbol !0
@al = alias i64, ptr addrspace(1) @b
@llvm.amdgcn.module.lds = internal addrspace(3) global %pair poison, align 8, !absolute_symbol !2
@u = internal addrspace(3) global [128 x i8] poison, align 16, !absolute_symbol !2
@t = internal addrspace(3) global [128 x i8] poison, align 16, !absolute_symbol !1
@d = internal addrspace(1) global i64 0, align 8
@z = external addrspace(3) global [0 x i8], align 8
@y = external addrspace(3) global {}, align 4
@r = internal addrspace(3) global i32 poison, align 4, !absolute_symbol !3
!0 = !{i64 0, i64 256}
!2 = !{i32 16, i32 17}
!3 = !{i32 16, i32 24}
"""
# The declaration of @h is different in the two captures. For @t only the content of the metadata is different: the
# compiler places it at 16 in one capture and at 32 in the other.
CHANGED = ("@h = internal addrspace(1) global i64 0, align 8\n!1 = !{i32 16, i32 17}\n",
           "@h = internal addrspace(1) global i64 0, align 16\n!1 = !{i32 32, i32 33}\n")

USE = "declare void @use(...)\n"
SPACE = {**dict.fromkeys(("@m", "@n", "@c"), 4), **dict.fromkeys(("@l", "@u", "@t", "@z", "@y", "@r", "@llvm.amdgcn.module.lds"), 3)}


class Side(list):
    """The lines of one function. `side` selects the declarations of @h and @t."""
    side = 0
    convention = "amdgpu_kernel "
    # The globals that the IR of the function uses.
    uses = ()


def module(functions):
    """fx.module with the calling convention, the input registers and the frame objects of each function, and the globals."""
    side = next(iter(functions.values())).side
    # The largest object with a fixed address ends at 160 (AMDGPUMachineFunctionInfo.cpp:117-129).
    size = '"amdgpu-lds-size"="160" '
    bodies = {n: [x for x in lines if not x.startswith("stack: ")] for n, lines in functions.items()}
    text = fx.module(bodies).replace('"target-cpu"', size + '"target-cpu"')
    at = text.index('  target triple')
    at = text.index("\n", at) + 1
    text = text[:at] + "".join(f"  {x}\n" for x in (GLOBALS + CHANGED[side] + USE).splitlines()) + text[at:]
    for name, lines in functions.items():
        rows = [x.removeprefix("stack: ") for x in lines if x.startswith("stack: ")]
        # The MIR parser needs the alloca of each name.
        found = [re.search(r"name: ([^,']+), .*size: (\d+), alignment: (\d+)", x) for x in rows]
        slots = "".join(f"    %{m[1]} = alloca [{m[2]} x i8], align {m[3]}, addrspace(5)\n" for m in found if m)
        slots += "".join(f"    call void (...) @use(ptr addrspace({SPACE.get(x, 1)}) {x})\n" for x in lines.uses)
        head = f"  define void @{name}() #0 {{\n"
        assert text.count(head) == 1, name
        text = text.replace(head, head.replace("void", lines.convention + "void") + slots)
        if rows:
            start = text.index(f"\nname:            {name}\n")
            at = text.index("\nbody:", start) + 1
            text = text[:at] + "stack:\n" + "".join(f"  - {{ {x} }}\n" for x in rows) + text[at:]
    return legal_pairs.declare(text)


def frame(k, name, size, align, extra=""):
    return f"stack: id: {k}, name: {name}, type: default, offset: 0, size: {size}, alignment: {align}{extra}"


def numbered(text):
    ids = {}
    return [re.sub(r"%(?!bb\b|stack\b|fixed-stack\b)\w+", lambda m: ids.setdefault(m[0], f"%{len(ids)}"), x.strip())
            if not x.startswith("stack: ") else x for x in text.strip("\n").splitlines() if x.strip()]


def code(space, text, result="%r", ty=None):
    """One block. The word %p is the input pointer, P its type and N the type of an index. `%x + 4` is a G_PTR_ADD."""
    place, index = PLACE[space], "i64" if space in (0, 1, 4) else "i32"
    # A result of another width has its own register, so that no register has two views.
    other = {"p0": "$vgpr4_vgpr5", "p3": "$vgpr4"}.get(ty) if {space, ty} in ({0, "p3"}, {3, "p0"}) else None
    target = other or place
    out, count = [], 0
    for line in text.strip().splitlines():
        line = line.strip()
        if m := re.fullmatch(r"(%\w+) = (%\w+) \+ (-?\d+)", line):
            count += 1
            out += [f"%k{count}:_(N) = G_CONSTANT N {m[3]}", f"{m[1]}:_(P) = G_PTR_ADD {m[2]}, %k{count}(N)"]
        elif m := re.fullmatch(r"(%\w+) = (%\w+) & (-?\d+)", line):
            count += 1
            out += [f"%k{count}:_(N) = G_CONSTANT N {m[3]}", f"{m[1]}:_(P) = G_PTRMASK {m[2]}, %k{count}(N)"]
        elif line:
            out.append(line)
    body = "\n".join(x if x.startswith("stack: ") else re.sub(r"\b[NP]\b", lambda m: index if m[0] == "N" else f"p{space}", x)
                     for x in (*[x for x in out if x.startswith("stack: ")],
                               *([f"%p:_(P) = COPY {place}"] if re.search(r"%p\b", text) or result == "%p" else []),
                               *[x for x in out if not x.startswith("stack: ")],
                               f"{target} = COPY {result}({ty or 'P'})", f"S_ENDPGM 0, implicit {target}"))
    return numbered(body)


def paths(one, two):
    """The entry promises an alignment of %p. Block 1 returns `one` and block 2 returns `two`. $vgpr2 selects."""
    return numbered(f"""bb.0:
%p:_(p1) = COPY $vgpr0_vgpr1
%s:_(i32) = COPY $vgpr2
%z:_(i32) = G_CONSTANT i32 0
%m:_(i64) = G_CONSTANT i64 -16
%c:_(i1) = G_ICMP intpred(eq), %s(i32), %z
G_BRCOND %c(i1), %bb.2
G_BR %bb.1
bb.1:
{one}
G_BR %bb.3
bb.2:
{two}
G_BR %bb.3
bb.3:
%r:_(p1) = G_PHI %a(p1), %bb.1, %b(p1), %bb.2
$vgpr0_vgpr1 = COPY %r(p1)
S_ENDPGM 0, implicit $vgpr0_vgpr1""")


def legalized(x, y):
    """The input and the output of the legalizer for one cast that keeps the bits, as in legalize-addrspacecast.mir."""
    return [Side(code(x, f"%r:_(p{y}) = {op} %p(P)", ty=f"p{y}")) for op in ("G_ADDRSPACE_CAST", "G_BITCAST")]


def build():
    out = {}

    def add(name, source, target, expected):
        source, target = Side(source), Side(target)
        target.side = 1
        source.uses = target.uses = sorted(set(re.findall(r"@[-\w$.]+", " ".join([*source, *target]))))
        out[name] = source, target, expected

    def both(name, source, target, expected):
        add(name, source, target, expected)
        add(name + "_back", target, source, expected)
    first, second = frame(0, "a", 16, 16), frame(1, "b", 8, 4)
    zero = "%f:_(P) = G_FRAME_INDEX %stack.0.a\n"
    # Dynamic local memory: a type of size 0.
    empty = "%y:_(P) = G_GLOBAL_VALUE @y\n"
    one = "%g:_(P) = G_FRAME_INDEX %stack.1.b\n"

    def stack(text, result="%r", **kw):
        return code(5, f"{first}\n{second}\n{text}", result, **kw)
    # 28A04: frame objects.
    add("frame_chain", stack(zero + "%q = %f + 4\n%r = %q + 4"), stack(zero + "%r = %f + 8"), PROVED)
    # 28A02: the largest offset in the object, which has 16 bytes.
    add("frame_largest", stack(zero + "%q = %f + 8\n%r = %q + 7"), stack(zero + "%r = %f + 15"), PROVED)
    add("frame_offsets", stack(zero + "%r = %f + 4"), stack(zero + "%r = %f + 8"), REFUTED)
    add("frame_objects", stack(zero, "%f"), stack(one, "%g"), REFUTED)
    # The names say that the objects are apart, but the claim has no such premise. It is not a counterexample either.
    compare = "%c:_(i1) = G_ICMP intpred(eq), %f(P), %g\n%r:_(N) = G_ZEXT %c(i1)"
    add("frame_apart", stack(zero + one + compare, ty="N"), stack("%r:_(N) = G_CONSTANT N 0", ty="N"), OPEN)
    # The distance of two objects. The frame layout can give 16, and the captures do not state it.
    pair = frame(0, "a", 16, 16) + "\n" + frame(1, "b", 16, 16) + "\n"
    ends = pair + zero + one + "%i:_(N) = G_PTRTOINT %f(P)\n%j:_(N) = G_PTRTOINT %g(P)\n%r:_(N) = G_SUB %j, %i"
    both("frame_distance", code(5, ends, ty="N"), code(5, pair + "%r:_(N) = G_CONSTANT N 16", ty="N"), OPEN)
    # The end of one object can be the start of the other one. The last byte cannot.
    both("frame_end", code(5, pair + zero + "%r = %f + 16"), code(5, pair + one, "%g"), OPEN)
    both("frame_last", code(5, pair + zero + "%r = %f + 15"), code(5, pair + one, "%g"), REFUTED)
    # A kernel can have its frame at a constant address.
    both("frame_constant", code(5, pair + zero, "%f"), code(5, pair + "%r:_(P) = G_CONSTANT i32 16"), OPEN)
    # One name, and another declaration in the other capture.
    add("frame_declared_twice", code(5, first + "\n" + zero, "%f"),
        code(5, frame(0, "a", 8, 8) + "\n" + zero, "%f"), OPEN)
    add("frame_undeclared", code(5, zero, "%f"), code(5, zero + "%r = %f + 0"), OPEN)
    spill = frame(0, "a", 8, 8, ", stack-id: sgpr-spill") + "\n" + zero
    add("frame_sgpr_spill", code(5, spill, "%f"), code(5, spill + "%r = %f + 4"), OPEN)
    # An address follows from the stack table and the index. A new name of an object with the same index is no change.
    def table(names):
        return "".join(frame(k, x, 16, 16) + "\n" for k, x in enumerate(names))

    def at(k, name, text=""):
        return f"%f:_(P) = G_FRAME_INDEX %stack.{k}.{name}\n" + text
    twice, once = "%q = %f + 4\n%r = %q + 4", "%r = %f + 8"
    both("frame_renamed", code(5, table("a") + at(0, "a", twice)), code(5, table("b") + at(0, "b", once)), PROVED)
    both("frame_renamed_two", code(5, table("ab") + at(1, "b", twice)), code(5, table("cd") + at(1, "d", once)), PROVED)
    both("frame_other_index", code(5, table("ab") + at(0, "a"), "%f"), code(5, table("ab") + at(1, "b"), "%f"), REFUTED)
    both("frame_renamed_index", code(5, table("ab") + at(0, "a"), "%f"), code(5, table("cd") + at(1, "d"), "%f"), REFUTED)
    # One name at two indexes: the order of the objects changed, so no object has a partner.
    both("frame_exchanged", code(5, table("ab") + at(0, "a", twice)), code(5, table("ba") + at(1, "a", once)), OPEN)
    both("frame_exchanged_index", code(5, table("ab") + at(0, "a", twice)), code(5, table("ba") + at(0, "b", once)), OPEN)
    both("frame_moved", code(5, table("ab") + at(0, "a", twice)), code(5, table("ca") + at(1, "a", once)), OPEN)
    # Another object, before, after or between the objects of the other capture.
    both("frame_added_before", code(5, table("ab") + at(0, "a", twice)), code(5, table("cab") + at(1, "a", once)), OPEN)
    both("frame_added_after", code(5, table("ab") + at(0, "a", twice)), code(5, table("abc") + at(0, "a", once)), OPEN)
    both("frame_added_between", code(5, table("ab") + at(0, "a", twice)), code(5, table("acb") + at(0, "a", once)), OPEN)
    # The index is sufficient. A release build of clang discards the names.
    unnamed = frame(0, "''", 16, 16) + "\n%f:_(P) = G_FRAME_INDEX %stack.0\n"
    add("frame_unnamed", code(5, unnamed + twice), code(5, unnamed + once), PROVED)
    # 28A04: globals.
    a, b, w, e, h = (f"%{x}:_(P) = G_GLOBAL_VALUE @{x}\n" for x in "abweh")
    add("global_chain", code(1, a + "%q = %a + 4\n%r = %q + 8"), code(1, a + "%r = %a + 12"), PROVED)
    add("global_offsets", code(1, a + "%r = %a + 12"), code(1, a + "%r = %a + 11"), REFUTED)
    add("global_objects", code(1, a, "%a"), code(1, b, "%b"), REFUTED)
    # Two objects of one module: the linker fixes their distance.
    ends = "%i:_(N) = G_PTRTOINT %b(P)\n%j:_(N) = G_PTRTOINT %d(P)\n%r:_(N) = G_SUB %j, %i"
    both("global_distance", code(1, b + "%d:_(P) = G_GLOBAL_VALUE @d\n" + ends, ty="N"),
         code(1, "%r:_(N) = G_CONSTANT N 8", ty="N"), OPEN)
    add("global_weak_chain", code(1, w + "%q = %w + 4\n%r = %q + 8"), code(1, w + "%r = %w + 12"), PROVED)
    add("global_weak", code(1, a, "%a"), code(1, w, "%w"), OPEN)
    add("global_external", code(1, b, "%b"), code(1, e, "%e"), OPEN)
    # An internal global has a new name in the other capture. The IR of each function names only its own global.
    d = "%d:_(P) = G_GLOBAL_VALUE @d\n"
    add("global_renamed", code(1, b, "%b"), code(1, d, "%d"), OPEN)
    out["global_renamed"][0].uses, out["global_renamed"][1].uses = ["@b"], ["@d"]
    # Two internal globals exchange their names, so the IR of the function names them in another order.
    for name, sides in dict(global_exchanged=(b, d), global_exchanged_back=(d, b)).items():
        add(name, code(1, sides[0], "%b" if sides[0] is b else "%d"), code(1, sides[1], "%b" if sides[1] is b else "%d"), OPEN)
        out[name][0].uses, out[name][1].uses = ["@b", "@d"], ["@d", "@b"]
    add("global_unmentioned", code(1, b, "%b"), code(1, d, "%d"), OPEN)
    out["global_unmentioned"][0].uses = out["global_unmentioned"][1].uses = []
    m, n, c = (f"%{x}:_(P) = G_GLOBAL_VALUE @{x}\n" for x in "mnc")
    add("global_mergeable", code(4, m, "%m"), code(4, n, "%n"), OPEN)
    add("global_alias", code(1, b, "%b"), code(1, "%x:_(P) = G_GLOBAL_VALUE @al", "%x"), OPEN)
    add("global_declared_twice", code(1, h, "%h"), code(1, h, "%h"), OPEN)
    add("global_constant", code(4, c + "%q = %c + 16\n%r = %q & -16"), code(4, c + "%r = %c + 16"), PROVED)
    # The compiler places this object at its first use, and no capture states the place.
    local = "%l:_(P) = G_GLOBAL_VALUE @l\n"
    add("global_local", code(3, local, "%l"), code(3, "%r:_(P) = G_CONSTANT i32 0"), OPEN)
    add("global_local_chain", code(3, local + "%q = %l + 4\n%r = %q + 4"), code(3, local + "%r = %l + 8"), OPEN)
    ranged = "%r:_(P) = G_GLOBAL_VALUE @r\n"
    add("global_local_range", code(3, ranged + "%q = %r + 4\n%t = %q + 4", "%t"), code(3, ranged + "%q = %r + 8", "%q"), OPEN)
    # The compiler knows this address and can write it as a constant.
    add("global_local_constant", code(3, "%u:_(P) = G_GLOBAL_VALUE @u", "%u"), code(3, "%r:_(P) = G_CONSTANT i32 0"), OPEN)
    # Two offsets from it differ at each address, as in `global_local_offsets`.
    add("global_absolute", code(1, "%s:_(P) = G_GLOBAL_VALUE @s", "%s"),
        code(1, "%s:_(P) = G_GLOBAL_VALUE @s\n%r = %s + 8"), REFUTED)
    # Only the content of the metadata is different: the addresses are 24 and 40.
    fixed, moved = (f"%{x}:_(P) = G_GLOBAL_VALUE @{x}\n" for x in "ut")
    add("global_metadata", code(3, moved + "%q = %t + 4\n%r = %q + 4"), code(3, moved + "%r = %t + 8"), OPEN)
    add("global_metadata_same", code(3, fixed + "%q = %u + 4\n%r = %q + 4"), code(3, fixed + "%r = %u + 8"), PROVED)
    # Two offsets in one object of local memory differ at each address. The compiler can know the address itself.
    both("global_local_offsets", code(3, fixed + "%r = %u + 4"), code(3, fixed + "%r = %u + 8"), REFUTED)
    add("global_constant_offsets", code(4, c + "%r = %c + 8"), code(4, c + "%r = %c + 16"), REFUTED)
    add("global_local_mask", code(3, fixed + "%r = %u & -32"), code(3, fixed, "%u"), OPEN)
    # The legalizer writes a trap for local memory in a function that is not a module entry.
    seven = "%r:_(P) = G_CONSTANT i32 7"
    add("global_local_dead", code(3, seven), code(3, fixed + seven), PROVED)
    # Dynamic local memory: all such variables have one address, which this model does not state.
    add("global_local_dynamic", code(3, seven), code(3, "%z:_(P) = G_GLOBAL_VALUE @z\n" + seven), OPEN)
    add("global_local_empty", code(3, seven), code(3, empty + seven), OPEN)
    add("global_callee_trap", code(3, seven), code(3, fixed + seven), OPEN)
    module_lds = "%l:_(P) = G_GLOBAL_VALUE @llvm.amdgcn.module.lds\n"
    add("global_callee_module", code(3, module_lds + "%q = %l + 4\n%r = %q + 4"), code(3, module_lds + "%r = %l + 8"), PROVED)
    for name in ("global_callee_trap", "global_callee_module"):
        for side in out[name][:2]:
            side.convention = ""
    # 28A08: the alignment of an object.
    add("frame_mask", stack(zero + "%r = %f & -16"), stack(zero, "%f"), PROVED)
    add("frame_mask_after_add", stack(zero + "%q = %f + 4\n%r = %q & -16"), stack(zero + "%r = %f + 4"), REFUTED)
    # The frame of these two functions has %b at the offset 16, so the mask changes nothing.
    add("frame_mask_weak", stack(one + "%r = %g & -16"), stack(one, "%g"), OPEN)
    add("global_mask", code(1, a + "%r = %a & -16"), code(1, a, "%a"), PROVED)
    add("global_mask_weak", code(1, b + "%r = %b & -16"), code(1, b, "%b"), REFUTED)
    # 28A08: G_ASSERT_ALIGN. Only its result is aligned.
    for space in (1, 5):
        promise = "%q:_(P) = G_ASSERT_ALIGN %p, 16\n"
        plain = code(space, "", "%p")
        add(f"assert_mask_p{space}", code(space, promise + "%r = %q & -16"), code(space, promise, "%q"), PROVED)
        add(f"assert_mask_after_add_p{space}", code(space, promise + "%o = %q + 4\n%r = %o & -16"),
            code(space, promise + "%r = %o + 0".replace("%o", "%q").replace("+ 0", "+ 4")), REFUTED)
        add(f"assert_weak_p{space}", code(space, "%q:_(P) = G_ASSERT_ALIGN %p, 4\n%r = %q & -16"),
            code(space, "%q:_(P) = G_ASSERT_ALIGN %p, 4", "%q"), REFUTED)
        add(f"assert_operand_p{space}", code(space, promise + "%r = %p & -16"), code(space, promise, "%p"), REFUTED)
        add(f"assert_drop_p{space}", code(space, promise, "%q"), plain, PROVED)
        add(f"assert_add_p{space}", plain, code(space, promise, "%q"), REFUTED)
        add(f"assert_one_p{space}", plain, code(space, "%q:_(P) = G_ASSERT_ALIGN %p, 1", "%q"), PROVED)
    # 28A08: a promise on one path says nothing on the other path.
    promise, mask = "{0}:_(p1) = G_ASSERT_ALIGN %p, 16", "{0}:_(p1) = G_PTRMASK %p, %m(i64)"
    copy = "{0}:_(p1) = COPY %p(p1)"
    add("assert_same_path", paths(promise.format("%q") + "\n%a:_(p1) = G_PTRMASK %q, %m(i64)", mask.format("%b")),
        paths(promise.format("%a"), mask.format("%b")), PROVED)
    add("assert_other_path", paths(promise.format("%a"), mask.format("%b")),
        paths(promise.format("%a"), copy.format("%b")), REFUTED)
    # 28A07: the legalizer writes the casts that keep the bits as G_BITCAST. Null is 0 in these spaces.
    for x, y in ((0, 1), (1, 0), (0, 4), (4, 0), (1, 4), (4, 1)):
        # The two casts alone are one model graph (`legalized` below), so each side also has offsets.
        end = f"\n%k:_(i64) = G_CONSTANT i64 {{}}\n%r:_(p{y}) = G_PTR_ADD %x, %k(i64)"
        add(f"legalized_{x}_{y}", code(x, f"%q = %p + 4\n%x:_(p{y}) = G_ADDRSPACE_CAST %q(P)" + end.format(8), ty=f"p{y}"),
            code(x, f"%x:_(p{y}) = G_BITCAST %p(P)" + end.format(12), ty=f"p{y}"), PROVED)
        add(f"null_{x}_{y}", code(x, f"%n:_(P) = G_CONSTANT i64 0\n%r:_(p{y}) = G_ADDRSPACE_CAST %n(P)", ty=f"p{y}"),
            code(x, f"%r:_(p{y}) = G_CONSTANT i64 0", ty=f"p{y}"), PROVED)
        # `nonnull` gives poison for null, so the target can drop it and cannot add it.
        plain, flagged = (code(x, f"%r:_(p{y}) = {word}G_ADDRSPACE_CAST %p(P)", ty=f"p{y}") for word in ("", "nonnull "))
        add(f"null_{x}_{y}_flag_drop", flagged, plain, PROVED)
        add(f"null_{x}_{y}_flag_add", plain, flagged, REFUTED)
    # 28A07: flat and local. Null is 0 in flat and -1 in local.
    to_local, to_flat = "%r:_(p3) = G_ADDRSPACE_CAST %p(P)", "%r:_(p0) = G_ADDRSPACE_CAST %p(P)"
    low = "%i:_(i64) = G_PTRTOINT %p(P)\n%t:_(i32) = G_TRUNC %i(i64)\n%l:_(p3) = G_INTTOPTR %t(i32)\n"
    # The instructions of legalize-addrspacecast.mir, test_addrspacecast_p0_to_p3.
    legal = ("%n:_(p3) = G_CONSTANT i32 -1\n%z:_(P) = G_CONSTANT i64 0\n" + low +
             "%c:_(i1) = G_ICMP intpred(ne), %p(P), %z\n%r:_(p3) = G_SELECT %c(i1), %l, %n")
    add("local_from_flat_legalized", code(0, to_local, ty="p3"), code(0, legal, ty="p3"), PROVED)
    add("local_from_flat_lifted", code(0, legal, ty="p3"), code(0, to_local, ty="p3"), PROVED)
    add("local_from_flat_unchecked", code(0, to_local, ty="p3"), code(0, low, "%l", ty="p3"), REFUTED)
    # With `nonnull` the legalizer omits the check of null (AMDGPULegalizerInfo.cpp:2645).
    known = to_local.replace("G_ADDR", "nonnull G_ADDR")
    add("local_from_flat_nonnull", code(0, known, ty="p3"), code(0, low, "%l", ty="p3"), PROVED)
    add("local_from_flat_nonnull_add", code(0, to_local, ty="p3"), code(0, known, ty="p3"), REFUTED)
    null = "%n:_(P) = G_CONSTANT i64 0\n%r:_(p3) = G_ADDRSPACE_CAST %n(P)"
    add("local_from_flat_null", code(0, null, ty="p3"), code(0, "%r:_(p3) = G_CONSTANT i32 -1", ty="p3"), PROVED)
    add("local_from_flat_null_zero", code(0, null, ty="p3"), code(0, "%r:_(p3) = G_CONSTANT i32 0", ty="p3"), REFUTED)
    # The same rule with the aperture. A shift reads the high half of the register.
    high = ("%b:_(i64) = COPY $src_shared_base\n%k:_(i64) = G_CONSTANT i64 32\n%h:_(i64) = G_LSHR %b, %k(i64)\n"
            "%a:_(i32) = G_TRUNC %h(i64)\n%i:_(i32) = G_PTRTOINT %p(P)\n%m:_(p0) = G_MERGE_VALUES %i(i32), %a(i32)\n")
    legal = (high + "%n:_(P) = G_CONSTANT i32 -1\n%z:_(p0) = G_CONSTANT i64 0\n%c:_(i1) = G_ICMP intpred(ne), %p(P), %n\n"
             "%r:_(p0) = G_SELECT %c(i1), %m, %z")
    add("local_to_flat_legalized", code(3, to_flat, ty="p0"), code(3, legal, ty="p0"), PROVED)
    null = "%n:_(P) = G_CONSTANT i32 -1\n%r:_(p0) = G_ADDRSPACE_CAST %n(P)"
    add("local_to_flat_null", code(3, null, ty="p0"), code(3, "%r:_(p0) = G_CONSTANT i64 0", ty="p0"), PROVED)
    known = to_flat.replace("G_ADDR", "nonnull G_ADDR")
    add("local_to_flat_nonnull", code(3, known, ty="p0"), code(3, high, "%m", ty="p0"), PROVED)
    # The aperture is fixed by the hardware and is not in the module. Each difference of these pairs needs its value.
    add("local_to_flat_nonnull_add", code(3, to_flat, ty="p0"), code(3, known, ty="p0"), OPEN)
    add("local_to_flat_unchecked", code(3, to_flat, ty="p0"), code(3, high, "%m", ty="p0"), OPEN)
    add("local_flat_local", code(3, "%x:_(p0) = G_ADDRSPACE_CAST %p(P)\n%r:_(P) = G_ADDRSPACE_CAST %x(p0)"),
        code(3, "", "%p"), OPEN)
    # The flat address 0xffffffff becomes the local null and then the flat null, for each aperture.
    both("flat_local_flat", code(0, "%x:_(p3) = G_ADDRSPACE_CAST %p(P)\n%r:_(P) = G_ADDRSPACE_CAST %x(p3)"),
         code(0, "", "%p"), REFUTED)
    # A bitcast keeps each bit, and the two spaces have pointers of 32 bits.
    add("bitcast_3_5", code(3, "%x:_(p5) = G_BITCAST %p(P)\n%r:_(P) = G_BITCAST %x(p5)"), code(3, "", "%p"), PROVED)
    # Null of the private space is -1. The address 0 is another address.
    test = "%z:_(P) = G_CONSTANT i32 {}\n%c:_(i1) = G_ICMP intpred(eq), %p(P), %z\n%r:_(N) = G_ZEXT %c(i1)"
    add("private_null", code(5, test.format(-1), ty="N"), code(5, test.format(0), ty="N"), REFUTED)
    return out


# The IR, the stack table and the body are the output of `llc -O0 -global-isel -mcpu=gfx1250 -stop-after=irtranslator`
# (LLVM 24) for a function with two allocas or two variables of local memory, without spaces at the end of a line. The
# reviews of this stage found a wrong PROVED for `llc_moved` and `llc_local`, and a wrong REFUTED for `llc_distance`. The
# attributes also have the features of the other fixtures, because a profile needs a wave size.
LLC_LAYOUT = ("e-m:e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-"
              "p9:192:256:256:32-p10:32:32-p11:32:32-p13:32:32-p14:32:32-p15:32:32-i64:64-v16:16-v24:32-v32:32-v48:64-"
              "v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9")
LLC_LOCAL = """@x = external addrspace(3) global i32, align 4
@y = external addrspace(3) global i32, align 4
@llvm.used = appending global [2 x ptr] [ptr addrspacecast (ptr addrspace(3) @x to ptr), ptr addrspacecast (ptr addrspace(3) @y to ptr)], section "llvm.metadata"
"""
LLC_ROW = """  - {{ id: {}, name: {}, type: default, offset: 0, size: 16, alignment: 16,
      stack-id: default, callee-saved-register: '', callee-saved-restored: true,
      debug-info-variable: '', debug-info-expression: '', debug-info-location: '' }}
"""


def llc_module(functions):
    """The printed form of llc for functions of `llc_pairs`."""
    out = f"--- |\n  target datalayout = \"{LLC_LAYOUT}\"\n  target triple = \"amdgcn-amd-amdhsa\"\n"
    if any(x.local for x in functions.values()):
        out += "  \n" + "".join(f"  {x}\n" for x in LLC_LOCAL.splitlines())
    for name, lines in functions.items():
        slots = "".join(f"    %{x} = alloca [16 x i8], align 16, addrspace(5)\n" for x in lines.names)
        out += (f"  \n  ; Function Attrs: noinline optnone\n  define {'amdgpu_gfx ' * lines.local}i32 @{name}() #0 {{\n{slots}"
                + "".join(f"    {x}\n" for x in lines.ir) + "  }\n")
    out += '  \n  attributes #0 = { noinline optnone "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }\n...\n'
    for name, lines in functions.items():
        rows = "".join(LLC_ROW.format(k, x) for k, x in enumerate(lines.names))
        body = "".join(f"    {x}\n" for x in lines if not x.startswith("stack: "))
        rows = f"\n{rows}" if rows else "           []\n"
        out += (f"---\nname:            {name}\nalignment:       4\nlegalized:       false\nregBankSelected: false\n"
                f"selected:        false\nfailedISel:      false\nisSSA:           true\ntracksRegLiveness: true\n"
                f"frameInfo:\n  maxAlignment:    {16 if lines.names else 1}\nfixedStack:      []\nstack:{rows}entry_values:    []\n"
                f"callSites:       []\nconstants:       []\nbody:             |\n  bb.1 (%ir-block.0):\n{body}...\n")
    return out


def llc_pairs():
    """The address of one alloca as the result. The target of a PROVED pair has one instruction less.

    `llc_distance`: both functions return 16 (`llc` gives the offsets 0 and 16). `llc_local`: the first function returns
    4 and the second one 0, because the legalizer places @y before @x only in the first one.
    """
    def printed(lines, ir, names="", local=False):
        lines = Side(lines)
        lines.names, lines.ir, lines.local = names, ir.splitlines(), local
        return lines

    def side(names, returned, dead=True):
        lines = [frame(k, x, 16, 16) for k, x in enumerate(names)]
        lines += [f"%{8 + k}:_(p5) = G_FRAME_INDEX %stack.{k}.{x}" for k, x in enumerate(names) if dead or k == returned]
        lines += [f"%10:_(i32) = G_PTRTOINT %{8 + returned}(p5)", "$vgpr0 = COPY %10(i32)", "SI_RETURN implicit $vgpr0"]
        return printed(lines, f"%p = ptrtoint ptr addrspace(5) %{names[returned]} to i32\nret i32 %p", names)
    one, moved = side("ab", 0), side("ca", 1)
    rows = [frame(k, x, 16, 16) for k, x in enumerate("ab")]
    ir = "%x = ptrtoint ptr addrspace(5) %a to i32\n%y = ptrtoint ptr addrspace(5) %b to i32\n%v = sub i32 %y, %x\nret i32 "
    end = "$vgpr0 = COPY %{}(i32)", "SI_RETURN implicit $vgpr0"
    distance = printed([*rows, "%8:_(p5) = G_FRAME_INDEX %stack.0.a", "%10:_(i32) = G_PTRTOINT %8(p5)",
                        "%9:_(p5) = G_FRAME_INDEX %stack.1.b", "%11:_(i32) = G_PTRTOINT %9(p5)",
                        "%12:_(i32) = G_SUB %11, %10", end[0].format(12), end[1]], ir + "%v", "ab")
    sixteen = printed([*rows, "%13:_(i32) = G_CONSTANT i32 16", end[0].format(13), end[1]], ir + "16", "ab")
    ir = "%a = ptrtoint ptr addrspace(3) @x to i32\n"
    both = printed(["%0:_(p3) = G_GLOBAL_VALUE @x", "%1:_(i32) = G_PTRTOINT %0(p3)", "%2:_(p3) = G_GLOBAL_VALUE @y",
                    "%3:_(i32) = G_PTRTOINT %2(p3)", "%4:_(i32) = G_XOR %1, %3", "%5:_(i32) = G_XOR %4, %3",
                    end[0].format(5), end[1]],
                   ir + "%b = ptrtoint ptr addrspace(3) @y to i32\n%m = xor i32 %a, %b\n%v = xor i32 %m, %b\nret i32 %v", local=True)
    single = printed(["%0:_(p3) = G_GLOBAL_VALUE @x", "%1:_(i32) = G_PTRTOINT %0(p3)", end[0].format(1), end[1]],
                     ir + "ret i32 %a", local=True)
    return dict(llc_distance=(distance, sixteen, OPEN), llc_distance_back=(sixteen, distance, OPEN),
                llc_local=(both, single, OPEN), llc_local_back=(single, both, OPEN),
                llc_moved=(one, moved, OPEN), llc_moved_back=(moved, one, OPEN),
                llc_renamed=(one, side("cd", 0, dead=False), PROVED), llc_index=(one, side("ab", 1), REFUTED))
