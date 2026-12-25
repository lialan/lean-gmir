"""Which physical register names can share storage.

A comparison takes one free input for each entry register. Two names that share storage, for example
`$vgpr2_vgpr3` and `$vgpr2`, are not independent, so such a set of inputs has entry states that no machine has.
"""
import re

# The gap of a graph in which a value depends on a write to another view of the same storage. The graph has one value for
# each name, so it does not show this dependency. No region of such a function has a verdict.
ALIAS = "register-alias"


def units(reg, fp=True):
    """Split a physical register name into storage units, or return None.

    `fp` says that one number names one FP register, as on AArch64. On Arm,
    $d0 holds $s0 and $s1 instead.
    """
    name = reg[1:].removesuffix("_lo16").removesuffix("_hi16")
    if re.fullmatch(r"([vsat]gpr|ttmp)\d+(_\1\d+)*", name):
        return frozenset(name.split("_"))
    if m := re.fullmatch(r"[wx](\d+)", name):
        return frozenset(["x" + m[1]])
    if m := re.fullmatch(r"[bhsdqz](\d+)", name):
        return frozenset(["z" + m[1]]) if fp else None
    if re.fullmatch(r"(sp_reg|fp_reg|scc|vcc|vcc_lo|vcc_hi|exec|exec_lo|exec_hi|m0|mode)", name):
        return frozenset(["m0"] if name == "m0" else [name.partition("_")[0]])
    if m := re.fullmatch(r"(src_(?:(?:shared|private)_(?:base|limit)|flat_scratch_base))(_lo|_hi)?", name):
        # AMDGPU aperture registers (SIRegisterInfo.td). They are read-only.
        return frozenset([m[1]])
    if name.startswith("context."):
        # Immutable adapter inputs have disjoint storage outside the register file.
        return frozenset([name])
    if name.startswith("object."):
        # The address of an object (`region_pointer.OBJECT`). It is an input of the function and no register.
        return frozenset([name])
    return None


def table(locations, arch=None):
    """The storage units of each name, or None if the family is not known."""
    sizes = {x[1] for x in locations if re.fullmatch(r"\$[bhsdqz]\d+", x)}
    fp = len(sizes) < 2 or (arch or "").startswith("aarch64")
    return {x: units(x, fp) for x in locations}


def overlapping(locations, arch=None):
    """Two names may alias unless both families are known and disjoint."""
    names, found, owner = sorted(locations), table(locations, arch), {}
    for x in names:
        if found[x] is None:
            return x if len(names) > 1 else None
        for u in found[x]:
            if owner.setdefault(u, x) != x:
                return x
    return None


def view(name):
    """The register of an entry location and the vector shape of its lanes, or None for the address of an object.

    `region_vector.place` and `region_pointer.OBJECT` give the two forms of the names.
    """
    if name.startswith("$object."):
        return None
    m = re.fullmatch(r"(.+)\[\d+:(\d+xi\d+)\]", name)
    return (m[1], m[2]) if m else (name, None)


def clashing(names):
    """Two of the names that are different views of one storage, or None. The lanes of one vector shape are one view.

    The address of an object is no register, so it shares no storage.
    """
    views = {}
    for x in sorted(names):
        if v := view(x):
            views.setdefault(v, x)
    found, owner = table({reg for reg, _ in views}), {}
    for v, x in views.items():
        if found[v[0]] is None and len(views) > 1:
            return x, next(y for w, y in views.items() if w != v)
        for u in found[v[0]] or ():
            if owner.setdefault(u, v) != v:
                return views[owner[u]], x
    return None


def shared_inputs(old, new):
    """Two entry registers of a pair that are not independent inputs, or None.

    Two known names are not independent if they have a common unit. A name of an unknown family is a problem only
    if each side has a name that the other side does not read: then the two names can be two views of one register.
    The lanes of one vector shape are independent, and so is the address of an object.
    """
    views = {x: v for x in {*old, *new} if (v := view(x))}
    old, new = ({views[x][0] for x in side if x in views} for side in (old, new))
    found, names = table(old | new), sorted(views)
    for k, x in enumerate(names):
        for y in names[k + 1:]:
            (a, form), (b, other) = views[x], views[y]
            if a == b:
                if form != other:
                    return x, y
            elif found[a] is not None and found[b] is not None:
                if found[a] & found[b]:
                    return x, y
            elif (a in old - new and b in new - old) or (b in old - new and a in new - old):
                return x, y
    return None
