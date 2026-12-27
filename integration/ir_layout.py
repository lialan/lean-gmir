"""DataLayout requirements shared by reference IR and machine slices."""
import re

from mir import Unsupported


def check(ok, reason):
    if not ok:
        raise Unsupported(reason)


def check_p0_layout(layout):
    """Check the effective integral 64-bit p0 and index, returning its alignments in bits."""
    check(layout, "missing DataLayout for p0")
    # DataLayout::setPointerSpec replaces all fields for the same address space.
    p0 = ("", 64, 64, 64, 64)
    names = set()
    for part in layout.split("-"):
        if part.startswith("ni:"):
            check(not any(re.fullmatch("0+", n) for n in part.split(":")), "non-integral p0")
        if not part.startswith("p"):
            continue
        m = re.fullmatch(r"p([euzo]*)0*([0-9]{0,8})(?:\(([^:]+)\))?:0*([0-9]{1,8}):0*([0-9]{1,5})"
                         r"(?::0*([0-9]{1,5})(?::0*([0-9]{1,8}))?)?", part)
        check(m, "invalid pointer specification for p0 layout " + part)
        flags, space, name = m[1], int(m[2] or 0), m[3]
        check(space < 1 << 24 and flags.count("z") + flags.count("o") <= 1, "invalid pointer specification")
        check(space or not set(flags) & {"e", "u"}, "non-integral p0")
        if name:
            check(name not in ("P", "G", "A") and name not in names, "invalid address space name")
            names.add(name)
        size, abi = int(m[4]), int(m[5])
        pref, index = int(m[6] or abi), int(m[7] or size)
        check(0 < index <= size < 1 << 24, "invalid pointer or index size")
        check(8 <= abi <= pref < 1 << 16 and not (abi & (abi - 1) or pref & (pref - 1)),
              "invalid pointer alignment")
        if not space:
            p0 = flags, size, abi, pref, index
    flags, size, abi, pref, index = p0
    check(not flags and size == index == 64, "unsupported p0 layout")
    return abi, pref
