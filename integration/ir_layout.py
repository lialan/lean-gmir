"""DataLayout requirements shared by reference IR and machine slices."""
from mir import Unsupported
from target import layout_fields


def check(ok, reason):
    if not ok:
        raise Unsupported(reason)


def check_p0_layout(layout):
    """Check the effective integral 64-bit p0 and index, returning its alignments in bits."""
    check(layout, "missing DataLayout for p0")
    alignments = layout_fields(layout)["p0"]
    check(alignments, "unsupported p0 layout")
    return tuple(alignments)
