"""G_ASSERT_ZEXT and G_ASSERT_SEXT in the program model (27A14). Trusted part.

Sources at the model pin (llvm/docs/GlobalISel/GenericOpcode.md, GenericOpcodes.td, MachineVerifier.cpp):

* The operation "signifies that the contents of a register were previously extended from a smaller type".
* It acts "like copies". It "should always be safe" to replace the destination with the source.
* The immediate is the width of the smaller type. It is at least 1 and less than the width of the scalar.

LLVM does not say what a wrong promise means. The model gives poison to the result of this one instruction:

    G_ASSERT_ZEXT x, k = x if x = x & (2^k - 1), else poison
    G_ASSERT_SEXT x, k = x if x = sext_inreg(x, k), else poison

This is the weakest meaning with both properties that LLVM uses. Poison lets a transformation use the promise at a use of
the result, and the source always refines the result. A wrong promise is no undefined behavior and says nothing about
the source register, so an assertion that the new program adds cannot limit the inputs of the old program. A local
statement has the same meaning (`instruction` in fixed.py), node for node.

G_ASSERT_ALIGN is a promise about a pointer. The program model has no pointers, so a function with it is UNSUPPORTED.
"""
import re

OPERATIONS = ("G_ASSERT_ZEXT", "G_ASSERT_SEXT")
KEY = re.compile(r"(G_ASSERT_[ZS]EXT):([1-9][0-9]{0,2})")


def size(key):
    """The width of the smaller type, or None if the key is no assertion."""
    m = KEY.fullmatch(key)
    return int(m[2]) if m else None


def tree(key, w, args):
    """An assertion as nested nodes `(op, widths, slot, operands)` over its operand, like `flag_tree`."""
    (value,), k = args, size(key)
    if key.startswith("G_ASSERT_ZEXT"):
        back = ("node", "G_AND", [w], 0, [value, ("lit", w, f"{(1 << k) - 1:0{(w + 3) // 4}x}")])
    else:
        back = ("node", f"G_SEXT_INREG:{k}", [w], 0, [value])
    return ("node", "require", [w], 0, [("node", "G_ICMP:eq", [1], 0, [value, back]), value])


def evaluate(key, w):
    """The operation on a defined value. None is poison."""
    k = size(key)
    mask = (1 << k) - 1

    def run(a):
        low = a & mask
        if key.startswith("G_ASSERT_SEXT") and low >> (k - 1):
            low |= (1 << w) - 1 - mask
        return a if a == low else None
    return run
