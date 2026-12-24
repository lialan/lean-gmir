"""G_ASSERT_ZEXT, G_ASSERT_SEXT and the integer form of G_ASSERT_ALIGN in the program model (27A14). Trusted part.

Sources at the model pin (llvm/docs/GlobalISel/GenericOpcode.md, GenericOpcodes.td, MachineVerifier.cpp):

* The operation "signifies that the contents of a register were previously extended from a smaller type".
* It acts "like copies". It "should always be safe" to replace the destination with the source.
* The immediate is the width of the smaller type. It is at least 1 and less than the width of the scalar.
* G_ASSERT_ALIGN "asserts that a value has at least the given alignment". The value can be a scalar: the AMDGPU rules
  have S32 and S64 (AMDGPURegBankLegalizeRules.cpp). The known low bits are zero (GISelValueTracking.cpp).
* All three are optimization hints (TargetOpcodes.def). The selector replaces the destination of a hint with the source
  (InstructionSelect.cpp).

LLVM does not say what a wrong promise means. The model gives poison to the result of this one instruction:

    G_ASSERT_ZEXT x, k = x if x = x & (2^k - 1), else poison
    G_ASSERT_SEXT x, k = x if x = sext_inreg(x, k), else poison
    G_ASSERT_ALIGN x, n = x if x = x & (2^w - n), else poison

The alignment n is a power of two and at most 2^w, as in `assertion_size` of mir.py.

This is the weakest meaning with both properties that LLVM uses. Poison lets a transformation use the promise at a use of
the result, and the source always refines the result. A wrong promise is no undefined behavior and says nothing about
the source register, so an assertion that the new program adds cannot limit the inputs of the old program. A local
statement has the same meaning (`instruction` in fixed.py), node for node.

This file has the integer form of G_ASSERT_ALIGN only. region_pointer.py writes the pointer form as integer operations with
the same meaning.
"""
import re

OPERATIONS = ("G_ASSERT_ZEXT", "G_ASSERT_SEXT", "G_ASSERT_ALIGN")
KEY = re.compile(r"G_ASSERT_[ZS]EXT:([1-9][0-9]{0,2})|G_ASSERT_ALIGN:([1-9][0-9]{0,18})")


def size(key):
    """The width of the smaller type or the alignment, or None if the key is no assertion."""
    m = KEY.fullmatch(key)
    return int(m[1] or m[2]) if m else None


def legal(key, w):
    """Whether the key is an assertion with a legal immediate for a value of `w` bits."""
    k = size(key)
    if k is None:
        return False
    if key.startswith("G_ASSERT_ALIGN"):
        return k & (k - 1) == 0 and k <= 1 << w and k < 1 << 63
    return k < w


def mask(key, w):
    """The bits that a value with the promise of G_ASSERT_ZEXT or G_ASSERT_ALIGN can have."""
    k = size(key)
    return (1 << w) - k if key.startswith("G_ASSERT_ALIGN") else (1 << k) - 1


def tree(key, w, args):
    """An assertion as nested nodes `(op, widths, slot, operands)` over its operand, like `flag_tree`."""
    (value,), k = args, size(key)
    if key.startswith("G_ASSERT_SEXT"):
        back = ("node", f"G_SEXT_INREG:{k}", [w], 0, [value])
    else:
        back = ("node", "G_AND", [w], 0, [value, ("lit", w, f"{mask(key, w):0{(w + 3) // 4}x}")])
    return ("node", "require", [w], 0, [("node", "G_ICMP:eq", [1], 0, [value, back]), value])


def evaluate(key, w):
    """The operation on a defined value. None is poison."""
    k = size(key)

    def run(a):
        if key.startswith("G_ASSERT_SEXT"):
            low = a & ((1 << k) - 1)
            back = low | (1 << w) - (1 << k) if low >> (k - 1) else low
        else:
            back = a & mask(key, w)
        return a if a == back else None
    return run


EXTENSIONS = ("G_ASSERT_ZEXT", "G_ASSERT_SEXT")
BANKS = ("sgpr", "vgpr", "agpr", "vcc")     # AMDGPURegisterBanks.td


def bank(name):
    """The register bank of a bank or a register class in the MIR text. None for `_`, and `?` if this file does not know it."""
    if name == "_":
        return None
    m = re.match(r"(sgpr|sreg|vgpr|vreg|agpr|areg)_", name)
    return name if name in BANKS else m[1][0] + "gpr" if m else "?"


def keeps_bank(to, source):
    """The rule of MachineVerifier.cpp for the banks and classes of an extension assertion, or None if it is not known.

    Only the source can have a bank alone. A result with a class needs the same class. A class of the source and its bank
    for the result is legal.
    """
    if to in ("_", source):
        return True
    a, b = bank(to), bank(source)
    if b is None or to not in BANKS and a != "?":
        return False
    # A scalar class can be in the bank SGPR or VCC. The type decides that.
    return None if "?" in (a, b) or source not in BANKS and {a, b} == {"sgpr", "vcc"} else a == b
