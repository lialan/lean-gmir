"""Check the facts of the LLVM IR part of a function.

A counterexample can be wrong if the tool ignores a premise or a permission of the IR part. So each fact that the tool does not use and
that is not harmless prevents a refutation, and the reason names it. A proof stays valid, because its statement uses no such fact."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

gm = ".lake/build/bin/gmir"
P, R, N, U = "PROVED", "REFUTED", "UNKNOWN", "UNSUPPORTED"
GPU = '"target-cpu"="gfx1100" "target-features"="+wavefrontsize32"'
WORD = ["liveins: $vgpr0", "%0:_(i32) = COPY $vgpr0"]
POINTER = ["liveins: $vgpr0, $vgpr1", "%0:_(p5) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1"]
GLOBAL = ["liveins: $vgpr0_vgpr1, $vgpr2", "%0:_(p1) = COPY $vgpr0_vgpr1", "%1:_(i32) = COPY $vgpr2"]
RETURN = ["$vgpr0 = COPY %9(i32)", "SI_RETURN implicit $vgpr0"]


def add(number):
    return [*WORD, f"%1:_(i32) = G_CONSTANT i32 {number}", "%9:_(i32) = G_ADD %0, %1", *RETURN]


def keep(mask):
    """The complete word, and only the bits of the mask. Each counterexample has another bit."""
    return ([*WORD, "%9:_(i32) = COPY %0", *RETURN],
            [*WORD, f"%1:_(i32) = G_CONSTANT i32 {mask}", "%9:_(i32) = G_AND %0, %1", *RETURN])


def store(value, space=5, offset=0, end="SI_RETURN"):
    """Store %1 or zero behind the pointer %0."""
    code = ["%2:_(i32) = G_CONSTANT i32 0", f"%3:_(i{64 if space == 1 else 32}) = G_CONSTANT i{64 if space == 1 else 32} {offset}",
            f"%4:_(p{space}) = G_PTR_ADD %0, %3"]
    return [*(GLOBAL if space == 1 else POINTER), *code, f"G_STORE {value}, %4 :: (store (i32), addrspace {space})", end]


def stores(value, end="S_ENDPGM 0"):
    """Store a value in private memory and in global memory."""
    return ["liveins: $vgpr0, $vgpr1, $vgpr2_vgpr3", "%0:_(p5) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1", "%2:_(p1) = COPY $vgpr2_vgpr3",
            "%3:_(i32) = G_CONSTANT i32 0", f"G_STORE {value}, %0 :: (store (i32), addrspace 5)",
            f"G_STORE {value}, %2 :: (store (i32), addrspace 1)", end]


def float_stores(op, value):
    """Store a floating-point result in private memory, and a value in global memory."""
    return ["liveins: $vgpr0, $vgpr1, $vgpr2_vgpr3", "%0:_(p5) = COPY $vgpr0", "%1:_(f32) = COPY $vgpr1", "%2:_(p1) = COPY $vgpr2_vgpr3",
            f"%3:_(f32) = {op} %1, %1", "G_STORE %3, %0 :: (store (f32), addrspace 5)",
            f"G_STORE {value}, %2 :: (store (f32), addrspace 1)", "S_ENDPGM 0"]


def fill(size):
    """Set some bytes of private memory after a store in local memory."""
    return ["liveins: $vgpr0, $vgpr1, $vgpr2", "%0:_(p3) = COPY $vgpr0", "%1:_(p5) = COPY $vgpr1", "%2:_(i32) = COPY $vgpr2",
            "%3:_(i8) = G_CONSTANT i8 90", f"%4:_(i32) = G_CONSTANT i32 {size}", "G_STORE %2, %0 :: (store (i32), addrspace 3)",
            "G_MEMSET %1(p5), %3(i8), %4(i32), 0 :: (store (i8), align 1, addrspace 5)", "S_ENDPGM 0"]


def load(metadata):
    """The value of a load and the same value without its high bits."""
    first = [*WORD[:1], "%0:_(p5) = COPY $vgpr0", f"%1:_(i32) = G_LOAD %0 :: (load (i32), {metadata}addrspace 5)"]
    return ([*first, "%9:_(i32) = COPY %1", *RETURN],
            [*first, "%2:_(i32) = G_CONSTANT i32 15", "%9:_(i32) = G_AND %1, %2", *RETURN])


def sum_of_loads(first, second, swap):
    """The sum of two loads, each with its metadata."""
    return ["liveins: $vgpr0, $vgpr1", "%0:_(p5) = COPY $vgpr0", "%1:_(p5) = COPY $vgpr1",
            f"%2:_(i32) = G_LOAD %0 :: (load (i32), {first}addrspace 5)", f"%3:_(i32) = G_LOAD %1 :: (load (i32), {second}addrspace 5)",
            "%9:_(i32) = G_ADD %3, %2" if swap else "%9:_(i32) = G_ADD %2, %3", *RETURN]


def load_of(source, sides):
    return tuple([x.replace("(load (i32)", f"(load (i32) from {source}") for x in side] for side in sides)


def pair(number, amount):
    """Two result registers. The second one is poison if the amount is 32."""
    return ["liveins: $vgpr0, $vgpr1", "%0:_(i32) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1", f"%2:_(i32) = G_CONSTANT i32 {number}",
            f"%3:_(i32) = G_CONSTANT i32 {amount}", "%4:_(i32) = G_ADD %0, %2", "%5:_(i32) = G_SHL %1, %3(i32)", "$vgpr0 = COPY %4(i32)",
            "$vgpr1 = COPY %5(i32)", "SI_RETURN implicit $vgpr0, implicit $vgpr1"]


def loop(value, test="G_ICMP intpred(eq), %0, %1"):
    """The loop has no end if the test is true."""
    return ["liveins: $vgpr0", "successors: %bb.1", "%0:_(i32) = COPY $vgpr0", "%1:_(i32) = G_CONSTANT i32 0", "G_BR %bb.1", "bb.1:",
            "successors: %bb.1, %bb.2", f"%2:_(i1) = {test}", "G_BRCOND %2(i1), %bb.1", "G_BR %bb.2", "bb.2:",
            f"%9:_(i32) = G_CONSTANT i32 {value}", RETURN[0], "S_ENDPGM 0, implicit $vgpr0"]


def ends(mask):
    """A loop that always ends, and then the low bits of the input."""
    return ["liveins: $vgpr0", "successors: %bb.1", "%0:_(i32) = COPY $vgpr0", "G_BR %bb.1", "bb.1:", "successors: %bb.1, %bb.2",
            "%2:_(i1) = G_CONSTANT i1 0", "G_BRCOND %2(i1), %bb.1", "G_BR %bb.2", "bb.2:", f"%5:_(i32) = G_CONSTANT i32 {mask}",
            "%9:_(i32) = G_AND %0, %5", RETURN[0], "S_ENDPGM 0, implicit $vgpr0"]


def low(register, masks):
    """The low bits of one input register."""
    return [[f"liveins: ${register}", f"%0:_(i32) = COPY ${register}", f"%1:_(i32) = G_CONSTANT i32 {mask}", "%9:_(i32) = G_AND %0, %1", *RETURN]
            for mask in masks]


def private(first, end="S_ENDPGM 0"):
    """Load private bytes and store them, or zero, in global memory. Fill other private bytes before."""
    head = ["liveins: $vgpr0, $vgpr1, $vgpr2_vgpr3, $vgpr4", "%0:_(p5) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1",
            "%2:_(p1) = COPY $vgpr2_vgpr3", "%5:_(p5) = COPY $vgpr4", "%6:_(i8) = G_CONSTANT i8 0", "%7:_(i32) = G_CONSTANT i32 4",
            "G_MEMSET %5(p5), %6(i8), %7(i32), 0 :: (store (i32), addrspace 5)", *first, "%3:_(i32) = G_LOAD %0 :: (load (i32), addrspace 5)", "%4:_(i32) = G_CONSTANT i32 0"]
    return [[*head, f"G_STORE {value}, %2 :: (store (i32), addrspace 1)", end] for value in ("%3", "%4")]


def pointer(address, register=0):
    """The two sides differ only if the 64-bit pointer in two registers has this address."""
    words = f"$vgpr{register}", f"$vgpr{register + 1}"
    return ([f"liveins: {words[0]}, {words[1]}", f"%0:_(i32) = COPY {words[0]}", f"%1:_(i32) = COPY {words[1]}",
             f"%2:_(i32) = G_CONSTANT i32 {address}", f"%3:_(i32) = G_CONSTANT i32 {-(address < 0)}", "%4:_(i1) = G_ICMP intpred(eq), %0(i32), %2",
             "%5:_(i1) = G_ICMP intpred(eq), %1(i32), %3", "%6:_(i1) = G_AND %4, %5", "%9:_(i32) = G_ZEXT %6(i1)", *RETURN],
            [f"liveins: {words[0]}, {words[1]}", "%9:_(i32) = G_CONSTANT i32 0", *RETURN])


def halves(registers, *positions):
    """The two sides differ only if two words of the input registers are zero. The names have one or two registers of 32 bits."""
    code, words = ["liveins: " + ", ".join("$" + x for x in registers)], []
    for number, register in enumerate(registers):
        parts = [f"%{len(words) + 10 + x}" for x in range(register.count("gpr"))]
        copy = parts[0] if len(parts) == 1 else f"%{number}"
        code.append(f"{copy}:_(i{32 * len(parts)}) = COPY ${register}")
        if len(parts) > 1:
            code.append(", ".join(x + ":_(i32)" for x in parts) + f" = G_UNMERGE_VALUES {copy}(i64)")
        words += parts
    first, second = (words[x] for x in positions)
    return ([*code, f"%5:_(i32) = G_OR {first}, {second}", "%6:_(i32) = G_CONSTANT i32 0", "%7:_(i1) = G_ICMP intpred(eq), %5(i32), %6",
             "%9:_(i32) = G_ZEXT %7(i1)", *RETURN], [code[0], "%9:_(i32) = G_CONSTANT i32 0", *RETURN])


def kept(*memory, wrong=True, swap=False):
    """Load a word with a memory operand and add a number to it. The two sides can have two operands."""
    return tuple(["liveins: $vgpr0", "%0:_(p5) = COPY $vgpr0", f"%1:_(i32) = G_CONSTANT i32 {1 + side * wrong}",
                  f"%2:_(i32) = G_LOAD %0 :: ({operand}, addrspace 5)", f"%9:_(i32) = G_ADD {'%2, %1' if side and swap else '%1, %2'}", *RETURN]
                 for side, operand in enumerate(memory * 2 if len(memory) == 1 else memory))


def filled(*fills, mask=None):
    """Block operations with a register, a length and a memory operand. Then a wrong constant, or the low bits of the first register."""
    head = ["liveins: $vgpr0, $vgpr1", "%0:_(p5) = COPY $vgpr0", "%1:_(p5) = COPY $vgpr1", "%2:_(i32) = COPY $vgpr0", "%3:_(i8) = G_CONSTANT i8 0"]
    for number, (register, length, operand) in enumerate(fills, 10):
        head += [f"%{number}:_(i32) = G_CONSTANT i32 {length}",
                 f"G_MEMSET %{register}(p5), %3(i8), %{number}(i32), 0 :: (store (i8) into {operand}, addrspace 5)"]
    return [[*head, f"%8:_(i32) = G_CONSTANT i32 {value}", f"%9:_(i32) = {'G_AND' if mask else 'G_ADD'} %2, %8", *RETURN] for value in ((-1, mask) if mask else (1, 2))]


def parts(second):
    """Load two floats. The two sides have two operations on them."""
    return tuple(["liveins: $vgpr0", "%0:_(p5) = COPY $vgpr0", f"%1:_(i32) = G_CONSTANT i32 {second}", "%2:_(p5) = G_PTR_ADD %0, %1(i32)",
                  "%3:_(f32) = G_LOAD %0 :: (load (f32) from %ir.p, addrspace 5)",
                  f"%4:_(f32) = G_LOAD %2 :: (load (f32) from %ir.p + {second}, addrspace 5)", f"%5:_(f32) = {op} %3, %4",
                  "$vgpr0 = COPY %5(f32)", RETURN[1]] for op in ("G_FADD", "G_FMUL"))


def updated(operand):
    """Add one to a word of the local memory with one operation, and add a number to the result."""
    return tuple(["liveins: $vgpr0", "%0:_(p3) = COPY $vgpr0", "%1:_(i32) = G_CONSTANT i32 1", f"%2:_(i32) = G_CONSTANT i32 {number}",
                  f"%3:_(i32) = G_ATOMICRMW_ADD %0(p3), %1 :: (load store seq_cst (i32) on %ir.p{operand}, addrspace 3)",
                  "%9:_(i32) = G_ADD %3, %2", *RETURN] for number in (1, 2))


def branched(operand):
    """Load a float in the second block, and give two results there."""
    return tuple(["successors: %bb.1, %bb.2", "liveins: $vgpr0, $vgpr1", "%0:_(p5) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1", "%2:_(i32) = G_CONSTANT i32 16",
                  "%3:_(i1) = G_ICMP intpred(ult), %1(i32), %2", "G_BRCOND %3(i1), %bb.1", "G_BR %bb.2", "bb.1.ok:",
                  f"%4:_(f32) = G_LOAD %0 :: ({operand}, addrspace 5)", f"%5:_(f32) = {op} %4, %4", "$vgpr0 = COPY %5(f32)", RETURN[1],
                  "bb.2.no:", "$vgpr0 = COPY %1(i32)", RETURN[1]] for op in ("G_FADD", "G_FMUL"))


WRONG = add(1), add(2)
ADDRESS = (["liveins: $vgpr0_vgpr1", "%0:_(p0) = COPY $vgpr0_vgpr1", "%1:_(p0) = G_GLOBAL_VALUE @flat",
            "%2:_(i1) = G_ICMP intpred(eq), %0(p0), %1", "%9:_(i32) = G_ZEXT %2(i1)", *RETURN], ["%9:_(i32) = G_CONSTANT i32 0", *RETURN])
EQUAL = add(1), [*WORD, "%1:_(i32) = G_CONSTANT i32 1", "%9:_(i32) = G_ADD %1, %0", *RETURN]
NULL = ([*WORD, "%1:_(i32) = G_CONSTANT i32 0", "%2:_(i1) = G_ICMP intpred(eq), %0(i32), %1", "%9:_(i32) = G_ZEXT %2(i1)", *RETURN],
        [*WORD, "%9:_(i32) = G_CONSTANT i32 0", *RETURN])
BARRIER = "G_INTRINSIC_CONVERGENT_W_SIDE_EFFECTS intrinsic(@llvm.amdgcn.s.barrier)"
DEAD = store("%1"), store("%2")
# Each counterexample has two addresses with the distance one.
NEAR = (["liveins: $vgpr0, $vgpr1", "%0:_(i32) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1", "%2:_(i32) = G_SUB %0, %1", "%3:_(i32) = G_CONSTANT i32 1",
         "%4:_(i1) = G_ICMP intpred(eq), %2(i32), %3", "%9:_(i32) = G_ZEXT %4(i1)", *RETURN],
        ["liveins: $vgpr0, $vgpr1", "%9:_(i32) = G_CONSTANT i32 0", *RETURN])
# The same with a move of four bytes. The ranges have common bytes in the counterexample.
MOVED = [[*lines[:3], "%5:_(p5) = COPY $vgpr0", "%6:_(p5) = COPY $vgpr1", "%7:_(i32) = G_CONSTANT i32 4",
          "G_MEMMOVE %5(p5), %6(p5), %7(i32), 0 :: (store (i8) into %ir.p, addrspace 5), (load (i8) from %ir.q, addrspace 5)", *lines[3:]]
         for lines in (NEAR[0], [*NEAR[0][:3], *NEAR[1][1:]])]
# The complete word, and the word without the bits 1 to 7. They are equal if the first byte is 0 or 1.
BIT = [["liveins: $vgpr0", "%0:_(p5) = COPY $vgpr0", "%1:_(i32) = G_LOAD %0 :: (load (i32) from %ir.p, addrspace 5)", *lines, *RETURN]
       for lines in (["%9:_(i32) = COPY %1"], ["%2:_(i32) = G_CONSTANT i32 -255", "%9:_(i32) = G_AND %1, %2"])]
KERNEL = [[*lines[:-1], "S_ENDPGM 0, implicit $vgpr0"] for lines in WRONG]
# The number of the trailing zeros. Only zero gives two results.
COUNT = ([*WORD, "%9:_(i32) = G_CTTZ %0(i32)", *RETURN],
         [*WORD, "%1:_(i32) = G_CONSTANT i32 0", "%2:_(i32) = G_SUB %1, %0", "%3:_(i32) = G_AND %0, %2", "%4:_(i32) = G_CTLZ %3(i32)",
          "%5:_(i32) = G_CONSTANT i32 31", "%9:_(i32) = G_SUB %5, %4", *RETURN])
# Only a NaN gives another result.
UNORDERED = ([*WORD, "%1:_(i32) = G_CONSTANT i32 2147483647", "%2:_(i32) = G_AND %0, %1", "%3:_(i32) = G_CONSTANT i32 2139095040",
              "%4:_(i1) = G_ICMP intpred(ugt), %2(i32), %3", "%9:_(i32) = G_ZEXT %4(i1)", *RETURN], NULL[1])
ENDS = loop(1), loop(1, "G_CONSTANT i1 0")
ONE_WORD = ([*WORD, "%9:_(i32) = COPY %0", *RETURN], [*WORD, "%1:_(i16) = G_TRUNC %0(i32)", "%9:_(i32) = G_ANYEXT %1(i16)", *RETURN])
FLOATS = [["liveins: $vgpr0, $vgpr1", "%0:_(f32) = COPY $vgpr0", "%1:_(f32) = COPY $vgpr1", f"%9:_(f32) = {op} %0, %1", "$vgpr0 = COPY %9(f32)", RETURN[1]]
          for op in ("G_FADD", "G_FSUB")]
ONE = [*WORD, "%9:_(i32) = COPY %0", *RETURN], [*WORD, "%1:_(i32) = G_CONSTANT i32 1", "%9:_(i32) = G_UMAX %0, %1", *RETURN]
TWO = "ptr addrspace(5) %p, ptr addrspace(5) %q"
CONVENTIONS = "the two sides have different calling conventions: "
LIMIT = "!range !0, "
ACCESS = "!range !"
BRANCHED = "a branch on a value that can be poison or undef in the LLVM IR"
ACCESSED = "an access through a pointer that can be poison or undef in the LLVM IR"
MISSING = "an access in the LLVM IR that the claim does not have"
UNMATCHED = "an access in the LLVM IR that the old side of the claim does not have"
OUTSIDE = "an access outside of its object in the LLVM IR"
ANYWHERE = "an access that can be outside of its object in the LLVM IR"
WORD_OF = "load (i32) from %ir.p"
NULLED = "an access through a pointer that can be null in the LLVM IR"
FINE = "!amdgpu.no.fine.grained.memory of an instruction in the LLVM IR"
CALLED = "a call of a function with a body in this file in the LLVM IR"
COMPARE = "the tool cannot compare a fact of the LLVM IR between the two sides: "
KEEPS = "no counterexample in which the old side keeps a fact of the LLVM IR: "
HIGH = ([*WORD, "%1:_(i32) = G_CONSTANT i32 65535", "%9:_(i32) = G_AND %0, %1", *RETURN], [*WORD, "%9:_(i32) = COPY %0", *RETURN])
BYTE = ([*WORD, "%1:_(i32) = G_CONSTANT i32 255", "%9:_(i32) = G_AND %0, %1", *RETURN], HIGH[1])
# The high half of the old result is a choice. The new side changes one bit.
FREE = [*WORD, "%1:_(i16) = G_TRUNC %0(i32)", "%9:_(i32) = G_ANYEXT %1(i16)", *RETURN]
FLIPS = {bit: (FREE, [*WORD, f"%1:_(i32) = G_CONSTANT i32 {1 << bit}", "%9:_(i32) = G_XOR %0, %1", *RETURN]) for bit in (0, 8, 16)}
NAN = [*WORD, "%5:_(i16) = G_TRUNC %0(i32)", "%6:_(f16) = G_BITCAST %5(i16)", "%7:_(f16) = G_FCONSTANT half 0xH7E00",
       "%8:_(f16) = G_FADD %6, %7"]
UNDEFINED = ([*NAN, "%1:_(i32) = G_IMPLICIT_DEF", "%2:_(i32) = G_CONSTANT i32 1", "%9:_(i32) = G_AND %1, %2", *RETURN],
             [*NAN, "%9:_(i32) = G_CONSTANT i32 5", *RETURN])
GROUP = '"amdgpu-flat-work-group-size"="1,%d"'
GROUPS = '"amdgpu-max-num-workgroups"="4,4,4"'
UNWRITTEN = "a load of private memory that the entry function did not write"
WORDS = "ptr addrspace(5) {}%p, i32 %x"
FIVE = "dead_on_return(4) "
RANGE = "range(i32 0, 10) of argument 0"
# Name: the result and the attributes of the result, the arguments, the function attributes, the two bodies, the status, the fact in the
# reason. A list of two items has one text for each side.
CASES = {
    # The caller cannot read these bytes after the return.
    "dead_on_return": ("void", WORDS.format(FIVE), "", DEAD, N, FIVE + "of argument 0"),
    "dead_all": ("void", WORDS.format("dead_on_return "), "", DEAD, N, "dead_on_return of argument 0"),
    "dead_outside": ("void", WORDS.format(FIVE), "", (store("%1", offset=4), store("%2", offset=4)), N, FIVE + "of argument 0"),
    "dead_unused": ("i32", "i32 %x, ptr addrspace(5) dead_on_return(4) %p", "", WRONG, R, None),
    "observed": ("void", WORDS.format(""), "", DEAD, R, None),
    # The tool does not know an attribute. It can still prove the pair.
    "unknown": ("i32", "i32 %x", '"new-fact"="7"', WRONG, N, '"new-fact"="7"'),
    "unknown_argument": ("i32", 'i32 "new-fact" %x', "", WRONG, N, '"new-fact" of argument 0'),
    "unknown_equal": ("i32", "i32 %x", '"new-fact"="7"', EQUAL, P, None),
    # Premises of the inputs. Each counterexample of the first pairs violates the fact, so the same pair without the fact is wrong.
    "range": ("i32", "i32 range(i32 0, 10) %x", "", keep(15), N, RANGE),
    "range_plain": ("i32", "i32 %x", "", keep(15), R, None),
    "zeroext": ("i32", "i8 zeroext %x", "", keep(255), N, "zeroext of argument 0"),
    "zeroext_plain": ("i32", "i8 %x", "", keep(255), R, None),
    "align": ("i32", "ptr addrspace(5) align 16 %p", "", keep(-16), N, "align 16 of argument 0"),
    "align_plain": ("i32", "ptr addrspace(5) %p", "", keep(-16), R, None),
    "nonnull": ("i32", "ptr addrspace(5) nonnull %p", "", NULL, N, "nonnull of argument 0"),
    "nonnull_plain": ("i32", "ptr addrspace(5) %p", "", NULL, R, None),
    "range_equal": ("i32", "i32 range(i32 0, 10) %x", "", EQUAL, P, None),
    "dereferenceable": ("void", WORDS.format("dereferenceable(4) "), "", DEAD, N, "dereferenceable(4) of argument 0"),
    "noalias": ("void", WORDS.format("noalias "), "", DEAD, N, "noalias of argument 0"),
    "returned": ("i32", "i32 returned %x", "", WRONG, N, "returned of argument 0"),
    "load_range": ("i32", "ptr addrspace(5) %p", "", load("!range !0, "), N, ACCESS),
    # The number of a metadata node is not its meaning: !0 is another range on the new side. The text also does not name the access.
    "load_range_number": ("i32", TWO, "", (sum_of_loads(LIMIT, "", 0), sum_of_loads(LIMIT, "", 1)), N, COMPARE + ACCESS),
    "load_range_moves": ("i32", TWO, "", (sum_of_loads(LIMIT, "", 0), sum_of_loads("", LIMIT, 1)), N, COMPARE + ACCESS),
    "load_range_dropped": ("i32", TWO, "", (sum_of_loads(LIMIT, "", 0), sum_of_loads("", "", 1)), P, None),
    "load_range_added": ("i32", TWO, "", (sum_of_loads("", "", 0), sum_of_loads(LIMIT, "", 1)), N, "only the target side has a fact"),
    "metadata_number": ("i32", "i32 %x", "!new_fact !1", EQUAL, N, COMPARE + "!new_fact"),
    "named_type": ("i32", "i32 %x, ptr addrspace(5) byval(%S) %p", "", EQUAL, N, COMPARE + "byval(%S) of argument 1"),
    "plain_type": ("i32", "i32 %x, ptr addrspace(5) byval(i32) %p", "", EQUAL, P, None),
    # The module has the bytes of a constant, and the caller can write the other global.
    "load_constant": ("i32", "ptr addrspace(5) %p", "", load_of("@constant", load("")), N, "the constant @constant of a memory access"),
    "load_constant_equal": ("i32", TWO, "", load_of("@constant", (sum_of_loads("", "", 0), sum_of_loads("", "", 1))), N,
                            COMPARE + "the constant @constant of a memory access"),
    "load_global": ("i32", "ptr addrspace(5) %p", "", load_of("@global", load("")), R, None),
    "load_expression": ("i32", "ptr addrspace(5) %p", "", load_of("`ptr addrspace(5) getelementptr (i8, ptr addrspace(5) @constant, i32 4)`",
                                                                  load("")), N, "the constant @constant of a memory access"),
    "load_offset_constant": ("i32", "ptr addrspace(5) %p", "", load_of("%ir.a", load("")), N, "the constant @constant of a memory access"),
    # No other module can write this variable.
    "load_internal": ("i32", "ptr addrspace(5) %p", "", load_of("@internal", load("")), N, "a load from @internal, which only its module can write"),
    "load_offset_argument": ("i32", "ptr addrspace(5) %p", "", load_of("%ir.a", load("")), R, None),
    "load_unknown_object": ("i32", "ptr addrspace(5) %p", "", load_of("%ir.a", load("")), N, "a load from an unknown object of the LLVM IR"),
    "load_two_objects": ("i32", "ptr addrspace(5) %p, i1 %c", "", load_of("%ir.a", load("")), N, "a load from an unknown object of the LLVM IR"),
    "load_alloca": ("i32", "ptr addrspace(5) %p", "", load_of("%ir.a", load("")), N, "a load from an alloca without a store before it"),
    # The IR part has a load, and the machine code does not say which object it reads.
    "load_no_object": ("i32", "ptr addrspace(5) %p", "", load(""), N, "a load without an object of the LLVM IR"),
    # The limit is only for a counterexample.
    "load_internal_equal": ("i32", TWO, "", load_of("@internal", (sum_of_loads("", "", 0), sum_of_loads("", "", 1))), P, None),
    # The body can exclude a value. The machine code has no instruction for these facts.
    "assume_load": ("i32", "ptr addrspace(5) %p", "", load_of("%ir.p", load("")), N, "a call of llvm.assume in the LLVM IR"),
    "assume_argument": ("i32", "i32 %x", "", keep(15), N, "a call of llvm.assume in the LLVM IR"),
    "assume_bundle": ("i32", "ptr addrspace(5) %p", "", keep(-16), N, "a call of llvm.assume in the LLVM IR"),
    "assume_equal": ("i32", "i32 %x", "", EQUAL, N, COMPARE + "a call of llvm.assume in the LLVM IR"),
    "body_nonnull": ("i32", "ptr addrspace(5) %p", "", load_of("%ir.p", load("")), N, "!nonnull of an instruction in the LLVM IR"),
    "body_noundef": ("i32", "ptr addrspace(5) %p", "", load_of("%ir.p", load("")), R, None),
    "body_range": ("i32", "i32 %x", "", WRONG, N, "range(i32 0, 10) of the result of a call in the LLVM IR"),
    # The IR load has the range, and the memory operand of the machine code does not have it.
    "load_range_body": ("i32", "ptr addrspace(5) %p", "", load_of("%ir.p", load("")), N, "!range of an instruction in the LLVM IR"),
    # A premise of only the new side: the two sides have the same machine code, but the new side has fewer defined executions.
    "range_new": ("i32", TWO, "", EQUAL, N, "only the target side has a fact"),
    "range_old": ("i32", TWO, "", EQUAL, P, None),
    "noundef_new": ("i32", TWO, "", EQUAL, N, "only the target side has a fact"),
    "noundef_old": ("i32", TWO, "", EQUAL, P, None),
    "noundef_both": ("i32", TWO, "", EQUAL, P, None),
    "range_both": ("i32", TWO, "", EQUAL, P, None),
    # The machine code does not have the condition, and only the other branch has a defined execution.
    "branch_unreachable": ("i32", "i32 %x", "", keep(15), N, "a branch to unreachable in the LLVM IR"),
    "branch_unreachable_both": ("i32", "i32 %x", "", EQUAL, P, None),
    # No branch goes to the block with unreachable.
    "branch_dead": ("i32", "i32 %x", "", WRONG, R, None),
    "branch_trap": ("i32", "i32 %x", "", keep(15), R, None),
    # The form of the same branches after the IR passes of AMDGPU: the block has a call and then a branch.
    "wave_unreachable": ("i32", "i32 %x", "", keep(15), N, "a branch to unreachable in the LLVM IR"),
    "wave_unreachable_new": ("i32", "i32 %x", "", EQUAL, N, "only the target side has a fact"),
    "wave_unreachable_old": ("i32", "i32 %x", "", EQUAL, P, None),
    "wave_trap": ("i32", "i32 %x", "", keep(15), R, None),
    # Other undefined behavior that the tool finds in the body.
    "branch_poison": ("i32", "i32 %x", "", keep(15), N, BRANCHED),
    "branch_poison_new": ("i32", "i32 %x", "", EQUAL, N, "only the target side has a fact"),
    "branch_poison_both": ("i32", "i32 %x", "", EQUAL, P, None),
    "branch_poison_select": ("i32", "i32 %x", "", keep(15), N, BRANCHED),
    "branch_null": ("i32", "i32 %x", "", keep(15), N, NULLED),
    # Zero can be an address of the global memory, but LLVM knows no object there.
    "branch_null_global": ("i32", "i32 %x", "", keep(15), N, ANYWHERE),
    "branch_divide": ("i32", "i32 %x", "", keep(15), N, "a division by a value that can be zero, poison or undef in the LLVM IR"),
    "branch_call": ("i32", "i32 %x", "", keep(15), N, "a call of a pointer that can be null in the LLVM IR"),
    # After a call that does not return, no other instruction has a defined execution.
    "branch_trap_null": ("i32", "i32 %x", "", keep(15), R, None),
    # Each call of an intrinsic is open unless the tool has a reason.
    "call_open": ("i32", "ptr %q, i32 %x", "", WRONG, N, "a call of llvm.invariant.start in the LLVM IR"),
    "call_open_new": ("i32", "ptr %q, i32 %x", "", EQUAL, N, "only the target side has a fact"),
    "call_open_both": ("i32", "ptr %q, i32 %x", "", EQUAL, P, None),
    # The compiler can remove a loop that must end. The loop of the machine code is another one.
    "loop_other": ("i32", "i32 %x", "mustprogress", (ends(-1), ends(15)), N, "a loop that must end in the LLVM IR"),
    "loop_other_option": ("i32", "i32 %x", "", (ends(-1), ends(15)), N, "!llvm.loop of an instruction in the LLVM IR"),
    "loop_other_plain": ("i32", "i32 %x", "", (ends(-1), ends(15)), R, None),
    "loop_option": ("i32", "i32 %x", "", ENDS, N, "!llvm.loop of an instruction in the LLVM IR"),
    # The two ranges of llvm.memcpy are equal or have no common byte. The ranges of llvm.memmove can overlap.
    "copy_apart": ("i32", TWO, "", NEAR, N, "a call of llvm.memcpy in the LLVM IR"),
    "copy_inline_apart": ("i32", TWO, "", NEAR, N, "a call of llvm.memcpy.inline in the LLVM IR"),
    "move_apart": ("i32", TWO, "", MOVED, R, None),
    # The attributes of an argument of a call exclude inputs.
    "call_nonnull": ("i32", "ptr addrspace(5) %p", "", NULL, N, "nonnull of an argument of a call in the LLVM IR"),
    "fill_nonnull": ("i32", "ptr addrspace(5) %p", "", NULL, N, "nonnull of an argument of a call in the LLVM IR"),
    "fill_plain": ("i32", "ptr addrspace(5) %p", "", NULL, R, None),
    "declared_nonnull": ("i32", "ptr addrspace(5) %p", "", NULL, N, "nonnull of an argument of a call in the LLVM IR"),
    "call_range": ("i32", "i32 %x", "", keep(15), N, "range(i32 0, 16) of an argument of a call in the LLVM IR"),
    "call_class": ("i32", "float %x", "", UNORDERED, N, "nofpclass(nan) of an argument of a call in the LLVM IR"),
    "call_undefined": ("i32", "i32 %x", "", keep(15), N, "noundef of an argument of a call in the LLVM IR"),
    "call_defined": ("i32", "i32 %x", "", keep(15), R, None),
    # The caller gives defined bytes, but the first bytes of an alloca are undefined.
    "call_loaded": ("i32", "i32 %x, ptr addrspace(5) %p", "", keep(15), R, None),
    "call_alloca": ("i32", "i32 %x", "", keep(15), N, "noundef of an argument of a call in the LLVM IR"),
    "call_bit": ("i32", "ptr addrspace(5) %p", "", BIT, N, "noundef of an argument of a call in the LLVM IR"),
    "call_bit_member": ("i32", "ptr addrspace(5) %p", "", BIT, N, "noundef of an argument of a call in the LLVM IR"),
    "call_bit_element": ("i32", "ptr addrspace(5) %p", "", BIT, N, "noundef of an argument of a call in the LLVM IR"),
    "call_byte": ("i32", "ptr addrspace(5) %p", "", BIT, R, None),
    # The local memory of a kernel has no defined first value.
    "call_kernel_local": ("amdgpu_kernel void", "ptr addrspace(3) %p", "", KERNEL, N, "noundef of an argument of a call in the LLVM IR"),
    "call_kernel_global": ("amdgpu_kernel void", "ptr addrspace(1) %p", "", KERNEL, R, None),
    "return_trap": ("i32", "i32 %x", "willreturn", keep(15), N, "a call that must return in the LLVM IR"),
    "return_loop_trap": ("i32", "i32 %x", "willreturn", keep(15), N, "a call that must return in the LLVM IR"),
    "return_self": ("i32", "i32 %x", "willreturn", keep(15), N, CALLED),
    "return_self_progress": ("i32", "i32 %x", "mustprogress", keep(15), N, CALLED),
    "call_endless": ("i32", "i32 %x", "", keep(15), N, CALLED),
    "call_alias_nonnull": ("i32", "ptr addrspace(5) %p", "", NULL, N, CALLED),
    "branch_shift": ("i32", "i32 %x", "", keep(31), N, BRANCHED),
    "branch_shift_constant": ("i32", "i32 %x", "", keep(31), R, None),
    "branch_phi": ("i32", "i32 %x", "", keep(15), N, BRANCHED),
    "branch_element": ("i32", "i32 %x", "", keep(15), N, BRANCHED),
    "branch_expect": ("i32", "i32 %x", "", keep(15), N, BRANCHED),
    "branch_flag": ("i32", "i32 %x", "", keep(15), N, BRANCHED),
    "branch_freeze": ("i32", "i32 %x", "", keep(15), R, None),
    "switch_shift": ("i32", "i32 %x", "", keep(31), N, BRANCHED),
    "divide_selected": ("i32", "i32 %x", "", keep(15), N, "a division by a value that can be zero, poison or undef in the LLVM IR"),
    "divide_minus": ("i32", "i32 %x", "", keep(15), N, "a division by a value that can be zero, -1, poison or undef in the LLVM IR"),
    "divide_constant": ("i32", "i32 %x", "", keep(15), R, None),
    "access_selected": ("i32", "i32 %x, ptr %q", "", keep(15), N, NULLED),
    "access_inbounds": ("i32", "i32 %x, ptr addrspace(5) %p", "", keep(15), N, ACCESSED),
    "access_plain": ("i32", "i32 %x, ptr addrspace(5) %p", "", keep(15), R, None),
    "null_freeze": ("i32", "i32 %x, ptr %q", "", keep(15), N, NULLED),
    "null_member": ("i32", "i32 %x, ptr %q", "", keep(15), N, NULLED),
    "null_lane": ("i32", "i32 %x, ptr %q", "", keep(15), N, NULLED),
    "null_mask": ("i32", "i32 %x, ptr %q", "", keep(15), N, NULLED),
    "null_least": ("i32", "i32 %x, ptr %q", "", keep(15), N, NULLED),
    "null_intrinsic": ("i32", "i32 %x, ptr %q", "", keep(15), N, NULLED),
    "null_fill": ("i32", "i32 %x, ptr %q", "", keep(15), N, NULLED),
    "null_weak": ("i32", "i32 %x", "", keep(15), N, NULLED),
    # The two sides differ only for a null argument. A counterexample states that the argument is not null.
    "null_load": ("i32", "ptr %p", "", pointer(0), N, NULLED),
    "null_store": ("i32", "ptr %p", "", pointer(0), N, NULLED),
    "null_call": ("i32", "ptr %p", "", pointer(0), N, "a call of a pointer that can be null in the LLVM IR"),
    "null_function": ("i32", "i32 %x", "", keep(15), N, "a call of a pointer that can be null in the LLVM IR"),
    "null_function_new": ("i32", "i32 %x", "", EQUAL, N, "a call of a pointer that can be null in the LLVM IR"),
    "null_loaded": ("i32", "i32 %x, ptr addrspace(5) %p", "", keep(15), N, NULLED),
    "null_new": ("i32", "i32 %x, ptr %q", "", EQUAL, N, NULLED),
    "null_unread": ("i32", "ptr %p", "", pointer(0), R, None),
    "null_permitted": ("i32", "ptr %p", "null_pointer_is_valid", pointer(0), R, None),
    # No side reads the high word, so the caller can select it.
    "null_low": ("i32", "ptr %p", "", NULL, R, None),
    "null_offset": ("i32", "ptr %p", "", pointer(-8), N, NULLED),
    # The base of an address has no object if it is null, also if the address is not null.
    "null_offset_base": ("i32", "ptr %p", "", pointer(0), N, NULLED),
    "null_negative": ("i32", "ptr %p", "", pointer(8), N, NULLED),
    "null_negative_base": ("i32", "ptr %p", "", pointer(0), N, NULLED),
    "null_chain": ("i32", "ptr %p", "", pointer(-8), N, NULLED),
    "null_inbounds": ("i32", "ptr %p", "", pointer(1), N, ACCESSED),
    "null_select": ("i32", "ptr %p, ptr %q", "", pointer(0, 2), N, NULLED),
    "null_merge": ("i32", "ptr %p, ptr %q, i32 %x", "", pointer(0), N, NULLED),
    "null_merge_second": ("i32", "ptr %p, ptr %q, i32 %x", "", pointer(0, 2), N, NULLED),
    "null_frozen": ("i32", "ptr noundef %p", "", pointer(0), N, NULLED),
    # One read has the last word of an argument and the first word of the next one.
    "null_words_after": ("i32", "i32 %x, ptr %p", "", halves(("vgpr0_vgpr1", "vgpr2"), 1, 2), N, NULLED),
    "null_words_before": ("i32", "ptr %p, i32 %x", "", halves(("vgpr0", "vgpr1_vgpr2"), 0, 1), N, NULLED),
    "null_words_both": ("i32", "i32 %x, ptr %p, i32 %y", "", halves(("vgpr0_vgpr1", "vgpr2_vgpr3"), 1, 2), N, NULLED),
    "null_words_scalar": ("i32", "i32 inreg %x, ptr inreg %p", "", halves(("sgpr0_sgpr1", "sgpr2"), 1, 2), N, NULLED),
    "null_words_apart": ("i32", "i32 %x, ptr %p", "", halves(("vgpr0_vgpr1", "vgpr2"), 1, 2), R, None),
    "null_cycle": ("i32", "ptr %p, i32 %x", "", low("vgpr2", (15, 7)), N, NULLED),
    "null_kernel": ("amdgpu_kernel void", "ptr %p", "", KERNEL, N, NULLED),
    "null_argument_new": ("i32", "ptr %p", "", EQUAL, N, "only the target side has a fact"),
    "null_argument_equal": ("i32", "ptr %p", "", EQUAL, P, None),
    # Each form of counterexample states it.
    "premise_plain": ("i32", "ptr %p, i32 %x", "", low("vgpr2", (15, 7)), R, None),
    "premise_range": ("range(i32 0, 100) i32", "ptr %p, i32 %x", "", low("vgpr2", (15, 7)), R, None),
    "premise_offset": ("i32", "ptr %p, i32 %x", "", low("vgpr2", (15, 7)), R, None),
    "premise_negative": ("i32", "ptr %p, i32 %x", "", low("vgpr2", (15, 7)), R, None),
    "premise_wide": ("i32", "ptr %p, i64 %x", "", halves(("vgpr0_vgpr1", "vgpr2"), 0, 0), R, None),
    "premise_loop": ("i32", "ptr %p", "", (ends(15), ends(7)), R, None),
    "premise_choice": ("i32", "ptr %p", "", ONE_WORD, R, None),
    "premise_float": ("i32", "ptr %p", "", FLOATS, R, None),
    "premise_load": ("i32", "ptr addrspace(5) %p, ptr %q", "", BIT, R, None),
    "address_global": ("i32", "i32 %x", "", keep(15), R, None),
    "address_freeze": ("i32", "i32 %x", "", keep(15), R, None),
    "address_poison": ("i32", "i32 %x", "", keep(15), N, NULLED),
    "address_alloca": ("i32", "i32 %x", "", keep(15), R, None),
    "call_shader_local": ("spir_kernel void", "ptr addrspace(3) %p", "", KERNEL, N, "noundef of an argument of a call in the LLVM IR"),
    "result_flag": ("noundef i32", "i32 %x", "", keep(15), N, "a noundef result that can be poison or undef in the LLVM IR"),
    "result_defined": ("noundef i32", "i32 %x", "", keep(15), R, None),
    "result_flag_equal": ("noundef i32", "i32 %x", "", EQUAL, P, None),
    "fill_poison": ("i32", "i32 %x, ptr addrspace(5) %p", "", keep(15), N, "a length that can be poison or undef in the LLVM IR"),
    "fill_selected": ("i32", "i32 %x, ptr addrspace(5) %p", "", keep(15), N, "a length that can be poison or undef in the LLVM IR"),
    "unlisted": ("i32", "i32 %x", "", keep(15), N, "a terminator indirectbr in the LLVM IR"),
    "return_call": ("i32", "i32 %x", "willreturn", keep(15), R, None),
    # The result of the shift is poison if the amount is 32 or more.
    "shift_noundef": ("i32", "i32 %x", "", keep(31), N, "noundef of the result of a call in the LLVM IR"),
    "shift_noundef_equal": ("i32", "i32 %x", "", EQUAL, P, None),
    "call_noundef_body": ("i32", "i32 %x", "", EQUAL, P, None),
    "call_noundef_body_differs": ("i32", "i32 %x", "", EQUAL, N, COMPARE + CALLED),
    "shift_open": ("i32", "i32 %x", "", keep(31), N, "a call of llvm.sshl.sat in the LLVM IR"),
    "shift_constant": ("i32", "i32 %x", "", keep(31), R, None),
    # Zero gives poison, and the two sides give it two values.
    "count_poison": ("i32", "i32 %x", "", COUNT, N, "a call of llvm.cttz in the LLVM IR"),
    "count_plain": ("i32", "i32 %x", "", COUNT, R, None),
    # A body with only unreachable says nothing if the two sides have it.
    "stub_new": ("i32", "i32 %x", "", EQUAL, N, "a body with only unreachable in the LLVM IR"),
    "stub_old": ("i32", "i32 %x", "", EQUAL, P, None),
    "stub_old_wrong": ("i32", "i32 %x", "", WRONG, N, "a body with only unreachable in the LLVM IR"),
    "entry_unreachable": ("i32", "i32 %x", "", WRONG, N, "an execution to unreachable in the LLVM IR"),
    # The two bodies have the same text, but not the same type, global variable, function or target of an alias.
    "refer_type": ("i32", "i32 %x, ptr %q", "", EQUAL, N, COMPARE + "a flag of add in the LLVM IR"),
    "refer_global": ("i32", "i32 %x", "", EQUAL, N, COMPARE + "a flag of getelementptr in the LLVM IR"),
    "refer_function": ("i32", "i32 %x", "", EQUAL, N, COMPARE + CALLED),
    "refer_alias": ("i32", "i32 %x", "", EQUAL, N, COMPARE + "a flag of add in the LLVM IR"),
    "refer_equal": ("i32", "i32 %x", "", EQUAL, P, None),
    # A fact of only the new side prevents a proof, also if it cannot make a counterexample wrong.
    "flag_new": ("i32", "i32 %x", "", EQUAL, N, "a flag of add in the LLVM IR"),
    "flag_old": ("i32", "i32 %x", "", EQUAL, P, None),
    "flag_both": ("i32", "i32 %x", "", EQUAL, P, None),
    "flag_wrong": ("i32", "i32 %x", "", WRONG, R, None),
    # The two bodies have this flag, but on different values.
    "flag_other": ("i32", "i32 %x", "", EQUAL, N, COMPARE + "a flag of add in the LLVM IR"),
    "address_new": ("i32", TWO, "", EQUAL, N, "a flag of getelementptr in the LLVM IR"),
    "tbaa_new": ("i32", TWO, "", EQUAL, N, "!tbaa of an instruction in the LLVM IR"),
    "tbaa_old": ("i32", TWO, "", EQUAL, P, None),
    "tbaa_both": ("i32", TWO, "", EQUAL, P, None),
    "uniform_new": ("i32", TWO, "", EQUAL, N, "!amdgpu.uniform of an instruction in the LLVM IR"),
    # One number, but the two nodes have different content.
    "uniform_both": ("i32", TWO, "", EQUAL, N, COMPARE + "!amdgpu.uniform of an instruction in the LLVM IR"),
    "call_noundef_new": ("i32", "i32 %x", "", EQUAL, N, "noundef of an argument of a call in the LLVM IR"),
    "call_noundef_both": ("i32", "i32 %x", "", EQUAL, P, None),
    "argument_noundef_new": ("i32", ["i32 %x", "i32 noundef %x"], "", EQUAL, N, "noundef of argument 0"),
    "result_noundef_new": (["i32", "noundef i32"], "i32 %x", "", EQUAL, N, "noundef of the result"),
    "function_nounwind_new": ("i32", "i32 %x", ["", "nounwind"], EQUAL, N, "nounwind"),
    # These say nothing about the behavior.
    "hint_new": ("i32", TWO, "", EQUAL, P, None),
    "loop_hint_new": ("i32", "i32 %x", "", EQUAL, P, None),
    "loop_order_new": ("i32", "i32 %x", "", EQUAL, N, "!llvm.loop of an instruction in the LLVM IR"),
    "function_noinline_new": ("i32", "i32 %x", ["", "noinline"], EQUAL, P, None),
    # These calls state nothing about a value.
    "body_trap": ("i32", "i32 %x", "", WRONG, R, None),
    "body_fake_use": ("i32", "i32 %x", "", WRONG, R, None),
    "body_count": ("i32", "i32 %x", "", WRONG, R, None),
    "body_sideeffect": ("i32", "i32 %x", "", WRONG, R, None),
    "load_plain": ("i32", "ptr addrspace(5) %p", "", load(""), R, None),
    # These cannot exclude a witness: the entry contract gives a defined value, and the type fills its register.
    "noundef": ("noundef i32", "i32 noundef %x", "", WRONG, R, None),
    "signext": ("i32", "i32 signext %x", "", WRONG, R, None),
    "noalias_unused": ("i32", "i32 %x, ptr noalias %p", "", WRONG, R, None),
    # Premises of the behavior.
    "result_dereferenceable": ("dereferenceable(4) ptr addrspace(5)", "i32 %x", "", WRONG, N, "dereferenceable(4) of the result"),
    # A counterexample states these. In the first pair of each fact, the old side can keep the fact. In the second pair, each difference
    # needs an old result that violates it.
    "result_range": ("range(i32 0, 10) i32", "i32 %x", "", WRONG, R, None),
    "result_range_never": ("range(i32 0, 10) i32", "i32 %x", "", keep(15), N, KEEPS + "range(i32 0, 10) of the result"),
    "result_range_wraps": ("range(i32 -4, 16) i32", "i32 %x", "", keep(15), R, None),
    "result_align": ("align 16 ptr addrspace(5)", "i32 %x", "", WRONG, R, None),
    "result_align_never": ("align 16 ptr addrspace(5)", "i32 %x", "", keep(-16), N, KEEPS + "align 16 of the result"),
    "result_nonnull": ("nonnull ptr addrspace(5)", "i32 %x", "", WRONG, R, None),
    "result_nonnull_never": ("nonnull ptr addrspace(5)", "i32 %x", "", ONE, N, KEEPS + "nonnull of the result"),
    "result_plain": ("ptr addrspace(5)", "i32 %x", "", ONE, R, None),
    "result_noundef": ("noundef i64", "i64 %x", "", (pair(1, 1), pair(2, 1)), R, None),
    "result_noundef_never": ("noundef i64", "i64 %x", "", (pair(1, 32), pair(2, 32)), N, KEEPS + "noundef of the result"),
    "result_poison": ("i64", "i64 %x", "", (pair(1, 32), pair(2, 32)), R, None),
    # An undefined bit in a noundef result makes the behavior of the old side undefined.
    "undefined_noundef": ("noundef i32", "i32 %x", "", UNDEFINED, N, "noundef of the result"),
    "undefined_plain": ("i32", "i32 %x", "", UNDEFINED, R, None),
    # The attribute limits the numbers in an input register that the body reads.
    "group_size": ("i32", "", GROUP % 64, low("vgpr31", (1023, 63)), N, GROUP % 64),
    "group_size_full": ("i32", "", GROUP % 1024, low("vgpr31", (1023, 63)), R, None),
    "group_size_unused": ("i32", "i32 %x", GROUP % 64, WRONG, R, None),
    "group_count": ("i32", "", GROUPS, low("sgpr12", (1023, 3)), N, GROUPS),
    "group_count_plain": ("i32", "", "", low("sgpr12", (1023, 3)), R, None),
    "group_count_unused": ("i32", "i32 %x", GROUPS, WRONG, R, None),
    "null_valid": ("void", WORDS.format(""), "null_pointer_is_valid", DEAD, N, "null_pointer_is_valid"),
    "null_valid_unused": ("i32", "i32 %x", "null_pointer_is_valid", WRONG, R, None),
    "noreturn": ("i32", "i32 %x", "noreturn", WRONG, N, "noreturn"),
    "strictfp": ("i32", "i32 %x", "strictfp", WRONG, N, "strictfp"),
    "straight": ("i32", "i32 %x", "mustprogress nofree norecurse nosync nounwind willreturn memory(none)", WRONG, R, None),
    "loop": ("i32", "i32 %x", "mustprogress", (loop(1), loop(2)), R, None),
    "loop_never": ("i32", "i32 %x", "willreturn", ENDS, N, KEEPS + "willreturn"),
    "loop_ends": ("i32", "i32 %x", "", ENDS, R, None),
    "loop_plain": ("i32", "i32 %x", "", (loop(1), loop(2)), R, None),
    "read_only": ("void", WORDS.format(""), "memory(read)", DEAD, N, "memory(read)"),
    # The private memory ends with a kernel, and the global memory does not.
    "kernel_private": ("amdgpu_kernel void", WORDS.format(""), "", (store("%1", end="S_ENDPGM 0"), store("%2", end="S_ENDPGM 0")), N,
                       "the final private memory of a kernel or a shader is not an observation"),
    # The private memory differs too, but the counterexample needs the global memory.
    "kernel_both": ("amdgpu_kernel void", "", "", (stores("%1"), stores("%3")), R, None),
    "kernel_float_private": ("amdgpu_kernel void", "", "", (float_stores("G_FADD", "%1"), float_stores("G_FMUL", "%1")), N,
                             "the final private memory of a kernel or a shader is not an observation"),
    "kernel_float_both": ("amdgpu_kernel void", "", "", (float_stores("G_FADD", "%3"), float_stores("G_FMUL", "%3")), R, None),
    # The new side writes one byte more. It has undefined behavior if this byte has no permission.
    "kernel_longer": ("amdgpu_kernel void", "", "", (fill(1), fill(2)), R, None),
    "function_private": ("void", "", "", (stores("%1", "SI_RETURN"), stores("%3", "SI_RETURN")), R, None),
    "kernel_global": ("amdgpu_kernel void", "ptr addrspace(1) %p, i32 %x", "",
                      (store("%1", 1, end="S_ENDPGM 0"), store("%2", 1, end="S_ENDPGM 0")), R, None),
    # The first bytes of the private memory of a kernel are undefined, but a caller gives a function its private memory.
    "kernel_unwritten": ("amdgpu_kernel void", "", "", private([]), N, UNWRITTEN),
    "kernel_written": ("amdgpu_kernel void", "", "", private(["G_STORE %1, %0 :: (store (i32), addrspace 5)"]), R, None),
    "function_unwritten": ("void", "", "", private([], "SI_RETURN"), R, None),
    # The caller does not read the high half of a register with an i16.
    "narrow_high": ("i16", "i32 %x", "", HIGH, N, "the results can be equal in the 16 bits of the IR result type"),
    "narrow_low": ("i16", "i32 %x", "", WRONG, R, None),
    "narrow_extended": ("zeroext i16", "i32 %x", "", HIGH, R, None),
    # A counterexample shows the difference in these bits for each choice of the old side.
    "narrow_choice": ("i16", "i32 %x", "", FLIPS[0], R, None),
    "narrow_choice_last": ("i16", "i32 %x", "", FLIPS[8], R, None),
    "narrow_choice_above": ("i8", "i32 %x", "", FLIPS[8], N, "kernel did not discharge the complete claim"),
    "narrow_choice_free": ("i16", "i32 %x", "", FLIPS[16], P, None),
    # The smaller width of two integer types counts. The tool cannot compare the results of two other types.
    "two_widths": (["i8", "i16"], "i32 %x", "", BYTE, N, "the results can be equal in the 8 bits of the IR result type"),
    "two_widths_new": (["i16", "i8"], "i32 %x", "", BYTE, N, "the results can be equal in the 8 bits of the IR result type"),
    "two_widths_low": (["i8", "i16"], "i32 %x", "", WRONG, R, None),
    "two_types": (["i32", "float"], "i32 %x", "", WRONG, N, "the different result types i32 and float"),
    # No claim relates two calling conventions, also if the two bodies are equal.
    "kernel_and_c": (["amdgpu_kernel void", "void"], "", "", (stores("%1"), stores("%1")), U, CONVENTIONS + "amdgpu_kernel and ccc"),
    "kernel_and_shader": (["amdgpu_kernel void", "amdgpu_cs void"], "", "", (stores("%1"), stores("%3")), U,
                          CONVENTIONS + "amdgpu_kernel and amdgpu_cs"),
    "kernel_and_spir": (["amdgpu_kernel void", "spir_kernel void"], "", "", (stores("%1"), stores("%1")), U,
                        CONVENTIONS + "amdgpu_kernel and spir_kernel"),
    "float_kernel_and_c": (["amdgpu_kernel void", "void"], "", "", (float_stores("G_FADD", "%1"), float_stores("G_FMUL", "%1")), U,
                           CONVENTIONS + "amdgpu_kernel and ccc"),
    "c_and_fast": (["i32", "fastcc i32"], "i32 %x", "", EQUAL, U, CONVENTIONS + "ccc and fastcc"),
    "gfx_and_c_wrong": (["amdgpu_gfx i32", "i32"], "i32 %x", "", WRONG, U, CONVENTIONS + "amdgpu_gfx and ccc"),
    "fast_equal": ("fastcc i32", "i32 %x", "", EQUAL, P, None),
    # The two sides have different IR parts. A fact of only the old side cannot make a proof wrong.
    "old_only": ("i32", ["i32 range(i32 0, 10) %x", "i32 %x"], "", EQUAL, P, None),
    "new_only": ("i32", ["i32 %x", "i32 range(i32 0, 10) %x"], "", EQUAL, N, "only the target side has a fact"),
    "different_wrong": ("i32", ["i32 %x", "i32 range(i32 0, 10) %x"], "", WRONG, N, RANGE),
    # The size and the alignment of an access of the body. An equal access of the old machine code excludes the same addresses.
    "size_missing": ("i32", "ptr addrspace(5) %p", "", WRONG, N, MISSING),
    "size_byte": ("i32", "ptr addrspace(5) %p", "", WRONG, R, None),
    "size_kept": ("i32", "ptr addrspace(5) %p", "", kept(WORD_OF), R, None),
    "size_align": ("i32", "ptr addrspace(5) %p", "", kept(WORD_OF), N, UNMATCHED),
    "size_align_kept": ("i32", "ptr addrspace(5) %p", "", kept(WORD_OF + ", align 8"), R, None),
    "size_align_old": ("i32", "ptr addrspace(5) %p", "", kept(WORD_OF + ", align 8", WORD_OF), R, None),
    "size_align_target": ("i32", "ptr addrspace(5) %p", "", kept(WORD_OF, WORD_OF + ", align 8"), N, UNMATCHED),
    "size_wide": ("i32", "ptr addrspace(5) %p", "", kept(WORD_OF), N, UNMATCHED),
    "size_wide_parts": ("float", "ptr addrspace(5) %p", "", parts(4), R, None),
    "size_wide_gap": ("float", "ptr addrspace(5) %p", "", parts(8), N, UNMATCHED),
    "size_other_pointer": ("i32", TWO, "", kept(WORD_OF), N, UNMATCHED),
    "size_store": ("i32", "ptr addrspace(5) %p", "", kept(WORD_OF), N, UNMATCHED),
    "size_offset": ("i32", "ptr addrspace(5) %p", "", kept("load (i32) from %ir.a"), R, None),
    "size_offset_base": ("i32", "ptr addrspace(5) %p", "", kept(WORD_OF), N, UNMATCHED),
    "size_block": ("float", "ptr addrspace(5) %p, i32 %x", "", branched("load (f32) from %ir.p, align 8"), R, None),
    "size_block_other": ("float", "ptr addrspace(5) %p, i32 %x", "", branched("load (f32) from %ir.p, align 8"), N, UNMATCHED),
    "size_atomic": ("i32", "ptr addrspace(3) %p", "", updated(", align 8"), R, None),
    "size_atomic_align": ("i32", "ptr addrspace(3) %p", "", updated(""), N, UNMATCHED),
    "size_new": ("i32", "ptr addrspace(5) %p", "", EQUAL, N, "only the target side has a fact of the LLVM IR that the tool does not use: " +
                 "an access in the LLVM IR that the machine code does not have"),
    "size_old": ("i32", "ptr addrspace(5) %p", "", EQUAL, P, None),
    "size_both": ("i32", "ptr addrspace(5) %p", "", EQUAL, P, None),
    "size_new_kept": ("i32", "ptr addrspace(5) %p", "", kept(WORD_OF, wrong=False, swap=True), P, None),
    # The two bodies are equal, and only the old machine code has the access.
    "size_lost": ("i32", "ptr addrspace(5) %p", "", kept(WORD_OF, "load (i32)", wrong=False), P, None),
    "size_lost_new": ("i32", "ptr addrspace(5) %p", "", kept(WORD_OF, "load (i32)", wrong=False), N,
                      "only the target side has a fact of the LLVM IR that the tool does not use: an access in the LLVM IR that the machine code does not have"),
    "size_new_wrong": ("i32", "ptr addrspace(5) %p", "", kept(WORD_OF), R, None),
    "size_length": ("i32", "ptr addrspace(5) %p, i32 %x", "", WRONG, N, "an access with a variable size in the LLVM IR"),
    # The memory operand of a block operation has one byte. The operation has the length.
    "size_fill": ("i32", TWO, "", filled((0, 4, "%ir.p")), R, None),
    "size_fill_short": ("i32", TWO, "", filled((0, 3, "%ir.p")), N, UNMATCHED),
    # A length of zero is no access. The accesses of the other operation cannot replace it.
    "size_fill_empty": ("i32", TWO, "", filled((0, 0, "%ir.p, align 8"), (1, 3, "%ir.q"), mask=-8), N, UNMATCHED),
    "size_fill_empty_wide": ("i32", TWO, "", filled((0, 0, "%ir.p, align 8"), (1, 7, "%ir.q"), mask=-8), N, UNMATCHED),
    "size_flat": ("i32", "i32 %x, ptr %p", "", WRONG, R, None),
    "size_flat_align": ("i32", "i32 %x, ptr %p", "", WRONG, N, MISSING),
    # The object of an address. No register shows a variable offset.
    "object_inside": ("i32", "i32 %x", "", WRONG, R, None),
    "object_wide": ("i32", "i32 %x", "", WRONG, N, OUTSIDE),
    "object_after": ("i32", "i32 %x", "", WRONG, N, OUTSIDE),
    "object_index": ("i32", "i32 %x", "", WRONG, N, ANYWHERE),
    "object_index_local": ("i32", "i32 %x", "", WRONG, N, ANYWHERE),
    "object_align": ("i32", "i32 %x", "", WRONG, N, "an access with a larger alignment than its object in the LLVM IR"),
    "object_constant": ("i32", "i32 %x", "", WRONG, N, "a store to a constant in the LLVM IR"),
    "object_local": ("i32", "i32 %x", "", WRONG, R, None),
    # An alloca with lifetime markers. Each access must be between the only two markers of its object, in one block without a cycle.
    "lifetime": ("i32", "i32 %x", "", WRONG, R, None),
    "lifetime_offset": ("i32", "i32 %x", "", WRONG, R, None),
    "lifetime_two": ("i32", "i32 %x", "", WRONG, R, None),
    "lifetime_empty": ("i32", "i32 %x", "", WRONG, R, None),
    "lifetime_outside": ("i32", "i32 %x", "", WRONG, N, OUTSIDE),
    "lifetime_align": ("i32", "i32 %x", "", WRONG, N, "an access with a larger alignment than its object in the LLVM IR"),
    # The first store is after the start, so the loaded value is not defined.
    "lifetime_undefined": ("i32", "i32 %x", "", WRONG, N, BRANCHED),
    **{"lifetime_" + x: ("i32", "i32 %x", "", WRONG, N, "a call of llvm.lifetime.end in the LLVM IR") for x in (
        "before", "early", "after", "late", "again", "cycle", "other", "unmarked", "block", "swapped", "stored", "filled", "selected", "number", "index", "cast")},
    "lifetime_open": ("i32", "i32 %x", "", WRONG, N, "a call of llvm.lifetime.start in the LLVM IR"),
    # The machine code does not have these effects of the body, and the attribute excludes them.
    "effect_readonly": ("i32", "i32 %x, ptr addrspace(5) readonly %p", "", WRONG, N, "readonly of argument 1"),
    "effect_readonly_load": ("i32", "i32 %x, ptr addrspace(5) readonly %p", "", WRONG, R, None),
    "effect_memory": ("i32", "i32 %x, ptr addrspace(5) %p", "memory(none)", WRONG, N, "memory(none)"),
    # These calls access memory that the function cannot name.
    "effect_memory_trap": ("i32", "i32 %x", "memory(none)", WRONG, N, "memory(none)"),
    "effect_memory_barrier": ("i32", "i32 %x", "memory(none)", WRONG, N, "memory(none)"),
    "effect_memory_local": ("i32", "i32 %x", "memory(none)", WRONG, R, None),
    "effect_order": ("i32", "i32 %x, ptr addrspace(5) %p", "nosync", WRONG, N, "nosync"),
    # The definition of an intrinsic shows if it can synchronize.
    "effect_barrier": ("i32", "i32 %x", "nosync", WRONG, N, "nosync"),
    "effect_fence": ("i32", "i32 %x", "nosync", WRONG, N, "nosync"),
    "effect_no_order": ("i32", "i32 %x, ptr addrspace(5) %p", "nosync", WRONG, R, None),
    "effect_call": ("i32", "i32 %x", "norecurse", WRONG, N, "norecurse"),
    "different_harmless": ("i32", ["i32 %x", "i32 noundef %x"], ["", "nounwind"], WRONG, R, None),
    # The caller selects the kind of its memory. The facts say nothing about the address or the bytes.
    **{f"kind_{x}": ("i32", "i32 %x, ptr addrspace(1) %p", "", WRONG, R, None) for x in ("fine", "remote", "index", "exchange", "load", "new_wrong")},
    "premise_kind": ("i32", "i32 %x, ptr %p", "", WRONG, R, None),
    "kind_global": ("i32", "i32 %x", "", WRONG, N, FINE),
    "kind_private": ("i32", "i32 %x, ptr addrspace(5) %p", "", WRONG, N, FINE),
    "kind_byref": ("i32", "i32 %x, ptr addrspace(1) byref(i8) %p", "", WRONG, N, FINE),
    "kind_loaded": ("i32", "i32 %x, ptr addrspace(1) %p", "", WRONG, N, FINE),
    "kind_new": ("i32", "i32 %x, ptr addrspace(1) %p", "", EQUAL, N, "only the target side has a fact of the LLVM IR that the tool does not use: " + FINE),
    "kind_both": ("i32", "i32 %x, ptr addrspace(1) %p", "", EQUAL, P, None),
    # If this row gets a claim, examine isCallerMemory in IRFacts.cpp again. Its reason needs that the address of a global has no model.
    "kind_address": ("i32", "ptr %p", "", ADDRESS, U, "requires single-block effect-free SSA"),
    # A write can give poison only to a load that can execute after it. If the value is defined, the branch is no fact against a proof.
    "write_new": ("i32", "i32 %x, ptr addrspace(5) %p", "", EQUAL, P, None),
    **{f"write_{x}": ("i32", "i32 %x, ptr addrspace(5) %p", "", WRONG, *want) for x, want in dict(
        after=(R, None), next=(R, None), loop_after=(R, None), atomic=(R, None), before=(N, BRANCHED), arm=(N, BRANCHED), loop=(N, BRANCHED),
        volatile=(N, BRANCHED), fence=(N, BRANCHED), atomic_before=(N, "an atomic operation on a value that can be poison or undef in the LLVM IR")).items()},
}


# The IR body of a function, or one for each side. Each other function has only unreachable.
SPACE = "ptr addrspace(5)"
LIMITED = "%c = icmp ult i32 {}, 16\n    call void @llvm.assume(i1 %c)"
BRANCH = "%c = icmp ult i32 %x, 16\n    br i1 %c, label %ok, label %no\n  ok:\n    ret i32 %x\n  no:"
READ = f"%a = load i32, {SPACE} %p, "
WAVE = ("%c = icmp uge i32 %x, 16\n    %q = call {{ i1, i32 }} @llvm.amdgcn.if.i32(i1 %c)\n    %d = extractvalue {{ i1, i32 }} %q, 0\n"
        "    %e = extractvalue {{ i1, i32 }} %q, 1\n    br i1 %d, label %no, label %out\n  no:\n    {}call void @llvm.amdgcn.unreachable()\n"
        "    br label %out\n  out:\n    call void @llvm.amdgcn.end.cf.i32(i32 %e)\n    ret i32 %x\n  end:")
POISON = "br i1 {}, label %ok, label %no\n  ok:\n    ret i32 %x\n  no:\n    ret i32 0\n  end:"
START = "%a = call ptr @llvm.invariant.start.p0(i64 4, ptr %q)"
LOOP = "br label %l\n  l:\n    br i1 true, label %e, label %l, !llvm.loop !{}\n  e:\n    ret i32 %x\n  end:"
VALUE = "%a = call i32 @value(i32 {}%x)"
SPIN = "%c = icmp ult i32 %x, 16\n    br i1 %c, label %ok, label %no\n  no:\n    br label %no{}\n  ok:\n    ret i32 %x\n  end:"
WAIT = "br label %l\n  l:\n    %c = icmp eq i32 %x, 0\n    br i1 %c, label %l, label %e, !llvm.loop !11\n  e:\n    ret i32 1\n  end:"
COPY = f"call void @llvm.mem{{}}.p5.p5.i32({SPACE} %p, {SPACE} %q, i32 4, i1 false)"
FILL = f"call void @llvm.memset.p5.i32({SPACE} {{}}%p, i8 0, i32 1, i1 false)"
DECIDE = "%d = icmp eq i32 %b, 4\n    " + POISON.format("%d")
LOCAL, OTHER = (f"%{x} = alloca i32, addrspace(5)" for x in "lm")
START_L, START_M, END_L, END_M = (f"call void @llvm.lifetime.{y}.p5({SPACE} %{x})" for y in ("start", "end") for x in "lm")
STORE_L, STORE_M = (f"store i32 0, {SPACE} %{x}" for x in "lm")
EXPECT = "\n    %u = call i1 @llvm.expect.i1(i1 noundef %v, i1 true)"
SHIFT = "%a = call {}i32 @llvm.sshl.sat.i32(i32 1, i32 {})"
TRAILING = "%a = call i32 @llvm.cttz.i32(i32 %x, i1 {})"
FINE_BYTE = "%a = atomicrmw add ptr{} {}, i8 1 seq_cst, align 1, !amdgpu.no.fine.grained.memory !{{}}"
BYTE_P = f"%b = load i8, {SPACE} %p"
STORE_P = f"store i8 0, {SPACE} %p"
TEST_B = "%d = icmp eq i8 %b, 4"
ENDS_D = "br i1 %d, label %ok, label %no\n  ok:\n    ret i32 %x\n  no:"
BODIES = {
    **dict.fromkeys(("kind_fine", "kind_both"), FINE_BYTE.format(" addrspace(1)", "%p")),
    "kind_remote": FINE_BYTE.format(" addrspace(1)", "%p").replace("fine.grained", "remote"),
    "kind_index": "%q = getelementptr i8, ptr addrspace(1) %p, i32 %x\n    " + FINE_BYTE.format(" addrspace(1)", "%q"),
    "kind_exchange": "%a = cmpxchg ptr addrspace(1) %p, i8 1, i8 2 seq_cst seq_cst, align 1, !amdgpu.no.fine.grained.memory !{}",
    "kind_load": "%a = load i8, ptr addrspace(1) %p, !amdgpu.no.fine.grained.memory !{}",
    **dict.fromkeys(("kind_new", "kind_new_wrong"), [FINE_BYTE.format(" addrspace(1)", "%p").split(", !")[0], FINE_BYTE.format(" addrspace(1)", "%p")]),
    **dict.fromkeys(("premise_kind", "kind_address"), FINE_BYTE.format("", "%p")),
    "kind_global": FINE_BYTE.format("", "@flat"),
    "kind_private": FINE_BYTE.format(" addrspace(5)", "%p"),
    "kind_byref": FINE_BYTE.format(" addrspace(1)", "%p"),
    "kind_loaded": "%q = load ptr addrspace(1), ptr addrspace(1) %p, align 1\n    " + FINE_BYTE.format(" addrspace(1)", "%q"),
    "write_after": f"{BYTE_P}\n    {STORE_P}\n    {TEST_B}\n    {POISON.format('%d')}",
    "write_next": f"{BYTE_P}\n    {TEST_B}\n    {ENDS_D}\n    {STORE_P}",
    "write_loop_after": f"{BYTE_P}\n    {TEST_B}\n    br label %l\n  l:\n    {STORE_P}\n    br i1 %d, label %l, label %e\n  e:\n    ret i32 %x\n  end:",
    "write_atomic": f"{BYTE_P}\n    %a = atomicrmw add {SPACE} %p, i8 %b seq_cst, align 1",
    "write_before": f"{STORE_P}\n    {BYTE_P}\n    {TEST_B}\n    {POISON.format('%d')}",
    "write_arm": f"%c = icmp eq i32 %x, 0\n    br i1 %c, label %s, label %l\n  s:\n    {STORE_P}\n    br label %l\n  l:\n    {BYTE_P}\n    {TEST_B}\n    {POISON.format('%d')}",
    "write_loop": f"br label %l\n  l:\n    {BYTE_P}\n    {TEST_B}\n    {STORE_P}\n    br i1 %d, label %l, label %e\n  e:\n    ret i32 %x\n  end:",
    "write_volatile": f"{BYTE_P.replace('load', 'load volatile')}\n    {TEST_B}\n    {POISON.format('%d')}",
    "write_fence": f"fence seq_cst\n    {BYTE_P}\n    {TEST_B}\n    {POISON.format('%d')}",
    "write_new": ["", f"{BYTE_P}\n    {STORE_P}\n    {TEST_B}\n    {POISON.format('%d')}"],
    "write_atomic_before": f"{STORE_P}\n    {BYTE_P}\n    %a = atomicrmw add {SPACE} %p, i8 %b seq_cst, align 1",
    "assume_load": f"%a = load i32, {SPACE} %p\n    " + LIMITED.format("%a"),
    "assume_argument": LIMITED.format("%x"),
    "assume_bundle": f'call void @llvm.assume(i1 true) ["align"({SPACE} %p, i32 16)]',
    "assume_equal": LIMITED.format("%x"),
    "body_nonnull": f"%a = load {SPACE}, {SPACE} %p, !nonnull !{{}}",
    "body_noundef": f"%a = load i32, {SPACE} %p, !noundef !{{}}",
    "load_range_body": READ + "!range !0",
    "range_new": ["", READ + "!range !0"],
    "range_old": [READ + "!range !0", ""],
    "noundef_new": ["", READ + "!noundef !{}"],
    "noundef_old": [READ + "!noundef !{}", ""],
    "noundef_both": READ + "!noundef !{}",
    "range_both": READ + "!range !10",
    "branch_unreachable": BRANCH,
    "branch_unreachable_both": BRANCH,
    "branch_dead": "ret i32 %x\n  dead:",
    "branch_trap": BRANCH + "\n    call void @llvm.trap()",
    "wave_unreachable": WAVE.format(""),
    "wave_unreachable_new": ["", WAVE.format("")],
    "wave_unreachable_old": [WAVE.format(""), ""],
    "wave_trap": WAVE.format("call void @llvm.trap()\n    "),
    "branch_poison": POISON.format("poison"),
    "branch_poison_new": ["", POISON.format("poison")],
    "branch_poison_both": POISON.format("poison"),
    "branch_poison_select": "%c = icmp ult i32 %x, 16\n    %d = select i1 %c, i1 true, i1 poison\n    " + POISON.format("%d"),
    "branch_null": BRANCH + "\n    store i32 0, ptr null\n    ret i32 %x\n  end:",
    "branch_null_global": BRANCH + "\n    store i32 0, ptr addrspace(1) null\n    ret i32 %x\n  end:",
    "branch_divide": BRANCH + "\n    %a = udiv i32 %x, 0\n    ret i32 %x\n  end:",
    "branch_call": BRANCH + "\n    call void null()\n    ret i32 %x\n  end:",
    "branch_trap_null": BRANCH + "\n    call void @llvm.trap()\n    store i32 0, ptr null",
    "loop_other": SPIN.format(""),
    "loop_other_option": SPIN.format(", !llvm.loop !11"),
    "loop_other_plain": SPIN.format(""),
    "loop_option": WAIT,
    "copy_apart": COPY.format("cpy"),
    "copy_inline_apart": COPY.format("cpy.inline"),
    "move_apart": COPY.format("move"),
    "call_nonnull": f"%a = call i32 @length({SPACE} nonnull %p)",
    "fill_nonnull": FILL.format("noundef nonnull align 4 dereferenceable(4) "),
    "fill_plain": FILL.format("noundef "),
    "declared_nonnull": f"%a = call i32 @present({SPACE} %p)",
    "call_range": "%a = call i32 @llvm.umin.i32(i32 noundef range(i32 0, 16) %x, i32 100)",
    "call_class": "%a = call float @llvm.fabs.f32(float noundef nofpclass(nan) %x)",
    "call_undefined": "%c = icmp ult i32 %x, 16\n    %b = select i1 %c, i32 1, i32 undef\n    %a = call i32 @llvm.umin.i32(i32 noundef %b, i32 100)",
    "call_defined": "%b = and i32 %x, 7\n    %a = call noundef i32 @llvm.umin.i32(i32 noundef %b, i32 100)",
    "call_loaded": f"%w = load i8, {SPACE} %p\n    %a = zext i8 %w to i32\n    %b = call i32 @llvm.umin.i32(i32 noundef %a, i32 100)",
    "call_alloca": "%q = alloca i32, addrspace(5)\n    %a = load i32, ptr addrspace(5) %q\n    %b = call i32 @llvm.umin.i32(i32 noundef %a, i32 100)",
    "call_bit": f"%v = load i1, {SPACE} %p" + EXPECT,
    "call_bit_member": f"%a = load {{ i1 }}, {SPACE} %p\n    %v = extractvalue {{ i1 }} %a, 0" + EXPECT,
    "call_bit_element": f"%a = load [4 x i1], {SPACE} %p\n    %v = extractvalue [4 x i1] %a, 0" + EXPECT,
    "call_byte": f"%w = load i8, {SPACE} %p\n    %v = trunc i8 %w to i1" + EXPECT,
    "call_kernel_local": "%w = load i8, ptr addrspace(3) %p\n    %a = zext i8 %w to i32\n    %b = call i32 @llvm.umin.i32(i32 noundef %a, i32 100)\n    ret void\n  end:",
    "call_kernel_global": "%w = load i8, ptr addrspace(1) %p\n    %a = zext i8 %w to i32\n    %b = call i32 @llvm.umin.i32(i32 noundef %a, i32 100)\n    ret void\n  end:",
    "return_trap": BRANCH + "\n    call void @llvm.trap()",
    "return_loop_trap": BRANCH + "\n    call void @llvm.looptrap()\n    ret i32 0\n  end:",
    "return_self": BRANCH + "\n    %a = call i32 @return_self(i32 %x)\n    ret i32 %a\n  end:",
    "return_self_progress": BRANCH + "\n    %a = call i32 @return_self_progress(i32 %x)\n    ret i32 %a\n  end:",
    "call_endless": BRANCH + "\n    call void @spin()\n    ret i32 %x\n  end:",
    "call_alias_nonnull": f"call void @reads({SPACE} %p)",
    "branch_shift": "%b = shl i32 1, %x\n    " + DECIDE,
    "branch_shift_constant": "%b = shl i32 %x, 3\n    " + DECIDE,
    "branch_phi": "%c = icmp ult i32 %x, 16\n    br i1 %c, label %one, label %two\n  one:\n    br label %join\n  two:\n    br label %join\n"
                  "  join:\n    %b = phi i32 [ 1, %one ], [ poison, %two ]\n    " + DECIDE,
    "branch_element": "%b = extractelement <16 x i32> zeroinitializer, i32 %x\n    " + DECIDE,
    "branch_expect": "%c = icmp ult i32 %x, 16\n    %s = select i1 %c, i1 true, i1 poison\n    %e = call i1 @llvm.expect.i1(i1 %s, i1 true)\n    "
                     + POISON.format("%e"),
    "branch_flag": "%b = add nuw i32 %x, -16\n    " + DECIDE,
    "branch_freeze": "%y = add nuw i32 %x, -16\n    %b = freeze i32 %y\n    " + DECIDE,
    "switch_shift": "%b = shl i32 1, %x\n    switch i32 %b, label %no [ i32 4, label %ok ]\n  ok:\n    ret i32 %x\n  no:\n    ret i32 0\n  end:",
    "divide_selected": "%c = icmp ult i32 %x, 16\n    %d = select i1 %c, i32 7, i32 0\n    %a = udiv i32 %x, %d",
    "divide_minus": "%a = sdiv i32 %x, -1",
    "divide_constant": "%a = sdiv i32 %x, 7",
    "access_selected": "%c = icmp ult i32 %x, 16\n    %s = select i1 %c, ptr %q, ptr null\n    %a = load i8, ptr %s",
    "access_inbounds": f"%s = getelementptr inbounds i8, {SPACE} %p, i32 %x\n    %a = load i8, {SPACE} %s",
    "access_plain": f"%s = getelementptr i8, {SPACE} %p, i32 %x\n    %a = load i8, {SPACE} %s",
    "null_freeze": "%c = icmp ult i32 %x, 16\n    %s = select i1 %c, ptr %q, ptr null\n    %r = freeze ptr %s\n    store i8 0, ptr %r",
    "null_member": "%c = icmp ult i32 %x, 16\n    %s = select i1 %c, ptr %q, ptr null\n    %m = insertvalue { ptr, i32 } zeroinitializer, ptr %s, 0\n    %r = extractvalue { ptr, i32 } %m, 0\n    store i8 0, ptr %r",
    "null_lane": "%c = icmp ult i32 %x, 16\n    %s = select i1 %c, ptr %q, ptr null\n    %m = insertelement <2 x ptr> zeroinitializer, ptr %s, i32 0\n    %r = extractelement <2 x ptr> %m, i32 0\n    store i8 0, ptr %r",
    "null_mask": "%m = and i32 %x, 15\n    %w = zext i32 %m to i64\n    %r = inttoptr i64 %w to ptr\n    store i8 0, ptr %r",
    "null_least": "%m = call i32 @llvm.umin.i32(i32 %x, i32 15)\n    %w = zext i32 %m to i64\n    %r = inttoptr i64 %w to ptr\n    store i8 0, ptr %r",
    "null_intrinsic": "%w = zext i32 %x to i64\n    %r = call ptr @llvm.ptrmask.p0.i64(ptr %q, i64 %w)\n    store i8 0, ptr %r",
    "null_fill": "%c = icmp ult i32 %x, 16\n    %s = select i1 %c, ptr %q, ptr null\n    call void @llvm.memset.p0.i32(ptr %s, i8 0, i32 4, i1 false)",
    "null_weak": "store i8 0, ptr @weak",
    "null_load": "%a = load i8, ptr %p",
    "null_store": "store i8 0, ptr %p",
    "null_call": "call void %p()",
    "null_function": "call void @weak.function()",
    "null_function_new": ["", "call void @weak.function()"],
    "null_loaded": f"%q = load ptr, {SPACE} %p\n    %a = load i8, ptr %q",
    "null_new": ["", "%c = icmp ult i32 %x, 16\n    %s = select i1 %c, ptr %q, ptr null\n    %r = freeze ptr %s\n    store i8 0, ptr %r"],
    "null_unread": "%a = ptrtoint ptr %p to i64",
    "null_low": "store i8 0, ptr %p",
    "null_offset": "%a = getelementptr i32, ptr %p, i64 2\n    store i8 0, ptr %a",
    "null_offset_base": "%a = getelementptr i32, ptr %p, i64 2\n    store i8 0, ptr %a",
    **dict.fromkeys(("null_negative", "null_negative_base", "premise_negative"), "%a = getelementptr i32, ptr %p, i64 -2\n    store i8 0, ptr %a"),
    "null_chain": "%a = getelementptr i32, ptr %p, i64 2\n    %b = getelementptr i32, ptr %a, i64 -2\n    store i8 0, ptr %b",
    **dict.fromkeys(("null_merge", "null_merge_second"),
                    "%c = icmp eq i32 %x, 0\n    br i1 %c, label %left, label %join\n  left:\n    br label %join\n  join:\n"
                    "    %a = phi ptr [ %p, %left ], [ %q, %0 ]\n    store i8 0, ptr %a"),
    "null_frozen": "%a = freeze ptr %p\n    store i8 0, ptr %a",
    **dict.fromkeys(("null_words_after", "null_words_before", "null_words_both", "null_words_scalar", "premise_wide"), "store i8 0, ptr %p"),
    "null_words_apart": "%a = ptrtoint ptr %p to i64",
    "premise_offset": "%a = getelementptr i32, ptr %p, i64 2\n    store i8 0, ptr %a",
    "null_inbounds": "%a = getelementptr inbounds i32, ptr %p, i64 2\n    store i8 0, ptr %a",
    "null_select": "%c = icmp eq ptr %p, %q\n    %s = select i1 %c, ptr %p, ptr %q\n    store i8 0, ptr %s",
    "null_cycle": "br label %next\n  next:\n    %a = phi ptr [ %p, %0 ], [ %b, %next ]\n    store i8 0, ptr %a\n    %b = getelementptr i8, ptr %a, i64 1\n"
                  "    %c = icmp eq i32 %x, 0\n    br i1 %c, label %next, label %end\n  end:\n    ret i32 0\n  dead:",
    "null_kernel": "store i8 0, ptr %p\n    ret void\n  end:",
    "null_argument_new": ["", "store i8 0, ptr %p"],
    "null_argument_equal": "store i8 0, ptr %p",
    **dict.fromkeys(("premise_plain", "premise_range", "premise_loop", "premise_choice", "premise_float"), "store i8 0, ptr %p"),
    "premise_load": "%a = load i32, ptr addrspace(5) %p\n    store i8 0, ptr %q",
    "null_permitted": "store i8 0, ptr %p",
    "address_global": "store i8 0, ptr @flat",
    "address_freeze": "%c = icmp ult i32 %x, 16\n    %s = select i1 %c, ptr @flat, ptr @flat.other\n    %r = freeze ptr %s\n    store i8 0, ptr %r",
    "address_poison": "%w = add nuw i32 %x, -16\n    %c = icmp ult i32 %w, 16\n    %s = select i1 %c, ptr @flat, ptr @flat.other\n    %r = freeze ptr %s\n    store i8 0, ptr %r",
    "address_alloca": "%a = alloca i32, addrspace(5)\n    store i32 0, ptr addrspace(5) %a",
    "call_shader_local": "%w = load i8, ptr addrspace(3) %p\n    %a = zext i8 %w to i32\n    %b = call i32 @llvm.umin.i32(i32 noundef %a, i32 100)\n    ret void\n  end:",
    "result_flag": "%a = add nuw i32 %x, -16\n    ret i32 %a\n  end:",
    "result_defined": "%a = add i32 %x, -16\n    ret i32 %a\n  end:",
    "result_flag_equal": "%a = add nuw i32 %x, -16\n    ret i32 %a\n  end:",
    "fill_poison": BRANCH + f"\n    call void @llvm.memset.p5.i32({SPACE} %p, i8 0, i32 poison, i1 false)\n    ret i32 0\n  end:",
    "fill_selected": f"%c = icmp ult i32 %x, 16\n    %n = select i1 %c, i32 4, i32 poison\n    call void @llvm.memset.p5.i32({SPACE} %p, i8 0, i32 %n, i1 false)",
    "unlisted": "indirectbr ptr blockaddress(@unlisted, %ok), [ label %ok ]\n  ok:\n    ret i32 %x\n  end:",
    "return_call": "%a = call i32 @llvm.umin.i32(i32 %x, i32 100)",
    "shift_noundef": SHIFT.format("noundef ", "%x"),
    "shift_noundef_equal": SHIFT.format("noundef ", "%x"),
    "call_noundef_body": "%a = call noundef i32 @twice(i32 %x)",
    "call_noundef_body_differs": "%a = call noundef i32 @inner(i32 %x)",
    "shift_open": SHIFT.format("", "%x"),
    "shift_constant": SHIFT.format("noundef ", 31),
    "count_poison": TRAILING.format("true"),
    "count_plain": TRAILING.format("false"),
    "stub_new": ["ret i32 %x", ""],
    "stub_old": ["", "ret i32 %x"],
    "stub_old_wrong": ["", "ret i32 %x"],
    "entry_unreachable": "%a = add i32 %x, 1\n    unreachable\n  end:",
    "refer_type": "%b = add nuw i32 %x, 1\n    %a = getelementptr %S, ptr %q, i32 1",
    "refer_global": f"%a = getelementptr inbounds i8, {SPACE} @sized, i32 4",
    "refer_function": "%a = add nuw i32 %x, 1\n    %b = call i32 @inner(i32 %x)",
    "refer_alias": f"%a = add nuw i32 %x, 1\n    %b = ptrtoint {SPACE} @other to i32",
    "refer_equal": f"%a = add nuw i32 %x, 1\n    %b = ptrtoint {SPACE} @constant to i32\n    %c = call i32 @value(i32 %x)",
    "call_open": START,
    "call_open_new": ["", START],
    "call_open_both": START,
    "flag_new": ["", "%a = add nuw i32 %x, 1"],
    "flag_old": ["%a = add nuw i32 %x, 1", ""],
    "flag_both": "%a = add nuw i32 %x, 1",
    "flag_wrong": "%a = add nuw i32 %x, 1",
    "flag_other": ["%a = add nuw i32 %x, 1", "%a = add nuw i32 %x, 2"],
    "address_new": ["", f"%a = getelementptr inbounds i8, {SPACE} %p, i32 4"],
    "tbaa_new": ["", READ + "!tbaa !2"],
    "tbaa_old": [READ + "!tbaa !2", ""],
    "tbaa_both": READ + "!tbaa !2",
    "uniform_new": ["", READ + "!amdgpu.uniform !{}"],
    "uniform_both": READ + "!amdgpu.uniform !1",
    "call_noundef_new": [VALUE.format(""), VALUE.format("noundef ")],
    "call_noundef_both": VALUE.format("noundef "),
    "hint_new": ["", READ.replace("i32", "i8") + '!annotation !5'],
    "loop_hint_new": ["", LOOP.format(6)],
    "loop_order_new": ["", LOOP.format(8)],
    "body_trap": "call void @llvm.trap()",
    "body_fake_use": "call void (...) @llvm.fake.use(i32 %x)",
    "body_range": "%a = call range(i32 0, 10) i32 @llvm.bitreverse.i32(i32 %x)",
    "body_count": "%a = call range(i32 0, 33) i32 @llvm.ctpop.i32(i32 %x)",
    "body_sideeffect": "call void @llvm.sideeffect()",
    **dict.fromkeys(("size_missing", "size_kept", "size_old", "size_both"), f"%a = load i32, {SPACE} %p"),
    "size_byte": f"%a = load i8, {SPACE} %p",
    **dict.fromkeys(("size_align", "size_align_kept", "size_align_old", "size_align_target"), READ + "align 8"),
    "size_wide": f"%a = load i64, {SPACE} %p, align 4",
    **dict.fromkeys(("size_wide_parts", "size_wide_gap"), f"%a = load i64, {SPACE} %p, align 4\n    ret float 0.0\n  end:"),
    "size_other_pointer": f"%a = load i32, {SPACE} %q",
    "size_lost": f"%a = load i32, {SPACE} %p",
    "size_store": f"store i32 0, {SPACE} %p",
    **dict.fromkeys(("size_offset", "size_offset_base"), f"%a = getelementptr i8, {SPACE} %p, i32 8\n    %b = load i32, {SPACE} %a"),
    "size_block": BRANCH.replace("ret i32 %x", READ + "align 8\n    ret float 0.0") + "\n    ret float 0.0\n  end:",
    "size_block_other": BRANCH.replace("ret i32 %x", "ret float 0.0") + "\n    " + READ + "align 8\n    ret float 0.0\n  end:",
    **dict.fromkeys(("size_new", "size_new_kept", "size_new_wrong", "size_lost_new"), ["", f"%a = load i32, {SPACE} %p"]),
    **dict.fromkeys(("size_atomic", "size_atomic_align"), "%a = atomicrmw add ptr addrspace(3) %p, i32 1 seq_cst, align 8"),
    "size_length": f"call void @llvm.memset.p5.i32({SPACE} %p, i8 0, i32 %x, i1 false)",
    **dict.fromkeys(("size_fill", "size_fill_short"), FILL.format("").replace("i32 1", "i32 4")),
    **dict.fromkeys(("size_fill_empty", "size_fill_empty_wide"), f"store i8 0, {SPACE} %p, align 8"),
    "size_flat": "store i32 0, ptr %p, align 1",
    "size_flat_align": "store i32 0, ptr %p",
    "object_inside": f"%a = load i32, {SPACE} @global",
    "object_wide": f"%a = load i64, {SPACE} @global, align 4",
    "object_after": f"%s = getelementptr i8, {SPACE} @global, i32 1\n    %a = load i32, {SPACE} %s, align 1",
    "object_index": f"%s = getelementptr i8, {SPACE} @global, i32 %x\n    %a = load i8, {SPACE} %s",
    "object_index_local": f"%l = alloca [4 x i8], addrspace(5)\n    %s = getelementptr i8, {SPACE} %l, i32 %x\n    store i8 0, {SPACE} %s",
    "object_align": f"%a = load i32, {SPACE} @global, align 64",
    "object_constant": BRANCH + f"\n    store i32 0, {SPACE} @constant\n    ret i32 %x\n  end:",
    "lifetime": f"{LOCAL}\n    {START_L}\n    {STORE_L}\n    %a = load i32, {SPACE} %l\n    {END_L}",
    "lifetime_offset": f"{LOCAL}\n    {START_L}\n    %s = getelementptr i8, {SPACE} %l, i32 3\n    store i8 0, {SPACE} %s\n    {END_L}",
    "lifetime_two": "\n    ".join((LOCAL, OTHER, START_L, START_M, STORE_L, END_L, STORE_M, END_M)),
    "lifetime_empty": f"{LOCAL}\n    {START_L}\n    {END_L}",
    "lifetime_outside": f"{LOCAL}\n    {START_L}\n    %s = getelementptr i8, {SPACE} %l, i32 1\n    store i32 0, {SPACE} %s, align 1\n    {END_L}",
    "lifetime_align": f"{LOCAL}\n    {START_L}\n    {STORE_L}, align 64\n    {END_L}",
    "lifetime_undefined": f"{LOCAL}\n    {START_L}\n    %b = load i32, {SPACE} %l\n    {STORE_L}\n    {END_L}\n    {DECIDE}",
    "lifetime_before": f"{LOCAL}\n    {STORE_L}\n    {START_L}\n    {END_L}",
    "lifetime_early": f"{LOCAL}\n    {STORE_L}\n    {START_L}\n    {STORE_L}\n    {END_L}",
    "lifetime_late": f"{LOCAL}\n    {START_L}\n    {STORE_L}\n    {END_L}\n    %a = load i32, {SPACE} %l",
    "lifetime_after": f"{LOCAL}\n    {START_L}\n    {END_L}\n    {STORE_L}",
    "lifetime_again": "\n    ".join((LOCAL, START_L, STORE_L, END_L, START_L, STORE_L, END_L)),
    "lifetime_cycle": f"{LOCAL}\n    br label %b\n  b:\n    {START_L}\n    {STORE_L}\n    {END_L}\n    %c = icmp eq i32 0, 0\n"
                      "    br i1 %c, label %e, label %b\n  e:\n    ret i32 %x\n  end:",
    "lifetime_other": "\n    ".join((LOCAL, OTHER, START_L, STORE_L, END_M)),
    "lifetime_unmarked": "\n    ".join((LOCAL, OTHER, START_M, STORE_L, END_M)),
    "lifetime_block": f"{LOCAL}\n    {START_L}\n    br label %b\n  b:\n    {STORE_L}\n    {END_L}\n    ret i32 %x\n  end:",
    "lifetime_swapped": f"{LOCAL}\n    {END_L}\n    {STORE_L}\n    {START_L}",
    "lifetime_stored": "\n    ".join((LOCAL, f"%m = alloca {SPACE}, addrspace(5)", START_L, START_M, f"store {SPACE} %l, {SPACE} %m", END_M, END_L)),
    "lifetime_filled": "\n    ".join((LOCAL, START_L, FILL.format("").replace("%p", "%l"), END_L)),
    "lifetime_selected": "\n    ".join((LOCAL, OTHER, START_L, START_M, "%c = icmp ult i32 %x, 16", f"%s = select i1 %c, {SPACE} %l, {SPACE} %m",
                                       f"store i32 0, {SPACE} %s", END_M, END_L)),
    "lifetime_number": f"{LOCAL}\n    {START_L}\n    {STORE_L}\n    %n = ptrtoint {SPACE} %l to i32\n    {END_L}",
    "lifetime_index": f"{LOCAL}\n    {START_L}\n    %s = getelementptr i8, {SPACE} %l, i32 %x\n    store i8 0, {SPACE} %s\n    {END_L}",
    "lifetime_cast": f"{LOCAL}\n    {START_L}\n    %s = addrspacecast {SPACE} %l to ptr\n    store i32 0, ptr %s\n    {END_L}",
    "lifetime_open": f"{LOCAL}\n    {START_L}\n    {STORE_L}",
    "object_local": f"%l = alloca [4 x i8], addrspace(5)\n    %s = getelementptr i8, {SPACE} %l, i32 3\n    store i8 0, {SPACE} %s",
    "effect_readonly": f"store i8 0, {SPACE} %p",
    **dict.fromkeys(("effect_readonly_load", "effect_memory"), f"%a = load i8, {SPACE} %p"),
    "effect_memory_local": f"%l = alloca i32, addrspace(5)\n    store i32 0, {SPACE} %l",
    "effect_order": f"%a = load volatile i8, {SPACE} %p",
    "effect_memory_trap": "%c = icmp ult i32 %x, 16\n    br i1 %c, label %t, label %e\n  t:\n    call void @llvm.trap()\n    br label %e\n"
                          "  e:\n    ret i32 %x\n  end:",
    **dict.fromkeys(("effect_barrier", "effect_memory_barrier"), "call void @llvm.amdgcn.s.barrier()"),
    "effect_fence": "fence seq_cst",
    "effect_no_order": FILL.format(""),
    "effect_call": "%a = call i32 @value(i32 %x)",
    "load_offset_constant": f"%a = getelementptr i8, {SPACE} @constant, i32 4",
    "load_offset_argument": f"%a = getelementptr i8, {SPACE} %p, i32 4",
    "load_unknown_object": f"%a = load {SPACE}, {SPACE} %p",
    "load_two_objects": f"%a = select i1 %c, {SPACE} %p, {SPACE} @constant",
    "load_alloca": "%a = alloca i32, addrspace(5)",
    "load_no_object": f"%a = load i32, {SPACE} %p",
}


XNACK = "amdgpu.xnack"
SIZES = "exactly one of +wavefrontsize32 and +wavefrontsize64"
OPTION = "no counterexample because the tool does not use a fact of the LLVM IR: recorded option -fp-contract=fast"
# The module flags or the target features of the two sides, or the recorded commands. Then the status of the equal pair, the status of
# the wrong pair and the fact.
MACHINES = {
    "xnack-differs": (((XNACK, 0), (XNACK, 1)), N, N, "module flag amdgpu.xnack (0 and 1)"),
    "xnack-absent": (((XNACK, 1), None), N, N, "module flag amdgpu.xnack (1 and absent)"),
    "xnack-equal": (((XNACK, 1), (XNACK, 1)), P, R, None),
    "unknown-flag": ((("new-flag", 1), ("new-flag", 1)), P, N, "module flag new-flag"),
    "xnack-option": ([["llc", "-mcpu=gfx1100", "-amdgpu-xnack=0", "in.ll"]], P, R, None),
    "unknown-option": ([["llc", "-fp-contract=fast", "in.ll"]], P, N, OPTION),
    # The two sides have one module, so one number has one meaning.
    "one-module": (("!new_fact",) * 2, P, N, "!new_fact"),
    # The two bodies have the same text, and the type i64 has another alignment.
    "layout-differs": (("e-n32:64-i64:64", "e-n32:64-i64:32"), N, R, COMPARE + "a flag of add"),
    "layout-equal": (("e-n32:64-i64:64",) * 2, P, R, None),
    # LLVM selects no code for a function with both sizes. The last entry of a size counts.
    "both-sizes": (("+wavefrontsize32,+wavefrontsize64",) * 2, U, U, SIZES),
    "one-size": (("+wavefrontsize32,+wavefrontsize64,-wavefrontsize64",) * 2, P, R, None),
    "two-commands": ([["llc", "-amdgpu-xnack=0", "in.ll"], ["llc", "in.ll"]], N, N, "option -amdgpu-xnack=0 of only some"),
}


def machine(name):
    """Write one pair, or one offline capture with the recorded commands. Return the arguments of the command."""
    facts = MACHINES[name][0]
    root = Path("ir-machine-" + name)
    root.mkdir()
    texts = []
    for side in (0, 1):
        head = "".join(f"  define i32 @{x}(i32 %x) #0 {{ unreachable }}\n" for x in ("equal", "wrong")) + f"  attributes #0 = {{ {GPU} }}\n"
        if facts[side:] and str(facts[side]).startswith("!"):
            head = head.replace("#0 {", f"#0 {facts[side]} !0 {{") + "  !0 = !{i32 1}\n"
        elif isinstance(facts, tuple) and str(facts[side]).startswith("e-"):
            head = f'  target datalayout = "{facts[side]}"\n' + head.replace("unreachable", "\n    %a = add nuw i32 %x, 1\n    ret i32 %a\n ")
        elif isinstance(facts, tuple) and isinstance(facts[side], str):
            head = head.replace("+wavefrontsize32", facts[side])
        elif isinstance(facts, tuple) and facts[side]:
            head += '  !llvm.module.flags = !{!0}\n  !0 = !{i32 1, !"%s", i32 %d}\n' % facts[side]
        bodies = "".join(f"---\nname: {x}\ntracksRegLiveness: true\nbody: |\n  bb.0:\n" + "".join(f"    {y}\n" for y in code[side]) + "...\n"
                         for x, code in (("equal", EQUAL), ("wrong", WRONG)))
        texts.append('--- |\n  target triple = "amdgcn-amd-amdhsa"\n' + head + "...\n" + bodies)
    paths = [root / f"base.{x}.mir" for x in ("before", "after")]
    for path, text in zip(paths, texts):
        path.write_text(text)
    if isinstance(facts, tuple):
        return ["diff", *paths, "--forward"]
    snapshots = {p.stem: dict(file=p.name, sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for p in paths}
    snapshots |= {f"patched.{x}": dict(missing="not captured") for x in ("before", "after")}
    (root / "capture.json").write_text(json.dumps(dict(
        schema="Capture/v1", revision=1, modelPin="37a1706d0eac1774701a0a44d9fb4fa542f56fde", pairing=dict(logFiles={}), argv=facts,
        snapshots=snapshots, trust=dict(capture="local-files"))))
    return ["offline", root]


def check_machine(name, report):
    _, equal, wrong, fact = MACHINES[name]
    rows = report["runs"][0]["functions"]
    assert {x: rows[x]["status"] for x in rows} == dict(equal=equal, wrong=wrong), (name, rows)
    for row in rows.values():
        assert row["status"] in (P, R) or fact in row["reason"], (name, row)


NODES = ('  !10 = !{i32 0, i32 20}\n  !2 = !{!3, !3, i64 0}\n  !3 = !{!"int", !4, i64 0}\n  !4 = !{!"root"}\n  !5 = !{!"text"}\n'
         '  !6 = distinct !{!6, !7}\n  !7 = !{!"llvm.loop.unroll.count", i32 4}\n'
         '  !11 = distinct !{!11, !12}\n  !12 = !{!"llvm.loop.mustprogress"}\n'
         '  !8 = distinct !{!8, !9}\n  !9 = !{!"llvm.loop.vectorize.enable"}\n')


def write():
    paths = Path("ir-facts-old.mir"), Path("ir-facts-new.mir")
    for side, path in enumerate(paths):
        heads, groups, bodies = [], [], []
        for index, (name, (result, args, attributes, code, *_)) in enumerate(CASES.items()):
            result, args, attributes = (x[side] if isinstance(x, list) else x for x in (result, args, attributes))
            metadata, attributes = (attributes, "") if attributes.startswith("!") else ("", attributes)
            body = BODIES.get(name, "")
            body = body[side] if isinstance(body, list) else body
            # A body with only unreachable is on both sides or on none.
            stub = name not in BODIES or not body and name.startswith("stub")
            end = "unreachable" if stub or body.endswith((":", "@llvm.trap()")) else "ret i32 0"
            heads.append(f"  define {result} @{name}({args}) #{index} {metadata} {{\n    {body}\n    {end}\n  }}\n")
            # The control flow profile is for gfx1250.
            gpu = GPU.replace("gfx1100", "gfx1250") if name.startswith(("loop", "premise_loop")) else GPU
            groups.append(f"  attributes #{index} = {{ {attributes} {gpu} }}\n")
            lines = "".join(f"  {x}\n" if x.startswith("bb.") else f"    {x}\n" for x in code[side])
            bodies.append(f"---\nname: {name}\ntracksRegLiveness: true\nbody: |\n  bb.0:\n{lines}...\n")
        # The two modules give one name and one number different meanings.
        heads.insert(0, f"  %S = type {{ i{32 << side} }}\n")
        heads.insert(1, "  @weak = extern_weak global i8\n  declare extern_weak void @weak.function()\n  @flat = global i8 0\n  @flat.other = global i8 0\n")
        heads.insert(2, "  @constant = addrspace(5) constant i32 3\n  @global = addrspace(5) global i32 3\n  @internal = internal addrspace(5) global i32 3\n"
                     f"  declare i32 @value(i32)\n  declare i32 @length({SPACE})\n  declare i32 @present({SPACE} nonnull)\n"
                     f"  @sized = addrspace(5) global [{4 << side} x i8] zeroinitializer\n"
                     f"  @other = alias i32, {SPACE} @{'constant' if side else 'global'}\n"
                     f"  define internal i32 @inner(i32 %x) {{\n    ret i32 {side}\n  }}\n"
                     "  define internal i32 @twice(i32 %x) {\n    %a = shl i32 %x, 1\n    ret i32 %a\n  }\n"
                     "  define internal void @spin() mustprogress {\n    br label %l\n  l:\n    br label %l\n  }\n"
                     f"  define void @read({SPACE} nonnull %p) {{\n    ret void\n  }}\n  @reads = alias void ({SPACE}), ptr @read\n")
        # LLVM numbers a node when it reads it. So the nodes are before their uses, and !0 has one number in the two modules.
        nodes = f"  !0 = !{{i32 0, i32 {100 - 90 * side}}}\n  !1 = !{{i32 {side + 1}}}\n" + NODES
        text = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n' + nodes + "".join(heads + groups) + "...\n" + "".join(bodies)
        path.write_text(text)
    return paths


# LLVM reads each of these triples as AMDGPU. The size of the local memory is a number for two operating systems only.
SYMBOL = "the size of the local memory is a symbol for the target triple "
TRIPLES = {
    "bare": (("amdgcn",) * 2, P, R, U, SYMBOL + "amdgcn"),
    "mesa": (("amdgcn-mesa-mesa3d",) * 2, P, R, U, SYMBOL + "amdgcn-mesa-mesa3d"),
    "pal": (("amdgcn-amd-amdpal",) * 2, P, R, P, None),
    "two": (("amdgcn", "amdgcn-amd-amdhsa"), U, U, U, "target or SSA transition"),
    "no-cpu": (("amdgcn",) * 2, U, U, U, 'the CPU "generic" of the target triple amdgcn is not a gfx processor'),
}
SIZE = [*WORD, "%1:_(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.groupstaticsize)"]
SIZE_PAIR = ([*SIZE, "%2:_(i32) = G_CONSTANT i32 65535", "%9:_(i32) = G_AND %1, %2", *RETURN], [*SIZE, "%9:_(i32) = COPY %1", *RETURN])


def triple(name):
    """Write one pair with an equal function, a wrong function and one that reads the size of the local memory."""
    code = dict(equal=EQUAL, wrong=WRONG, size=SIZE_PAIR)
    paths = [Path(f"ir-triple-{name}-{x}.mir") for x in ("old", "new")]
    for side, path in enumerate(paths):
        heads = "".join(f"  define i32 @{x}(i32 %x) #0 {{ unreachable }}\n" for x in code) + "  declare i32 @llvm.amdgcn.groupstaticsize()\n"
        cpu = '"no-cpu"' if name == "no-cpu" else GPU
        bodies = "".join(f"---\nname: {x}\ntracksRegLiveness: true\nbody: |\n  bb.0:\n" + "".join(f"    {y}\n" for y in body[side]) + "...\n"
                         for x, body in code.items())
        path.write_text(f'--- |\n  target triple = "{TRIPLES[name][0][side]}"\n{heads}  attributes #0 = {{ {cpu} }}\n...\n{bodies}')
    return paths


def check_triple(name, report):
    _, *status, fact = TRIPLES[name]
    rows = report["runs"][0]["functions"]
    assert {x: rows[x]["status"] for x in rows} == dict(zip(("equal", "wrong", "size"), status)), (name, rows)
    for row in rows.values():
        assert row["status"] in (P, R) or row["reason"] == fact, (name, row)


# llc replaces the layout of a file with the one of the triple. Each change contradicts only one part of it.
LAYOUT = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-n32:64-S32-A5-G1"
CONFLICT = "the data layout of the file contradicts the target triple amdgcn-amd-amdhsa: "
LAYOUTS = {
    # The layout, and the part for the functions word, global (address space 1) and local (address space 3).
    "short": (LAYOUT, None, None, None),
    "order": ("E" + LAYOUT[1:], *("the byte order",) * 3),
    "pointer": ("e-p:64:64", None, None, "the pointer width of address space 3"),
    "index": (LAYOUT.replace("p1:64:64", "p1:64:64:64:32"), None, "the index width of address space 1", None),
    "integral": (LAYOUT + "-ni:1", None, "the integral pointers of address space 1", None),
    "text": ("e-p:64:64-zz", *("it is not valid",) * 3),
}


def doubled(entry, space=None):
    """Two forms of 2 * %1, as the result or in a store."""
    end = [f"G_STORE %9, %0 :: (store (i32), addrspace {space})", "S_ENDPGM 0"] if space else RETURN
    return ([*entry, "%9:_(i32) = G_ADD %1, %1", *end], [*entry, "%2:_(i32) = G_CONSTANT i32 1", "%9:_(i32) = G_SHL %1, %2(i32)", *end])


SPACES = dict(word=doubled(["liveins: $vgpr0", "%1:_(i32) = COPY $vgpr0"]), global_store=doubled(
    ["liveins: $vgpr0_vgpr1, $vgpr2", "%0:_(p1) = COPY $vgpr0_vgpr1", "%1:_(i32) = COPY $vgpr2"], 1), local_store=doubled(
    ["liveins: $vgpr0, $vgpr1", "%0:_(p3) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1"], 3))

# A real big-endian target. The operations on scalar values do not depend on the byte order.
W0 = ["$w0 = COPY %9(i32)", "RET_ReallyLR implicit $w0"]
VECTOR, MEMORY = (x + " in a big-endian data layout" for x in ("vector", "memory access"))
PAIR = ["liveins: $d0", "%0:_(<2 x i32>) = COPY $d0"]
WIDE = ["liveins: $x0", "%0:_(i64) = COPY $x0"]
WORDS = ["liveins: $w0, $w1", "%0:_(i32) = COPY $w0", "%1:_(i32) = COPY $w1"]
ADDRESS = ["liveins: $x0", "%0:_(p0) = COPY $x0"]
STORED = ["liveins: $x0, $w1", "%0:_(p0) = COPY $x0", "%1:_(i32) = COPY $w1"]
LOW = [*WIDE, "%9:_(i32) = G_TRUNC %0(i64)", *W0]
LANE = [*PAIR, "%9:_(i32), %2:_(i32) = G_UNMERGE_VALUES %0(<2 x i32>)", *W0]
BIG = {
    "bitcast": ([*PAIR, "%1:_(i64) = G_BITCAST %0(<2 x i32>)", "%9:_(i32) = G_TRUNC %1(i64)", *W0], LANE, U, VECTOR),
    "vector_unmerge": (LANE, [*PAIR, "%1:_(i64) = G_CONSTANT i64 0", "%9:_(i32) = G_EXTRACT_VECTOR_ELT %0(<2 x i32>), %1(i64)", *W0], U, VECTOR),
    "unmerge": ([*WIDE, "%9:_(i32), %2:_(i32) = G_UNMERGE_VALUES %0(i64)", *W0], LOW, P, None),
    "merge": ([*WORDS, "%2:_(i64) = G_MERGE_VALUES %0(i32), %1(i32)", "%9:_(i32) = G_TRUNC %2(i64)", *W0],
              [*WORDS, "%9:_(i32) = COPY %0(i32)", *W0], P, None),
    # The bit offset of a G_EXTRACT from a scalar counts from the lowest bit for each byte order. See lowerExtract in LLVM.
    "extract": ([*WIDE, "%9:_(i32) = G_EXTRACT %0(i64), 0", *W0], LOW, P, None),
    "store": ([*STORED, "G_STORE %1(i32), %0(p0) :: (store (i32))", "RET_ReallyLR"],
              [*STORED, "%2:_(i16) = G_TRUNC %1(i32)", "%3:_(i32) = G_CONSTANT i32 16", "%4:_(i32) = G_LSHR %1, %3(i32)", "%5:_(i16) = G_TRUNC %4(i32)",
               "%6:_(i64) = G_CONSTANT i64 2", "%7:_(p0) = G_PTR_ADD %0, %6(i64)", "G_STORE %2(i16), %0(p0) :: (store (i16), align 4)",
               "G_STORE %5(i16), %7(p0) :: (store (i16))", "RET_ReallyLR"], U, MEMORY),
    # There is no profile for a load of AArch64, also for a little-endian one.
    "load": ([*ADDRESS, "%1:_(i64) = G_LOAD %0(p0) :: (load (i64))", "%9:_(i32) = G_TRUNC %1(i64)", *W0],
             [*ADDRESS, "%9:_(i32) = G_LOAD %0(p0) :: (load (i32), align 8)", *W0], U, None),
}


def modules(name, target, attributes, code):
    """Write the two sides of some functions in one module form."""
    paths = [Path(f"ir-layout-{name}-{x}.mir") for x in ("old", "new")]
    for side, path in enumerate(paths):
        heads = "".join(f"  define void @{x}() #0 {{ unreachable }}\n" for x in code) + f"  attributes #0 = {{ {attributes} }}\n"
        bodies = "".join(f"---\nname: {x}\ntracksRegLiveness: true\nbody: |\n  bb.0:\n" + "".join(f"    {y}\n" for y in body[side]) + "...\n"
                         for x, body in code.items())
        path.write_text(f"--- |\n{target}{heads}...\n{bodies}")
    return paths


def layout(name):
    if name == "big":
        return modules(name, '  target triple = "aarch64_be-unknown-linux-gnu"\n', '"big"', BIG)
    return modules(name, f'  target datalayout = "{LAYOUTS[name][0]}"\n  target triple = "amdgcn-amd-amdhsa"\n', GPU, SPACES)


def check_layout(name, report):
    rows = report["runs"][0]["functions"]
    want = ({x: case[2:] for x, case in BIG.items()} if name == "big" else
            {x: (U, CONFLICT + part) if part else (P, None) for x, part in zip(SPACES, LAYOUTS[name][1:])})
    assert set(rows) == set(want), (name, rows)
    for x, (status, reason) in want.items():
        assert rows[x]["status"] == status and (reason is None or rows[x]["reason"] == reason), (name, x, rows[x])


# The calling convention puts each narrow result in a wider integer register, and the high bits have no meaning.
NARROW = "the results can be equal in the 32 bits of the IR result type"
SOFT = {"float": (N, NARROW), "i32": (N, NARROW), "i64": (R, None)}


# A fence and a barrier in the machine code need two equal modules. Such a function has no counterexample, so only the reason shows the attribute.
ORDERED = {"fence": "G_FENCE 7, 1", "barrier": BARRIER}


def ordered():
    """The wrong pair with one ordered operation, with and without nosync. The body has no such operation."""
    paths = Path("ir-order-old.mir"), Path("ir-order-new.mir")
    for path, code in zip(paths, WRONG):
        heads = "".join(f"  define i32 @{x}{kind}(i32 %x) #0{kind and ' nosync'} {{ ret i32 0 }}\n" for x in ORDERED for kind in ("", "_nosync"))
        bodies = "".join(f"---\nname: {x}{kind}\ntracksRegLiveness: true\nbody: |\n  bb.0:\n" + "".join(f"    {y}\n" for y in [*code[:-2], line, *code[-2:]])
                         + "...\n" for x, line in ORDERED.items() for kind in ("", "_nosync"))
        path.write_text(f'--- |\n  target triple = "amdgcn-amd-amdhsa"\n{heads}  attributes #0 = {{ {GPU} }}\n...\n{bodies}')
    return paths


def check_ordered(report):
    rows = report["runs"][0]["functions"]
    assert set(rows) == {x + kind for x in ORDERED for kind in ("", "_nosync")}, rows
    for name, row in rows.items():
        fact = "of the LLVM IR: nosync" if name.endswith("_nosync") else "the value of an operation is not known"
        assert row["status"] == N and fact in row["reason"], (name, row)


def soft():
    paths = Path("ir-soft-old.mir"), Path("ir-soft-new.mir")
    for path, code in zip(paths, (["%1:_(i64) = G_CONSTANT i64 4294967295", "%9:_(i64) = G_AND %0, %1"], ["%9:_(i64) = COPY %0"])):
        heads = "".join(f"  define {x} @{x}_result(i64 %x) #0 {{ unreachable }}\n" for x in SOFT)
        lines = ["liveins: $x10", "%0:_(i64) = COPY $x10", *code, "$x10 = COPY %9(i64)", "PseudoRET implicit $x10"]
        body = "tracksRegLiveness: true\nbody: |\n  bb.0:\n" + "".join(f"    {x}\n" for x in lines)
        path.write_text('--- |\n  target triple = "riscv64-unknown-linux-gnu"\n' + heads + '  attributes #0 = { "target-features"="-f,-d" }\n...\n'
                        + "".join(f"---\nname: {x}_result\n{body}...\n" for x in SOFT))
    return paths


def check_soft(report):
    rows = report["runs"][0]["functions"]
    assert set(rows) == {x + "_result" for x in SOFT}, rows
    for name, (status, fact) in SOFT.items():
        row = rows[name + "_result"]
        assert row["status"] == status and (fact is None or fact in row["reason"]), (name, row)


# The check comes before the choice of a profile, so it is the same for a different target and for an interface.
INPUT = ["%0:_(i32) = G_IMPLICIT_DEF", "%1:_(i32) = G_ADD %0, %0", "FAKE_USE %1(i32)"]
PCS = {
    "aarch64": ("aarch64", ("i32", "aarch64_vector_pcs i32"), [*WORDS, "%9:_(i32) = G_ADD %0, %1", *W0], "ccc and aarch64_vector_pcs"),
    "interface": ("amdgcn-amd-amdhsa", ("void", "amdgpu_gfx void"), INPUT, "ccc and amdgpu_gfx"),
}


def convention(name):
    """Write a pair with two conventions and a pair with one. The bodies are equal, and the two modules are not."""
    target, results, code, _ = PCS[name]
    paths = [Path(f"ir-convention-{name}-{x}.mir") for x in ("old", "new")]
    for side, path in enumerate(paths):
        heads = "".join(f"  define {x} @{y}() {{ unreachable }}\n" for y, x in (("two", results[side]), ("one", results[0])))
        body = "tracksRegLiveness: true\nbody: |\n  bb.0:\n" + "".join(f"    {x}\n" for x in code)
        path.write_text(f'--- |\n  target triple = "{target}"\n{heads}...\n' + "".join(f"---\nname: {x}\n{body}...\n" for x in ("two", "one")))
    if name == "interface":
        limits = Path("ir-convention.txt")
        limits.write_text("inputs %x:_(i32)\nret i32\n")
        return [*paths, "--interface", limits]
    return paths


def check_convention(name, report):
    rows = report["runs"][0]["functions"]
    assert {x: rows[x]["status"] for x in rows} == dict(two=U, one=P), (name, rows)
    assert rows["two"]["reason"] == CONVENTIONS + PCS[name][-1], (name, rows)


def check(report):
    rows = report["runs"][0]["functions"]
    assert set(rows) == set(CASES), rows
    for name, (*_, status, fact) in CASES.items():
        row = rows[name]
        assert row["status"] == status, (name, row)
        assert ("reason" in row) == (status in (N, U)), (name, row)
        if fact:
            assert fact in row["reason"], (name, row["reason"])
        # The report names the premise of a counterexample about the pointers.
        stated = status == R and name.startswith(("premise_", "null_low")) or name == "size_flat"
        offsets = {"premise_offset": ["8"], "premise_negative": [str(2**64 - 8)], "size_flat": ["1", "2", "3"]}.get(name, [])
        assert row.get("inputPremises") == ({"notNull": {"units": "words", "offsets": offsets}} if stated else None), (name, row)


if __name__ == "__main__":
    if sys.argv[1] == "prove":
        result = subprocess.run([gm, "diff", *write(), "--forward", "--strict-ci", "--output", "ir-facts"], stdout=subprocess.PIPE)
        assert result.returncode == 4, result.stdout
        check(json.loads(result.stdout))
        result = subprocess.run([gm, "diff", *soft(), "--forward", "--output", "ir-soft"], stdout=subprocess.PIPE)
        assert result.returncode == 4, result.stdout
        check_soft(json.loads(result.stdout))
        result = subprocess.run([gm, "diff", *ordered(), "--forward", "--output", "ir-order"], stdout=subprocess.PIPE)
        assert result.returncode == 0, result.stdout
        check_ordered(json.loads(result.stdout))
        for name, (_, _, wrong, _) in MACHINES.items():
            result = subprocess.run([gm, *machine(name), "--output", "ir-out-" + name], stdout=subprocess.PIPE)
            assert result.returncode == (4 if wrong == R else 0), (name, result.stdout)
            check_machine(name, json.loads(result.stdout))
        for name, (_, _, wrong, *_) in TRIPLES.items():
            result = subprocess.run([gm, "diff", *triple(name), "--forward", "--output", "ir-triple-" + name], stdout=subprocess.PIPE)
            assert result.returncode == (4 if wrong == R else 0), (name, result.stdout)
            check_triple(name, json.loads(result.stdout))
        for name in PCS:
            result = subprocess.run([gm, "diff", *convention(name), "--forward", "--output", "ir-convention-" + name], stdout=subprocess.PIPE)
            assert result.returncode == 0, (name, result.stdout)
            check_convention(name, json.loads(result.stdout))
        for name in (*LAYOUTS, "big"):
            result = subprocess.run([gm, "diff", *layout(name), "--forward", "--output", "ir-layout-" + name], stdout=subprocess.PIPE)
            assert result.returncode == 0, (name, result.stdout)
            check_layout(name, json.loads(result.stdout))
    else:
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", "ir-facts"]))
        assert result["status"] == "ACCEPTED", result
        report = json.loads(Path("ir-facts", "report.json").read_bytes())
        check(report)
        # The report cannot hide the premise about the pointers, and it cannot change it.
        path = Path("ir-facts", "report.json")
        text = path.read_text()
        for premise in (None, {"notNull": {"units": "words", "offsets": []}}):
            forged = json.loads(text)
            row = forged["runs"][0]["functions"]["premise_offset"]
            del row["inputPremises"]
            if premise:
                row["inputPremises"] = premise
            path.write_text(json.dumps(forged, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n")
            bad = subprocess.run([gm, "replay", "--strict", "--evidence", "ir-facts"], capture_output=True)
            path.write_text(text)
            assert bad.returncode and b"mismatch" in bad.stderr, bad
        # Evidence of an older version has no version of the memory accesses.
        path = Path("ir-facts", f"binding-{report['runs'][0]['functions']['size_kept']['index']}.json")
        text = path.read_text()
        assert text.count('"accessFormat":"AccessRows/v1",') == 1, text
        path.write_text(text.replace('"accessFormat":"AccessRows/v1",', ""))
        bad = subprocess.run([gm, "replay", "--strict", "--evidence", "ir-facts"], capture_output=True)
        path.write_text(text)
        assert bad.returncode and b"another version of gmir" in bad.stderr, bad
        # The claim of a counterexample states that no pointer is null, with each offset. A claim with another offset is no evidence.
        changed = Path("ir-facts-changed")
        shutil.copytree("ir-facts", changed)
        claim = changed / report["runs"][0]["functions"]["premise_offset"]["claim"]
        text = claim.read_text()
        assert text.count("HoldsNotNull ⟨reads⟩ ⟨.words, [8]⟩") == 1, text
        claim.write_text(text.replace(".words, [8]", ".words, [4]"))
        result = subprocess.run([gm, "replay", "--strict", "--evidence", changed], stdout=subprocess.PIPE)
        assert result.returncode not in (0, 4) and b"ACCEPTED" not in result.stdout, result
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", "ir-soft"]))
        assert result["status"] == "ACCEPTED", result
        check_soft(json.loads(Path("ir-soft", "report.json").read_bytes()))
        for name in MACHINES:
            result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", "ir-out-" + name]))
            assert result["status"] == "ACCEPTED", result
            check_machine(name, json.loads(Path("ir-out-" + name, "report.json").read_bytes()))
        for name in TRIPLES:
            result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", "ir-triple-" + name]))
            assert result["status"] == "ACCEPTED", result
            check_triple(name, json.loads(Path("ir-triple-" + name, "report.json").read_bytes()))
        # The evidence of one triple is not evidence for another one, also if only the operating system is new.
        changed = Path("ir-triple-changed")
        shutil.copytree("ir-triple-bare", changed)
        for side in ("input.mir", "right.mir"):
            text = (changed / side).read_text()
            assert text.count('"amdgcn"') == 1
            (changed / side).write_text(text.replace('"amdgcn"', '"amdgcn-amd-amdhsa"'))
        result = subprocess.run([gm, "replay", "--strict", "--evidence", changed], stdout=subprocess.PIPE)
        assert result.returncode not in (0, 4) and b"ACCEPTED" not in result.stdout, result
        for name in PCS:
            result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", "ir-convention-" + name]))
            assert result["status"] == "ACCEPTED", result
            check_convention(name, json.loads(Path("ir-convention-" + name, "report.json").read_bytes()))
        for name in (*LAYOUTS, "big"):
            result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", "ir-layout-" + name]))
            assert result["status"] == "ACCEPTED", result
            check_layout(name, json.loads(Path("ir-layout-" + name, "report.json").read_bytes()))
        # The evidence for one layout is not evidence for another one.
        changed = Path("ir-layout-changed")
        shutil.copytree("ir-layout-short", changed)
        for side in ("input.mir", "right.mir"):
            text = (changed / side).read_text()
            assert text.count('datalayout = "e-') == 1
            (changed / side).write_text(text.replace('datalayout = "e-', 'datalayout = "E-'))
        result = subprocess.run([gm, "replay", "--strict", "--evidence", changed], stdout=subprocess.PIPE)
        assert result.returncode not in (0, 4) and b"ACCEPTED" not in result.stdout, result
