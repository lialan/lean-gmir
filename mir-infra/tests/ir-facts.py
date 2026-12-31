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


WRONG = add(1), add(2)
EQUAL = add(1), [*WORD, "%1:_(i32) = G_CONSTANT i32 1", "%9:_(i32) = G_ADD %1, %0", *RETURN]
NULL = ([*WORD, "%1:_(i32) = G_CONSTANT i32 0", "%2:_(i1) = G_ICMP intpred(eq), %0(i32), %1", "%9:_(i32) = G_ZEXT %2(i1)", *RETURN],
        [*WORD, "%9:_(i32) = G_CONSTANT i32 0", *RETURN])
DEAD = store("%1"), store("%2")
ENDS = loop(1), loop(1, "G_CONSTANT i1 0")
ONE = [*WORD, "%9:_(i32) = COPY %0", *RETURN], [*WORD, "%1:_(i32) = G_CONSTANT i32 1", "%9:_(i32) = G_UMAX %0, %1", *RETURN]
TWO = "ptr addrspace(5) %p, ptr addrspace(5) %q"
CONVENTIONS = "the two sides have different calling conventions: "
LIMIT = "!range !0, "
ACCESS = "!range !"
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
    "different_harmless": ("i32", ["i32 %x", "i32 noundef %x"], ["", "nounwind"], WRONG, R, None),
}


# The IR body of a function. The other functions have no instruction before the end.
SPACE = "ptr addrspace(5)"
LIMITED = "%c = icmp ult i32 {}, 16\n    call void @llvm.assume(i1 %c)"
BODIES = {
    "assume_load": f"%a = load i32, {SPACE} %p\n    " + LIMITED.format("%a"),
    "assume_argument": LIMITED.format("%x"),
    "assume_bundle": f'call void @llvm.assume(i1 true) ["align"({SPACE} %p, i32 16)]',
    "assume_equal": LIMITED.format("%x"),
    "body_nonnull": f"%a = load {SPACE}, {SPACE} %p, !nonnull !{{}}",
    "body_noundef": f"%a = load i32, {SPACE} %p, !noundef !{{}}",
    "body_range": "%a = call range(i32 0, 10) i32 @llvm.bitreverse.i32(i32 %x)",
    "body_count": "%a = call range(i32 0, 33) i32 @llvm.ctpop.i32(i32 %x)",
    "body_sideeffect": "call void @llvm.sideeffect()",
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


def write():
    paths = Path("ir-facts-old.mir"), Path("ir-facts-new.mir")
    for side, path in enumerate(paths):
        heads, groups, bodies = [], [], []
        for index, (name, (result, args, attributes, code, *_)) in enumerate(CASES.items()):
            result, args, attributes = (x[side] if isinstance(x, list) else x for x in (result, args, attributes))
            metadata, attributes = (attributes, "") if attributes.startswith("!") else ("", attributes)
            body = BODIES.get(name, "")
            heads.append(f"  define {result} @{name}({args}) #{index} {metadata} {{\n    {body}\n    unreachable\n  }}\n")
            # The control flow profile is for gfx1250.
            gpu = GPU.replace("gfx1100", "gfx1250") if name.startswith("loop") else GPU
            groups.append(f"  attributes #{index} = {{ {attributes} {gpu} }}\n")
            lines = "".join(f"  {x}\n" if x.startswith("bb.") else f"    {x}\n" for x in code[side])
            bodies.append(f"---\nname: {name}\ntracksRegLiveness: true\nbody: |\n  bb.0:\n{lines}...\n")
        # The two modules give one name and one number different meanings.
        heads.insert(0, f"  %S = type {{ i{32 << side} }}\n")
        heads.insert(1, "  @constant = addrspace(5) constant i32 3\n  @global = addrspace(5) global i32 3\n  @internal = internal addrspace(5) global i32 3\n")
        nodes = f"  !0 = !{{i32 0, i32 {100 - 90 * side}}}\n  !1 = !{{i32 {side + 1}}}\n"
        text = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n' + "".join(heads + groups) + nodes + "...\n" + "".join(bodies)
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
VECTOR, FIELD, MEMORY = (x + " in a big-endian data layout" for x in ("vector", "bit field", "memory access"))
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
    "extract": ([*WIDE, "%9:_(i32) = G_EXTRACT %0(i64), 0", *W0], LOW, U, FIELD),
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


if __name__ == "__main__":
    if sys.argv[1] == "prove":
        result = subprocess.run([gm, "diff", *write(), "--forward", "--strict-ci", "--output", "ir-facts"], stdout=subprocess.PIPE)
        assert result.returncode == 4, result.stdout
        check(json.loads(result.stdout))
        result = subprocess.run([gm, "diff", *soft(), "--forward", "--output", "ir-soft"], stdout=subprocess.PIPE)
        assert result.returncode == 4, result.stdout
        check_soft(json.loads(result.stdout))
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
        check(json.loads(Path("ir-facts", "report.json").read_bytes()))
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
