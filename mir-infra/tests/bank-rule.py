"""Check that the AMDGPU register bank rule is about each instruction of the input, also if the tool removes the instruction before the proof."""
import json
from pathlib import Path
import re
import subprocess
import sys

gm, out = ".lake/build/bin/gmir", Path("bank-rule")
X, Y = "%x:vgpr(i32) = COPY $vgpr0", "%y:vgpr(i32) = COPY $vgpr1"
UNDEF, ZERO = "%a:{}(i32) = G_IMPLICIT_DEF", "%z:vgpr(i32) = G_CONSTANT i32 0"
# Two uses of %b, and a result that is %x for each value of %b.
MASK = [ZERO, "%m:vgpr(i32) = G_AND %b, %z", "%n:vgpr(i32) = G_MUL %b, %z", "%o:vgpr(i32) = G_OR %m, %n", "%r:vgpr(i32) = G_OR %x, %o"]
SAME = [X, "%r:vgpr(i32) = COPY %x(i32)"]
HALF = [X, "%h:vgpr(i16) = G_TRUNC %x(i32)"]
LOW = [*HALF, "%r:vgpr(i32) = G_ZEXT %h(i16)"]
FLOAT = "%f:vgpr(f32) = COPY $vgpr0"
PAIR = "%f:vgpr(<2 x f16>) = COPY $vgpr0"
TO_WORD = ["%q:vgpr(i16) = G_BITCAST %i(f16)", "%r:vgpr(i32) = G_ZEXT %q(i16)"]
LANE, MEMORY = "lane-varying input to scalar bank", "SGPR result of a memory access"
S, T = "%s:sgpr(i32) = COPY $sgpr0", "%t:sgpr(i32) = COPY $sgpr1"
ENTRY = "%s:_(i32) = COPY $sgpr0"
READ = "%r:_(i32) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.readfirstlane), %u(i32)"
POINTER, UNIFORM = ["%p:_(p1) = COPY $vgpr2_vgpr3"], [S, T, "%p:_(p1) = G_MERGE_VALUES %s(i32), %t(i32)"]
CROSS, ADD = "%b:sgpr(i32) = COPY %x(i32)", "%b:sgpr(i32) = G_ADD %s, %x"

NOT_LISTED = "SGPR result of an operation that is not known to be uniform: "
NARROW = [S, T, "%h:sgpr(i16) = G_TRUNC %s(i32)", "%g:sgpr(i16) = G_TRUNC %t(i32)"]
VECTOR = [*NARROW, "%v:sgpr(<2 x i16>) = G_BUILD_VECTOR %h(i16), %g(i16)"]
ONE, FLAG = "%k:sgpr(i32) = G_CONSTANT i32 1", "%c:sgpr(i32) = G_ICMP intpred(ult), %s(i32), %t"


def copies(*banks):
    """A register without a value, and a chain of copies. Each item is the bank of one register."""
    names = ["a", *"cde"[:len(banks) - 2], "b"]
    return [UNDEF.format(banks[0]), *(f"%{to}:{bank}(i32) = COPY %{source}(i32)" for source, to, bank in zip(names, names[1:], banks[1:]))]


def plain(lines):
    """The same lines without banks on the old side."""
    return [re.sub(r":[sv]gpr\(", ":_(", line) for line in lines], lines


def load(bank, pointer=POINTER):
    return plain([*pointer, f"%l:{bank}(i32) = G_LOAD %p(p1) :: (load (i32), addrspace 1)", "%r:vgpr(i32) = COPY %l(i32)"])


def update(bank):
    return plain([X, *POINTER, f"%o:{bank}(i32) = G_ATOMICRMW_ADD %p(p1), %x :: (load store seq_cst (i32), addrspace 1)", "%r:vgpr(i32) = COPY %o(i32)"])


def compare(bank):
    return plain([X, Y, *POINTER, f"%o:{bank}(i32) = G_ATOMIC_CMPXCHG %p(p1), %x, %y :: (load store seq_cst seq_cst (i32), addrspace 1)",
                  "%r:vgpr(i32) = COPY %o(i32)"])


def split(bank):
    """Two loads of 16 bits for one load of 32 bits."""
    return ([*POINTER, "%r:_(i32) = G_LOAD %p(p1) :: (load (i32), addrspace 1)"],
            [*POINTER, f"%a:{bank}(i16) = G_LOAD %p(p1) :: (load (i16), align 4, addrspace 1)", "%o:_(i64) = G_CONSTANT i64 2",
             "%q:_(p1) = G_PTR_ADD %p, %o(i64)", "%b:vgpr(i16) = G_LOAD %q(p1) :: (load (i16), addrspace 1)", "%c:vgpr(i32) = G_ZEXT %a(i16)",
             "%d:vgpr(i32) = G_ZEXT %b(i16)", "%k:vgpr(i32) = G_CONSTANT i32 16", "%e:vgpr(i32) = G_SHL %d, %k(i32)", "%r:vgpr(i32) = G_OR %c, %e"])


def written(bank):
    return plain([X, *POINTER, f"%b:{bank}(i32) = COPY %x(i32)", "G_STORE %b(i32), %p(p1) :: (store (i32), addrspace 1)"])


def carry(op):
    """The high word of a sum or a difference of two words of 64 bits."""
    return [S, T, ONE, f"%l:sgpr(i32), %c:sgpr(i32) = G_{op}O %s, %t", "%d:sgpr(i32) = G_AND %c, %k",
            f"%b:sgpr(i32), %e:sgpr(i32) = G_{op}E %s, %t, %d"]


SATURATING = ("uaddsat", "usubsat", "saddsat", "ssubsat")
MODE = {"fceil": "%f", "ffloor": "%f", "intrinsic_trunc": "%f", "fma": "%f, %g, %h", "fmad": "%f, %g, %h", "fminnum_ieee": "%f, %g",
        "fmaxnum_ieee": "%f, %g"}


# The operations that can have an SGPR result. The list in hasUniformResult() of Binding.cpp must have a row for each entry. G_IMPLICIT_DEF and COPY are
# in "copy_scalar", G_INTTOPTR and G_PTR_ADD in the suite store-context, and G_SBFX, G_UBFX, S_BFE_I32 and S_BFE_U32 in the suite scalar-bfe.
LISTED = {
    "constant": ["%b:sgpr(i32) = G_CONSTANT i32 7"],
    "fconstant_bitcast": ["%f:sgpr(f32) = G_FCONSTANT float 1.0", "%b:sgpr(i32) = G_BITCAST %f(f32)"],
    "freeze": [S, "%b:sgpr(i32) = G_FREEZE %s"],
    "trunc_zext": [*NARROW, "%b:sgpr(i32) = G_ZEXT %h(i16)"],
    "sext": [*NARROW, "%b:sgpr(i32) = G_SEXT %h(i16)"],
    "anyext": [*NARROW, "%e:sgpr(i32) = G_ANYEXT %h(i16)", "%k:sgpr(i32) = G_CONSTANT i32 65535", "%b:sgpr(i32) = G_AND %e, %k"],
    "sext_inreg": [S, "%b:sgpr(i32) = G_SEXT_INREG %s, 8"],
    "merge_unmerge": [S, T, "%w:sgpr(i64) = G_MERGE_VALUES %s(i32), %t(i32)", "%a:sgpr(i32), %b:sgpr(i32) = G_UNMERGE_VALUES %w(i64)"],
    "build_vector": [*VECTOR, "%b:sgpr(i32) = G_BITCAST %v(<2 x i16>)"],
    "build_vector_trunc": [S, T, "%v:sgpr(<2 x i16>) = G_BUILD_VECTOR_TRUNC %s(i32), %t(i32)", "%b:sgpr(i32) = G_BITCAST %v(<2 x i16>)"],
    "insert_element": [*VECTOR, ONE, "%w:sgpr(<2 x i16>) = G_INSERT_VECTOR_ELT %v, %h(i16), %k(i32)", "%b:sgpr(i32) = G_BITCAST %w(<2 x i16>)"],
    "extract_element": [*VECTOR, ONE, "%e:sgpr(i16) = G_EXTRACT_VECTOR_ELT %v(<2 x i16>), %k(i32)", "%b:sgpr(i32) = G_ZEXT %e(i16)"],
    "icmp_select": [S, T, ONE, FLAG, "%d:sgpr(i32) = G_AND %c, %k", "%b:sgpr(i32) = G_SELECT %d(i32), %s, %t"],
    "uaddo_uadde": carry("UADD"), "usubo_usube": carry("USUB"),
    **{name: ["%f:sgpr(f32) = COPY $sgpr0", f"%g:sgpr(f32) = G_{name.upper()} %f", "%b:sgpr(i32) = G_BITCAST %g(f32)"] for name in ("fneg", "fabs")},
    **{f"assert_{name}": [S, f"%b:sgpr(i32) = G_ASSERT_{name.upper()} %s, 8"] for name in ("align", "sext", "zext")},
    "concat_vectors": [*VECTOR, "%w:sgpr(<4 x i16>) = G_CONCAT_VECTORS %v(<2 x i16>), %v(<2 x i16>)", "%d:sgpr(i64) = G_BITCAST %w(<4 x i16>)",
                       "%a:sgpr(i32), %b:sgpr(i32) = G_UNMERGE_VALUES %d(i64)"],
    "fshr": [S, T, ONE, "%b:sgpr(i32) = G_FSHR %s, %t, %k(i32)"], "abs": [S, "%b:sgpr(i32) = G_ABS %s"],
    **{name: [S, f"%b:sgpr(i32) = G_{name.upper()} %s(i32)"] for name in ("ctlz", "cttz", "ctlz_zero_poison", "cttz_zero_poison")},
    "convert_byte": [S, "%f:sgpr(f32) = G_AMDGPU_CVT_F32_UBYTE0 %s", "%b:sgpr(i32) = G_BITCAST %f(f32)"],
    # These operations read the register MODE, which has one value for the wave.
    **{name: [f"%{x}:sgpr(f32) = COPY $sgpr{k}" for k, x in enumerate("fgh")] + [f"%i:sgpr(f32) = G_{name.upper()} {args}", "%b:sgpr(i32) = G_BITCAST %i(f32)"]
       for name, args in MODE.items()},
    "fpext": [S, "%h:sgpr(i16) = G_TRUNC %s(i32)", "%f:sgpr(f16) = G_BITCAST %h(i16)", "%g:sgpr(f32) = G_FPEXT %f(f16)", "%b:sgpr(i32) = G_BITCAST %g(f32)"],
    "fcanonicalize": ["%f:sgpr(f32) = COPY $sgpr0", "%g:sgpr(f32) = G_FCANONICALIZE %f", "%b:sgpr(i32) = G_BITCAST %g(f32)"],
    "fsqrt": ["%f:sgpr(f32) = COPY $sgpr0", "%g:sgpr(f32) = G_FSQRT %f", "%b:sgpr(i32) = G_BITCAST %g(f32)"],
    "fcmp": ["%f:sgpr(f32) = COPY $sgpr0", "%g:sgpr(f32) = COPY $sgpr1", "%b:sgpr(i32) = G_FCMP floatpred(olt), %f(f32), %g"],
    "ctpop": [S, "%b:sgpr(i32) = G_CTPOP %s(i32)"],
    **{name: [S, T, f"%b:sgpr(i32) = G_{name.upper()} %s, %t"] for name in (
        "add", "sub", "and", "or", "xor", "smin", "smax", "umin", "umax", "mul", "umulh", *SATURATING)},
    "bswap": [S, "%b:sgpr(i32) = G_BSWAP %s"],
    **{name: [S, "%k:sgpr(i32) = G_CONSTANT i32 3", f"%b:sgpr(i32) = G_{name.upper()} %s, %k(i32)"] for name in ("shl", "lshr", "ashr")},
}
ID = "%b:sgpr(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.workitem.id.{})"
NO_MODEL = "unsupported AMDGPU intrinsic"
# An SGPR result of an operation that is not in the list, and the reason. The model refuses some of these operations before this rule.
OTHER = {
    "work_item_x": (NOT_LISTED + "llvm.amdgcn.workitem.id.x", [ID.format("x")]),
    **{f"work_item_{x}": (NOT_LISTED + f"llvm.amdgcn.workitem.id.{x}", [ID.format(x)]) for x in "yz"},
    "local_size": (NOT_LISTED + "llvm.amdgcn.groupstaticsize", ["%b:sgpr(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.groupstaticsize)"]),
    "lane_count": (NO_MODEL, [S, "%b:sgpr(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.mbcnt.lo), %s(i32), %s(i32)"]),
    "ballot": ("unsupported convergent intrinsic", [S, T, "%c:vcc(i1) = G_ICMP intpred(eq), %s(i32), %t", "%b:sgpr(i32) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.ballot), %c(i1)"]),
    "clock": (NOT_LISTED + "G_READCYCLECOUNTER", ["%w:sgpr(i64) = G_READCYCLECOUNTER", "%b:sgpr(i32) = G_TRUNC %w(i64)"]),
    "rounding": (NOT_LISTED + "G_GET_ROUNDING", ["%b:sgpr(i32) = G_GET_ROUNDING"]),
    "target_operation": (NOT_LISTED + "G_AMDGPU_FFBH_U32", [S, "%b:sgpr(i32) = G_AMDGPU_FFBH_U32 %s(i32)"]),
    "multiply": (NOT_LISTED + "G_SMULH", [S, T, "%b:sgpr(i32) = G_SMULH %s, %t"]),
    "reverse": (NOT_LISTED + "G_BITREVERSE", [S, "%b:sgpr(i32) = G_BITREVERSE %s"]),
    "float_sum": (NOT_LISTED + "G_FADD", ["%f:sgpr(f32) = COPY $sgpr0", "%g:sgpr(f32) = COPY $sgpr1", "%i:sgpr(f32) = G_FADD %f, %g", "%b:sgpr(i32) = G_BITCAST %i(f32)"]),
}


def changed(lines):
    """Two sides with the same operations. The new side has one more COPY."""
    return [*lines, "%r:vgpr(i32) = COPY %b(i32)"], [*lines, "%q:vgpr(i32) = COPY %b(i32)", "%r:vgpr(i32) = COPY %q(i32)"]


# The tool removes each COPY of a register without a value if the last register has more than one use.
RIGHT = {
    "copy_vector": (SAME, [X, *copies("vgpr", "vgpr"), *MASK]),
    "copy_scalar": (SAME, [X, *copies("sgpr", "sgpr"), *MASK]),
    "copy_to_vector": (SAME, [X, *copies("sgpr", "vgpr"), *MASK]),
    "later_right": (SAME, [X, *copies("vgpr", "vgpr"), *MASK]),
    "early_right": (SAME, [X, *copies("sgpr", "vgpr"), *MASK]),
    # A register without a bank can be different in each lane. It can read a register with one value for the wave.
    "early_partly": ([X, S, "%r:vgpr(i32) = G_ADD %x, %s"], [X, S, "%q:_(i32) = G_ADD %s, %x", "%r:vgpr(i32) = COPY %q(i32)"]),
    "early_uniform": plain([S, "%b:sgpr(i32) = COPY %s(i32)", "%r:vgpr(i32) = COPY %b(i32)"]),
    "early_load": load("vgpr"), "early_update": update("vgpr"), "early_compare": compare("vgpr"), "early_split": split("vgpr"), "early_store": written("vgpr"),
    # A literal is equal in all lanes, also without a bank. The legalizer makes such registers.
    "early_literal": ([S, "%k:sgpr(i32) = G_CONSTANT i32 255", "%b:sgpr(i32) = G_AND %s, %k", "%r:_(i32) = COPY %b(i32)"],
                      [S, "%k:_(i32) = G_CONSTANT i32 255", "%b:sgpr(i32) = G_AND %s, %k", "%r:_(i32) = COPY %b(i32)"]),
    "early_float_literal": plain(["%k:_(f32) = G_FCONSTANT float 1.0", "%b:sgpr(i32) = G_BITCAST %k(f32)", "%r:_(i32) = COPY %b(i32)"]),
    # No register has a bank. The wave model has the condition of this instruction.
    "early_read_lane": ([ENTRY, "%u:_(i32) = G_XOR %s, %s", READ], [ENTRY, "%u:_(i32) = G_CONSTANT i32 0", READ]),
}
# A name that starts with "later" has banks on both sides, as for a pass after the bank selection. None: the old side is the new side without banks.
# A name that starts with "early" has registers with a bank or a class, and no side has the property of the bank selection.
WRONG = {
    "early_copy": (SAME, [X, CROSS, "%r:vgpr(i32) = COPY %b(i32)"]), "early_copy_old": ([X, CROSS, "%r:vgpr(i32) = COPY %b(i32)"], SAME),
    "early_add": ([X, S, "%r:vgpr(i32) = G_ADD %s, %x"], [X, S, ADD, "%r:vgpr(i32) = COPY %b(i32)"]),
    "early_add_old": ([X, S, ADD, "%r:vgpr(i32) = COPY %b(i32)"], [X, S, "%r:vgpr(i32) = G_ADD %s, %x"]),
    "early_mask": (SAME, [X, *copies("vgpr", "sgpr"), *MASK]), "early_mask_old": ([X, *copies("vgpr", "sgpr"), *MASK], SAME),
    "early_no_bank": (SAME, ["%x:_(i32) = COPY $vgpr0", CROSS, "%r:_(i32) = COPY %b(i32)"]),
    "early_condition": ([X, S, T, "%c:_(i1) = G_ICMP intpred(eq), %x(i32), %s", "%r:_(i32) = G_SELECT %c(i1), %s, %t"],
                        [X, S, T, "%c:vcc(i1) = G_ICMP intpred(eq), %x(i32), %s", "%b:sgpr(i32) = G_SELECT %c(i1), %s, %t",
                         "%r:vgpr(i32) = COPY %b(i32)"]),
    "early_trunc": plain([X, "%b:sgpr(i16) = G_TRUNC %x(i32)", "%r:vgpr(i32) = G_ZEXT %b(i16)"]),
    "early_select": plain([X, S, T, "%c:vgpr(i1) = G_TRUNC %x(i32)", "%b:sgpr(i32) = G_SELECT %c(i1), %s, %t", "%r:vgpr(i32) = COPY %b(i32)"]),
    "early_merge": plain([X, S, "%b:sgpr(i64) = G_MERGE_VALUES %s(i32), %x(i32)", "%r:vgpr(i32) = G_TRUNC %b(i64)"]),
    "early_freeze": plain([X, "%b:sgpr(i32) = G_FREEZE %x", "%r:vgpr(i32) = COPY %b(i32)"]),
    "early_modf": plain([FLOAT, "%i:sgpr(f32), %j:vgpr(f32) = G_FMODF %f", "%r:vgpr(i32) = G_BITCAST %i(f32)"]),
    # The register between the two banks has no bank.
    "early_between": plain([X, "%b:_(i32) = COPY %x(i32)", "%c:sgpr(i32) = COPY %b(i32)", "%r:vgpr(i32) = COPY %c(i32)"]),
    "early_store_scalar": written("sgpr"),
    # Only the definition by a literal is known to be equal in all lanes, and not a register that depends on it.
    "early_literal_copy": plain([S, "%j:_(i32) = G_CONSTANT i32 255", "%k:_(i32) = COPY %j(i32)", "%b:sgpr(i32) = G_AND %s, %k", "%r:_(i32) = COPY %b(i32)"]),
    "early_literal_trunc": plain([S, "%j:_(i64) = G_CONSTANT i64 255", "%k:_(i32) = G_TRUNC %j(i64)", "%b:sgpr(i32) = G_AND %s, %k", "%r:_(i32) = COPY %b(i32)"]),
    "early_undefined": plain([S, "%z:sgpr(i32) = G_CONSTANT i32 0", "%k:_(i32) = G_IMPLICIT_DEF", "%b:sgpr(i32) = G_AND %k, %z", "%r:_(i32) = COPY %b(i32)"]),
    "early_class": (SAME, [X, CROSS.replace("sgpr", "sreg_32"), "%r:vgpr(i32) = COPY %b(i32)"]),
    "mask_copy": (SAME, [X, *copies("vgpr", "sgpr"), *MASK]),
    "mask_chain": (SAME, [X, *copies("sgpr", "vgpr", "sgpr", "vgpr"), *MASK]),
    "mask_unused": (SAME, [X, *copies("vgpr", "sgpr"), "%d:sgpr(i32) = COPY %a(i32)", *MASK]),
    "later_mask": (SAME, [X, *copies("vgpr", "sgpr"), *MASK]),
    "later_old": ([X, *copies("vgpr", "sgpr"), *MASK], SAME),
    "later_outside": ([X, Y, "%b:sgpr(i32) = COPY %y(i32)", "%k:vgpr(i32) = G_ADD %x, %x", "%r:vgpr(i32) = G_XOR %k, %b"],
                      [X, Y, "%b:sgpr(i32) = COPY %y(i32)", "%o:vgpr(i32) = G_CONSTANT i32 1", "%k:vgpr(i32) = G_SHL %x, %o(i32)",
                       "%r:vgpr(i32) = G_XOR %k, %b"]),
    "freeze": (SAME, [X, UNDEF.format("vgpr"), "%b:sgpr(i32) = G_FREEZE %a", *MASK]),
    # Each use of the high bits gets an extension of its own.
    "extension": (LOW, [*HALF, "%b:sgpr(i32) = G_ANYEXT %h(i16)", "%k:vgpr(i32) = G_CONSTANT i32 65535", "%m:vgpr(i32) = G_AND %b, %k",
                        "%n:vgpr(i32) = G_AND %b, %k", "%r:vgpr(i32) = G_OR %m, %n"]),
    "extension_unused": (SAME, [*HALF, "%b:sgpr(i32) = G_ANYEXT %h(i16)", "%r:vgpr(i32) = COPY %x(i32)"]),
    "copy_unused": (SAME, [X, "%b:sgpr(i32) = COPY %x(i32)", "%r:vgpr(i32) = COPY %x(i32)"]),
    "entry": (None, ["%b:sgpr(i32) = COPY $vgpr0", "%r:vgpr(i32) = G_ADD %b, %b"]),
    # These instructions become several instructions.
    "modf": (None, [FLOAT, "%i:sgpr(f32), %j:vgpr(f32) = G_FMODF %f", "%r:vgpr(i32) = G_BITCAST %i(f32)"]),
    "modf_unused": (None, [FLOAT, "%i:vgpr(f32), %j:sgpr(f32) = G_FMODF %f", "%r:vgpr(i32) = G_BITCAST %i(f32)"]),
    "reduce": (None, [PAIR, "%s:vgpr(f16) = G_FCONSTANT half 0.0", "%i:sgpr(f16) = G_VECREDUCE_SEQ_FADD %s(f16), %f", *TO_WORD]),
    "reduce_any_order": (None, [PAIR, "%i:sgpr(f16) = G_VECREDUCE_FMAX %f(<2 x f16>)", *TO_WORD]),
}
# Operations of the list, with an operand that can be different in each lane.
WRONG |= {f"{start}_{name}_lane": changed(lines) for start in ("early", "later") for name, lines in {
    "fpext": ["%x:vgpr(i32) = COPY $vgpr0", "%h:vgpr(i16) = G_TRUNC %x(i32)", "%f:vgpr(f16) = G_BITCAST %h(i16)", "%g:sgpr(f32) = G_FPEXT %f(f16)",
              "%b:sgpr(i32) = G_BITCAST %g(f32)"],
    **{name: ["%x:vgpr(i32) = COPY $vgpr0", f"%b:sgpr(i32) = G_{name.upper()} %x(i32)"] for name in ("ctlz", "cttz", "bswap")},
    **{name: [X, S, f"%b:sgpr(i32) = G_{name.upper()} %s, %x"] for name in ("mul", "umulh", *SATURATING)},
    **{name: [FLOAT, "%g:sgpr(f32) = COPY $sgpr1", "%h:sgpr(f32) = COPY $sgpr2", f"%i:sgpr(f32) = G_{name.upper()} {args}",
              "%b:sgpr(i32) = G_BITCAST %i(f32)"] for name, args in MODE.items()},
    "fcanonicalize": [FLOAT, "%g:sgpr(f32) = G_FCANONICALIZE %f", "%b:sgpr(i32) = G_BITCAST %g(f32)"],
    "fsqrt": [FLOAT, "%g:sgpr(f32) = G_FSQRT %f", "%b:sgpr(i32) = G_BITCAST %g(f32)"],
    "fcmp": [FLOAT, "%g:sgpr(f32) = COPY $sgpr1", "%b:sgpr(i32) = G_FCMP floatpred(olt), %f(f32), %g"]}.items()}
# An access with an SGPR result. The last row is a right load: its address is equal in all lanes. The model has no statement about it.
ACCESS = {"early_load_scalar": load("sgpr"), "early_update_scalar": update("sgpr"), "early_compare_scalar": compare("sgpr"), "early_split_scalar": split("sgpr"),
          "early_load_uniform": load("sgpr", UNIFORM)}
RIGHT |= {f"later_{name}": changed(lines) for name, lines in LISTED.items()}
UNLISTED = {f"{start}_{name}": changed(lines) for start in ("early", "later") for name, (_, lines) in OTHER.items()} | {
    "early_id": ([ID.format("x").replace("sgpr", "_"), "%r:_(i32) = COPY %b(i32)"], [ID.format("x"), "%r:_(i32) = COPY %b(i32)"]),
    "early_id_old": ([ID.format("x"), "%r:_(i32) = COPY %b(i32)"], [ID.format("x").replace("sgpr", "_"), "%r:_(i32) = COPY %b(i32)"]),
    "early_id_shift": ([ID.format("x"), "%r:_(i32) = G_ADD %b, %b"], [ID.format("x"), "%k:_(i32) = G_CONSTANT i32 1", "%r:_(i32) = G_SHL %b, %k(i32)"]),
    # Two definitions of one register. The model needs SSA.
    "early_twice": changed([S, "%k:_(i32) = G_CONSTANT i32 1", "%k:_(i32) = G_CONSTANT i32 2", "%b:sgpr(i32) = G_AND %s, %k"]),
    "early_id_store": plain([ID.format("x"), *POINTER, "G_STORE %b(i32), %p(p1) :: (store (i32), addrspace 1)"]),
}
REASONS = {f"{start}_{name}": reason for start in ("early", "later") for name, (reason, _) in OTHER.items()} | {
    # The steps of these two intrinsics read the entry register of a lane.
    "later_work_item_y": "lane-varying input to scalar bank", "later_work_item_z": "lane-varying input to scalar bank",
    "later_clock": "unsupported register banks for G_READCYCLECOUNTER", "later_rounding": "unsupported register banks for G_GET_ROUNDING",
    **dict.fromkeys(("early_id", "early_id_old", "early_id_shift", "early_id_store"), OTHER["work_item_x"][0]), "early_twice": "incomplete coverage"}
# The new side gives the value of one lane to all lanes. So the two sides are equal for the first active lane, and can be different for another lane.
CONDITION = "%c:vcc(i1) = G_ICMP intpred(eq), %x(i32), %y"
ONE_LANE = {
    "first_lane": (SAME, [X, "%b:sgpr(i32) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.readfirstlane), %x(i32)", "%r:vgpr(i32) = COPY %b(i32)"]),
    "any_lane": (SAME, [X, "%b:sgpr(i32) = G_AMDGPU_READANYLANE %x", "%r:vgpr(i32) = COPY %b(i32)"]),
    "condition": ([X, Y, CONDITION, "%r:vgpr(i32) = G_ZEXT %c(i1)"],
                  [X, Y, CONDITION, "%b:sgpr(i32) = G_AMDGPU_COPY_SCC_VCC %c(i1)", "%r:vgpr(i32) = COPY %b(i32)"]),
}
ONE_LANE = {f"{start}_{name}": pair for start in ("early", "later") for name, pair in ONE_LANE.items()}
REASONS |= {f"{start}_{name}": reason for start in ("early", "later") for name, reason in {
    "first_lane": "lane-local exit", "any_lane": "requires uniform VGPR word before wave read", "condition": "requires uniform VCC comparison"}.items()}


def selected(*selector):
    """llvm.amdgcn.readlane of a copy of %x. The last line of the selector writes %i, which is the number of the lane."""
    read = "%read:sgpr(i32) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.readlane), {}(i32), %i(i32)"
    return [X, *selector, read.format("%x")], [X, *selector, "%c:vgpr(i32) = COPY %x(i32)", read.format("%c")]


# The source of the read can be different in each lane. The number of the lane must be one value of the wave.
SELECTED = {
    "later_select": (selected("%i:sgpr(i32) = COPY $sgpr1"), None),
    "later_select_lane": (selected("%i:vgpr(i32) = COPY $vgpr1"), "missing uniform wave selector"),
    "later_select_moved": (selected(Y, "%i:sgpr(i32) = COPY %y(i32)"), LANE),
    "later_select_undef": (selected("%i:sgpr(i32) = G_IMPLICIT_DEF"), "missing uniform wave selector"),
}
REASONS |= {name: reason for name, (_, reason) in SELECTED.items()}
CASES = RIGHT | WRONG | ACCESS | UNLISTED | ONE_LANE | {name: pair for name, (pair, _) in SELECTED.items()}


def function(name, lines, banks):
    live = sorted(set(re.findall(r"COPY (\$\w+)", " ".join(lines))))
    result = ["$vgpr16 = COPY %r(i32)", "S_ENDPGM 0, implicit $vgpr16"] if any("%r:" in line for line in lines) else ["S_ENDPGM 0"]
    live += ["$vgpr31"] if "workitem" in " ".join(lines) else []
    if any(line.startswith("%read:") for line in lines):
        result = ["$sgpr0 = COPY %read(i32)", "SI_RETURN_TO_EPILOG implicit $sgpr0"]
    lines = [*(["liveins: " + ", ".join(live)] if live else []), *lines, *result]
    early = name.startswith("early")
    if not banks and not early:
        lines = [re.sub(r":[sv]gpr\(", ":_(", line) for line in lines]
    return (f"---\nname: {name}\nlegalized: true\nregBankSelected: {str(banks and not early).lower()}\n"
            "tracksRegLiveness: true\nbody: |\n  bb.0:\n" + "".join(f"    {line}\n" for line in lines) + "...\n")


def files(stem):
    """Write the two sides of the cases."""
    head = ('--- |\n  target triple = "amdgcn-amd-amdhsa"\n' + "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in CASES) +
            '  attributes #0 = { "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }\n...\n')
    paths = [Path(f"{stem}-{side}.mir") for side in (0, 1)]
    for side, path in enumerate(paths):
        path.write_text(head + "".join(function(name, case[side] or case[1], banks=side == 1 or name.startswith("later")) for name, case in CASES.items()))
    return paths


def check(rows):
    assert rows.keys() == CASES.keys(), rows.keys()
    for name, row in rows.items():
        if name in RIGHT:
            assert (row["status"], row["scope"], row["theorem"]) == ("PROVED", "Function", "programVerified"), (name, row)
        elif name in SELECTED and not REASONS[name]:
            assert (row["status"], row["scope"]) == ("PROVED", "Function"), (name, row)
        else:
            # The binding refuses early_class before the check of the bank rule.
            reason = "requires integer LLT and modeled bank" if name == "early_class" else MEMORY if name in ACCESS else LANE
            reason = REASONS.get(name, reason)
            assert (row["status"], row["reason"]) == ("UNSUPPORTED", reason), (name, row)


if __name__ == "__main__":
    if sys.argv[1] == "prove":
        result = subprocess.run([gm, "diff", *files(out), "--forward", "--strict-ci", "--output", out], capture_output=True, text=True)
        assert result.returncode == 6, (result.returncode, result.stdout, result.stderr)
        check(json.loads(result.stdout)["runs"][0]["functions"])
    else:
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", out]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1, result
