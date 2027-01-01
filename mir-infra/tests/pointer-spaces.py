"""Check pointers in address spaces other than 0. The widths come from the data layout that LLVM has for the target."""
import json
from pathlib import Path
import re
import subprocess
import sys

gm = ".lake/build/bin/gmir"
PAIR = "$vgpr2_vgpr3"
ROOT = Path(__file__).resolve().parents[2]


def check_lists():
    """The driver and the Lean model must name the same address spaces. Lean decides, and the driver only gives the reason."""
    lean = (ROOT / "GMIR/MemoryEffect.lean").read_text()
    supported = lean.split("def MemoryEffect.supported ")[1].split("\n\n")[0]
    model = re.search(r"\.space n => \[([\d, ]+)\]\.contains n", supported)[1]
    header = (ROOT / "mir-infra/gmir/Binding.h").read_text()
    driver = header.split("bool isMemorySpace(unsigned AS) {\n")[1].split("}")[0]
    assert re.fullmatch(r"\s*return AS == \d+( \|\|\s+AS == \d+)*;\s*", driver), driver
    assert re.findall(r"\d+", driver) == re.findall(r"\d+", model), (driver, model)
    # The spaces that a flat pointer can reach and that have their own bytes in the model.
    flat = re.search(r"a == 0 && \(([^()]+)\)", lean.split("theorem coherent_spaces ")[1])[1]
    refused = re.search(r"for \(unsigned AS : \{([^}]+)\}\)\s+if \(Spaces\.count\(0\)", (ROOT / "mir-infra/gmir/ScalarEffects.cpp").read_text())[1]
    assert re.findall(r"\d+", flat) == re.findall(r"\d+", refused), (flat, refused)


def add(name, base, ty, w, value):
    return [f"%{name}k:_(s{w}) = G_CONSTANT i{w} {value}", f"%{name}:_({ty}) = G_PTR_ADD %{base}, %{name}k(s{w})"]


def twice(first, second):
    return lambda ty, w: [*add("a", "x", ty, w, first), *add("r", "a", ty, w, second)]


def once(value):
    return lambda ty, w: add("r", "x", ty, w, value)


def copy(ty, w):
    return [f"%r:_({ty}) = COPY %x({ty})"]


def through_integer(ty, w):
    return [f"%i:_(s{w}) = G_PTRTOINT %x({ty})", f"%r:_({ty}) = G_INTTOPTR %i(s{w})"]


def cleared(ty, w):
    return [f"%i:_(s{w}) = G_PTRTOINT %x({ty})", f"%k:_(s{w}) = G_CONSTANT i{w} -8", f"%j:_(s{w}) = G_AND %i, %k",
            f"%r:_({ty}) = G_INTTOPTR %j(s{w})"]


def masked(ty, w):
    return [f"%k:_(s{w}) = G_CONSTANT i{w} -8", f"%r:_({ty}) = G_PTRMASK %x, %k(s{w})"]


def equal(moved):
    """The choice between %x and %y when both pointers, moved by the same offset, are equal. It is always %y."""
    def body(ty, w):
        lines = [f"%c:_(s1) = G_ICMP intpred(eq), %x({ty}), %y", f"%r:_({ty}) = G_SELECT %c(s1), %x, %y"]
        if moved:
            lines = [*add("a", "x", ty, w, 16), *add("b", "y", ty, w, 16),
                     f"%c:_(s1) = G_ICMP intpred(eq), %a({ty}), %b", f"%r:_({ty}) = G_SELECT %c(s1), %x, %y"]
        return lines
    return body


def equal_lanes(moved):
    """The same choice for each lane of <2 x p3>."""
    def body(ty, w):
        lines = [f"%u:_(<2 x {ty}>) = G_BUILD_VECTOR %x({ty}), %y", f"%v:_(<2 x {ty}>) = G_BUILD_VECTOR %y({ty}), %x"]
        left, right = "uv"
        if moved:
            lines += [f"%k:_(s{w}) = G_CONSTANT i{w} 16", f"%o:_(<2 x s{w}>) = G_BUILD_VECTOR %k(s{w}), %k",
                      f"%a:_(<2 x {ty}>) = G_PTR_ADD %u, %o(<2 x s{w}>)", f"%b:_(<2 x {ty}>) = G_PTR_ADD %v, %o(<2 x s{w}>)"]
            left, right = "ab"
        return [*lines, f"%c:_(<2 x s1>) = G_ICMP intpred(ne), %{left}(<2 x {ty}>), %{right}",
                f"%s:_(<2 x {ty}>) = G_SELECT %c(<2 x s1>), %u, %v", f"%r:_({ty}), %t:_({ty}) = G_UNMERGE_VALUES %s(<2 x {ty}>)"]
    return body


def second(ty, w):
    return [f"%r:_({ty}) = COPY %y({ty})"]


def store(address, value="s32", space=None):
    """A store at the end of the function. The address comes from the integer %i."""
    def body(ty, w):
        name = space or ty[1:]
        lines = [f"%i:_(s{w}) = COPY $vgpr0", "%v:_(s32) = G_CONSTANT i32 7"]
        if address == "offset":
            lines += [f"%n:_(p{name}) = G_CONSTANT i{w} 0", f"%a:_(p{name}) = G_PTR_ADD %n, %i(s{w})"]
        else:
            lines.append(f"%a:_(p{name}) = G_INTTOPTR %i(s{w})")
        if value != "s32":
            lines.append(f"%l:_({value}) = G_BUILD_VECTOR %v(s32), %v(s32)")
        return [*lines, f"G_STORE %{'v' if value == 's32' else 'l'}({value}), %a(p{name}) :: (store ({value}), align 4, addrspace {name})"]
    return body


# Name to address space, width, old body and new body.
GPU = {f"offsets_p{space}": (space, w, twice(4, 8), once(12))
       for space, w in ((0, 64), (1, 64), (2, 32), (3, 32), (4, 64), (5, 32), (6, 32))}
GPU.update({
    "integer_p2": (2, 32, copy, through_integer),
    "mask_p5": (5, 32, cleared, masked),
    "equal_p3": (3, 32, equal(True), equal(False)),
    "equal_p1": (1, 64, equal(False), second),
    "equal_lanes_p3": (3, 32, equal_lanes(True), equal_lanes(False)),
    # The same offsets are zero only in an address space with 32-bit pointers.
    "wrap_p3": (3, 32, copy, twice(-2147483648, -2147483648)),
    "store_p5": (5, 32, store("offset"), store("integer")),
    "store_lanes_p3": (3, 32, store("offset", "<2 x s32>"), store("integer", "<2 x s32>")),
})
GPU_WRONG = {
    "wrap_p1": (1, 64, copy, twice(-2147483648, -2147483648)),
    "offset_p3": (3, 32, twice(4, 8), once(8)),
    "equal_p3": (3, 32, equal(False), copy),
}
ARM = {
    "offsets_p270": (270, 32, twice(4, 8), once(12)),
    "offsets_p272": (272, 64, twice(4, 8), once(12)),
    "equal_p272": (272, 64, equal(True), equal(False)),
}


def other_space(line):
    """Two different address spaces in one operation."""
    return lambda ty, w: [line, *add("r", "z", "p5", 32, 4)]


def reloads(first, last):
    """Two loads with a store between them. The new side uses the first load, which is wrong if the store can change its bytes."""
    def make(again):
        def body(ty, w):
            at = lambda space: f", addrspace {space}" if space else ""
            lines = [f"%x:_(p{first}) = COPY $vgpr0", "%v:_(s32) = COPY $vgpr1", f"%y:_(p{last}) = COPY {PAIR if last < 3 else '$vgpr2'}",
                     f"%a:_(s32) = G_LOAD %x(p{first}) :: (load (s32){at(first)})",
                     f"G_STORE %v(s32), %y(p{last}) :: (store (s32){at(last)})"]
            if again:
                lines.append(f"%b:_(s32) = G_LOAD %x(p{first}) :: (load (s32){at(first)})")
            return [*lines, f"$vgpr0 = COPY %{'b' if again else 'a'}(s32)", "SI_RETURN implicit $vgpr0"]
        return body
    return first, 32, make(True), make(False)


# No global pointer can name private memory. So the store keeps the loaded bytes.
RELOADS = {"reload_p5_store_p1": reloads(5, 1), "reload_p3_store_p5": reloads(3, 5)}
RELOADS_WRONG = {"reload_p5_store_p5": reloads(5, 5)}


def entry(space, scalar, change=None, pointer=2):
    """A store through a pointer that one COPY reads from an SGPR or from a VGPR pair."""
    def body(ty, w):
        wide, file = space < 3, "sgpr" if scalar else "vgpr"
        source = f"${file}{pointer}_{file}{pointer + 1}" if wide else f"${file}{pointer}"
        at = f", addrspace {space}" if space else ""
        return [f"%x:_(p{space}) = COPY {source}", "%v:_(s32) = COPY $vgpr1",
                *([f"%k:_(s32) = G_CONSTANT i32 {change}", "%n:_(s32) = G_ADD %v, %k"] if change is not None else []),
                f"G_STORE %{'v' if change is None else 'n'}(s32), %x(p{space}) :: (store (s32){at})", "SI_RETURN"]
    return body


def scalar_load(change=None):
    """A load through a pointer in two SGPRs."""
    def body(ty, w):
        lines = ["%x:_(p1) = COPY $sgpr2_sgpr3", "%a:_(s32) = G_LOAD %x(p1) :: (load (s32), addrspace 1)"]
        if change is not None:
            lines += [f"%k:_(s32) = G_CONSTANT i32 {change}", "%b:_(s32) = G_OR %a, %k"]
        return [*lines, f"$vgpr0 = COPY %{'a' if change is None else 'b'}(s32)", "SI_RETURN implicit $vgpr0"]
    return body


# One side has an addition of zero, and the wrong side changes the value or the pointer register.
RELOADS |= {
    "reload_entry_p0": (0, 64, entry(0, False, 0), entry(0, False)),
    **{f"reload_scalar_p{space}": (space, 32 if space > 2 else 64, entry(space, True, 0), entry(space, True)) for space in (0, 1, 3, 5)},
    "reload_scalar_load": (1, 64, scalar_load(0), scalar_load()),
}
RELOADS_WRONG |= {
    "reload_entry_p0": (0, 64, entry(0, False), entry(0, False, 1)),
    "reload_scalar_p1": (1, 64, entry(1, True), entry(1, True, pointer=4)),
    "reload_scalar_p3": (3, 32, entry(3, True), entry(3, True, pointer=3)),
    "reload_scalar_load": (1, 64, scalar_load(), scalar_load(1)),
}


def only(space):
    """One side that uses only one address space."""
    def body(ty, w):
        x, at = (PAIR, "") if space == 0 else ("$vgpr0", f", addrspace {space}")
        return [f"%x:_(p{space}) = COPY {x}", "%v:_(s32) = COPY $vgpr1", f"G_STORE %v(s32), %x(p{space}) :: (store (s32){at})",
                "SI_RETURN"]
    return body


# A flat pointer can name private and local memory, also if the two accesses are on different sides.
MIXED = {"reload_p5_store_p0": reloads(5, 0), "reload_p3_store_p0": reloads(3, 0),
         "reload_sides_p5_p0": (5, 32, only(5), only(0)), "reload_sides_p3_p0": (3, 32, only(3), only(0)),
         "reload_sides_p0_p5": (5, 32, only(0), only(5))}


def extends(first, last, **wrong):
    """A load, a calculation and a last store. The new side puts the extension into the load."""
    def make(new):
        def body(ty, w):
            change = wrong if new else {}
            lines, at = [], lambda space: f", addrspace {space}" if space else ""
            for name, space, (low, high) in (("x", first, ("$vgpr0", "$vgpr1")), ("y", last, ("$vgpr2", "$vgpr3"))):
                if GLOBAL.get(space):
                    lines += [f"%{name}l:_(s32) = COPY {low}", f"%{name}h:_(s32) = COPY {high}",
                              f"%{name}:_(p{space}) = G_MERGE_VALUES %{name}l(s32), %{name}h(s32)"]
                else:
                    lines.append(f"%{name}:_(p{space}) = COPY {low}")
            memory = f"%x(p{first}) :: (load (s8){at(first)})"
            lines += [f"%s:_(s32) = {change.get('load', 'G_SEXTLOAD')} {memory}"] if new else [f"%b:_(s8) = G_LOAD {memory}", "%s:_(s32) = G_SEXT %b(s8)"]
            return [*lines, f"%d:_(s32) = {change.get('value', 'G_ADD')} %s, %s",
                    f"G_STORE %d(s32), %{change.get('address', 'y')}(p{last}) :: (store (s32){at(last)})", "SI_RETURN"]
        return body
    return first, 32, make(False), make(True)


# The address spaces with 64-bit pointers.
GLOBAL = {space: True for space in (0, 1, 4)}
EXTENDS = {f"extend_p{first}_p{last}": extends(first, last) for first, last in ((0, 0), (1, 1), (3, 3), (5, 5), (4, 1), (4, 0), (1, 0), (3, 1), (1, 5), (5, 3))}
EXTENDS_WRONG = {f"extend_{kind}_p{space}": extends(space, space, **change) for space in (0, 3, 5) for kind, change in
                 (("zero", {"load": "G_ZEXTLOAD"}), ("value", {"value": "G_MUL"}), ("address", {"address": "x"}))}
MIXED["extend_p5_p0"], MIXED["extend_p3_p0"] = extends(5, 0), extends(3, 0)
CONSTANT = {"extend_p4_p4": extends(4, 4), "extend_p1_p4": extends(1, 4)}


def marked(kind, pointer, operand):
    """An access whose memory operand names another address space than the type of its pointer."""
    def make(new):
        def body(ty, w):
            address = "G_IMPLICIT_DEF" if kind == "prefix" else "COPY $vgpr0" if pointer in (3, 5) else f"COPY {PAIR}"
            lines = ["%w:_(s32) = COPY $vgpr1", "%q:_(p1) = COPY " + PAIR, f"%p:_(p{pointer}) = {address}"]
            at = lambda access: f"%p(p{pointer}) :: ({access} (s32){f', addrspace {operand}' if operand else ''})"
            total = "%r:_(s32) = G_ADD " + ("%w, %v" if new else "%v, %w")
            if kind == "load":
                return [*lines, f"%v:_(s32) = G_LOAD {at('load')}", total, "$vgpr0 = COPY %r(s32)", "SI_RETURN implicit $vgpr0"]
            lines.insert(0, "%v:_(s32) = COPY $vgpr0")
            if kind == "store":
                return [*lines, total, f"G_STORE %r(s32), {at('store')}", "SI_RETURN"]
            # An equal volatile store at the start of both functions. Then LLVM's combine of a division and a remainder.
            divide = ["%d:_(s32), %r:_(s32) = G_UDIVREM %v, %w"] if new else ["%d:_(s32) = G_UDIV %v, %w", "%r:_(s32) = G_UREM %v, %w"]
            last = [f"G_STORE %{name}(s32), %q(p1) :: (store (s32), addrspace 1)" for name in "dr"]
            divide.insert(1, last[0])
            return [*lines, f"G_STORE %v(s32), {at('volatile store')}", *divide, last[1], "SI_RETURN"]
        return body
    return pointer, 32, make(False), make(True)


MARKED = {"reload_load_p5_p1": (*marked("load", 5, 1), "unsupported load"), "reload_load_p1_p4": (*marked("load", 1, 4), "unsupported load"),
          "reload_store_p5_p1": (*marked("store", 5, 1), "unsupported store"),
          "reload_prefix_p1_p0": (*marked("prefix", 1, 0), "the memory operand and the pointer name different address spaces"),
          "reload_prefix_p1_p3": (*marked("prefix", 1, 3), "the memory operand and the pointer name different address spaces")}
MARKED_RIGHT = {"reload_load_p5": marked("load", 5, 5), "reload_store_p5": marked("store", 5, 5), "reload_prefix_p1": marked("prefix", 1, 1)}


def compare_spaces(ty, w):
    """LLVM has no comparison between two address spaces."""
    return ["%q:_(p5) = COPY $vgpr1", f"%c:_(s1) = G_ICMP intpred(eq), %x({ty}), %q", f"%r:_({ty}) = G_SELECT %c(s1), %x, %y"]


def load(ty, w):
    return [*add("a", "x", ty, w, 4), "%r:_(s32) = G_LOAD %a(p2) :: (load (s32), addrspace 2)"]


# The upper half of each address in address space 6. The MIR parser reads it only from the key under `machineFunctionInfo`.
HIGH = -32768


def short(op="G_LOAD", size=32, align=None, pointer="x", offset=0):
    """A load through a pointer in address space 6."""
    def body(ty, w):
        lines = add("a", pointer, ty, w, offset) if offset else []
        at = f", align {align}" if align else ""
        return [*lines, f"%r:_(s32) = {op} %{'a' if offset else pointer}(p6) :: (load (s{size}){at}, addrspace 6)"]
    return body


def joined(op="G_LOAD", size=32, align=None, pointer="x", offset=0, late=0, high=HIGH):
    """The same load after the legalizer. `offset` is a sum with 32 bits, and `late` is a sum with 64 bits."""
    def body(ty, w):
        lines = add("a", pointer, ty, w, offset) if offset else []
        lines.append(f"%j:_(s32) = G_PTRTOINT %{'a' if offset else pointer}(p6)")
        lines += ["%l:_(s64) = G_ZEXT %j(s32)"] if high is None else [f"%h:_(s32) = G_CONSTANT i32 {high}", "%l:_(s64) = G_MERGE_VALUES %j(s32), %h(s32)"]
        at = f", align {align}" if align else ""
        return [*lines, "%q:_(p4) = G_INTTOPTR %l(s64)", *(add("p", "q", "p4", 64, late) if late else []),
                f"%r:_(s32) = {op} %{'p' if late else 'q'}(p4) :: (load (s{size}){at}, addrspace 6)"]
    return body


def cast(ty, w):
    return ["%p:_(p4) = G_ADDRSPACE_CAST %x(p6)", "%r:_(s32) = G_LOAD %p(p4) :: (load (s32), addrspace 6)"]


SHORT = {
    "load_p6": (6, 32, short(), joined()),
    "load_sext": (6, 32, short("G_SEXTLOAD", 8), joined("G_SEXTLOAD", 8)),
    "load_zext": (6, 32, short("G_ZEXTLOAD", 16), joined("G_ZEXTLOAD", 16)),
    # The last address of the access can be after the end of address space 6 only if the alignment is too small.
    "load_unaligned": (6, 32, short("G_SEXTLOAD", 16, 1), joined("G_SEXTLOAD", 16, 1)),
    "load_offset": (6, 32, short(offset=8), joined(offset=8)),
    "load_cast": (6, 32, short(), cast),
}
SHORT_ZERO = {"load_low": (6, 32, short(), joined(high=None)), "load_low_sext": (6, 32, short("G_SEXTLOAD", 8), joined("G_SEXTLOAD", 8, high=None))}
SHORT_WRONG = {
    "load_sext_to_zext": (6, 32, short("G_SEXTLOAD", 8), joined("G_ZEXTLOAD", 8)),
    "load_zext_to_sext": (6, 32, short("G_ZEXTLOAD", 16), joined("G_SEXTLOAD", 16)),
    "load_high_bits": (6, 32, short(), joined(high=None)),
    "load_other_high_bits": (6, 32, short(), joined(high=HIGH + 1)),
    "load_pointer": (6, 32, short(), joined(pointer="y")),
    # The sum in address space 6 has 32 bits, and the sum in address space 4 goes to the next high bits.
    "load_carry": (6, 32, short(offset=8), joined(late=8)),
}
# Only the access in address space 6 is undefined for the last address, and it is on the new side.
SHORT_END = {"load_end": (6, 32, joined("G_ZEXTLOAD", 16, 1), short("G_ZEXTLOAD", 16, 1))}


def banked(body, reg="$vgpr0", lines=(), **banks):
    """The body after bank selection. `banks` has each register that is not in a VGPR. The address %x is a COPY of `reg`."""
    def result(ty, w):
        text = "\n".join([*(lines or [f"%x:_(p6) = COPY {reg}"]), *body(ty, w)])
        for name, bank in banks.items():
            assert f"%{name}:_(" in text, name
            text = text.replace(f"%{name}:_(", f"%{name}:{bank}(")
        return text.replace(":_(", ":vgpr(").split("\n")
    return result


def kept(ty, w):
    """The address stays in address space 6. Only an unused constant is new."""
    return [*short()(ty, w), "%n:_(s32) = G_CONSTANT i32 0"]


MOVED = ["%v:_(p6) = COPY $vgpr0", "%x:_(p6) = COPY %v(p6)"]
SGPR = {"x": "sgpr", "j": "sgpr", "h": "sgpr", "l": "sgpr", "q": "sgpr"}
# A function with a name that ends in `_before` has banks, but not the property RegBankSelected.
BANKED = {
    "load_vgpr": (banked(short()), banked(joined())),
    "load_vgpr_offset": (banked(short(offset=8)), banked(joined(offset=8))),
    "load_vgpr_unaligned": (banked(short("G_SEXTLOAD", 16, 1)), banked(joined("G_SEXTLOAD", 16, 1))),
    "load_vgpr_kept": (banked(short()), banked(kept)),
    "load_vgpr_kept_before": (banked(short()), banked(kept)),
    # A uniform address and one load for each lane.
    "load_sgpr_kept": (banked(short(), "$sgpr0", x="sgpr"), banked(kept, "$sgpr0", x="sgpr")),
}
BANKED_WRONG = {
    "load_high_bits": (banked(short()), banked(joined(high=None))),
    "load_sgpr_sext_to_zext": (banked(short("G_SEXTLOAD", 8), "$sgpr0", x="sgpr"), banked(short("G_ZEXTLOAD", 8), "$sgpr0", x="sgpr")),
}
BANKED_OPEN = {
    "load_result": (banked(short(), "$sgpr0", x="sgpr", r="sgpr"), banked(joined(), "$sgpr0", **SGPR, r="sgpr"),
                    "SGPR result of a memory access"),
    # This pair is right, but the list of operations with an SGPR result does not have G_PTRTOINT.
    "load_sgpr": (banked(short(), "$sgpr0", x="sgpr"), banked(joined(), "$sgpr0", **SGPR),
                  "SGPR result of an operation that is not known to be uniform: G_PTRTOINT"),
    "load_moved": (banked(short()), banked(joined(), lines=MOVED, **SGPR), "lane-varying input to scalar bank"),
    "load_moved_before": (banked(short()), banked(joined(), lines=MOVED, **SGPR), "lane-varying input to scalar bank"),
    "load_moved_word": (banked(short()), banked(joined(), j="sgpr"), "lane-varying input to scalar bank"),
}


def number(load, *lines):
    """A load whose address in address space 6 comes from the number %d."""
    return lambda ty, w: ["%i:_(s32) = COPY $vgpr0", *lines, "%n:_(p6) = G_INTTOPTR %d(s32)", *load(ty, w)]


def both_numbers(*lines):
    return 6, 32, number(short(pointer="n"), *lines), number(joined(pointer="n"), *lines)


# The address needs a fact that the model of this load does not have. The two normal functions in the same file keep their verdicts.
SHORT_CONTEXT = {
    "load_workitem": both_numbers("%d:_(s32) = G_INTRINSIC intrinsic(@llvm.amdgcn.workitem.id.x)"),
    "load_lane": both_numbers("%d:_(s32) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.readfirstlane), %i(s32)"),
    "load_undefined": both_numbers("%u:_(s32) = G_IMPLICIT_DEF", "%d:_(s32) = G_FREEZE %u"),
}


OPEN = {
    "cast_p3_to_p5": (3, 32, other_space("%z:_(p5) = G_ADDRSPACE_CAST %x(p3)"), "unsupported pointer use"),
    "store_p3_to_p5": (3, 32, store("integer"), "unresolved effect"),
    "fat_p7": (7, 160, copy, "non-integral pointer in address space 7"),
    "resource_p8": (8, 128, copy, "non-integral pointer in address space 8"),
    "load_p2": (2, 32, load, "no memory model for address space 2"),
    "store_p6": (6, 32, store("integer"), "no memory model for address space 6"),
    "load_volatile_p6": (6, 32, lambda ty, w: [line.replace("(load", "(volatile load") for line in short()(ty, w)],
                         "no memory model for address space 6"),
    # The memory operand says address space 6, but the address does not come from such a pointer.
    "load_p4_as_p6": (6, 32, short(), "no memory model for address space 6"),
}


def banked_function(name, lines):
    text = "".join(f"    {line}\n" for line in ["liveins: $sgpr0, $vgpr0", *lines, "$vgpr0 = COPY %r(s32)", "S_ENDPGM 0, implicit $vgpr0"])
    selected = "" if name.endswith("_before") else "legalized: true\nregBankSelected: true\n"
    return f"---\nname: {name}\n{selected}body: |\n  bb.0:\n{text}...\n"


def function(name, space, w, body, gpu):
    ty = f"p{space}"
    if any(f":{bank}(" in line for bank in ("sgpr", "vgpr") for line in body(ty, w)):
        return banked_function(name, body(ty, w))
    out = "s32" if name.startswith("load") else "p5" if name.startswith("cast") else ty
    n = w // 32
    if name.startswith(("store", "reload", "extend")):
        inputs = {"store": "", "reload": ", $vgpr1, " + PAIR, "extend": ", $vgpr1, $vgpr2, $vgpr3"}
        live = "$vgpr0" + inputs[name.split("_")[0]]
        if name.startswith("reload_scalar"):
            live = "$vgpr1, $sgpr2_sgpr3" + ", $sgpr4_sgpr5" * (w == 64)
        lines = ["liveins: " + live, *body(ty, w)]
        return f"---\nname: {name}\nbody: |\n  bb.0:\n" + "".join(f"    {line}\n" for line in lines) + "...\n"
    if gpu:
        reg = lambda k: "$" + "_".join(f"vgpr{i}" for i in range(k * n, (k + 1) * n))
        first, end = reg(0), "S_ENDPGM 0, implicit "
        result = "$vgpr0" if out == "s32" else first
    else:
        reg = lambda k: f"${'w' if w == 32 else 'x'}{k}"
        result, end = reg(0), "RET_ReallyLR implicit "
    lines = [f"liveins: {reg(0)}, {reg(1)}", f"%x:_({ty}) = COPY {reg(0)}", f"%y:_({ty}) = COPY {reg(1)}", *body(ty, w),
             f"{result} = COPY %r({out})", end + result]
    return f"---\nname: {name}\nbody: |\n  bb.0:\n" + "".join(f"    {line}\n" for line in lines) + "...\n"


def diff(cases, out, code, gpu='"target-cpu"="gfx1100"', high=0):
    paths = []
    triple = "amdgcn-amd-amdhsa" if gpu else "aarch64"
    for side in (0, 1):
        text = f'--- |\n  target triple = "{triple}"\n'
        text += "".join(f"  define void @{n}(){' #0' if gpu else ''} {{ ret void }}\n" for n in cases)
        text += (f"  attributes #0 = {{ {gpu} }}\n" if gpu else "") + "...\n"
        text += "".join(function(name, space, w, bodies[side], gpu) for name, (space, w, *bodies) in cases.items())
        if high:
            text = text.replace("\nbody: |", f"\nmachineFunctionInfo:\n  highBitsOf32BitAddress: {high & 0xffffffff}\nbody: |")
        paths.append(Path(f"{out}-{side}.mir"))
        paths[-1].write_text(text)
    proc = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci", "--output", out], capture_output=True, text=True)
    assert proc.returncode == code, (proc.returncode, proc.stdout, proc.stderr)
    if code == 2:
        return proc.stderr
    run, = json.loads(proc.stdout)["runs"]
    assert set(run["functions"]) == set(cases)
    return run["functions"]


def check_right(rows):
    for name, row in rows.items():
        assert (row["status"], row["scope"], row["direction"]) == ("PROVED", "Function", "new_refines_old"), (name, row)


def check_wrong(rows):
    for name, row in rows.items():
        assert (row["status"], row["scope"], row["theorem"]) == ("REFUTED", "Function", "programVerified"), (name, row)
    for name in ("wrap_p1", "offset_p3"):
        _, ((old, new),) = rows[name]["witness"]
        assert None not in (old, new) and old != new, rows[name]["witness"]
    # The pointers are different, and the old side then selects %y.
    (x, y), ((old, new),) = rows["equal_p3"]["witness"]
    assert x != y and (old, new) == (y, x), rows["equal_p3"]["witness"]


names = [Path(f"spaces-{part}") for part in ("gpu", "wrong", "arm", "reload", "reload-wrong", "extend", "extend-wrong",
                                             "short", "short-zero", "short-wrong", "short-bank", "short-bank-wrong")]
WAVE32 = '"target-cpu"="gfx1250" "target-features"="+wavefrontsize32"'
if sys.argv[1] == "prove":
    check_lists()
    check_right(diff(GPU, names[0], 0))
    check_wrong(diff(GPU_WRONG, names[1], 4))
    check_right(diff(ARM, names[2], 0, gpu=None))
    check_right(diff(RELOADS, names[3], 0, WAVE32))
    check_right(diff(EXTENDS, names[5], 0, WAVE32))
    for name, row in [*diff(RELOADS_WRONG, names[4], 4, WAVE32).items(), *diff(EXTENDS_WRONG, names[6], 4, WAVE32).items()]:
        assert (row["status"], row["scope"], row["theorem"]) == ("REFUTED", "Function", "programVerified"), (name, row)
    check_right(diff(SHORT, names[7], 0, WAVE32, HIGH))
    check_right(diff(SHORT_ZERO, names[8], 0, WAVE32))
    for name, row in diff(SHORT_WRONG, names[9], 4, WAVE32, HIGH).items():
        assert (row["status"], row["scope"], row["theorem"]) == ("REFUTED", "Function", "programVerified"), (name, row)
    with_space = lambda rows: {name: (6, 32, *row[:2]) for name, row in rows.items()}
    check_right(diff(with_space(BANKED), names[10], 0, WAVE32, HIGH))
    for name, row in diff(with_space(BANKED_WRONG), names[11], 4, WAVE32, HIGH).items():
        assert (row["status"], row["scope"], row["theorem"]) == ("REFUTED", "Function", "programVerified"), (name, row)
    for name, row in diff(with_space(BANKED_OPEN), Path("spaces-short-bank-open"), 3, WAVE32, HIGH).items():
        assert (row["status"], row["reason"]) == ("UNSUPPORTED", BANKED_OPEN[name][-1]), (name, row)
    row = diff(SHORT_END, Path("spaces-short-end"), 5, WAVE32, HIGH)["load_end"]
    assert (row["status"], row["reason"]) == ("UNKNOWN", "kernel did not discharge the complete claim"), row
    normal = {"load_p6": SHORT["load_p6"], "load_high_bits": SHORT_WRONG["load_high_bits"]}
    rows = diff({**SHORT_CONTEXT, **normal}, Path("spaces-short-context"), 4, WAVE32, HIGH)
    assert (rows["load_p6"]["status"], rows["load_high_bits"]["status"]) == ("PROVED", "REFUTED"), rows
    for name in SHORT_CONTEXT:
        status, reason = rows[name]["status"], rows[name]["reason"]
        assert status == "UNSUPPORTED" and reason.endswith(" together with a load from address space 6"), (name, rows[name])
    for name, row in diff(MIXED, Path("spaces-mixed"), 3, WAVE32).items():
        space = MIXED[name][0]
        assert (row["status"], row["reason"]) == ("UNSUPPORTED", f"address spaces 0 and {space} can name the same memory"), (name, row)
    for name, row in diff(CONSTANT, Path("spaces-constant"), 3, WAVE32).items():
        assert (row["status"], row["reason"]) == ("UNSUPPORTED", "store to constant memory"), (name, row)
    check_right(diff(MARKED_RIGHT, Path("spaces-marked-right"), 0, WAVE32))
    for name, row in diff({name: case[:-1] for name, case in MARKED.items()}, Path("spaces-marked"), 3, WAVE32).items():
        assert (row["status"], row["reason"]) == ("UNSUPPORTED", MARKED[name][-1]), (name, row)
    assert "Type mismatch in generic instruction" in diff({"compare": (3, 32, compare_spaces, copy)}, Path("spaces-compare"), 2)
    changed = lambda body: lambda ty, w: [*body(ty, w), "%n:_(s32) = G_CONSTANT i32 0"]
    cases = {name: (space, w, body, changed(body)) for name, (space, w, body, _) in OPEN.items()}
    # The new side stores to the same number in a different memory.
    cases["store_p3_to_p5"] = (3, 32, store("integer"), store("integer", space=5))
    cases["store_p6"] = (6, 32, store("offset"), store("integer"))
    cases["load_p4_as_p6"] = (6, 32, short(), lambda ty, w: [
        "%i:_(s32) = COPY $vgpr0", "%l:_(s64) = G_ZEXT %i(s32)", "%p:_(p4) = G_INTTOPTR %l(s64)",
        "%r:_(s32) = G_LOAD %p(p4) :: (load (s32), addrspace 6)"])
    rows = diff(cases, Path("spaces-open"), 3)
    for name, row in rows.items():
        assert (row["status"], row["reason"]) == ("UNSUPPORTED", OPEN[name][-1]), (name, row)
else:
    for path in names:
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", path]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
