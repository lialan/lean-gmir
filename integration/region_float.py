"""Programs with floating-point operations: import, Lean text, echo, steps and execution (Phase 2.9). Trusted part.

`FPProgram` extends `region_choice.ChoiceProgram` with the sites of GMIR/FPProgram.lean. `w` is the width of the result:

    ("cast", a, b, w, dst, src)           G_FPEXT or G_FPTRUNC from format a to format b
    ("canon", f, w, dst, src)             G_FCANONICALIZE
    ("castIn", given, wide, mid, out, a, b, w, dst, src)    `cast` in a denormal mode that is not the default one
    ("canonIn", given, out, f, w, dst, src)             `canon` in such a mode
    ("arith", op, f, w, dst, a, b)        G_FADD, G_FSUB, G_FMUL or G_FDIV
    ("root", f, w, dst, src)              G_FSQRT
    ("wide", op, f, w, dst, a, b, c)      G_FMA, or a minimum or maximum operation, which has its second operand two times
    ("wideIn", given, out, op, f, w, dst, a, b, c)     an operation or input read with explicit denormal modes
    ("int", op, v, f, w, dst, src)        G_SITOFP or G_UITOFP from v bits to format f. It has one result
    ("flip", f, w, dst, src)              a zero operand of an instruction with `nsz`
    ("hole", op, flags, f, w, dst, src)     the result of an instruction with rewrite flags (float_flags.py)
    ("rewrite", flags, text, f, w, dst, x, y, z)    a rewrite without a rule of the result `x` with the operands `y` and `z`

G_FMAD has no site of its own. It is G_FMUL and then G_FADD (`fmad_steps` in GMIR/FPWideRules.lean), so `expanded` writes these two.
The sign operations, the constants and G_BITCAST are bit operations: they have the instructions of region_program.py.

Rules of this module:

* The low-level type of a register identifies the format (float_format.py). `f16` and `bf16` are different. `s16` and
  `i16` identify no format, so an FP operation on them has no meaning here (29A02).
* A constant is read as text, with integers. No value goes through a host float (A1).
* The types of a graph do not name a format, so the import writes the formats into the operation key, as in
  `G_FPEXT:f16:f32`. An operation without such a key has no site and thus no meaning.
* A conversion, G_FCANONICALIZE, an arithmetic operation, G_FSQRT and G_FCMP need a function whose snapshot shows
  the environment. A dynamic mode, `strictfp` or a missing IR function is a gap. The denormal modes of an operation
  of WITH_MODES become part of its key and program. G_FCMP has an input site for each distinct operand
  when the input mode can flush a subnormal to zero. G_IS_FPCLASS, G_FCOPYSIGN and the other bit operations need no environment (LangRef.md,
  `llvm.is.fpclass` and "Behavior of Floating-Point NaN values").
* An instruction that reads or changes the environment is a gap, also if nothing uses its result.
* float_flags.py expands value flags (`nnan`, `ninf`, `nsz`, `nneg`) and rewrite flags (`contract`, `reassoc`, `arcp`, `afn`).
  In non-default denormal modes it refuses `nsz` and rewrites of arithmetic, including G_FMA and G_FMAD.

Production path: `projected` rewrites the graph of one function. Generation and strict replay both
call it, in `region_replay.project`. The sign operations and G_FCONSTANT become integer
instructions, so a function without another FP operation gets a normal function verdict. The claim
about that `Program` is the claim of GMIR/FPProgram.lean (`fpProgram_det`). G_FCMP, G_IS_FPCLASS and
G_FCOPYSIGN are deterministic and have an expression of their own (float_ops.py), so they get a verdict too.
The same applies to the integer conversions of region_convert.py: `expanded` writes one with a bf16 side as
a sequence. An integer that is too wide for the sequence (`BFLOAT_INTEGER`) has a site with one result. An `i32` result of G_FCMP is the zero extension of the `i1` result, for AMDGPU f16 and f32 scalars and lanes.

The operations of `DECIDED` keep a choice, because LangRef permits a set of NaN results. In an environment where they
have a meaning they have the effect `nondeterministic-value`, and `region_program.programs` selects `FPProgram` for both
sides. The claim is `GMIR.FPProgram.Refines`: it holds for each `FPEnv`, because the model pin does not name the extra NaN
payloads and the canonical NaN of a target. A refutation is `GMIR.FPProgram.Refuted`: the claim is false for each `FPEnv` in
which a rewrite flag of one instruction alone permits nothing.

The old side can have choices for its flags. A composition can select one result of each choice first (`selection`), and its steps
are about the selected program. `GMIR.FPProgram.Refines.chosen` carries the theorem over to the old function.
A composition can have steps of the kind `float`. `RULES` gives their fields and their Lean text. The other steps have the
theorem of GMIR/Choice.lean, and `FPSim.base` carries it over. GMIR/FPArithRules.lean has the rules for two operands, and
GMIR/FPWideRules.lean those for the sites `wide`. GMIR/FPFlagRules.lean has the rules for the sites `flip`, `hole` and `rewrite`.

region_float_lanes.py divides vectors into lanes, and region_float_access.py writes the loads and stores, before this
module reads the graph. Each computed lane has its own site. Copies preserve that choice.

Semantic sources: see GMIR/FPSemantics.lean and docs/phase29/formats.md.
"""
from copy import copy
import re
from typing import NamedTuple

import families
import float_boundary
import float_flags
import float_ops
import float_arith
import float_wide
from families.floats import CONVERSIONS, MODES
from float_flags import FLIP, HOLE, OTHER, PICK, REWRITE
from family import atom_width
from float_arith import BINARY, arithmetic, square_root
from float_format import (BFLOAT, CHOICES, DOUBLE, FORMATS, HALF, SINGLE, Format, Gap, carried, cast_value, constant as constant_bits,
                          flushed, format_of, nan_result, rounded, value_at)
from float_wide import COUNT, EXTREMA, FUSED, MODED, READ, RELAXED, WIDE, is_wide
from mir import Invalid
# region_graph puts region_core on the path, so it comes before region_choice.
from region_graph import architecture, check_operands, effects as effects_of, flags_of, integer, opcode_table, read_functions
from region_graph import graph_of as integer_graph
import float_env
import region_choice
import region_convert
import region_float_lanes
import region_partial
import region_vector
from region_choice import REASON, UNDEF, ChoiceProgram, is_site, lean_site, pure_choice
from region_convert import FROM_INTEGER, lean as flag, signed
from region_core.canon import require
from region_core.storage import view
from region_program import Unsupported, echo_inst, echo_term, lean_list, lean_term, triples, width

# The operations that have a choice: a NaN result, the sign of a zero, or a result that a rewrite flag permits.
ARITHMETIC = (*float_wide.ROUNDING, *CONVERSIONS, *BINARY, "G_FSQRT", *FUSED, *EXTREMA, FLIP, HOLE, OTHER)
# The operations with a choice for which GMIR/FPArithRules.lean, GMIR/FPWideRules.lean and GMIR/FPFlagRules.lean have the rules of
# a composition.
DECIDED = ARITHMETIC
COMPARISONS = ("G_FCMP", "G_IS_FPCLASS")
# The operations whose key and site have the denormal modes of the function.
WITH_MODES = (*float_wide.INTEGRAL, *CONVERSIONS, *EXTREMA, *MODED, "G_FMAD", "G_FCMP")
# These operations read or write subnormal values, and GMIR has their meaning in the default denormal modes only.
DEFAULT_ONLY = (FLIP,)
OPERATIONS = (*ARITHMETIC, *COMPARISONS, "G_FCOPYSIGN", "G_FNEG", "G_FABS", "G_FCONSTANT", "G_BITCAST",
              *region_convert.KEYS)
# These operations move or resize bits. They have the same meaning for a register with an FP type.
TRANSPARENT = ("COPY", "G_MERGE_VALUES", "G_UNMERGE_VALUES", "G_TRUNC", "G_ZEXT", "G_ANYEXT", "G_IMPLICIT_DEF",
               "IMPLICIT_DEF", "G_FREEZE", "G_SELECT", "phi")
# If the production path cannot read a function, the effect of each of these operations names its own gap.
NAMED = (*DECIDED, *COMPARISONS, *region_convert.KEYS, "G_FCOPYSIGN", "G_FNEG", "G_FABS", "G_FCONSTANT", "G_SELECT")
# The operations of the production path that need the default environment. `with_flags` tests it for `nsz`.
NEEDS_DEFAULT = DEFAULT_ONLY
NO_EFFECTS = effects_of()
# The kinds of sites, with the number of operands.
OPERANDS = dict(cast=1, canon=1, castIn=1, canonIn=1, arith=2, root=1, wide=3, wideIn=3, flip=1, hole=1, rewrite=3, int=1)
MARKS = ("flip", "hole")
# The Lean text of a mode or of a format.
LEAN = {**MODES, **{name: f.lean for name, f in FORMATS.items()}}
TEST = "(by decide +kernel)"
TEXT = re.compile(r"[\w+./?,-]+", re.ASCII)      # The text of a site in a Lean string.


# Environment


def environment(text, name, default=False):
    """None if the snapshot shows the FP environment of the function, else the gap. See float_env.py.

    Without `default` each denormal mode is permitted, if the text states it. This is sufficient for the operations of
    region_convert.py: a rounded integer is never subnormal, and a subnormal operand gives the integer of a zero
    (`fromInteger_normal` and `toInt_small` in GMIR/FPInteger.lean).
    `default` is for the operations of DEFAULT_ONLY: a denormal mode that is not the default
    one is also a gap.
    """
    return float_env.gap(text, name, integer=not default)


# Import


def bits(ty):
    """The integer type with the bits of a scalar FP type. Other types do not change."""
    return f"i{FORMATS[ty].width}" if ty in FORMATS else ty


def erased(value):
    """Replace each FP type of a graph fragment. The opcode keys do not change."""
    if isinstance(value, dict):
        return {k: bits(v) if k == "type" else [bits(x) for x in v] if k == "defs" else
                v if k == "origin" else erased(v) for k, v in value.items()}
    return [erased(x) for x in value] if isinstance(value, list) else value


def plain_form(ins):
    """An instruction whose only gap is an FP type, and which this module can read. The reader marks one of `DECIDED` as a choice."""
    effects = ins["effects"] or {}
    allowed = {"unmodeled-type", "unmodeled-opcode", *([REASON] if ins["opKey"].split(" ")[0] in DECIDED else [])}
    return not any(v for k, v in effects.items() if k != "unknowns") and set(effects.get("unknowns", ())) <= allowed


def declared(graph):
    """Restore explicit scalar LLTs before erasing formats to bits.

    The reader records the definition types first. Unmerge has one type per
    result. A lane emitted by region_vector already has its type and can
    have a vector origin. Never infer a format from the width or a use.
    """
    formats = {}
    for ins in graph["instrs"]:
        printed = ins["origin"]["types"]
        defs = ins["defs"]
        for k, ty in enumerate(defs):
            if ty in FORMATS:
                formats[f"{ins['id']}#{k}"] = ty
            elif (len(defs) == 1 or ins["opKey"] == "G_UNMERGE_VALUES") and k < len(printed) and \
                    printed[k] in FORMATS and ty == bits(printed[k]):
                formats[f"{ins['id']}#{k}"] = printed[k]
    if not formats:
        return graph

    def read(r, copy):
        return dict(r, type=formats.get(r["def"], r["type"]) if "def" in r else copy or r["type"])
    instrs = []
    for ins in graph["instrs"]:
        own = formats.get(ins["id"] + "#0")
        # A copy from a physical register reads the bits as the type of its result.
        copy = own if ins["opKey"] == "COPY" else None
        defs = [formats.get(f"{ins['id']}#{k}", ty) for k, ty in enumerate(ins["defs"])]
        instrs.append(dict(ins, defs=defs, reads=[read(r, copy) for r in ins["reads"]],
                           writes=[dict(w, value=read(w["value"], None)) for w in ins["writes"]]))
    return dict(graph, instrs=instrs)


def with_flags(graph, read):
    """(graph with the declared formats and with the instructions of float_flags.py for each flag, gaps).

    `gaps` has the reason for each instruction with a flag without a stated meaning. It stays as it is, so the caller must not
    use the graph if there is one. `read` gives the denormal modes of the function, or it raises `Gap`.
    The formats come first: float_flags.py writes a class test or a choice with the type of the operand.
    """
    graph, gaps, made = declared(graph), {}, {}
    if not any(map(float_flags.flagged, graph["instrs"])):
        return graph, gaps
    flags = float_flags.Flags(graph, lambda ty=None: read().of(ty) != float_env.Mode()
                              if ty in ("f16", "f32", "f64") else read() != float_env.Modes())
    for ins in graph["instrs"]:
        made[ins["id"]] = [ins]
        try:
            # The original value of an operand of a later test stands before the instruction, which has the last place.
            made[ins["id"]] = flags.expand(ins) if float_flags.flagged(ins) else [*flags.shadow(ins), ins]
        except Gap as exc:
            gaps[ins["id"]] = str(exc)
    return dict(graph, instrs=[x for ins in graph["instrs"] for x in made[ins["id"]]], blocks=[
        dict(b, instrs=[x["id"] for i in b["instrs"] for x in made[i]]) for b in graph["blocks"]]), gaps


def wide_result(ins):
    """A scalar or scalarized G_FCMP with an `i32` result."""
    return ins["opKey"].split(" ")[0] == "G_FCMP" and ins["defs"] == ["i32"] and any(
        region_float_lanes.lane(t) in ("i32", "s32") for t in ins["origin"]["types"][:1])


def imported(graph, amdgpu=False):
    """The graph with integer types, and (operation, formats, constant) for each FP instruction.

    `graph` is a result of `with_flags`, so it has the declared formats. `amdgpu` permits an `i32` result of G_FCMP."""
    found, instrs, views, helpers = {}, [], {}, {}
    order = {ins["id"]: k for k, ins in enumerate(graph["instrs"])}
    for ins in graph["instrs"]:
        key, *extra = ins["opKey"].split(" ")
        reads, name = ins["reads"], ins["id"]
        types = [*ins["defs"], *(r["type"] for r in reads), *(w["value"]["type"] for w in ins["writes"])]
        for place, ty in [(r.get("loc"), r["type"]) for r in reads] + [
                (w["location"], w["value"]["type"]) for w in ins["writes"]]:
            if place:
                # The lanes of one register with one shape are different bits of it.
                register, form = view(place) or (place, None)
                views.setdefault(register, set()).add(form or bits(ty))
        new = erased(ins)
        if reason := float_env.limit(ins["opKey"]):
            # The instruction stays, and its effect names the limit. No program can have this effect.
            old = ins["effects"] or {}
            new.update(valueIdentity="unique", effects=dict(old, unknowns=[reason, *(
                u for u in old.get("unknowns", ()) if u not in ("unmodeled-type", "unmodeled-opcode"))]))
            found[name] = "limit", (), reason
        elif (target := families.target_operation(key)) and (target.fp_site or any(t in FORMATS for t in types)):
            # Keep the unresolved effect until the target application has been checked.
            if not target.accepts(ins["defs"], [r["type"] for r in reads]):
                raise Unsupported("fp-format-mismatch: " + key)
        elif key in OPERATIONS:
            # The order of the reasons is part of the report: an undef operand, the form, the flags, the types.
            # `UNDEF` has no vector type. An integer conversion names the undef operand there too.
            if any(UNDEF.fullmatch(x) or key in region_convert.KEYS and x.startswith("undef:") for x in extra):
                raise Unsupported("fp-undef-operand: " + key)
            vector = region_vector.untyped(ins["opKey"])
            if not vector and (not plain_form(ins) or len(ins["defs"]) != 1 or ins["writes"]):
                raise Unsupported("unmodeled-opcode")
            if ins["flags"]:
                raise Unsupported("fp-flags: " + key)
            if vector:
                # `region_vector.lower` gave this operation one result for each lane. Its vector types name the gap.
                whole, operands, out = vector
                if plain_form(ins) and len(out) == 1 and not ins["writes"]:
                    operation(key, whole.split(" ")[1:], out[0], operands, ins["origin"]["types"])
                raise Unsupported("unmodeled-opcode")
            wide = amdgpu and wide_result(ins)
            found[name] = operation(key, extra, "i1" if wide else ins["defs"][0], [r["type"] for r in reads], ins["origin"]["types"])
            new.update(opKey="fp", effects=None, valueIdentity="structural")
            if wide:
                # SIISelLowering.cpp: setBooleanContents(ZeroOrOneBooleanContent). AMDGPULegalizerInfo.cpp has an i32 result
                # for these formats.
                if found[name][1][0] not in (HALF, SINGLE):
                    raise Unsupported("fp-comparison-result: i32")
                test = dict(new, id=name + ".i1", defs=["i1"])
                found[test["id"]], helpers[name] = found.pop(name), [test]
                instrs.append(test)
                new.update(opKey="G_ZEXT", reads=[{"def": test["id"] + "#0", "type": "i1"}])
            elif key in COMPARISONS and found[name][1] == (BFLOAT,):
                helpers[name] = upper_half(new, order)
                instrs += helpers[name]
        elif any(t in FORMATS for t in types) or any(
                m[2] in FORMATS for m in map(UNDEF.fullmatch, extra) if m):
            if key not in TRANSPARENT or ins["flags"]:
                raise Unsupported(float_boundary.reason(ins["opKey"]))
            if key in ("G_MERGE_VALUES", "G_UNMERGE_VALUES"):
                parts = ins["defs"] if key == "G_UNMERGE_VALUES" else [r["type"] for r in reads]
                if len(set(parts)) != 1 or extra or ins["writes"]:
                    raise Unsupported("fp-format-change: " + key)
            if key == "COPY" and len(set(types)) != 1:
                raise Unsupported("fp-format-change: COPY")
            if key == "G_SELECT" and len(set(types) - {"i1"}) != 1:
                raise Unsupported("fp-format-change: G_SELECT")
            new["opKey"] = " ".join([key, *(f"undef:{m[1]}:{bits(m[2])}:{m[3]}" if (m := UNDEF.fullmatch(x)) else x
                                            for x in extra)])
            if not extra and key != "phi" and key not in families.CHOICES and plain_form(ins):
                if key != "COPY":
                    if key not in opcode_table()["operations"] or not all(
                            map(integer, [*new["defs"], *(r["type"] for r in new["reads"])])):
                        raise Unsupported("unmodeled-type")
                    check_operands(key, new["defs"], [r["type"] for r in new["reads"]])
                new.update(effects=None, valueIdentity="structural")
        instrs.append(new)
    # The reader reports an FP type of a physical copy, and two types of one location. The bits decide.
    unknowns = [u for u in graph["unknowns"] if not (
        u["kind"] == "unmodeled-type" and u["detail"] in FORMATS or
        u["kind"] == "register-view" and len(views.get(u["detail"], "??")) == 1)]
    whole = {k: v if k in ("instrs", "unknowns") else erased(v) for k, v in graph.items()}
    if helpers:
        whole["blocks"] = [dict(b, instrs=[x for i in b["instrs"] for x in (*(h["id"] for h in helpers.get(i, ())), i)])
                           for b in graph["blocks"]]
    return dict(whole, instrs=instrs, unknowns=unknowns), found


def upper_half(ins, order):
    """Replace each `bf16` operand of `ins` by the `f32` pattern with the same value. Return the new instructions.

    `class_bfloat` and `units_bfloat` in GMIR/FPCompare.lean state that the class and the value do not change.
    The new instructions have the order of the definitions, so exchanged operands do not exchange them.
    """
    made, seen = [], {}
    for r in sorted(ins["reads"], key=lambda r: order.get(r.get("def", "").split("#")[0], -1)):
        key = tuple(sorted(r.items()))
        if key not in seen:
            wide, high = (f"{ins['id']}.{len(seen)}.{x}" for x in ("zext", "shl"))
            common = dict(ins, flags=[], writes=[], effects=None, defs=["i32"])
            made.append(dict(common, id=wide, opKey="G_ZEXT", reads=[r]))
            made.append(dict(common, id=high, opKey="G_SHL", reads=[
                {"def": wide + "#0", "type": "i32"}, dict(imm="00000010", type="i32")]))
            seen[key] = {"def": high + "#0", "type": "i32"}
    ins["reads"] = [seen[tuple(sorted(r.items()))] for r in ins["reads"]]
    return made


def lowered(ins, op, formats, value):
    """The integer instruction with the meaning of a bit operation. `ins` has integer types.

    `neg_xor`, `abs_and` and `sign_masks` in GMIR/FPProgram.lean state the meaning. The operations of
    float_ops.py keep their own key.
    """
    ty, = ins["defs"]
    if op in COMPARISONS or op == "G_FCOPYSIGN":
        return dict(ins, opKey=op if value is None else f"{op}:{value}", effects=None, valueIdentity="structural")
    if op == "G_BITCAST":
        key, literals = "COPY", []
    elif op == "G_FCONSTANT":
        key, literals = "const", [value]
    elif op == "G_FNEG":
        key, literals = "G_XOR", [formats[0].signbit]
    else:
        key, literals = "G_AND", [formats[0].signbit - 1]
    more = [dict(imm=format(x, f"0{(width(ty) + 3) // 4}x"), type=ty) for x in literals]
    return dict(ins, opKey=key, reads=[*ins["reads"], *more], effects=None, valueIdentity="structural")


def has_float(ins):
    """The instruction is an operation of this module, or a value of it has an FP type."""
    types = [*ins["defs"], *(r["type"] for r in ins["reads"]), *(w["value"]["type"] for w in ins["writes"])]
    key = ins["opKey"].split(" ")[0]
    return float_flags.flagged(ins) or key in OPERATIONS or float_env.limit(ins["opKey"]) is not None or any(t in FORMATS for t in types)


def unknown_environment():
    return "fp-environment-unknown: no snapshot"


def no_modes():
    raise Gap(unknown_environment())


def modes_of(op, formats, read):
    """The denormal modes of an operation of WITH_MODES (`float_env.site_modes`). The default modes give ().

    `read` gives the modes of the function, or it raises `Gap`.
    """
    try:
        return float_env.site_modes(read(), *(f.name for f in formats), key=op)
    except Gap as exc:
        raise Unsupported(str(exc)) from exc


def site_key(op, formats, modes=(), licence=None):
    """The key of an operation with a site. The denormal modes are in it if one of them is not `ieee`. A hole has its licence, and a
    rewrite without a rule has its flags and its text."""
    return ":".join([op, *(f.name for f in formats), *modes, *([licence] if op in (HOLE, OTHER) else [])])


def wide_integer(op, formats, w):
    """Two roundings through binary32 are not one, so this conversion of a `w`-bit integer is one site."""
    return op in region_convert.FROM_INTEGER and BFLOAT in formats and w > region_convert.BFLOAT_INTEGER


def integer_key(op, formats, w):
    return f"{op}:i{w}:{formats[0].name}"


def written(graph, found, site, chosen, blocked=False):
    """The graph with the meaning of each operation. `site` writes an operation of ARITHMETIC.

    `blocked` says that the integer conversions have no meaning, so `site` writes them too.
    """
    instrs = []
    for ins in graph["instrs"]:
        op, formats, value = found.get(ins["id"], (None, (), None))
        if op in region_convert.KEYS and not blocked and not wide_integer(op, formats, value):
            ins = converted(ins, op, formats, value)
        elif op in ARITHMETIC or op in region_convert.KEYS:
            ins = site(ins, op, formats, value)
        elif op and op != "limit":
            ins = lowered(ins, op, formats, value)
        instrs.append(ins)
    graph = region_float_lanes.literals(dict(graph, instrs=instrs), found)
    return graph if blocked else expanded(graph, found, chosen)


def with_choice(ins, key):
    return dict(ins, opKey=key, valueIdentity="unique", effects=effects_of(unknowns=[REASON]))


def projected(doc, gap=unknown_environment, conversion_gap=unknown_environment, amdgpu=False, modes=no_modes):
    """The graph of the production path.

    An operation of `DECIDED` gets a key with its formats and the effect of a choice. The key of an operation of `WITH_MODES` also has its
    denormal modes: `modes()` gives the modes of the function (`float_env.read`), or it raises `Gap`.
    Another operation of ARITHMETIC keeps the effect `unmodeled-opcode`. Its key names the formats, because the
    types do not. An integer conversion names the reason `conversion_gap()` (`environment` without `default`). If there is
    none, `expanded` gives the instructions of a conversion with a bf16 side, or the conversion has a site (`wide_integer`).
    `gap()` is the result of `environment` with `default`. Only a function with an operation of NEEDS_DEFAULT needs it here.
    An instruction that reads or changes the environment has the effect of `float_env.limit`, so it is never
    removed and the report names it.
    A graph with an FP form that this module cannot read has no projection: see `refused`.
    The same sites apply to the scalar operations that region_vector emits.
    """
    if not any(map(has_float, declared(doc)["instrs"])):
        return doc
    source, gaps = with_flags(doc, modes)
    try:
        if gaps:
            raise Unsupported(next(iter(gaps.values())))
        whole, found = imported(source, amdgpu)
        kinds = {op for op, *_ in found.values()}
        if not kinds.isdisjoint(NEEDS_DEFAULT) and (reason := gap()):
            raise Unsupported(reason)
        chosen = {name: modes_of(op, formats, modes) for name, (op, formats, _) in found.items() if op in WITH_MODES}
    except (Unsupported, Invalid):
        return refused(doc, gaps, gap, conversion_gap, amdgpu, modes)
    blocked = not kinds.isdisjoint(region_convert.KEYS) and conversion_gap()
    effects = {i["id"]: i["effects"] or NO_EFFECTS for i in source["instrs"]}

    def site(ins, op, formats, value):
        key = site_key(op, formats, chosen.get(ins["id"], ()), value)
        if op in DECIDED:
            return with_choice(ins, key)
        if op in region_convert.KEYS and not blocked:
            return converted(ins, op, formats, value)
        reason = op in region_convert.KEYS and blocked or ("unmodeled-type" if op in CONVERSIONS else "unmodeled-opcode")
        return dict(ins, opKey=key, valueIdentity="unique",
                    effects=dict(effects[ins["id"]], unknowns=[reason]))
    return named_literals(written(whole, found, site, chosen, blocked))


def named_literals(graph):
    """In a function with memory, each literal operand of `lowered` or `upper_half` becomes a constant of its own.

    A proof about memory pairs registers (region_memory.py). So `G_FNEG x` and `G_XOR x, m` with a G_CONSTANT `m` need the
    same instructions there. The value is the same: the operand is the only reader of the new constant.
    """
    if not any(ins["effects"] and ins["effects"]["events"] for ins in graph["instrs"]):
        return graph
    made = {}
    for ins in graph["instrs"]:
        rows, reads = [], []
        for k, r in enumerate(ins["reads"]):
            if ins["opKey"] in ("G_XOR", "G_AND", "G_SHL") and "imm" in r:
                name = f"{ins['id']}!literal{k}"
                rows.append(dict(ins, id=name, opKey="const", flags=[], writes=[], effects=None, defs=[r["type"]], reads=[r],
                                 valueIdentity="structural"))
                r = {"def": name + "#0", "type": r["type"]}
            reads.append(r)
        made[ins["id"]] = [*rows, dict(ins, reads=reads)] if rows else [ins]
    return dict(graph, instrs=[x for ins in graph["instrs"] for x in made[ins["id"]]],
                blocks=[dict(b, instrs=[x["id"] for i in b["instrs"] for x in made[i]]) for b in graph["blocks"]])


def refused(doc, gaps, gap, conversion_gap, amdgpu=False, modes=no_modes):
    """The graph of a function that `projected` cannot read. Its operations stay, and each one of NAMED names its own gap.
    `gaps` has the reasons of `with_flags`. An instruction with another flag has the gap that it has without the flag.

    An integer conversion without a gap of its own has its meaning here too, as in `projected`: the environment that another
    operation needs is no gap of the conversion. This applies only if another gap stays, so the function has no verdict.
    The result is `doc` itself if no operation has a gap to name. An FP operation without a name is unmodeled in `doc`.
    """
    instrs, changed, meant = [], False, {}
    lanes = region_float_lanes.divided(doc)
    for ins, typed in zip(doc["instrs"], declared(doc)["instrs"], strict=True):
        (key, *extra), reason = ins["opKey"].split(" "), gaps.get(ins["id"])
        if any(map(UNDEF.fullmatch, extra)) or reason == f"fp-flags: form of {key}":
            reason = None       # An undef operand, or a form that is not the usual one, is the reason before the flags.
        if not reason and key in NAMED and (key != "G_SELECT" or ins["effects"] is None):
            if flag_only := float_flags.flagged(typed):
                typed, = float_flags.meaning(typed)
            try:
                _, found = imported(dict(instrs=[typed], blocks=[], unknowns=[]), amdgpu)
                if key in WITH_MODES:
                    modes_of(*found[ins["id"]][:2], modes)      # It raises the reason.
                reason = gap() if key in NEEDS_DEFAULT else conversion_gap() if key in region_convert.KEYS else None
                if key in region_convert.KEYS and not reason and not flag_only and not (lanes and wide_integer(*found[ins["id"]])):
                    meant.update(found)
            except (Unsupported, Invalid) as exc:
                reason = str(exc)
        if reason := reason or gaps.get(ins["id"]):
            old = ins["effects"] or NO_EFFECTS
            other = [u for u in old["unknowns"] if u not in ("unmodeled-opcode", "unmodeled-type", REASON, "unmodeled-flag")]
            ins, changed = dict(ins, valueIdentity="unique", effects=dict(old, unknowns=[reason, *other])), True
        instrs.append(ins)
    if meant and (doc["unknowns"] or any(
            set((ins["effects"] or NO_EFFECTS)["unknowns"]) - {REASON} for ins in instrs if ins["id"] not in meant)):
        instrs = [converted(ins, *meant[ins["id"]]) if ins["id"] in meant else ins for ins in instrs]
        graph = expanded(dict(doc, instrs=instrs), meant)
    else:
        graph = dict(doc, instrs=instrs) if changed else doc
    # Match the bit types of the other side's scalarized registers. Otherwise contract construction
    # reports a register type mismatch before it can report the rejected flag on each lane.
    return erased(graph) if lanes and gaps else graph


def converted(ins, op, formats, value):
    """An integer conversion with its meaning: one site (`wide_integer`), or one instruction that `expanded` can divide."""
    if wide_integer(op, formats, value):
        return with_choice(ins, integer_key(op, formats, value))
    return dict(ins, opKey=op, effects=None, valueIdentity="structural")


def through_single(op, formats, value):
    """An integer conversion with a bf16 side. `region_convert.bfloat_steps` gives its instructions."""
    return op in region_convert.KEYS and BFLOAT in formats and not wide_integer(op, formats, value)


def expanded(graph, found, chosen=None):
    """The graph with a sequence for each conversion with a bf16 side and for each G_FMAD. The production path and `program_of`
    use it."""
    def sequence(ins):
        op, formats, value = found.get(ins["id"], (None, (), None))
        if op == "G_FMAD":
            return separate(ins, formats, ins["opKey"].split(":")[2:])
        if op == "G_FCMP" and chosen and (modes := chosen.get(ins["id"])) and modes[0] != "ieee":
            return compared(ins, formats, modes[0])
        return region_convert.bfloat_steps(ins, op) if op and through_single(op, formats, value) else [ins]
    steps = {ins["id"]: sequence(ins) for ins in graph["instrs"]}
    return dict(graph, instrs=[x for ins in graph["instrs"] for x in steps[ins["id"]]],
                blocks=[dict(b, instrs=[x["id"] for i in b["instrs"] for x in steps[i]]) for b in graph["blocks"]])


PRODUCT = ".product"     # The name of the G_FMUL of a G_FMAD is the name of the G_FMAD and this text.


def compared(ins, formats, mode):
    """Read each register once before comparing in an input mode that flushes."""
    names, sites, operands = {}, [], []
    for r in ins["reads"]:
        name = region_choice.source(r)
        if name not in names:
            names[name] = f"{ins['id']}.{len(names)}.read"
            site = dict(ins, id=names[name], defs=[r["type"]], reads=[r])
            sites.append(with_choice(site, site_key(READ, formats, (mode, "ieee"))))
        operands.append({"def": names[name] + "#0", "type": r["type"]})
    return [*sites, dict(ins, reads=operands)]


def separate(ins, formats, modes):
    """G_FMAD as G_FMUL and then G_FADD (GenericOpcodes.td, `LegalizerHelper::lowerFMad`).

    The product has a register of its own, so another G_FMUL of the function keeps its own NaN. The two are one MIR
    instruction: see `ChoiceProgram.uses` for its undefined operands. The site of its rewrite flags reads the sum.
    """
    product = ins["id"] + PRODUCT
    return [dict(ins, id=product, opKey=site_key("G_FMUL", formats, modes), reads=ins["reads"][:2]),
            dict(ins, opKey=site_key("G_FADD", formats, modes), reads=[{"def": product + "#0", "type": ins["defs"][0]}, ins["reads"][2]])]


def operation(key, extra, out, types, printed=()):
    """(operation, formats, constant or width of the integer). It rejects each form without a stated meaning.

    `printed` has the types as the text gives them. There `s32` and `i32` are different.
    """
    try:
        return meaning(key, extra, out, types, printed)
    except Gap as exc:
        raise Unsupported(str(exc)) from exc


def meaning(key, extra, out, types, printed):
    """`operation`. A type without a format and a constant without a pattern raise `Gap`."""
    if key == "G_FCONSTANT":
        word, _, text = " ".join(extra).partition(" ")
        f = next((f for f in FORMATS.values() if f.keyword == word), None)
        if types or f is None or not text:
            raise Unsupported("fp-constant: " + " ".join(extra)[:40])
        # The register type names the format. The keyword of the immediate is no evidence: the verifier compares its size only.
        if format_of(out) != f:
            raise Unsupported("fp-format-mismatch: constant")
        return key, (f,), constant_bits(f, text)
    if key in COMPARISONS or key == "G_FCOPYSIGN" or key in BINARY or key in FUSED or key in EXTREMA:
        return numeric(key, extra, out, types)
    if key in (HOLE, OTHER) and len(extra) == 1 and len(types) == (1 if key == HOLE else 3):
        # float_flags.py writes the licence, or the flags and the text of an expression, as one word.
        if any(format_of(t) != format_of(out) for t in types):
            raise Unsupported("fp-format-mismatch: " + key)
        return key, (format_of(out),), extra[0]
    if extra or len(types) != 1:
        raise Unsupported("unmodeled-opcode")
    if key in region_convert.KEYS:
        whole, fp = region_convert.sides(key, out, types[0])
        f = format_of(fp)
        if not re.fullmatch("i[1-9][0-9]*", whole):
            raise Unsupported("unmodeled-type")
        w = int(whole[1:])
        if not region_convert.legal(key, *((f.width, w) if key in region_convert.FROM_INTEGER else (w, f.width))):
            raise Unsupported("operand-type")
        return key, (f,), w
    if key == "G_BITCAST":
        if not all(integer(bits(t)) for t in (out, types[0])) or bits(out) != bits(types[0]):
            raise Unsupported("unmodeled-type")
        # MachineVerifier.cpp: "bitcast must change the type".
        if out == types[0] and (len(printed) != 2 or printed[0] == printed[1]):
            raise Unsupported("fp-bitcast: the type does not change")
        return key, (), None
    # The operand is first: `<2 x s16>` has no format, and that is a stronger reason than its shape.
    a, b = format_of(types[0]), format_of(out)
    if key in ("G_FNEG", "G_FABS", "G_FCANONICALIZE", "G_FSQRT", FLIP, *float_wide.ROUNDING):
        if a != b:
            raise Unsupported("fp-format-mismatch: " + key)
        return key, (a,), None
    if not (a.width < b.width if key == "G_FPEXT" else a.width > b.width):
        raise Unsupported("operand-type")
    return key, (a, b), None


def numeric(key, extra, out, types):
    """`meaning` for a comparison, a class test, G_FCOPYSIGN and an operation of BINARY, FUSED or EXTREMA."""
    if len(types) != (1 if key == "G_IS_FPCLASS" else 3 if key in FUSED else 2):
        raise Unsupported("unmodeled-opcode")
    if key in FUSED or key in EXTREMA:
        if extra:
            raise Unsupported("unmodeled-opcode")
        f, *others = map(format_of, (out, *types))
        if any(g != f for g in others):
            raise Unsupported("fp-format-mismatch: " + key)
        return key, (f,), None
    first, last = format_of(types[0]), format_of(types[-1])
    if key == "G_FCOPYSIGN" or key in BINARY:
        if extra:
            raise Unsupported("unmodeled-opcode")
        # The verifier has no rule that the sign operand of G_FCOPYSIGN has the format of the result.
        if format_of(out) != first or key in BINARY and first != last:
            raise Unsupported("fp-format-mismatch: " + key)
        return key, (first, last) if key == "G_FCOPYSIGN" else (first,), None
    if first != last:
        raise Unsupported("fp-format-mismatch: " + key)
    # GenericOpcode.md: the value for true depends on the target. For i1 there is only one.
    if out != "i1":
        raise Unsupported("fp-comparison-result: " + out)
    m = re.fullmatch(r"floatpred\((\w+)\)" if key == "G_FCMP" else r"(\d+)", " ".join(extra))
    if not m or not float_ops.known(f"{key}:{m[1]}"):
        raise Unsupported("unmodeled-opcode")
    return key, (first,), m[1]


def site_form(key):
    """(operation, words after it) of the key of an operation with a site, or None."""
    op = next((op for op in (*ARITHMETIC, *float_wide.TARGET, READ, *region_convert.FROM_INTEGER) if key.startswith(op) and key[len(op):len(op) + 1] in ("", ":", " ")), None)
    # The expression is the entire final field of a rewrite. The decoder
    # still validates it against TEXT before granting any permission.
    return None if op is None else (op, key[len(op) + 1:].split(":", 2 if op == OTHER else -1))


def floating(graph):
    """The function has an operation with an FP site."""
    return any(pure_choice(ins) and site_form(ins["opKey"]) is not None for ins in graph["instrs"])


def conversion(ins):
    """The site of an operation without its registers, and the width of each operand. None for another instruction."""
    found = site_form(ins["opKey"]) if pure_choice(ins) else None
    if found is None:
        return None
    op, words = found
    if op in FROM_INTEGER:
        return integer_conversion(ins, op, words)
    licence = ()
    if op in (HOLE, OTHER):
        # The operation and its flags, or the flags and the text of an expression.
        words, licence = words[:1], tuple(words[1:])
        if len(licence) != 2 or not TEXT.fullmatch(licence[1]):
            raise Unsupported("unmodeled-opcode")
        flags = licence[op == HOLE].split(",")
        if not set(flags) <= set(REWRITE) or flags != sorted(set(flags), key=REWRITE.index):
            raise Unsupported("unmodeled-opcode")
    count = 2 if op in ("G_FPEXT", "G_FPTRUNC") else 1
    operands = 3 if op in FUSED or op in (OTHER, "G_AMDGPU_FMED3") else 2 if op in BINARY or op in EXTREMA else 1
    names, modes = words[:count], words[count:]
    if modes and (op not in WITH_MODES or len(modes) != 2 * count or not set(modes) <= MODES.keys() or set(modes) == {"ieee"}):
        raise Unsupported("unmodeled-opcode")
    # `expanded` replaces each G_FMAD, so one that is left has no site.
    if op == "G_FMAD" or (op == READ and not modes) or ins["flags"] or ins["writes"] or len(ins["defs"]) != 1 or not set(names) <= FORMATS.keys() \
            or (len(names), len(ins["reads"])) != (count, operands):
        raise Unsupported("unmodeled-opcode")
    a, b = FORMATS[names[0]], FORMATS[names[-1]]
    if modes and op not in ("G_FPEXT", "G_FPTRUNC") and a is BFLOAT:
        # `FPInst.direct`: this operation has an `f32` value, and float_env.site_modes refuses it.
        raise Unsupported("unmodeled-opcode")
    if any(width(r["type"]) != a.width for r in ins["reads"]) or width(ins["defs"][0]) != b.width or \
            op == "G_FPEXT" and a.width >= b.width or op == "G_FPTRUNC" and a.width <= b.width:
        raise Unsupported("operand-type")
    if op in float_wide.INTEGRAL:
        return ("wideIn", *(modes or ("ieee", "ieee")), float_wide.INTEGRAL[op], *names, b.width), a.width
    if modes and op not in CONVERSIONS:
        return ("wideIn", *modes, EXTREMA.get(op) or MODED[op], *names, b.width), a.width
    kind = (("arith", BINARY[op]) if op in BINARY else ("wide", WIDE[op]) if op in WIDE else ("root",) if op == "G_FSQRT" else
            ("flip",) if op == FLIP else ("hole", *licence) if op == HOLE else ("rewrite", *licence) if op == OTHER else
            (("canon" if op == "G_FCANONICALIZE" else "cast") + "In" * bool(modes),))
    return (*kind, *modes, *names, b.width), a.width


def integer_conversion(ins, op, words):
    """`conversion` for the site of a conversion from an integer."""
    if ins["flags"] or ins["writes"] or len(ins["defs"]) != 1 or len(ins["reads"]) != 1 or len(words) != 2 or words[1] not in FORMATS:
        raise Unsupported("unmodeled-opcode")
    operand, f = width(ins["reads"][0]["type"]), FORMATS[words[1]]
    if words[0] != f"i{operand}" or operand > 64 or width(ins["defs"][0]) != f.width:
        raise Unsupported("operand-type")
    return ("int", op, operand, f.name, f.width), operand


class FPProgram(ChoiceProgram):
    """One side as `GMIR.FPProgram`. The graph is a result of `projected` or of `with_sites`."""
    FLOATS = True

    def instructions(self, ins):
        """The sites of undefined operands (`ChoiceProgram.uses`), then the operation."""
        if ins["opKey"] == PICK and pure_choice(ins):
            # One of the results that a rewrite flag permits.
            if ins["reads"] or ins["writes"] or ins["flags"] or ins["defs"] != ["i1"]:
                raise Unsupported("unmodeled-opcode")
            return [("pick", 1, self.names[ins["id"] + "#0"])]
        found = conversion(ins)
        if found is None:
            return super().instructions(ins)
        head, operand = found
        sites, reads = self.uses(ins["id"], ins["reads"])
        dst, atoms = self.names[ins["id"] + "#0"], [self.atom(r) for r in reads]
        if any(a[0] != "in" or atom_width(a) != operand for a in atoms):
            raise Unsupported("unmodeled-opcode")
        registers = [a[1] for a in atoms]
        if is_wide(head):
            registers += [registers[-1]] * (3 - len(registers))
        return [*sites, (*head, dst, *registers)]

    def echo(self):
        """The value that `FPProgram.json` prints."""
        return dict(schema="LeanFPProgram/v1", blocks=[
            dict(insts=[echo_fp(i) for i in insts], term=echo_term(term)) for insts, term in self.blocks])

    def chosen(self, selection):
        """`FPProgram.choose`: this program with one result for some of its choices. None in the selection keeps an instruction."""
        require(type(selection) is list and len(selection) == len(self.blocks) and all(
            type(row) is list and len(row) == len(insts) and all(k is None or type(k) is int and 0 <= k < 2 for k in row)
            for row, (insts, _) in zip(selection, self.blocks)), "composition.selection")
        made = copy(self)
        made.blocks = [([choose(i, k) for i, k in zip(insts, row)], term) for row, (insts, term) in zip(selection, self.blocks)]
        require(all((k is None) == (i == j) for row, (insts, _), (then, _) in zip(selection, self.blocks, made.blocks)
                    for k, i, j in zip(row, insts, then)), "composition.selection names an instruction without a choice")
        return made

    def lean(self):
        blocks = [f"⟨{lean_list(map(lean_fp, insts))}, {lean_term(term)}⟩" for insts, term in self.blocks]
        return f"⟨{lean_list(blocks)}, by decide +kernel, by decide +kernel⟩"

    def refutation(self, new, entry, fuel, coins):
        # The bound needs no target coins. The general solver supplies one
        # entry per instruction and must use its own kernel check on replay.
        if not entry and fuel == 1 and coins == "[[]]" and (bound := square_bound(self, new)):
            index, proof = bound
            return (f"theorem top : old.RefutedOn new (EntryContract.Holds inputs) := FPSquare.refutedOn (entryRegs []) {coins} {index} legal "
                    f"(fun env ns => {proof})")
        return (f"theorem top : old.RefutedOn new (EntryContract.Holds inputs) := FPProgram.refutedOn_of_refutes (z := {lean_list(entry)}) "
                f"(fuel := {fuel}) (coins := {coins}) legal (by decide +kernel)")

    def at(self, env):
        """`FPProgram.at`: the program that region_choice.py can execute."""
        return Compiled([([compiled(i, env) for i in insts], term) for insts, term in self.blocks])


def square_bound(old, new):
    """Propagate the bound of FPSquare.moded through copies to a return.

    A pick is identified by its instruction position. The product and sum must
    use the same pick and modes. Lean reduces both programs at the observation.
    """
    if any(len(p.blocks) != 1 or p.blocks[0][1][0] != "ret" for p in (old, new)):
        return None
    outputs = []
    for program in (old, new):
        (body, term), = program.blocks
        regs = {}
        for position, inst in enumerate(body):
            match inst:
                case ("pick", width, dst):
                    # Count every site, but only an f32 word can feed the square.
                    value = ("pick", position) if width == 32 else None
                case (32, dst, ("lit", 32, bits)):
                    value = int(bits, 16)
                case (32, dst, ("in", src, 32)):
                    value = regs.get(src)
                case ("arith", op, "f32", 32, dst, a, b) | ("wideIn", _, _, op, "f32", 32, dst, a, b, _):
                    x, y = regs.get(a), regs.get(b)
                    if inst[0] == "wideIn":
                        if inst[-1] != b:
                            return None
                        rule = f"moded env {MODES[inst[1]]} {MODES[inst[2]]}"
                    else:
                        rule = "gradual env"
                    if op == "mul" and isinstance(x, tuple) and x[0] == "pick" and x == y:
                        value = ("square", x, rule, position)
                    elif op == "add" and isinstance(x, tuple) and x[:3] == ("square", y, rule):
                        value = ("bound", rule, y[1], x[3], position)
                    else:
                        return None
                case _:
                    return None
            regs[dst] = value
        outputs.append([regs.get(r) if w == 32 else None for w, r in term[2]])
    for index, (source, literal) in enumerate(zip(*outputs)):
        if (isinstance(source, tuple) and source[0] == "bound" and type(literal) is int
                and 0xbf800000 <= literal < 0xff800000):
            _, rule, pick, mul, add = source
            coins = ["(ns" + ".tail" * k + ".headD 0)" for k in (pick, mul, add)]
            operand = f"(BitVec.ofNat 32 {coins[0]}).toNat"
            arithmetic = coins[1:]
            if rule.startswith("moded"):
                arithmetic = [f"({coin} % 2 ^ (FPExtreme.coinsIn FPFormat.single))" for coin in arithmetic]
            return index, f"FPSquare.{rule} {operand} {' '.join(arithmetic)} {literal} (by decide +kernel)"
    return None


class Compiled(NamedTuple):
    blocks: list


def is_fp(inst):
    return type(inst[0]) is str and inst[0] in OPERANDS


def fields(inst):
    """(kind, names of the operation, the modes and the formats, registers). The width of the result is not in a field."""
    registers = OPERANDS[inst[0]] + 1
    return inst[0], inst[1:-registers - 1], inst[-registers:]


def shape(inst):
    """The operation, the formats and the width of a site, without its registers. Equal shapes have one Lean function."""
    return inst[:-OPERANDS[inst[0]] - 1]


def formats(inst):
    """The formats of the operands and of the result."""
    return [FORMATS[x] for x in fields(inst)[1] if x in FORMATS]


def is_conversion(inst):
    """The site is G_FPEXT, G_FPTRUNC or G_FCANONICALIZE. Only these have denormal modes."""
    return inst[0] in ("cast", "canon", "castIn", "canonIn")


def parts(inst):
    """The modes of a conversion, the format of its operand and the format of its result. The last one is None for
    G_FCANONICALIZE."""
    a, *b = formats(inst)
    return fields(inst)[1][:-1 - len(b)], a, b[0] if b else None


def choose(inst, k):
    """`FPInst.choose`: one result of a choice between rewrites, or the operand of an instruction that stands for a flag."""
    if k is not None and inst[:2] == ("pick", 1):
        return 1, inst[2], ("lit", 1, str(k))
    if k is not None and inst[0] in MARKS:
        return inst[-3], inst[-2], ("in", inst[-1], inst[-3])
    return inst


def covers(a, b):
    """`FPMark.covers`: the mark of the old side has each result of the one of the new side."""
    if a[0] != "hole" or b[0] != "hole" or a[1] != b[1] or a[3] != b[3]:
        return shape(a) == shape(b)
    return set(b[2].split(",")) <= set(a[2].split(","))


def lean_mark(inst):
    f = FORMATS[inst[-4]].lean
    if inst[0] == "flip":
        return f"(.flip {f})"
    return f'(.hole ⟨"{inst[1]}", {lean_flags(inst[2])}⟩ {f})'


def lean_flags(text):
    return lean_list("." + p for p in text.split(","))


def described(inst):
    """The text of a rewrite is a complete expression. Each other text only names an instruction, so it has no partner."""
    return "?" not in inst[2]


def lean_rewrite(inst):
    """The `GMIR.FPRewrite` of an instruction."""
    return f'⟨{lean_flags(inst[1])}, "{inst[2]}", {FORMATS[inst[3]].lean}⟩'


def echo_fp(inst):
    if inst[0] == "hole":
        return ["hole", inst[1], inst[2].split(","), inst[3], *inst[-2:]]
    if inst[0] == "rewrite":
        return ["rewrite", inst[1].split(","), *inst[2:4], *inst[-4:]]
    if is_fp(inst):
        kind, names, registers = fields(inst)
        return [kind, *(signed(x) if x in FROM_INTEGER else x for x in names), *registers]
    return list(inst) if is_site(inst) else echo_inst(inst)


def lean_name(name):
    if type(name) is int or name in FROM_INTEGER:
        return str(name) if type(name) is int else flag(signed(name))
    return LEAN.get(name) or "." + name


def moded(op):
    """An operation of `GMIR.FPModed`."""
    return f"(.arith .{op})" if op in BINARY.values() else "." + op


def lean_op(inst):
    """The operation of a site: a `GMIR.FPOp`, a `GMIR.FPArithOp` and a format, or a `GMIR.FPWide`."""
    kind, names, _ = fields(inst)
    require(kind in ("cast", "canon", "castIn", "canonIn", "root", "arith", "int", "wide", "wideIn"), "composition float step operation")
    if kind == "wideIn":
        given, out, op, f = names
        if op in float_wide.INTEGRAL.values():
            return f"(.integral {MODES[given]} {MODES[out]} {float_wide.integral_lean(op)} {FORMATS[f].lean})"
        if op in COUNT:
            return f"(.moded {MODES[given]} {MODES[out]} {moded(op)} {FORMATS[f].lean})"
        return f"(.extremeIn {MODES[given]} {MODES[out]} .{op} {FORMATS[f].lean})"
    if kind == "wide":
        return f"({'.fma' if names[0] == 'fma' else '.extreme .' + names[0]} {FORMATS[names[1]].lean})"
    text = " ".join(map(lean_name, names))
    return text if kind == "arith" else f"(.{kind} {text} : FPOp)"


def rule_of(name, inst):
    """The name of a rule that exists for one, two and three operands."""
    return name + ("₂" if inst[0] == "arith" else "₃" if is_wide(inst) else "")


def lean_fp(inst):
    if not is_fp(inst):
        return f".base ({lean_site(inst)})"
    if inst[0] in MARKS:
        return f".mark {lean_mark(inst)} {inst[-2]} {inst[-1]}"
    if inst[0] == "rewrite":
        return f".rewrite {lean_rewrite(inst)} {' '.join(map(str, inst[-4:]))}"
    kind, names, registers = fields(inst)
    head = lean_op(inst) if is_wide(inst) else " ".join(map(lean_name, names))
    return " ".join([f".{'wide' if is_wide(inst) else kind}", head, *map(str, registers)])


# Steps of a composition


def number(step, key):
    require(type(step.get(key)) is int and step[key] >= 0, "composition float step " + key)
    return step[key]


def trip(inst):
    """The theorem that each value of the narrow format survives the conversion to the wide format and back.

    `inst` is one of the two conversions. In another denormal mode, GMIR/FPModeTrip.lean has the rules. The result is the end
    of the name of the rule and its first arguments.
    """
    require(inst[0] in ("cast", "castIn"), "composition float step operation")
    modes, a, b = parts(inst)
    names = {frozenset(("f16", "f32")): "Trip.half", frozenset(("bf16", "f32")): "Trip.bfloat",
             frozenset(("f16", "f64")): "FPConvert.Trip.halfDouble", frozenset(("bf16", "f64")): "FPConvert.Trip.bfloatDouble",
             frozenset(("f32", "f64")): "FPConvert.Trip.singleDouble"}
    require(frozenset((a.name, b.name)) in names, "composition float step formats")
    found = names[frozenset((a.name, b.name))]
    if not modes:
        return "", found
    if a.width < b.width:
        # A flushed operand loses its value.
        require(modes[:2] == ("ieee", "ieee"), "composition float step mode")
        return "In", found
    # The input mode of the wide format must keep the extended value. `Keeps.half` is for f16 in f32. From f64 to bf16 the second
    # mode is the input mode of f32, and Lean checks that both are `ieee` there. The output modes are permissions.
    require(modes[0] == modes[1] and (modes[0] == "ieee" or (a.name, b.name) == ("f32", "f16")), "composition float step mode")
    return "In", f"{found} {'(Keeps.ieee _ _)' if modes[0] == 'ieee' else '(Keeps.half _)'} {TEST}"


def extend(step, inst, facts):
    (_, a, b), (dst, src), (rule, given) = parts(inst), inst[-2:], trip(inst)
    require(a.width < b.width, "composition float step formats")
    return f".extend{rule} {given} {TEST}", f".via {a.lean} {b.lean} {src} {dst} :: {kept(inst, facts)}"


def truncate(step, inst, facts):
    x, y, (rule, given) = number(step, "operand"), number(step, "mate"), trip(inst)
    return f".truncate{rule} (x := {x}) (y := {y}) {given} {TEST} {TEST} {TEST}", kept(inst, facts)


def recanon(step, inst, facts):
    require(inst[0] in ("canon", "canonIn"), "composition canonicalization")
    x, y = number(step, "operand"), number(step, "mate")
    return f".recanon (x := {x}) (y := {y}) {lean_op(inst)} {TEST} {TEST} {TEST} {TEST}", kept(inst, facts)


def twin(step, inst, facts):
    e, y = number(step, "first"), number(step, "mate")
    return f"{rule_of('.twin', inst)} (e := {e}) (y := {y}) {lean_op(inst)} {TEST} {TEST} {TEST}", kept(inst, facts)


def constant_mark(step, inst, facts):
    """`nsz` of a constant zero gives the zero that the proof needs."""
    require(inst[0] == "flip", "composition float step operation")
    n, k, c = (number(step, x) for x in ("value", "choice", "result"))
    mates = step["mates"]
    require(type(mates) is list and all(type(y) is int and y >= 0 for y in mates), "composition float step mates")
    return (f".constantMark (n := {n}) (k := {k}) (c := {c}) (ys := {lean_list(map(str, mates))}) {FORMATS[inst[-4]].lean} "
            f"{TEST} {TEST} {TEST} {TEST}"), kept(inst, facts)


def constant(step, inst, facts):
    require(OPERANDS[inst[0]] == 1 and inst[0] not in MARKS, "composition float step operation")
    n, k, c = (number(step, x) for x in ("value", "choice", "result"))
    mates = step["mates"]
    require(type(mates) is list and all(type(y) is int and y >= 0 for y in mates), "composition float step mates")
    return (f".constant (n := {n}) (k := {k}) (c := {c}) (ys := {lean_list(map(str, mates))}) {lean_op(inst)} "
            f"{TEST} {TEST} {TEST} {TEST}"), kept(inst, facts)


def fold(step, inst, facts):
    require(inst[0] == "arith", "composition float step operation")
    return folded(step, inst, facts, dict(x="left", y="right"))


def fold_wide(step, inst, facts):
    require(is_wide(inst), "composition float step operation")
    return folded(step, inst, facts, dict(x="left", y="right", z="third"))


def folded(step, inst, facts, operands):
    given = "".join(f" ({name} := {number(step, key)})" for name, key in operands.items())
    k, c = number(step, "choice"), number(step, "result")
    mates = step["mates"]
    require(type(mates) is list and all(type(y) is int and y >= 0 for y in mates), "composition float step mates")
    tests = " ".join([TEST] * (3 + len(operands)))
    result = "r" if is_wide(inst) else "c"
    return (f"{rule_of('.constant', inst)}{given} (k := {k}) ({result} := {c}) (ys := {lean_list(map(str, mates))}) {lean_op(inst)} "
            f"{tests}"), kept(inst, facts)


def neutral(name):
    def rule(step, inst, facts):
        require(inst[0] == "arith", "composition float step operation")
        c, y = number(step, "value"), number(step, "mate")
        return f".{name} (y := {y}) (c := {c}) .{inst[1]} {TEST} {TEST} {TEST} {TEST} {TEST}", kept(inst, facts)
    return rule


def same(step, inst, facts):
    """The minimum or the maximum of one register and itself."""
    require(inst[0] == "wide" and inst[1] != "fma" and inst[-3] == inst[-2] == inst[-1], "composition float step operation")
    return (f".same₃ (y := {number(step, 'mate')}) .{inst[1]} (f := {FORMATS[inst[2]].lean}) {TEST} {TEST} {TEST} {TEST}",
            kept(inst, facts))


def fused_keep(left):
    """G_FMA with the constants 1 and -0. With `left` the constant 1 is the first operand."""
    def rule(step, inst, facts):
        require(inst[:2] == ("wide", "fma"), "composition float step operation")
        x, k, z = (inst[-2], inst[-3], inst[-1]) if left else inst[-3:]
        return (f".keep₃ (x := {x}) (k := {k}) (z := {z}) (y := {number(step, 'mate')}) {flag(left)} (f := {FORMATS[inst[2]].lean}) "
                f"{TEST} {TEST} {TEST} {TEST} {TEST}"), kept(inst, facts)
    return rule


def mark(olds, news, facts):
    """An instruction of a flag on both sides. The new one can have fewer rewrite flags."""
    (a,), (b,) = olds, news
    require(a[0] in MARKS and b[0] in MARKS and covers(a, b), "composition float step operation")
    return f".mark {lean_mark(a)} {lean_mark(b)} {TEST} {TEST} {TEST}", kept(a, facts)


def rewrite(olds, news, facts):
    """A rewrite without a rule on both sides. Lean compares the texts, and it needs a relation for the result and for each operand."""
    (a,), (b,) = olds, news
    require(a[0] == "rewrite" and described(a) and shape(a) == shape(b), "composition float step operation")
    return f".rewrite {lean_rewrite(a)} {TEST} {TEST} {TEST} {TEST}", kept(a, facts)


def relax(olds, news, facts):
    """G_FMINNUM on the old side and G_FMINIMUMNUM on the new side, or the same for the maximum."""
    (a,), (b,) = olds, news
    require(relaxes(a, b), "composition float step operation")
    (op, f, modes), (other, *_) = float_wide.parts(a), float_wide.parts(b)
    rule = " ".join([".relaxIn₃", *(MODES[m] for m in modes)] if modes else [".relax₃"])
    return f"{rule} .{op} .{other} (f := {f.lean}) {TEST} {TEST} {TEST} {TEST} {TEST}", kept(a, facts)


def relaxes(a, b):
    """The operation of the new side has a subset of the results of the one of the old side (`relax_results`)."""
    if not (is_wide(a) and is_wide(b)):
        return False
    (op, *form), (other, *same) = float_wide.parts(a), float_wide.parts(b)
    return RELAXED.get(op) == other and form == same


def arm(step, inst, facts):
    """A G_SELECT of the old side with a known condition."""
    c, a, b = select_registers(inst)
    k = number(step, "value")
    return f".arm {inst[0]} (c := {c}) (a := {a}) (b := {b}) (k := {k}) {selected(step)} {TEST} {TEST} {TEST}", kept(inst, facts)


def arms(step, inst, facts):
    """A G_SELECT of the old side between one register and itself. The result is the value or poison."""
    c, a, b = select_registers(inst)
    require(a == b, "composition float step operation")
    return f".arms {inst[0]} (c := {c}) (a := {a}) {selected(step)} {TEST} {TEST}", kept(inst, facts)


def select_registers(inst):
    require(type(inst[0]) is int and inst[2][:2] == ("op", "G_SELECT") and all(x[0] == "in" for x in inst[2][3]),
            "composition float step operation")
    return [x[1] for x in inst[2][3]]


def selected(step):
    mates = step["mates"]
    require(type(mates) is list and all(type(y) is int and y >= 0 for y in mates), "composition float step mates")
    return f"(ys := {lean_list(map(str, mates))})"


def new_fold(step, inst, facts):
    """An operation of the new side on constants. Its result is one number, so each execution has it."""
    values, count = step["values"], OPERANDS.get(inst[0])
    require(inst[0] not in (*MARKS, "rewrite"), "composition float step operation")
    require(type(values) is list and len(values) == count and all(type(v) is int and v >= 0 for v in values),
            "composition float step values")
    if count == 1:
        return (f".newConstant (n := {values[0]}) (c := {number(step, 'result')}) {lean_op(inst)} "
                f"{TEST} {TEST} {TEST}"), facts
    given = " ".join(f"({name} := {v})" for name, v in zip("xyz", values))
    tests = " ".join([TEST] * (2 * count))      # The result, each constant and the relation, and the format of a site `wide`.
    return f"{rule_of('.newConstant', inst)} {given} (r := {number(step, 'result')}) {lean_op(inst)} {tests}", facts


def old(step, inst, facts):
    # The selection makes a copy of a mark that the new side does not have.
    require(inst[0] not in MARKS, "composition float step operation")
    if inst[0] == "rewrite":
        return f".oldRewrite {lean_rewrite(inst)} {TEST}", kept(inst, facts)
    return f"{rule_of('.old', inst)} {lean_op(inst)} {TEST}", kept(inst, facts)


def new(step, inst, facts):
    if inst[0] in MARKS:
        return f".newMark {lean_mark(inst)} {TEST}", facts
    if inst[0] == "rewrite":
        return f".newRewrite {lean_rewrite(inst)} {TEST}", facts
    return f"{rule_of('.new', inst)} {lean_op(inst)} {TEST}", facts


# The rules for one site without a partner: the fields and the Lean proof with the facts after the step. `new` and `newFold` are
# for a site of the new side, and the others are for a site of the old side.
RULES = {
    # The new side has nothing that depends on this result, or the old side has nothing like it.
    "old": ((), old),
    "new": ((), new),
    # The new side has an operation on the constants `values`, and `result` is its only result.
    "newFold": (("values", "result"), new_fold),
    # The first conversion of a pair that gives its operand back. The step `truncate` needs its fact.
    "extend": ((), extend),
    # The second one. `operand` is the operand of the first one, and `mate` has its value on the new side.
    "truncate": (("operand", "mate"), truncate),
    # The same operation on the same operand as the site of `first`. The new side reads `mate` for both.
    "twin": (("first", "mate"), twin),
    "recanon": (("operand", "mate"), recanon),
    # A conversion of the constant `value`. `result` is a permitted result, and each of `mates` has it.
    "constant": (("value", "choice", "result", "mates"), constant),
    "constantMark": (("value", "choice", "result", "mates"), constant_mark),
    # An operation of the constants `left` and `right`.
    "fold": (("left", "right", "choice", "result", "mates"), fold),
    # An operation of a site `wide` on three constants. A minimum or maximum operation has the second one two times.
    "foldWide": (("left", "right", "third", "choice", "result", "mates"), fold_wide),
    # The minimum or maximum of a register and itself, and G_FMA with 1 and -0. `mate` has the value of the register.
    "sameOperands": (("mate",), same),
    "fusedKeep": (("mate",), fused_keep(False)),
    "fusedKeepLeft": (("mate",), fused_keep(True)),
    # A G_SELECT of the old side. `value` is its condition, or its two values are one register. Each of `mates` has its result.
    "arm": (("value", "mates"), arm),
    "arms": (("mates",), arms),
    # An operation of a register and the neutral constant `value` gives the register back. `mate` has its value on the new
    # side. In `keepLeft` the constant is the first operand.
    "keep": (("value", "mate"), neutral("keep")),
    "keepLeft": (("value", "mate"), neutral("keepLeft")),
}
# These rules read a fact of an earlier step.
READERS = ("truncate", "twin", "recanon")
FIELDS = {"kind", "rule", "old", "new", "to"}


def kept(inst, facts):
    return f"keepFacts [{lean_fp(inst)}] {facts}"


def fp_step(step, olds, news, facts):
    """The proof of a step with an FP site, and the facts after it."""
    kind, sizes = step["kind"], (len(olds), len(news))
    if kind == "float" and step.get("rule") == "selectFold":
        require(step.keys() == FIELDS | {"condition", "outs"} and olds and news and
                any(map(is_fp, olds)) and step["outs"], "composition FP select fold")
        c = number(step, "condition")
        outs = triples(step["outs"], 3, "composition FP select outputs")
        return f".selectFold {c} {c} {outs} {TEST} {TEST}", f"keepFacts {lean_list(map(lean_fp, olds))} {facts}"
    if kind == "float" and step.get("rule") in ("relax", "mark", "rewrite"):
        require(sizes == (1, 1) and step.keys() == FIELDS, "composition float step fields")
        return dict(relax=relax, mark=mark, rewrite=rewrite)[step["rule"]](olds, news, facts)
    if kind == "float":
        require(type(step.get("rule")) is str and step["rule"] in RULES and
                sizes == ((0, 1) if step["rule"] in ("new", "newFold") else (1, 0)), "composition float step")
        fields, rule = RULES[step["rule"]]
        require(step.keys() == FIELDS | set(fields), "composition float step fields")
        return rule(step, (olds or news)[0], facts)
    require(kind == "site" and sizes == (1, 1) and is_fp(olds[0]) and is_fp(news[0]) and shape(olds[0]) == shape(news[0]),
            "composition float site")
    inst = olds[0]
    require(inst[0] not in (*MARKS, "rewrite"), "composition float site")
    registers = inst[len(shape(inst)):]
    tests = " ".join([TEST] * len(registers))       # One for each operand, and one for the relation after the step.
    return f"{rule_of('.site', inst)} {lean_op(inst)} {tests}", \
        f"{rule_of('siteFacts', inst)} {lean_op(inst)} {' '.join(map(str, registers))} {facts}"


def lean_steps(b, rows, each=False, context=None, flows=()):
    """The steps of one block as `FPSim`: (lines, old texts, new texts, names of the theorems).

    With `each` they are `FPEach` (GMIR/FPReading.lean): the step holds in each reading of a poison operand.

    A row is (step, relation before, relation after, old instructions, new instructions, texts, proof). `texts` and `proof`
    belong to `ChoicesSim`, or to `EachChoices` with `each`. They are None for a step with an FP site.

    With `context` (region_context.Facts) the steps are `FPSimOn`, and `flows` has the facts about the old side before and after
    each step (GMIR/FPFacts.lean). No theorem has facts and each reading: `region_program.render` refuses that pair.
    """
    lines, parts, chain, facts = [], dict(old=[], new=[]), [], "[]"
    require(not (each and context), "composition facts for each reading with a floating-point site")
    sim, name = ("FPEach", "f") if each else ("FPSimOn", "fp") if context else ("FPSim", "f")
    last = max((k for k, row in enumerate(rows) if row[0].get("rule") in READERS), default=-1)
    for k, (step, before, after, olds, news, texts, proof) in enumerate(rows):
        if proof is None:
            texts = [f"({lean_list(map(lean_fp, x))} : List FPInst)" for x in (olds, news)]
            proof, then = fp_step(step, olds, news, facts)
            if each:
                if not all(is_fp(x) for x in (*olds, *news)):
                    # `FPEach.sites` is about floating-point sites only.
                    raise Unsupported(region_partial.REASON + "a step of a fast-math flag has no theorem for each reading of a poison operand")
                proof = f".sites ({proof.replace('.', 'FPSim.', 1)}) {TEST}"
            if context:
                proof = f".step (FPSim{proof}) {context.kept(*flows[k])}"
        else:
            texts = [f"({t}.map FPInst.base)" for t in texts]
            proof, then = f".base {proof}", f"keepFacts {texts[0]} {facts}"
        given, left = (f"{context.list(x)} " for x in flows[k]) if context else ("", "")
        head = f"theorem {name}_{b}_{k} : {sim} {given}{before} {facts} {texts[0]} {texts[1]} {after}"
        if k < last:
            lines.append(f"def F_{b}_{k} : List OldFact := {then}")
            facts = f"F_{b}_{k}"
            lines.append(f"{head} {facts} {left}:= {proof}")
        else:
            facts = "[]"
            lines.append(f"{head} [] {left}:= {sim}.forget ({proof.replace('.', sim + '.', 1)})")
        for side, text in zip(("old", "new"), texts, strict=True):
            parts[side].append(text)
        chain.append(f"{name}_{b}_{k}")
    return lines, parts, chain


def graph_of(text, name, side):
    return integer_graph(text, name, side).doc


def with_sites(graph, modes, conversion_gap, amdgpu=False):
    """The graph for `FPProgram`, with a site for each operation of ARITHMETIC.

    `modes` is the result of `float_env.read`, or the reason of a gap. `conversion_gap` is the result of `environment`
    without `default`. A form without a meaning raises `Unsupported`.
    """
    def read():
        if isinstance(modes, str):
            raise Gap(modes)
        return modes
    graph, gaps = with_flags(graph, read)
    if gaps:
        raise Unsupported(next(iter(gaps.values())))
    graph, found = imported(graph, amdgpu)
    for op, _, reason in found.values():
        if op == "limit":
            raise Unsupported(reason)
    used = {op for op, *_ in found.values()}
    if isinstance(modes, str) and used & {*ARITHMETIC, "G_FCMP"}:
        raise Unsupported(modes)
    if used & set(DEFAULT_ONLY) and (reason := float_env.other_mode(modes)):
        raise Unsupported(reason)
    if conversion_gap and used & set(region_convert.KEYS):
        raise Unsupported(conversion_gap)

    def site(ins, op, formats, value):
        if op in region_convert.KEYS:
            return with_choice(ins, integer_key(op, formats, value))
        return with_choice(ins, site_key(op, formats, modes_of(op, formats, read) if op in WITH_MODES else (), value))
    chosen = {name: modes_of(op, fs, read) for name, (op, fs, _) in found.items() if op == "G_FCMP"}
    return written(graph, found, site, chosen)


def program_of(text, name, side="old"):
    """One side of a claim from raw snapshot text. The environment comes from the same text.

    This is not the production path: it has a site for each operation of ARITHMETIC, in each denormal mode.
    """
    if not flags_of(read_functions(text)[name])["isSSA"]:
        raise Unsupported("expected SSA machine code")
    try:
        modes = float_env.read(text, name)
    except Gap as exc:
        modes = str(exc)
    return FPProgram(with_sites(graph_of(text, name, side), modes, environment(text, name), architecture(text) == "amdgcn"))


# Execution. The results are untrusted: tests and searches use them, a proof never does.


class Env(NamedTuple):
    """`GMIR.FPEnv` with finite tables: (operation key, operand) to its extra payloads, and the name of a
    format to the (sign, payload) of its only canonical NaN. `zeros` and `signaling` are the open points of
    G_FMINNUM and G_FMAXNUM, and `doubled` is the one of G_FMA in bf16. With `flushed` a minimum or maximum operation obeys
    the denormal modes. The other four are the open points of the denormal modes (`float_format.READINGS`)."""
    extra: dict = {}
    canonical: dict = {}
    zeros: bool = False
    signaling: bool = False
    widened: bool = False
    mandated: bool = False
    same_sign: bool = False
    stepped: bool = False
    doubled: bool = False
    flushed: bool = False
    med3_number: bool = False

    @property
    def reading(self):
        return self.widened, self.mandated, self.same_sign, self.stepped


def cast_key(a, b):
    return f"{'G_FPEXT' if a.width < b.width else 'G_FPTRUNC'}:{a.name}:{b.name}"


class Cast(NamedTuple):
    """`GMIR.castIn`, and choice numbers that give each result once. Without `modes` each mode is `ieee`."""
    env: Env
    a: Format
    b: Format
    modes: tuple = ()

    def __call__(self, x, n):
        if not self.a.is_nan(x):
            return value_at(self.a, self.b, x, n, self.modes, self.env.reading)
        return nan_result(self.b, self.extra(x), [(self.a.quiet(x), carried(self.a, self.b, self.a.payload(x)))], n)

    def extra(self, x):
        return self.env.extra.get((cast_key(self.a, self.b), x), ())

    def numbers(self, x):
        if not self.a.is_nan(x):
            return tuple({self(x, n): n for n in reversed(CHOICES)}.values())
        every = [2 * case + s for s in (0, 1) for case in (0, 1, 2)]
        every += [8 * p + 6 + s for s in (0, 1) for p in self.extra(x)]
        return tuple({self(x, n): n for n in reversed(every)}.values())


class Canon(NamedTuple):
    """`GMIR.canonIn`."""
    env: Env
    f: Format
    modes: tuple = ()

    def __call__(self, x, n):
        if not self.f.is_nan(x):
            return value_at(self.f, None, x, n, self.modes, self.env.reading)
        if self.f.name in self.env.canonical:
            # One constant of the target: the choice has no effect.
            s, p = self.env.canonical[self.f.name]
            return self.f.nan(s & 1, 1, self.f.payload(p))
        return self.f.nan(n & 1, 1, self.f.payload(x))

    def numbers(self, x):
        return (0,) if self(x, 0) == self(x, 1) else (0, 1)


class Choice:
    """The choice numbers of an operation with NaN results. `result(*xs)` is None for a NaN result."""

    def __call__(self, *args):
        *xs, n = args
        found = None if any(map(self.f.is_nan, xs)) else self.result(*xs)
        return nan_result(self.f, self.extra(xs), self.inputs(xs), n) if found is None else found

    def inputs(self, xs):
        return [(self.f.quiet(x), self.f.payload(x)) for x in xs if self.f.is_nan(x)]

    def extra(self, xs):
        return self.env.extra.get((self.key, *xs), ())

    def numbers(self, *xs):
        if not any(map(self.f.is_nan, xs)) and self.result(*xs) is not None:
            return (0,)
        every = [s for s in (0, 1)]
        every += [8 * k + 2 * case + s for s in (0, 1) for case in (1, 2) for k in range(len(self.inputs(xs)))]
        every += [8 * p + 6 + s for s in (0, 1) for p in self.extra(xs)]
        return tuple({self(*xs, n): n for n in reversed(every)}.values())


class Arith(Choice):
    """`GMIR.arithRun`."""

    def __init__(self, env, op, f):
        self.env, self.op, self.f = env, op, f
        self.key = f"{next(k for k, v in BINARY.items() if v == op)}:{f.name}"

    def result(self, x, y):
        return arithmetic(self.op, self.f, x, y)


class Root(Choice):
    """`GMIR.rootRun`."""

    def __init__(self, env, f):
        self.env, self.f, self.key = env, f, "G_FSQRT:" + f.name

    def result(self, x):
        return square_root(self.f, x)


class Fma(Choice):
    """`GMIR.fmaRun`."""

    def __init__(self, env, f):
        self.env, self.f, self.key = env, f, "G_FMA:" + f.name

    def result(self, x, y, z):
        """`GMIR.fmaValue`."""
        if self.env.doubled and self.f is BFLOAT:
            return float_wide.fused_twice(x, y, z)
        return float_wide.fused(self.f, x, y, z)


class Extreme(Choice):
    """`GMIR.extremeRun` as `FPWide.run` calls it: the third operand has no effect. The top bit of a choice selects the NaN if
    G_FMINNUM or G_FMAXNUM permits the number too."""

    def __init__(self, env, op, f):
        self.env, self.op, self.f, self.rule = env, op, f, float_wide.RULES[op]

    def extra(self, xs):
        # `FPExtreme.wider`: LangRef.md, "`llvm.minnum` can be refined into `llvm.minimumnum`".
        wider = next((a for a, b in RELAXED.items() if b == self.op), self.op)
        sets = [self.env.extra.get((f"{next(k for k, v in EXTREMA.items() if v == op)}:{self.f.name}", *xs), ())
                for op in (self.op, wider)]
        return tuple(p for p in sets[0] if p in sets[1])

    def inputs(self, xs):
        found = super().inputs(xs)
        return [(1, p) for _, p in found] if self.rule == "ieee" else found

    def __call__(self, x, y, z, n):
        f, high = self.f, n >> self.f.coins & 1
        nans = [v for v in (x, y) if f.is_nan(v)]
        if not nans:
            free = self.rule == "num" and self.env.zeros and not (x | y) & ~f.signbit and n & 1
            return float_wide.pick(f, self.op.startswith("max") != bool(free), x, y)
        if len(nans) == 1:
            number, quiet = y if f.is_nan(x) else x, f.quiet(nans[0])
            if (self.rule == "number" or self.rule == "ieee" and quiet
                    or self.rule == "num" and (quiet or not (self.env.signaling and high))):
                return number
        return nan_result(f, self.extra((x, y)), self.inputs((x, y)), n % (1 << f.coins))

    def numbers(self, x, y, z):
        every = [0, 1, *(8 * k + 2 * case + s for s in (0, 1) for case in (1, 2) for k in (0, 1))]
        every += [8 * p + 6 + s for s in (0, 1) for p in self.extra((x, y))]
        every += [n | 1 << self.f.coins for n in every]
        return tuple({self(x, y, z, n): n for n in reversed(every)}.values())


class ExtremeIn(NamedTuple):
    """`GMIR.extremeIn`: `run` in the input mode and the output mode `modes`. The top bit of a choice flushes a subnormal result."""
    run: Extreme
    modes: tuple

    def read(self, x):
        return flushed(self.modes[0], self.run.f, x) if self.run.env.flushed else x

    def __call__(self, x, y, z, n):
        f, top = self.run.f, self.run.f.coins + 1
        value = self.run(self.read(x), self.read(y), z, n % (1 << top))
        return flushed(self.modes[1], f, value) if self.run.env.flushed and n >> top & 1 else value

    def numbers(self, x, y, z):
        some = self.run.numbers(self.read(x), self.read(y), z)
        every = [*some, *(n | 1 << self.run.f.coins + 1 for n in some)]
        return tuple({self(x, y, z, n): n for n in reversed(every)}.values())


class Moded(NamedTuple):
    """FPModed.run including the target's additional NaN payloads."""
    env: Env
    op: str
    f: Format
    modes: tuple

    def extra(self, xs):
        if self.op in float_wide.INTEGRAL.values():
            key = next(k for k, v in float_wide.INTEGRAL.items() if self.op == v)
            return self.env.extra.get((key + ":" + self.f.name, xs[0]), ()) if key in float_wide.ROUNDING else ()
        key = next(k for k, v in MODED.items() if self.op == v)
        return self.env.extra.get((("G_FCMP" if key == READ else key) + ":" + self.f.name, *xs[:COUNT[self.op]]), ())

    def __call__(self, x, y, z, n):
        xs, f = (x, y, z), self.f
        if self.op in float_wide.INTEGRAL.values():
            v = float_wide.integral(self.op, f, xs, self.modes, self.env.med3_number)
            return nan_result(f, self.extra(xs), float_arith.nans(f, xs[:1]), n) if v is None else v
        read = [flushed(self.modes[0], f, v) for v in xs] if self.env.flushed else xs
        if (number := float_wide.number(self.op, f, read)) is None:
            return nan_result(f, self.extra(xs), float_arith.nans(f, xs[:COUNT[self.op]]), n % (1 << f.coins))
        return flushed(self.modes[1], f, number) if n >> (f.coins + 1) & 1 else number

    def numbers(self, x, y, z):
        xs = x, y, z
        every = list(float_wide.choices(self.op, self.f, xs, self.modes))
        every += [8 * p + 6 + s for s in (0, 1) for p in self.extra(xs)]
        return tuple({self(*xs, n): n for n in reversed(every)}.values())


class Flip(NamedTuple):
    """`GMIR.flipRun`: an odd choice changes the sign of a zero."""
    f: Format

    def __call__(self, x, n):
        return x ^ self.f.signbit if n & 1 and not x & ~self.f.signbit else x

    def numbers(self, x):
        return (0, 1) if not x & ~self.f.signbit else (0,)


class Hole(NamedTuple):
    """`GMIR.holeRun` for a target in which no other rewrite exists: the field `passive` of `GMIR.FPEnv` keeps the value."""

    def __call__(self, x, n):
        return x

    def numbers(self, x):
        return (0,)


class Rewrite(NamedTuple):
    """`GMIR.FPRewrite.run` for a target without a rewrite: the field `active` of `GMIR.FPEnv` gives the ordinary value."""

    def __call__(self, x, a, b, n):
        return x

    def numbers(self, x, a, b):
        return (0,)


class Whole(NamedTuple):
    """`GMIR.intValue`: one result for each choice."""
    op: str
    v: int
    f: Format

    def __call__(self, x, n):
        return region_convert.from_integer(self.op, self.f, self.v, x)

    def numbers(self, x):
        return (0,)


def compiled(inst, env):
    """`FPInst.compile`: `call`, `call2` and `call3` sites stand for `ChoiceInst.call`, `call₂` and `call₃`."""
    if not is_fp(inst):
        return inst
    kind, names, registers = fields(inst)
    head, f = f"call{len(registers) - 1}".replace("call1", "call"), FORMATS[names[-1]]
    v, coins = f.width, f.coins
    if kind == "wide":
        # `FPWide.coins`
        coins, run = (coins, Fma(env, f)) if names[0] == "fma" else (coins + 1, Extreme(env, names[0], f))
    elif kind == "wideIn":
        given, out, op, _ = names
        coins += 0 if op in float_wide.INTEGRAL.values() else 2
        run = Moded(env, op, f, (given, out)) if op in float_wide.ARITY else ExtremeIn(Extreme(env, op, f), (given, out))
    elif kind == "arith":
        run = Arith(env, names[0], f)
    elif kind == "flip":
        coins, run = 1, Flip(f)
    elif kind == "hole":
        coins, run = 3 + f.width, Hole()    # `FPMark.coins`
    elif kind == "rewrite":
        coins, run = 2 + f.width, Rewrite()     # `FPRewrite.coins`
    elif kind == "root":
        run = Root(env, f)
    elif kind == "int":
        v, coins, run = names[1], 0, Whole(names[0], names[1], f)
    else:
        modes, a, b = parts(inst)
        v, run = a.width, Cast(env, a, b, modes) if b else Canon(env, a, modes)
    return (head, v, f.width, coins, *registers, run)


def permitted(a, b, x, env=Env(), modes=()):
    """Every result of a conversion of the pattern `x` in the target `env` and the denormal modes `modes`."""
    run = Cast(env, a, b, modes)
    return {run(x, n) for n in run.numbers(x)}


__all__ = ["FORMATS", "Env", "FPProgram", "Format", "environment", "floating", "format_of", "is_fp", "lean_steps", "program_of",
           "projected", "trip"]
