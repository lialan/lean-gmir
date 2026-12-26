"""The floating-point environment of a function, from the text of its snapshot (Phase 2.9).

`read` gives the denormal modes, or it raises `Gap` with the reason. It never uses a mode of the host, and it has no default for
a mode that it cannot read. `site_modes` selects the modes of one operation, and integration/region_float.py writes them into
the key of the operation. So they are a part of the program, of the claim and of its evidence. `gap` is the gate of the other
operations that round, or that can return a NaN: they have a meaning in the default environment only.

Two sources state the denormal modes, and they must agree:

* `denormal_fpenv` of the IR function. LangRef.md, "denormal_fpenv": the output mode, then the input
  mode, and a second pair for `f32`. A function without the attribute has `ieee|ieee`.
* `mode` in `machineFunctionInfo`. SIMachineFunctionInfo.h, `SIMode`: a field is false exactly if its
  mode is `preservesign`. A field with the default value (true) is not printed.

The rounding mode is not in the text. LangRef.md, "Floating-Point Environment": a function without
`strictfp` runs with round-to-nearest, and exception flags are not observable. A function with `strictfp` has no claim about
an operation that rounds, and an instruction that reads or changes the environment has no meaning (`limit`).
"""
import re
from typing import NamedTuple

from float_format import Gap

KINDS = ("ieee", "preservesign", "positivezero", "dynamic")
# Function attributes that give a permission, unless they have the default value.
FREE_ATTRIBUTES = {"no-nans-fp-math": "false", "no-infs-fp-math": "false", "no-signed-zeros-fp-math": "false",
                   "unsafe-fp-math": "false", "approx-func-fp-math": "false", "amdgpu-ieee": "true"}
FIELDS = ("ieee", "dx10-clamp", "fp32-input-denormals", "fp32-output-denormals", "fp64-fp16-input-denormals",
          "fp64-fp16-output-denormals")
# AMDGPUBaseInfo.h, `isShader`. SIModeRegisterDefaults.h gives these functions IEEE = false.
SHADERS = {"amdgpu_vs", "amdgpu_ls", "amdgpu_hs", "amdgpu_es", "amdgpu_gs", "amdgpu_ps", "amdgpu_cs",
           "amdgpu_cs_chain", "amdgpu_cs_chain_preserve"}
# TargetOpcodes.def of the model pin: each opcode that reads or changes the environment.
ACCESS = {"G_GET_FPENV", "G_SET_FPENV", "G_RESET_FPENV", "G_GET_FPMODE", "G_SET_FPMODE", "G_RESET_FPMODE",
          "G_GET_ROUNDING", "G_SET_ROUNDING"}


# Section E of Phase 2.9. The pin gives no error bound that a proof can use for these results, with `afn` and without it. So no
# value of them is permitted or excluded, and an equal operation on both sides is no proof that the results agree.
APPROXIMATE = {"G_" + x for x in ("FSIN FCOS FTAN FASIN FACOS FATAN FATAN2 FSINH FCOSH FTANH FSINCOS FEXP FEXP2 FEXP10 FLOG FLOG2 "
                                  "FLOG10 FPOW FPOWI").split()}
INTRINSICS = re.compile(r"G_INTRINSIC intrinsic\(@llvm\.amdgcn\.(?:rcp|rcp\.legacy|rsq|rsq\.clamp|sqrt|sin|cos|log|log\.clamp|exp2)(?:\.f\d+)?\)")


def limit(key):
    """The reason if an operation has an approximate result (section E), or if it depends on the environment outside its operands or
    changes it (29A12), else None. `key` is the operation key of the graph."""
    if INTRINSICS.match(key):
        return "fp-approximate: " + key.partition("@")[2].rstrip(")")
    key = key.split(" ")[0]
    if key in APPROXIMATE:
        return "fp-approximate: " + key
    if key.startswith("G_STRICT_"):
        return "fp-strict: " + key
    if key in ACCESS:
        return "fp-environment-access: " + key
    if key == "G_INTRINSIC_FPTRUNC_ROUND":
        # Its immediate names a rounding mode.
        return "fp-rounding-mode: " + key
    return None


def reported(names):
    """The first reason of `limit` in the names of some gaps. The other gaps of such an instruction only follow from it."""
    reasons = ("fp-environment", "fp-flags", "fp-strict: ", "fp-rounding-mode: ", "fp-approximate: ")
    return next((n for n in names if n.startswith(reasons)), None)


class Mode(NamedTuple):
    """`DenormalMode` of FloatingPointMode.h, in the order of the attribute."""
    output: str = "ieee"
    input: str = "ieee"


class Modes(NamedTuple):
    """`DenormalFPEnv` of FloatingPointMode.h. `base` is the mode of each format except `f32`."""
    base: Mode = Mode()
    single: Mode = Mode()

    def of(self, name):
        return self.single if name == "f32" else self.base


def site_modes(modes, a, b=None, key="G_FCANONICALIZE"):
    """The modes of a conversion from format `a` to `b`, or of the operation `key` on `a`. The default modes give ().

    `GMIR.castIn` has the input mode of `a`, two modes of the reading `widened`, and the output mode of `b`.
    `GMIR.canonIn` has the input mode and the output mode. G_FCANONICALIZE of `bf16` is refused if a mode of `bf16` or `f32` is
    not the default one. The lowering is a G_FPEXT to `f32`, a G_FCANONICALIZE of `f32` and a G_FPTRUNC (AMDGPULegalizerInfo.cpp,
    `widenScalarFor({BF16}, ..)`), and each of them has its own flush of its result. `canonIn` has one operation, so it does not
    have each result of these three. `GMIR.FPInst.direct` refuses the same instruction. Stage 29-D owns the form. The minimum and
    maximum operations have the same two modes (`GMIR.extremeIn`), and the same rule for `bf16`: the legalizer also widens them.

    The reading `widened` is the lowering in LegalizerHelper.cpp. AMDGPULegalizerInfo.cpp selects it for each subtarget.

    * Between `bf16` and `f32`, and from `f64` to `f16`: integer operations calculate the result (`lowerFPEXT_BF16`,
      `lowerFPTRUNC_F32_TO_BF16`, `lowerFPTRUNC_F64_TO_F16`), so they read the bits of the operand in each mode. The first
      truncation without `nnan` also has an `FCMP_UNO`. It only finds a NaN, and a flush makes no NaN.
    * From `bf16` to `f64`: the same shift, and then a conversion from `f32` in the input mode of `f32`.
    * From `f64` to `bf16`: a conversion to `f32`, a conversion back to `f64` for a comparison, and integer operations
      (`lowerFPTRUNC_F64_TO_BF16`). So the output mode and the input mode of `f32` apply to the value between them. The two
      results, in `f32` and in `bf16`, have independent choices. The reading `stepped` is for the last conversion from `f32`.
    * From `f16` to `f64` through `f32`: no value of `f16` is subnormal in `f32`, so the modes of `f32` change nothing.

    docs/families/floats.md has each step with its modes and its source line.
    """
    if b is None:
        found = modes.of(a).input, modes.of(a).output
        if a == "bf16" and modes != Modes():
            if "dynamic" in (*modes.base, *modes.single):
                raise Gap("fp-environment: a dynamic denormal mode")
            raise Gap(f"fp-environment-open: {key} of bf16 has an f32 value, and a mode is not the default one")
    else:
        given = modes.of(a).input
        integral = {a, b} == {"bf16", "f32"} or (a, b) == ("f64", "f16")
        wide = "ieee" if integral else modes.single.input if "bf16" in (a, b) else given
        found = given, wide, modes.single.output if (a, b) == ("f64", "bf16") else "ieee", modes.of(b).output
    if "dynamic" in found:
        raise Gap("fp-environment: a dynamic denormal mode")
    return found if set(found) != {"ieee"} else ()


def attribute(words):
    """The modes of the printed attribute `denormal_fpenv(...)` in the tokens of a function header."""
    places = [k for k, w in enumerate(words) if w == "denormal_fpenv"]
    if not places:
        return Modes()
    text = " ".join(words[places[0] + 1:])
    kind = "(" + "|".join(KINDS) + ")"
    pair = rf"{kind}(?: \| {kind})?"
    m = re.match(rf"\( (?:{pair})?(?P<both> , )?(?:float : {pair})? \)(?: |$)", text)
    if len(places) > 1 or not m or not (m[1] or m[4]) or bool(m["both"]) != bool(m[1] and m[4]):
        raise Gap("fp-environment-unknown: denormal_fpenv")
    base = Mode(m[1], m[2] or m[1]) if m[1] else Mode()
    return Modes(base, Mode(m[4], m[5] or m[4]) if m[4] else base)


def machine(function):
    """The `mode` fields of `machineFunctionInfo` as text, with the defaults that LLVM does not print."""
    properties = function.get("properties")
    info = properties.get("machineFunctionInfo", {}) if isinstance(properties, dict) else None
    mode = info.get("mode", {}) if isinstance(info, dict) else None
    if not isinstance(mode, dict) or not mode.keys() <= set(FIELDS):
        raise Gap("fp-environment-unknown: machineFunctionInfo")
    found = {k: str(mode.get(k, "true")).lower() for k in FIELDS}
    if not set(found.values()) <= {"true", "false"}:
        raise Gap("fp-environment-unknown: machineFunctionInfo")
    return found


def read(text, name, *, target=False, check_machine=True):
    """The denormal modes of one function. Each other property must have its default value."""
    # These modules read the families, and a family reads this file.
    from region_graph import read_functions
    from target import Unknown, describe
    try:
        functions = describe(text)["functions"]
    except Unknown as exc:
        raise Gap(f"fp-environment-unknown: {exc}") from exc
    if name not in functions:
        raise Gap("fp-environment-unknown: no IR definition of the function")
    # Only function attribute groups can supply a mode. The normalized header
    # contains bare @ and % placeholders and quoted strings with spaces.
    header = re.findall(r'[@%!]?"[^"]*"|\S+', functions[name]["header"])
    words = [w for w in header[:header.index("@")] if w in SHADERS]
    depth = 0
    for token in header[header.index("@") + 1:]:
        if token == "{" and not depth:
            depth = 1
        elif depth:
            depth += (token == "{") - (token == "}")
            if depth:
                words.append(token)
    for k, w in enumerate(words):
        key = w.strip('"')
        if key == "strictfp" or key.startswith("denormal-fp-math"):
            raise Gap("fp-environment: " + key)
        if target and key == "amdgpu-dx10-clamp" and words[k + 1:k + 3] != ["=", '"true"']:
            raise Gap("fp-environment: " + key)
        if key in FREE_ATTRIBUTES and words[k + 1:k + 3] != ["=", f'"{FREE_ATTRIBUTES[key]}"']:
            raise Gap("fp-environment: " + key)
    modes = attribute(words)
    # Other architectures do not have SIMachineFunctionInfo. Their MIR
    # fixtures carry denormal modes solely in the embedded IR.
    if not check_machine and not target:
        return modes
    fields = machine(read_functions(text)[name])
    if target and fields["dx10-clamp"] != "true":
        raise Gap("fp-environment: dx10-clamp")
    if fields["ieee"] != "true" or SHADERS & set(words) and '"amdgpu-ieee"' not in words:
        raise Gap("fp-environment: ieee")
    stated = {"fp32-input-denormals": modes.single.input, "fp32-output-denormals": modes.single.output,
              "fp64-fp16-input-denormals": modes.base.input, "fp64-fp16-output-denormals": modes.base.output}
    for key, kind in stated.items():
        if (fields[key] == "false") != (kind == "preservesign"):
            raise Gap(f"fp-environment-mismatch: {key} is {fields[key]}, and denormal_fpenv gives {kind}")
    return modes


def other_mode(modes):
    """The gap of an operation that has a meaning in the default modes only, or None in these modes."""
    return None if modes == Modes() else "fp-environment: a denormal mode that is not the default one"


def expectation_gap(text, name, arch):
    """Use the same default-mode check as a region with a full snapshot.
    A standalone AArch64 MIR document synthesizes an IR function with no
    attributes. No such default is implied for a partial IR snapshot.
    """
    if arch in ("aarch64", "arm64") and not re.search(r"(?m)^---[ \t]*[|>]|^machineFunctionInfo:", text):
        return other_mode(Modes())
    return gap(text, name)


def gap(text, name, integer=False):
    """The reason why the function has no default environment, or None.

    With `integer` the operation is a conversion from or to an integer. It gives one result in each denormal mode
    (`toInt_small` and `fromInteger_normal` in GMIR/FPInteger.lean), but the text must still state the modes consistently.
    """
    try:
        modes = read(text, name)
    except Gap as exc:
        return str(exc)
    return None if integer else other_mode(modes)


__all__ = ["Mode", "Modes", "expectation_gap", "gap", "limit", "other_mode", "read", "reported", "site_modes"]


def unresolved(graphs):
    """Name the actual unresolved FP choices in a function without a verdict."""
    from region_float import HOLE, OTHER, PICK, site_form

    sites = []
    for side, graph in graphs.items():
        for ins in graph["instrs"]:
            if "nondeterministic-value" not in (ins.get("effects") or {}).get("unknowns", []):
                continue
            key = ins["opKey"]
            site = site_form(key)
            if site is None and key != PICK:
                continue
            flags = []
            if site and site[0] in (OTHER, HOLE) and len(site[1]) == 3:
                flags = site[1][1 if site[0] == OTHER else 2].split(",")
            reason = ("no precision contract" if {"arcp", "afn"}.intersection(flags)
                      else "unresolved FP choices across permitted environment readings")
            sites.append(f"{reason} at {side}/{ins['id']}={key}")
    return "nondeterministic-value" + (": " + ", ".join(sites) if sites else "")
