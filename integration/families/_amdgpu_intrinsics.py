"""Intrinsic IDs at the pre-ISel boundary. See docs/pre-isel/limitations-G.md."""
from family import TargetOperation


def parameter(name, ident, value, theorem, op, limit):
    return TargetOperation("G_AMDGPU_INTRINSIC_" + name, 0, (32,), "GMIR.AMDGPUGMIR." + value,
                           intrinsic=("G_INTRINSIC", ident), context=("$context." + ident, op, limit),
                           theorem="GMIR.AMDGPUGMIR." + theorem, counterexample=True, supplied=True)


X = parameter("WORKITEM_ID_X", "llvm.amdgcn.workitem.id.x", "workitemX", "workitem_steps", "G_AND", 1023)
SIZE = parameter("GROUPSTATICSIZE", "llvm.amdgcn.groupstaticsize", "groupStaticSize", "group_steps", "G_UMIN", 327680)
MISSING = "missing single-wave EXEC, consumer lane and per-lane values at convergence"
OPERATIONS = (
    X, SIZE,
    TargetOperation("G_AMDGPU_INTRINSIC_READFIRSTLANE", 1, (32,),
                    intrinsic=("G_INTRINSIC_CONVERGENT", "llvm.amdgcn.readfirstlane"),
                    gap=MISSING + " for the first active source lane"),
    TargetOperation("G_AMDGPU_INTRINSIC_READLANE", 2, (32,),
                    intrinsic=("G_INTRINSIC_CONVERGENT", "llvm.amdgcn.readlane"),
                    gap=MISSING + ", uniform selector and active source lane"),
)


def pair(old, new):
    """Do not give a possible workitem preload an independent counterexample value."""
    from mir import Unsupported
    from region_vector import entries
    from region_core.storage import units, view

    if X.context[0] not in old.locations and X.context[0] not in new.locations:
        return
    inputs = set(entries(old)) | set(entries(new))
    if any((units(v[0]) or set()) & {"vgpr0", "vgpr31"} for name in inputs if (v := view(name))):
        raise Unsupported("workitem.id.x: missing relation to ABI workitem preload")


def check_context(op, source):
    """The free parameter must not contradict a known layout, launch bound or ABI."""
    import re
    from mir import Unsupported
    from region_graph import embedded_target, read_functions
    from target import modules

    machine, _ = embedded_target(source.text)
    header = machine["functions"][source.function]["header"]
    if op.name == X.name and any(k in header for k in (
            "amdgpu-no-workitem-id-x", "amdgpu-flat-work-group-size", "reqd_work_group_size",
            "amdgpu_vs", "amdgpu_ls", "amdgpu_hs", "amdgpu_es", "amdgpu_gs", "amdgpu_ps")):
        raise Unsupported("workitem.id.x: missing launch range or preload contract")
    for text in (source.text, source.other() if source.other else None):
        if not text or source.function not in read_functions(text):
            continue
        props = read_functions(text)[source.function]["properties"]
        info = props.get("machineFunctionInfo", {}) if isinstance(props, dict) else None
        if not isinstance(info, dict):
            raise Unsupported(f"{op.name}: unknown machine function info")
        if op.name == SIZE.name:
            if (info.get("ldsSize", "0") != "0" or info.get("dynLDSAlign", "1") != "1"
                    or any(re.search(r"addrspace\(3\)\s+(?:global|constant)", ir) for ir in modules(text))):
                raise Unsupported("groupstaticsize: missing static LDS layout constraints")
        else:
            args = info.get("argumentInfo", {})
            reg = args.get("workItemIDX") if isinstance(args, dict) else None
            if not isinstance(args, dict) or (reg and not re.search(r"\$vgpr(?:0|31)\b", str(reg))):
                raise Unsupported("workitem.id.x: unknown ABI workitem preload")


def application(ins, op, binding, source):
    from mir import Unsupported
    from region_graph import hexbits

    if ins["reads"] or ins["defs"] != ["i32"]:
        raise Unsupported(f"{op.name}: unsupported context read")
    check_context(op, source)
    place, key, limit = op.context
    temp = f"{ins['id']}.{op.name}.{binding}.0"
    base = dict(ins, valueIdentity="structural", effects=None)
    return [dict(base, id=temp, opKey="COPY", reads=[dict(loc=place, type="i32")]),
            dict(base, opKey=key, reads=[{"def": temp + "#0", "type": "i32"},
                                        dict(imm=hexbits(limit, "i32"), type="i32")])]


def obligation(op, outputs, code):
    """The entry location follows from the ID, independently of the emitted COPY."""
    import proof
    from region_program import location

    tmp, dst = outputs
    ident = op.intrinsic[1]
    entry = location("$context." + ident)
    return f"""import GMIR
open GMIR
theorem verified : PureExpansion "{ident}" 32 {dst} [{tmp}]
    (fun s => {op.lean} (s 32 {entry})) [{', '.join(code)}] :=
  {op.theorem} {entry} {tmp} {dst} (by decide)
""" + proof.AUDIT
