"""Intrinsic IDs at the pre-ISel boundary. See docs/pre-isel/limitations-G.md."""
from family import TargetOperation


def parameter(name, ident, value, theorem):
    return TargetOperation("G_AMDGPU_INTRINSIC_" + name, 0, (32,), "GMIR.AMDGPUGMIR." + value,
                           intrinsic=("G_INTRINSIC", ident), context=True,
                           theorem="GMIR.AMDGPUGMIR." + theorem, counterexample=True, supplied=True)


X = parameter("WORKITEM_ID_X", "llvm.amdgcn.workitem.id.x", "workitemX", "workitem_steps")
SIZE = parameter("GROUPSTATICSIZE", "llvm.amdgcn.groupstaticsize", "groupStaticSize", "group_steps")
X_INPUT = "$context." + X.intrinsic[1]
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

    if X_INPUT not in old.locations and X_INPUT not in new.locations:
        return
    inputs = set(entries(old)) | set(entries(new))
    if any((units(v[0]) or set()) & {"vgpr0", "vgpr31"} for name in inputs if (v := view(name))):
        raise Unsupported("workitem.id.x: missing relation to ABI workitem preload")


def check_context(op, source):
    """Bind the layout of both snapshots and exclude unknown launch constraints."""
    import re
    from mir import Unsupported
    from region_graph import embedded_target, read_functions
    from target import modules

    size = None
    for text in (source.text, source.other() if source.other else None):
        if not text or source.function not in read_functions(text):
            continue
        machine, _ = embedded_target(text)
        if not machine or source.function not in machine["functions"]:
            raise Unsupported(f"{op.name}: missing target context")
        header = machine["functions"][source.function]["header"]
        props = read_functions(text)[source.function]["properties"]
        info = props.get("machineFunctionInfo", {}) if isinstance(props, dict) else None
        if not isinstance(info, dict):
            raise Unsupported(f"{op.name}: unknown machine function info")
        if op.name == SIZE.name:
            # selectGroupStaticSize emits the MFI immediate only on these ABIs.
            if machine["triple"] not in ("amdgcn-amd-amdhsa", "amdgcn-amd-amdpal"):
                raise Unsupported("groupstaticsize: unresolved link-time LDS size")
            count = info.get("ldsSize", "0")
            if (not isinstance(count, str) or not re.fullmatch(r"0|[1-9][0-9]{0,5}", count)
                    or int(count) > 327680 or info.get("dynLDSAlign", "1") != "1"
                    or "amdgpu-lds-size" in header or any("addrspace(3)" in ir for ir in modules(text))):
                raise Unsupported("groupstaticsize: missing static LDS layout constraints")
            if size is not None and size != int(count):
                raise Unsupported("groupstaticsize: inconsistent static LDS layout")
            size = int(count)
        else:
            if any(k in header for k in (
                    "amdgpu-no-workitem-id-x", "amdgpu-flat-work-group-size", "reqd_work_group_size",
                    "amdgpu_vs", "amdgpu_ls", "amdgpu_hs", "amdgpu_es", "amdgpu_gs", "amdgpu_ps")):
                raise Unsupported("workitem.id.x: missing launch range or preload contract")
            if "argumentInfo" in info:
                args = info["argumentInfo"]
                reg = args.get("workItemIDX") if isinstance(args, dict) else None
                if not isinstance(reg, str) or not re.fullmatch(
                        r"\{\s*reg:\s*'\$vgpr(?:0|31)',\s*mask:\s*1023\s*\}", reg):
                    raise Unsupported("workitem.id.x: unknown ABI workitem preload or mask")
    return size


def application(ins, op, binding, source):
    from mir import Unsupported
    from region_graph import hexbits

    if ins["reads"] or ins["defs"] != ["i32"]:
        raise Unsupported(f"{op.name}: unsupported context read")
    size = check_context(op, source)
    temp = f"{ins['id']}.{op.name}.{binding}.0"
    base = dict(ins, valueIdentity="structural", effects=None)
    use = {"def": temp + "#0", "type": "i32"}
    if op.name == SIZE.name:
        return [dict(base, id=temp, opKey="const", reads=[dict(imm=hexbits(size, "i32"), type="i32")]),
                dict(base, opKey="COPY", reads=[use])], size
    return [dict(base, id=temp, opKey="COPY", reads=[dict(loc=X_INPUT, type="i32")]),
            dict(base, opKey="G_AND", reads=[use, dict(imm=hexbits(1023, "i32"), type="i32")])], None


def obligation(op, outputs, code, size):
    """Derive the expected value from the original ID and layout, independently of the rows."""
    import proof
    from region_program import location

    tmp, dst = outputs
    ident = op.intrinsic[1]
    if op.name == SIZE.name:
        arg, value = size, f"(fun _ => {op.lean} {size})"
    else:
        arg = location("$context." + ident)
        value = f"(fun s => {op.lean} (s 32 {arg}))"
    return f"""import GMIR
open GMIR
theorem verified : PureExpansion "{ident}" 32 {dst} [{tmp}]
    {value} [{', '.join(code)}] :=
  {op.theorem} {arg} {tmp} {dst} (by decide)
""" + proof.AUDIT
