"""Compare the Lean evaluator to the pinned compiler's constant folds."""
from collections import defaultdict
import json
import subprocess

from catalog import bits, literal
from coverage_report import OUT
from worker import canonical, require

OPS = {"G_" + op for op in """
    ADD SUB MUL AND OR XOR SHL LSHR ASHR TRUNC ZEXT SEXT SMIN SMAX UMIN UMAX
    UADDSAT SADDSAT USUBSAT SSUBSAT UMULH SMULH UAVGFLOOR UAVGCEIL SAVGFLOOR SAVGCEIL
    ABDS ABDU CLMUL CLMULH CLMULR ROTL ROTR SCMP UCMP USHLSAT SSHLSAT
    FCMP FNEG FABS FCOPYSIGN IS_FPCLASS
    ABS SITOFP UITOFP SEXT_INREG
""".split()}
OVERFLOW = {"G_" + s + op + "O" for s in "SU" for op in ("ADD", "SUB", "MUL")}
OPS.update(OVERFLOW)


def number(w, text):
    x = int(text, 16)
    require(0 <= x < 1 << w, "fold literal out of range")
    return x


ARITHMETIC = {"FADD","FSUB","FMUL","FDIV","FREM","FMA"}
STATUS = {"G_STRICT_" + n for n in ARITHMETIC}
MINMAX = {"G_" + op for op in """
    FMINNUM FMAXNUM FMINNUM_IEEE FMAXNUM_IEEE FMINIMUM FMAXIMUM FMINIMUMNUM FMAXIMUMNUM
""".split()}
NON_STRICT = MINMAX | {"G_" + n for n in ARITHMETIC} | {"G_FMAD","G_FLDEXP"}
UNARY_FP = {"G_" + op for op in """
    FPTOSI FPTOUI LLROUND LROUND INTRINSIC_LRINT INTRINSIC_LLRINT
    FCANONICALIZE FFLOOR FCEIL INTRINSIC_TRUNC FRINT FNEARBYINT INTRINSIC_ROUNDEVEN INTRINSIC_ROUND
""".split()}
PROBES = STATUS | NON_STRICT | UNARY_FP | {
    "G_STRICT_FLDEXP","G_STRICT_FCMP","G_STRICT_FCMPS"} | {"G_" + op for op in """
    ASSERT_ALIGN ASSERT_ZEXT ASSERT_SEXT BITREVERSE BSWAP CTLS CTLZ CTPOP CTTZ FSHL FSHR
    INSERT SADDE SBFX SDIV SREM SSUBE TRUNC_SSAT_S TRUNC_SSAT_U TRUNC_USAT_U UADDE UBFX UDIV UREM USUBE
    FPTOSI_SAT FPTOUI_SAT FPTRUNC FPEXT
""".split()}


MULTI = OVERFLOW | {"G_UADDE", "G_SADDE", "G_USUBE", "G_SSUBE"}
DIVISION = {"G_"+s+op for s in "SU" for op in ("DIV","REM","DIVREM")}
CONVERSIONS = {"G_FPEXT","G_FPTRUNC","G_FPTOSI_SAT","G_FPTOUI_SAT"}
TRUNCATING = {"G_FPTOSI","G_FPTOUI"}
CLOSED = OPS | MULTI | DIVISION | CONVERSIONS | TRUNCATING | {"G_" + op for op in """
    BITREVERSE BSWAP CTLS CTLZ CTPOP CTTZ FSHL FSHR TRUNC_SSAT_S TRUNC_SSAT_U
    TRUNC_USAT_U UBFX SBFX
""".split()}


def fold_jobs(name, rows):
    """Produce an equality for every supplied defined result."""
    if name not in CLOSED or name in DIVISION:
        return
    groups = defaultdict(dict)
    for row in rows:
        if row["out"] is None:
            require(name not in CONVERSIONS, "missing conversion result")
            continue
        xs = tuple(row["ops"])
        width = None if name in MULTI else row["w"]
        slots = groups[xs, row.get("imm", row.get("pred")), width]
        slot = row.get("res", 0)
        require(type(slot) is int and slot not in slots, "duplicate fold result")
        slots[slot] = literal(row["w"], number(row["w"], row["out"]))

    for (xs, imm, _), slots in groups.items():
        require(slots.keys() == ({0,1} if name in MULTI else {0}), "incomplete fold results")
        args = [literal(int(w), number(int(w), x)) for w,x in (s.split(":") for s in xs)]
        outs = [slots[i] for i in range(len(slots))]
        widths = [x[1] for x in outs]
        op = name if imm is None else f"{name}:{imm}"
        # The literal-to-node direction also rules out a poison result.
        pairs = [[x, ["n",0,i]] for i,x in enumerate(outs)]
        dag = dict(nodes=[[op,widths,args]], inputs=[], guard=["true"],
                   outputs=pairs + [p[::-1] for p in pairs])
        yield dag


def floating_jobs(name, rows):
    """Prove the result bits and any reported exception mask."""
    comparison = name in ("G_STRICT_FCMP","G_STRICT_FCMPS")
    scale = name in ("G_FLDEXP","G_STRICT_FLDEXP")
    strict = name.startswith("G_STRICT_")
    if name not in STATUS | NON_STRICT and not (comparison or scale):
        return []
    statements = []
    op = name.removeprefix("G_STRICT_" if strict else "G_")
    fields = {"w","ops","out"}
    if strict:
        fields.add("rm")
    if comparison:
        fields.add("pred")
    if name in STATUS:
        fields.add("status")
    for row in rows:
        require(row.keys() == fields, "floating fold fields")
        out, rm = row["w"], row.get("rm",1)
        require(type(out) is int and type(rm) is int and 0 <= rm < 5, "floating fold environment")
        operands = row["ops"]
        require(len(operands) == (3 if op in ("FMA","FMAD") else 2), "floating fold arity")
        w = int(operands[0].split(":")[0])
        require(w in (16,32,64) and out == (1 if comparison else w), "floating fold width")
        args = []
        for index, operand in enumerate(operands):
            width, x = operand.split(":")
            v = int(width)
            require(v in (32,64) if scale and index == 1 else v == w, "floating fold operand width")
            args.append(f"({number(v,x)}#{v})")
        value = number(out,row["out"])
        xs = " ".join(args)
        # APFloat returns NoStatus for scalbn and comparisons.
        if scale:
            eq = f"(ldexp {rm} {args[0]} {args[1]}.toInt).1 = {value}#{out}"
        elif comparison:
            pred = row["pred"]
            require(rm == 1 and isinstance(pred,str) and pred.isascii() and pred.isalpha(),
                    "strict fold predicate")
            signal = "true" if op == "FCMPS" else "false"
            p = f'(GMIR.FPBits.predicates.idxOf "{pred}")'
            eq = f"(decide ({p} < 16), (compareStrict {signal} {p} {xs}).1) = (true, {value}#1)"
        elif name in MINMAX:
            eq = f'pinnedMinmax "{op}" {xs} = {value}#{out}'
        elif op == "FMAD":
            a,b,c = args
            eq = f'(binary "FADD" 1 (binary "FMUL" 1 {a} {b}).1 {c}).1 = {value}#{out}'
        else:
            fn = "fused" if op == "FMA" else f'binary "{op}"'
            if strict:
                status = row["status"]
                require(type(status) is int and 0 <= status < 32, "strict fold status")
                eq = f"{fn} {rm} {xs} = ({value}#{out}, {status})"
            else:
                eq = f"({fn} 1 {xs}).1 = {value}#{out}"
        statements.append(eq)
    return statements


def unary_jobs(name, rows):
    require(name in UNARY_FP, "unary opcode")
    statements = []
    for row in rows:
        require(row.keys() == {"w","ops","out"} and len(row["ops"]) == 1, "unary fold fields")
        width, x = row["ops"][0].split(":")
        w, out = int(width), row["w"]
        require(w in (16,32,64) and type(out) is int and 0 < out <= 256, "unary fold width")
        expected = "none" if row["out"] is None else f'(some {number(out,row["out"])}#{out})'
        statements.append(f'unary "{name[2:]}" {out} ({number(w,x)}#{w}) = .ok {expected}')
    return statements


INTEGER_PROBES = PROBES - STATUS - NON_STRICT - UNARY_FP - CONVERSIONS - {
    "G_STRICT_FLDEXP","G_STRICT_FCMP","G_STRICT_FCMPS"}


def scalar_jobs(name, rows):
    """Replay each supplied literal through its original evaluator."""
    require(name in OPS | INTEGER_PROBES, "scalar opcode")
    fields = {"ops","w","out"}
    if name in MULTI:
        fields.add("res")
    if name in {"G_INSERT","G_SEXT_INREG","G_IS_FPCLASS"} or name.startswith("G_ASSERT_"):
        fields.add("imm")
    if name == "G_FCMP":
        fields.add("pred")
    statements = []
    for row in rows:
        out, slot, imm = row["w"], row.get("res",0), row.get("imm")
        require(row.keys() == fields and type(out) is int and 0 < out <= 256 and
                type(slot) is int and slot in (0,1) and
                ("imm" not in fields or type(imm) is int and imm >= 0), "scalar fold fields")
        args = []
        for operand in row["ops"]:
            width,x = operand.split(":")
            w = int(width)
            require(0 < w <= 256, "scalar operand width")
            args.append((w,number(w,x)))
        require(args, "scalar operands")
        value = None if row["out"] is None else number(out,row["out"])
        if name in INTEGER_PROBES:
            (w,x), *rest = args
            attr = "none" if imm is None else f"(some {imm})"
            expected = "absent" if value is None else f"(response ({value}#{out}))"
            statements.append(f'request "{name}" ({x}#{w}) {out} {slot} {attr} {rest} = .ok {expected}')
        else:
            op = name if "pred" not in fields and imm is None else f"{name}:{row.get('pred',imm)}"
            widths = [args[0][0],1] if name in OVERFLOW else [out]
            require(widths[slot] == out, "scalar result width")
            ref = ["n",0,slot]
            dag = dict(inputs=[],nodes=[[op,widths,[literal(*a) for a in args]]],
                       guard=["true"],outputs=[[ref,ref]])
            quoted = json.dumps(canonical(dag).decode())
            expected = "none" if value is None else f"some {value}"
            statements.append(f"(gmir% {quoted}).observations Assignment.empty = [({expected},{expected})]")
    return statements


def check_strict(statements):
    check_observations(statements, "GMIR.FloatingFold", "strict fold")


def check_observations(statements, module, label):
    source = f"""import {module}
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open {"GMIR" if module == "GMIR.Quote" else module} Lean
"""
    source += "\n".join(f"theorem observation{i} : {eq} := rfl" for i,eq in enumerate(statements))
    source += f"""
run_cmd do
  for i in [:{len(statements)}] do
    let name := ("observation" ++ toString i).toName
    let .thmInfo _ ← getConstInfo name | throwError "expected theorem"
    for ax in (← collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "untrusted axiom {{ax}}"
  IO.println "checked {len(statements)}"
"""
    # Scaling binary64 uses powers of two up to 1074 and deep Nat reductions.
    proc = subprocess.run(["lake","env","lean","-DmaxRecDepth=16384","-DmaxHeartbeats=4000000",
                           "-Dexponentiation.threshold=4096","--stdin"], input=source, text=True,
                          capture_output=True, cwd=OUT.parent, timeout=90)
    require(proc.returncode == 0 and proc.stdout == f"checked {len(statements)}\n" and not proc.stderr,
            label + " proof failed: " + (proc.stdout + proc.stderr)[:1024])
