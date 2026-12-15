"""Compare the Lean evaluator to the pinned compiler's constant folds."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
import subprocess

from applications import digest as file_digest
from candidates import CHUNK, proof_identity, prove
from catalog import bits, literal
from coverage_report import OUT
from replay import sample
from worker import call, canonical, digest, exchange, require, unique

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


def probe(name, rows):
    jobs = []
    for row in rows:
        operands = []
        for encoded in row["ops"]:
            w, x = encoded.split(":")
            operands.append([int(w),bits(int(w), number(int(w),x))])
        require(("rm" in row) == name.startswith("G_STRICT_") and
                ("status" in row) == (name in STATUS), "fold environment")
        jobs.append([name,row.get("rm",1),row["w"],row.get("pred",row.get("imm")),
                     row.get("res",0),operands])
    for i in range(0,len(jobs),4096):
        requests = [("evalFold",jobs[j:j+128]) for j in range(i,min(i+4096,len(jobs)),128)]
        results = (r for batch in exchange(requests) for r in batch)
        for row, got in zip(rows[i:i+4096],results,strict=True):
            w, expected = row["w"], row["out"]
            want = None if expected is None else bits(w,number(w,expected))
            require(type(got) is list and len(got) == 2 and got[0] == want and
                    ("status" not in row or got[1] == row["status"]),
                    f"{name} {row} evaluated to {got}")
    return len(rows)


def compare(name, rows):
    if name in PROBES:
        return probe(name, rows)
    if name not in OPS:
        return 0
    groups = defaultdict(list)
    for row in rows:
        args = [op.split(":") for op in row["ops"]]
        ws = tuple(int(w) for w, _ in args)
        w = row["w"]
        slot = row.get("res", 0)
        widths = [ws[0],1] if name in OVERFLOW else [w]
        require(0 <= slot < len(widths) and w == widths[slot], "fold result")
        op = name
        if name in ("G_SEXT_INREG", "G_IS_FPCLASS"):
            op += ":" + str(row["imm"])
        if name == "G_FCMP":
            op += ":" + row["pred"]
        groups[op,ws,tuple(widths),slot].append(row)

    checked = 0
    for (op,ws,widths,slot), cases in groups.items():
        args = [["in",i,w] for i,w in enumerate(ws)]
        ref = ["n",0,slot]
        dag = dict(inputs=ws, nodes=[[op,widths,args]], guard=["true"], outputs=[[ref,ref]])
        samples = [[sample(w, number(w, s.split(":")[1])) for w,s in zip(ws,row["ops"])]
                   for row in cases]
        result, = call("evalBatch", [dict(dag=dag,samples=samples)])
        for case, result_row in zip(cases,result["rows"],strict=True):
            w, expected = case["w"], case["out"]
            want = "poison" if expected is None else bits(w, number(w,expected))
            got = result_row["outputs"][0][0]
            require(got == want, f"{name} {case} evaluated to {got}")
            checked += 1
    return checked


MULTI = OVERFLOW | {"G_UADDE", "G_SADDE", "G_USUBE", "G_SSUBE"}
DIVISION = {"G_"+s+op for s in "SU" for op in ("DIV","REM","DIVREM")}
CONVERSIONS = {"G_FPEXT","G_FPTRUNC","G_FPTOSI_SAT","G_FPTOUI_SAT"}
TRUNCATING = {"G_FPTOSI","G_FPTOUI"}
CLOSED = OPS | MULTI | DIVISION | CONVERSIONS | TRUNCATING | {"G_" + op for op in """
    BITREVERSE BSWAP CTLS CTLZ CTPOP CTTZ FSHL FSHR TRUNC_SSAT_S TRUNC_SSAT_U
    TRUNC_USAT_U UBFX SBFX
""".split()}


def fold_jobs(name, rows):
    """Keep every defined FP conversion to integer and resize, sample other signatures."""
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

    chosen = {}
    for (xs, imm, _), slots in groups.items():
        require(slots.keys() == ({0,1} if name in MULTI else {0}), "incomplete fold results")
        args = [literal(int(w), number(int(w), x)) for w,x in (s.split(":") for s in xs)]
        outs = [slots[i] for i in range(len(slots))]
        widths = [x[1] for x in outs]
        op = name if imm is None else f"{name}:{imm}"
        signature = op, xs if name in CONVERSIONS | TRUNCATING else tuple(x[1] for x in args), tuple(widths)
        # Prefer nonzero examples with distinct operands over all-zero identities.
        score = sum(int(x[2],16) != 0 for x in args + outs), len(set(xs))
        if signature in chosen and chosen[signature][0] >= score:
            continue
        # The literal-to-node direction also rules out a poison result.
        pairs = [[x, ["n",0,i]] for i,x in enumerate(outs)]
        dag = dict(nodes=[[op,widths,args]], inputs=[], guard=["true"],
                   outputs=pairs + [p[::-1] for p in pairs])
        chosen[signature] = score, dag
    for _, dag in chosen.values():
        yield dag


def division_jobs(samples):
    """Check both DIVREM slots against llc's separate DIV and REM results."""
    for prefix in ("G_U","G_S"):
        div, rem = prefix+"DIV", prefix+"REM"
        for q, r in zip(samples[div],samples[rem],strict=True):
            w = q["w"]
            require(q.keys() == r.keys() == {"w","ops","out"} and
                    type(w) is int and w == r["w"] and len(q["ops"]) == 2 and
                    q["ops"] == r["ops"] and
                    (q["out"] is None) == (r["out"] is None), "unpaired division")
            args = []
            for operand in q["ops"]:
                width, x = operand.split(":")
                require(int(width) == w, "division width")
                args.append(literal(w,number(w,x)))
            divisor = int(args[1][2],16)
            # The open DAG profile excludes -1 even for safe concrete dividends.
            if divisor == 0 or (prefix == "G_S" and divisor == (1<<w)-1):
                continue
            require(q["out"] is not None, "missing division result")
            nodes = [[div,[w],args], [rem,[w],args], [div+"REM",[w,w],args]]
            values = [literal(w,number(w,row["out"])) for row in (q,r)]
            outputs = []
            for refs in ((["n",0,0],["n",1,0]), (["n",2,0],["n",2,1])):
                for value, ref in zip(values,refs,strict=True):
                    outputs.extend([[value,ref],[ref,value]])
            yield dict(nodes=nodes,inputs=[],guard=["true"],outputs=outputs)


def check_closed(jobs):
    names = {op.partition(":")[0] for d in jobs for op,_,_ in d["nodes"]}
    casts = [d for d in jobs if d["nodes"][0][0] in CONVERSIONS]
    require(len(casts) == len({canonical(d) for d in casts}) == 2004, "conversion inventory")
    for name, expected in [("G_FPTOSI",455),("G_FPTOUI",302)]:
        conversions = [d for d in jobs if d["nodes"][0][0] == name]
        require(len(conversions) == len({canonical(d) for d in conversions}) == expected, name)
    require(names == CLOSED and len(jobs) == 3370, "closed fold inventory")
    for i in range(0,len(jobs),CHUNK):
        batch = jobs[i:i+CHUNK]
        replies = call("evalBatch", [dict(dag=d,samples=[[]]) for d in batch])
        for dag, reply in zip(batch,replies,strict=True):
            row, = reply["rows"]
            require(row["guard"] is True and row["refines"] is True, f"fold mismatch {dag}")
    return prove(jobs)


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
            eq = f'minmax "{op}" {xs} = {value}#{out}'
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
    """Replay each remaining sample through its original evaluator."""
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


def validate(counts):
    sampled = set()
    for name, row in counts.items():
        n = row["samples"]
        require(type(n) is int and n >= 0 and row["checked"] == n and
                row["statuses"] == (n if name in STATUS else 0), "fold coverage " + name)
        if n:
            sampled.add(name)
    total = sum(r["checked"] for r in counts.values())
    statuses = sum(r["statuses"] for r in counts.values())
    require(len(counts) == 189 and total == 150123 and statuses == 58320 and
            sampled == OPS | PROBES, "fold inventory")
    return total, statuses, sorted(counts.keys() - sampled)


def collect():
    initial = proof_identity()
    binary = OUT / "plugin/bin/llc"
    data = subprocess.check_output([binary, "-mtriple=amdgcn-amd-amdhsa", "-x", "mir",
        "-run-pass=gisel-egraph-combiner", "-gisel-egraph-print-ops",
        "-gisel-egraph-print-op-samples", "-o", "/dev/null", "-"],
        input=b"---\nname: f\nbody: |\n  bb.0:\n...\n", timeout=30)
    table = json.loads(data, object_pairs_hook=unique)
    require(table['version'] == 1, 'fold version')
    counts = {}
    jobs = []
    strict, ordinary, unary, scalar, integer = [], [], [], [], []
    for entry in table["operators"]:
        name = entry["name"]
        rows = entry.get("samples", [])
        require(name not in counts, "duplicate operator")
        counts[name] = dict(samples=len(rows), checked=compare(name, rows),
                            statuses=sum("status" in r for r in rows) if name in STATUS else 0)
        jobs.extend(fold_jobs(name, rows))
        observations = floating_jobs(name, rows)
        if name in OPS:
            scalar.extend(scalar_jobs(name,rows))
        elif name in INTEGER_PROBES:
            integer.extend(scalar_jobs(name,rows))
        elif name in UNARY_FP:
            unary.extend(unary_jobs(name, rows))
        elif name in NON_STRICT:
            # The compiler repeats 42 FLDEXP samples. Prove every occurrence.
            expected = 8232 if name in ("G_FMA","G_FMAD") else 1008 if name == "G_FLDEXP" else 588
            distinct = 966 if name == "G_FLDEXP" else expected
            require(len(observations) == expected and len(set(observations)) == distinct,
                    "non-strict fold inventory " + name)
            ordinary.extend(observations)
        else:
            strict.extend(observations)
    checked, statuses, _ = validate(counts)
    pairs = list(division_jobs({e["name"]:e.get("samples",[]) for e in table["operators"]}))
    require(len(pairs) == 340, "paired division inventory")
    jobs.extend(pairs)
    require(len(set(strict)) == len(strict) == 92394, "strict fold inventory")
    require(len(set(ordinary)) == 25074 and len(ordinary) == 25116, "non-strict fold inventory")
    require(len(unary) == len(set(unary)) == 5010 and
            sum(s.endswith(".ok none") for s in unary) == 1647, "unary fold inventory")
    require(len(scalar) == len(set(scalar)) == 23075 and
            len(integer) == len(set(integer)) == 2524, "scalar fold inventory")
    casts = sum(counts[name]["checked"] for name in CONVERSIONS)
    require(casts == 2004 and sum(map(len,(strict,ordinary,unary,scalar,integer))) + casts == checked,
            "incomplete fold proofs")
    # Always regenerate source from the compiler dump, never from cached proofs.
    with ThreadPoolExecutor(max_workers=8) as pool:
        for group, module, label, size in [
                (strict,"GMIR.FloatingFold","strict fold",512),
                (ordinary,"GMIR.FloatingFold","non-strict fold",512),
                (unary,"GMIR.FoldRequest","unary fold",512),
                (scalar,"GMIR.Quote","scalar fold",256),
                (integer,"GMIR.IntegerFold","integer fold",256)]:
            chunks = (group[i:i+size] for i in range(0,len(group),size))
            list(pool.map(lambda batch: check_observations(batch,module,label),chunks))
    print(len(scalar), "scalar DAG and", len(integer), "integer probe proofs")
    print(len(unary), "unary FP proofs including absent folds")
    print(len(ordinary), "non-strict FP result proofs")
    print(len(strict), "strict FP result proofs including", statuses, "exception masks")
    proofs = check_closed(jobs)
    require(initial == proof_identity(), "changed fold checker")
    print(len(proofs), "closed fold proofs across", len(CLOSED), "operators")
    print("compiler folds", checked, "/", 150123, "samples across", len(OPS | PROBES), "operators")
    return dict(**initial,compiler=file_digest(binary),dump=digest(table),
                counts=counts,proofs=proofs,strictProofs=strict, nonStrictProofs=ordinary,
                unaryProofs=unary, scalarProofs=scalar, integerProofs=integer, conversionProofs=casts)


if __name__ == "__main__":
    path = OUT / "folds.json"
    path.unlink(missing_ok=True)
    path.write_bytes(canonical(collect()))
