"""Typed witnesses for the pinned offline verifier's fold-* hooks."""
from collections import Counter
from functools import partial
import json
import subprocess

from candidates import prove, prove_chunk
from catalog import literal
from fold_regions import FOLD_PROVER, fold_signatures
from worker import LEAN_GUARD, ROOT, canonical, digest, require, run_tree

WIDTHS = (1, 2, 3, 8, 16, 32, 64)
FLOATS = (16, 32, 64)
IMMEDIATES = (0, 1, 2, 3, 7, 8, 16, 24)
SLOW = {"G_UDIV","G_SDIV","G_UREM","G_SREM","G_CLMUL","G_CLMULR","G_CLMULH",
        "G_UMULH","G_SMULH","G_UMULO","G_SMULO"}
COUNTS = {"G_CTPOP","G_CTLZ","G_CTTZ","G_CTLS"}


def shapes(op, arity):
    # Follow the legacy verifier's typing domain. Group all slots of an
    # instruction into one obligation, even for the overflowing operations.
    for w in (1,2,3,4,8) if op in SLOW else WIDTHS:
        if op in ("G_SBFX","G_UBFX"):
            for i in WIDTHS:
                for k in WIDTHS:
                    yield op, [w,i,k], [w]
        elif op == "G_SEXT_INREG":
            for i in IMMEDIATES:
                if 0 < i < w:
                    yield f"{op}:{i}", [w], [w]
        elif op in ("G_INSERT","G_EXTRACT"):
            for v in WIDTHS:
                for i in IMMEDIATES:
                    if v < w and i + v <= w:
                        args, result = ([w,v],w) if op == "G_INSERT" else ([w],v)
                        yield f"{op}:{i}", args, [result]
        elif op == "G_UNMERGE_VALUES":
            for v in WIDTHS:
                if v < w and w % v == 0:
                    yield op, [w], [v] * (w // v)
        elif op == "G_MERGE_VALUES":
            yield op, [w] * arity, [w * arity]
        elif op.startswith("G_ICMP:"):
            yield op, [w,w], [1]
        elif op in ("G_SCMP","G_UCMP"):
            for v in WIDTHS[1:]:
                yield op, [w,w], [v]
        elif op in COUNTS or op.startswith("G_TRUNC") or op in ("G_SEXT","G_ZEXT"):
            for v in WIDTHS:
                if op in COUNTS or (v < w if op.startswith("G_TRUNC") else v > w):
                    yield op, [w], [v]
        elif op in ("G_FPEXT","G_FPTRUNC"):
            for v in FLOATS:
                if w in FLOATS and (v > w if op == "G_FPEXT" else v < w):
                    yield op, [w], [v]
        elif op in ("G_SITOFP","G_UITOFP"):
            for v in FLOATS:
                yield op, [w], [v]
        elif op.startswith("G_FPTO"):
            if w in FLOATS:
                for v in WIDTHS:
                    yield op, [w], [v]
        elif op in ("G_SADDE","G_UADDE","G_SSUBE","G_USUBE"):
            yield op, [w,w,1], [w,1]
        elif op in ("G_SADDO","G_UADDO","G_SSUBO","G_USUBO","G_SMULO","G_UMULO"):
            yield op, [w,w], [w,1]
        elif op != "G_BSWAP" or w % 16 == 0:
            yield op, [w] * arity, [w]


def inventory():
    for name, pattern in fold_signatures().items():
        op = pattern.split("(",1)[1].split()[0]
        for opcode, args, results in shapes(op, pattern.count("#")):
            # GenericOpcodes.td assigns both the offset and the size to type1.
            if op in ("G_SBFX","G_UBFX") and args[1] != args[2]:
                reason = "different bit-field index widths"
                yield name, None, dict(rule=name, args=args, results=results, reason=reason)
                continue
            values = [1] * len(args)
            if op in ("G_SBFX","G_UBFX"):
                values[1] = 0
            if op in ("G_CTLZ","G_CTLS"):
                values[0] = 1 << (args[0]-1)
            if op in ("G_SDIV","G_SREM") and args == [1,1]:
                values[0] = 0
            if op in ("G_SHL","G_LSHR","G_ASHR","G_USHLSAT","G_SSHLSAT") and args[0] == 1:
                values[1] = 0
            literals = [literal(w,x) for w,x in zip(args,values,strict=True)]
            outputs = [[["n",0,i],["n",0,i]] for i in range(len(results))]
            dag = dict(inputs=[],nodes=[[opcode,results,literals]],guard=["true"],outputs=outputs)
            yield name, dag, None


def closed_results(jobs):
    """Normalize closed expressions. Only the subsequent kernel proof is evidence."""
    source = ["import GMIR.Quote", "open GMIR Lean"]
    for dag in jobs:
        require(not dag["inputs"] and dag["guard"] == ["true"], "not a closed fold")
        term = json.dumps(canonical(dag).decode())
        source.append(f"#eval IO.println (toJson ((gmir% {term}).observations Assignment.empty)).compress")
    try:
        result = run_tree(["lake", "env", "lean", "--stdin"], cwd=ROOT, text=True, timeout=LEAN_GUARD,
                          input="\n".join(source), stdout=subprocess.PIPE)
    except subprocess.TimeoutExpired as exc:
        raise RuntimeError("verifier-timeout: Lean exceeded the time limit") from exc
    result.check_returncode()
    output = result.stdout
    return [json.loads(line) for line in output.splitlines()]


def propose(jobs):
    for i in range(0, len(jobs), 64):
        batch = jobs[i:i+64]
        for dag, row in zip(batch, closed_results(batch), strict=True):
            for pair, w, (x, y) in zip(dag["outputs"], dag["nodes"][0][1], row, strict=True):
                require(x == y and type(x) is int, "undefined fold witness")
                pair[1] = literal(w, x)


def evidence():
    initial = digest(FOLD_PROVER.read_text())
    names, jobs, excluded = [], [], []
    for name, dag, skip in inventory():
        if skip:
            excluded.append(skip)
        else:
            names.append(name)
            jobs.append(dag)
    require(set(names) == fold_signatures().keys(), "missing fold hook")
    propose(jobs)
    proofs = prove(jobs, run_chunk=partial(prove_chunk, prover=FOLD_PROVER))
    require(initial == digest(FOLD_PROVER.read_text()), "changed fold prover")
    return dict(prover=initial, witnesses=dict(Counter(names)), excluded=excluded, proofs=proofs)
