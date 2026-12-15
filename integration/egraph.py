"""Offline checks on the actual llc dump. Never authorize a dynamic merge."""
import json
import subprocess
from functools import partial

from candidates import check, checkpoint, proof_identity, prove
from catalog import Graph, literal
from coverage_report import OUT
from fold_hooks import evidence as fold_evidence
from fold_regions import check_fold_dump, fold_signatures
from replay import sample
from worker import ROOT, call, canonical, digest, issue, replay, require

WIDTHS = (1, 2, 3, 8, 16, 32, 64)


# These theorems quantify over the widths and computed parameters directly.
# Keep them separate from the fixed-width DAG proofs and their witnesses.
LAWS = {
    "trunc-of-anyext-narrow: (G_TRUNC (G_ANYEXT ?a)) => (G_TRUNC ?a)": "narrow",
    "trunc-of-anyext-same: (G_TRUNC (G_ANYEXT ?a)) => ?a": "same",
    "freeze-of-defined: (G_FREEZE ?a) => ?a ; refine-defined: a": "definedFreeze",
    "ubfx-to-shift-mask: (G_UBFX ?a #l #w) => (G_AND (G_LSHR ?a $0) $1)": "unsignedField",
    "sbfx-to-shifts: (G_SBFX ?a #l #w) => (G_ASHR (G_SHL ?a $0) $1)": "signedField",
    "clmul-comm: (G_CLMUL ?a ?b) => (G_CLMUL ?b ?a)": "clmulComm",
    "clmulh-comm: (G_CLMULH ?a ?b) => (G_CLMULH ?b ?a)": "clmulhComm",
    "clmulr-comm: (G_CLMULR ?a ?b) => (G_CLMULR ?b ?a)": "clmulrComm",
    "clmul-assoc: (G_CLMUL (G_CLMUL ?a ?b) ?c) => (G_CLMUL ?a (G_CLMUL ?b ?c))": "clmulAssoc",
    "factor-clmul-xor: (G_XOR (G_CLMUL ?a ?b) (G_CLMUL ?a ?c)) => (G_CLMUL ?a (G_XOR ?b ?c))": "factor",
    "factor-clmul-xor-id: (G_XOR (G_CLMUL ?a ?b) ?a) => (G_CLMUL ?a (G_XOR ?b 1))": "factorId",
    "udiv-left-zero: (G_UDIV 0 ?a) => 0 ; exact-defined: a": "zeroDividend",
    "urem-left-zero: (G_UREM 0 ?a) => 0 ; exact-defined: a": "zeroDividend",
    "sdiv-left-zero: (G_SDIV 0 ?a) => 0 ; exact-defined: a": "zeroDividend",
    "srem-left-zero: (G_SREM 0 ?a) => 0 ; exact-defined: a": "zeroDividend",
    "udiv-self: (G_UDIV ?a ?a) => 1 ; exact-defined: a": "selfDivision",
    "urem-self: (G_UREM ?a ?a) => 0 ; exact-defined: a": "selfDivision",
    "sdiv-self: (G_SDIV ?a ?a) => 1 ; exact-defined: a": "selfDivision",
    "srem-self: (G_SREM ?a ?a) => 0 ; exact-defined: a": "selfDivision",
    "sdiv-ones-to-neg: (G_SDIV ?a -1) => (G_SUB 0 ?a)": "minusOne",
    "srem-ones: (G_SREM ?a -1) => 0 ; exact-defined: a": "minusOne",
    "select-fold-udiv-l: (G_UDIV #d (G_SELECT ?c #a #b)) => (G_SELECT ?c $0 $1)": "selectDivisor",
    "select-fold-urem-l: (G_UREM #d (G_SELECT ?c #a #b)) => (G_SELECT ?c $0 $1)": "selectDivisor",
    "select-fold-sdiv-l: (G_SDIV #d (G_SELECT ?c #a #b)) => (G_SELECT ?c $0 $1)": "selectDivisor",
    "select-fold-srem-l: (G_SREM #d (G_SELECT ?c #a #b)) => (G_SELECT ?c $0 $1)": "selectDivisor",
    "smulfix-comm: (G_SMULFIX:0 ?a ?b) => (G_SMULFIX:0 ?b ?a)": "fixedComm",
    "smulfixsat-comm: (G_SMULFIXSAT:0 ?a ?b) => (G_SMULFIXSAT:0 ?b ?a)": "fixedComm",
    "umulfix-comm: (G_UMULFIX:0 ?a ?b) => (G_UMULFIX:0 ?b ?a)": "fixedComm",
    "umulfixsat-comm: (G_UMULFIXSAT:0 ?a ?b) => (G_UMULFIXSAT:0 ?b ?a)": "fixedComm",
    "icmp-eq-range: (G_ICMP:eq ?a #c) => $0 ; exact-defined: a": "notConstant",
    "icmp-ne-range: (G_ICMP:ne ?a #c) => $0 ; exact-defined: a": "notConstant",
}


SCOPE = "offline scalar and restricted projections"

PROJECTIONS = {
    "ptradd-zero: (G_PTR_ADD ?a 0) => ?a": "ptrAddZero",
    "ptrmask-ones: (G_PTRMASK ?a -1) => ?a": "ptrMaskOnes",
    "ptradd-assoc: (G_PTR_ADD (G_PTR_ADD ?p ?a) ?b) => (G_PTR_ADD ?p (G_ADD ?a ?b))": "ptrAddAssoc",
    "ptrmask-assoc: (G_PTRMASK (G_PTRMASK ?p ?a) ?b) => (G_PTRMASK ?p (G_AND ?a ?b))": "ptrMaskAssoc",
    "ptrtoint-of-inttoptr: (G_PTRTOINT (G_INTTOPTR ?a)) => ?a": "ptrToIntRoundTrip",
    "inttoptr-of-ptrtoint: (G_INTTOPTR (G_PTRTOINT ?a)) => ?a": "intToPtrRoundTrip",
    "brcond-not: (G_BRCOND (G_XOR ?c -1)) => (G_BRCOND:inverted ?c)": "invertBranch",
}


def projection_evidence():
    source = ROOT / "integration/EGraphEffects.lean"
    initial = digest(source.read_text())
    output = subprocess.check_output(["lake", "env", "lean", source], cwd=ROOT, timeout=90)
    expected = dict(PROJECTIONS, witnesses="projectionWitnesses")
    rules = {}
    for (line, lemma), raw in zip(expected.items(), output.splitlines(), strict=True):
        rule, (name, axioms) = json.loads(raw)
        require(rule == line.partition(": ")[0] and name == "GMIR.EGraph." + lemma,
                "changed projection theorem")
        rules[rule] = dict(lemma=name, axioms=axioms)
    witnesses = rules.pop("witnesses")
    for rule, row in rules.items():
        row["profile"] = "i1 successor or UB" if rule == "brcond-not" else "flat integral, equal widths"
    rules["inttoptr-of-ptrtoint"]["requires"] = "recovered provenance equals original"
    require(initial == digest(source.read_text()), "changed projection source")
    return dict(source=initial, rules=rules, witnesses=witnesses)


EXTENSIONS = {
    "fpext-of-fpext: (G_FPEXT (G_FPEXT ?a)) => (G_FPEXT ?a)": "resizeExact",
    "fptrunc-of-fpext-narrow: (G_FPTRUNC (G_FPEXT ?a)) => (G_FPTRUNC ?a)": "resizeExact",
    "fptrunc-of-fpext-wide: (G_FPTRUNC (G_FPEXT ?a)) => (G_FPEXT ?a)": "resizeExact",
    "fptosi-of-fpext: (G_FPTOSI (G_FPEXT ?a)) => (G_FPTOSI ?a) ; poison-exact": "integerExact",
    "fptoui-of-fpext: (G_FPTOUI (G_FPEXT ?a)) => (G_FPTOUI ?a) ; poison-exact": "integerExact",
    "fptosisat-of-fpext: (G_FPTOSI_SAT (G_FPEXT ?a)) => (G_FPTOSI_SAT ?a)": "integerExact",
    "fptouisat-of-fpext: (G_FPTOUI_SAT (G_FPEXT ?a)) => (G_FPTOUI_SAT ?a)": "integerExact",
}


def extension_evidence():
    source = ROOT / "integration/EGraphExtension.lean"
    initial = digest(source.read_text())
    output = subprocess.check_output(["lake", "env", "lean", source], cwd=ROOT, timeout=90)
    proofs = {}
    expected = ("resizeExact", "integerExact", "preserved", "extensionWitnesses")
    for lemma, raw in zip(expected, output.splitlines(), strict=True):
        name, axioms = json.loads(raw)
        require(name == "GMIR.EGraph." + lemma, "changed extension theorem")
        proofs[name] = axioms
    rules = {line.partition(": ")[0]: dict(lemma="GMIR.EGraph." + lemma,
                                           requires="GMIR.EGraph.ExactExtension")
             for line, lemma in EXTENSIONS.items()}
    require(initial == digest(source.read_text()), "changed extension source")
    return dict(source=initial, proofs=proofs, rules=rules)


def byte_casts():
    """Exact integer inputs for the compiler's FP composition hooks."""
    a = ["in",0,8]
    for i, f, ext, trunc, cross in [
            ("SITOFP", "FPTOSI_SAT", "SEXT", "TRUNC_SSAT_S", ("FPTOUI_SAT",4,"TRUNC_SSAT_U")),
            ("UITOFP", "FPTOUI_SAT", "ZEXT", "TRUNC_USAT_U", ("FPTOSI_SAT",16,"ZEXT"))]:
        for outer, out, result in [("FPEXT",32,i), ("FPTRUNC",16,i), (f,8,None),
                                   (f,16,ext), (f,4,trunc), cross]:
            mid = 32 if outer == "FPTRUNC" else 16
            suffix = {4:"-narrow",8:"-same",16:"-wide"}[out] if outer.endswith("_SAT") else ""
            name = outer.lower().replace("_","") + "-of-" + i.lower() + suffix
            rhs = f"(G_{result} ?a)" if result else "?a"
            line = f"{name}: (G_{outer} (G_{i} ?a)) => {rhs}"
            src = ("G_" + outer,out,[("G_" + i,mid,[a])])
            dst = ("G_" + result,out,[a]) if result else a
            yield name, line, Graph().dag([8], ["true"], [(src,dst)])


def cast_evidence():
    source = ROOT / "integration/EGraphCasts.lean"
    initial = digest(source.read_text())
    output = subprocess.check_output(["lake", "env", "lean", source], cwd=ROOT, timeout=90)
    lemma, (axioms, dags) = json.loads(output)
    expected = {name:dag for name, _, dag in byte_casts()}
    require(lemma == "GMIR.EGraph.exactByte" and canonical(dags) == canonical(list(expected.values())),
            "changed byte conversion theorem")
    require(initial == digest(source.read_text()), "changed conversion source")
    return dict(source=initial, lemma=lemma, axioms=axioms, statements=expected)


def integer_trips():
    for inner in ("SITOFP", "UITOFP"):
        for outer in ("FPTOSI", "FPTOUI"):
            ext = "SEXT" if (inner,outer) == ("SITOFP","FPTOSI") else "ZEXT"
            for width, suffix, op in [(4,"narrow","TRUNC"), (8,"same",None), (16,"wide",ext)]:
                name = f"{outer.lower()}-of-{inner.lower()}-{suffix}"
                rhs = f"(G_{op} ?a)" if op else "?a"
                line = f"{name}: (G_{outer} (G_{inner} ?a)) => {rhs}"
                yield name, line, (inner == "SITOFP", outer == "FPTOSI", width)


def trip_evidence():
    source = ROOT / "integration/EGraphRoundTrip.lean"
    initial = digest(source.read_text())
    output = subprocess.check_output(["lake", "env", "lean", source], cwd=ROOT, timeout=90)
    proofs, cases = json.loads(output)
    require([p[0] for p in proofs] == ["GMIR.EGraph." + n for n in ("forward","exact","witnesses")],
            "changed integer conversion proofs")
    rules = {}
    for (name, _, (s,t,w)), case in zip(integer_trips(), cases, strict=True):
        # A signed source needs a signed destination. An unsigned source
        # needs a ninth bit when the result is signed.
        exact = (not s or t) and w >= 8 + int(t and not s)
        require(canonical(case) == canonical([s,[t,[w,exact]]]), "changed integer conversion theorem")
        row = dict(widths=[8,16,w], forward="proved", reverse="proved" if exact else "refuted")
        if not exact:
            row["counterexample"] = "80"
        rules[name] = row
    require(initial == digest(source.read_text()), "changed conversion source")
    return dict(source=initial, proofs=proofs, rules=rules)


def laws():
    source = ROOT / "integration/EGraphLaws.lean"
    initial = digest(source.read_text())
    output = subprocess.check_output(["lake", "env", "lean", source], cwd=ROOT, timeout=90)
    theorems = {}
    unreachable = {}
    for (line, lemma), raw in zip(LAWS.items(), output.splitlines(), strict=True):
        rule, (name, axioms) = json.loads(raw)
        require(rule == line.partition(": ")[0] and name == "GMIR.EGraph." + lemma,
                "changed universal theorem")
        group = unreachable if lemma == "notConstant" else theorems
        group[rule] = dict(lemma=name, axioms=axioms)
    require(initial == digest(source.read_text()), "changed theorem source")
    return dict(source=initial, theorems=theorems, unreachable=unreachable)


def widths(name):
    if name in ("select-bool","select-bool-not"):
        return (1,)
    if name in ("select-zext","select-sext","scmp-self","ucmp-self"):
        return WIDTHS[1:]
    # The signed literal +1 must be representable (SignedLiterals).
    return WIDTHS[1:] if name in ("smulo-overflow-one","sdiv-one","srem-one") else WIDTHS


def annotation(name, drops):
    if name.startswith("select-factor-") or name == "select-not":
        return " ; poison-exact"
    if not drops:
        return ""
    return " ; exact-defined: " + drops


def fold_patterns():
    x = "(G_SELECT ?c #a #b)"
    rhs = "(G_SELECT ?c $0 $1)"
    for op in ("add","sub","mul","and","or","xor","shl","lshr","ashr","smin","smax",
               "umin","umax","abds","abdu","uavgfloor","uavgceil","savgfloor","savgceil",
               "umulh","smulh","uaddsat","saddsat","usubsat","ssubsat","ushlsat","sshlsat",
               "rotl","rotr","clmul","clmulr","clmulh"):
        name = "select-fold-" + op
        yield name, f"(G_{op.upper()} {x} #d)", rhs, None
        if op in ("sub","usubsat","ssubsat","rotl","rotr"):
            yield name+"-l", f"(G_{op.upper()} #d {x})", rhs, None
    for pred in ("eq","ne","ult","ule","ugt","uge","slt","sle","sgt","sge"):
        yield "select-fold-icmp-"+pred, f"(G_ICMP:{pred} {x} #d)", rhs, None
    for op in ("abs","trunc","zext","sext","bswap","bitreverse","ctpop","ctlz","cttz","ctls",
               "trunc_ssat_s","trunc_ssat_u","trunc_usat_u"):
        yield "select-fold-"+op.replace("_",""), f"(G_{op.upper()} {x})", rhs, None


def fold_instances(name, lhs):
    # Quantify over the matched constants and expand both computed slots.
    # This proves the distribution law independently of the C++ folder.
    op = lhs.split()[0][1:]
    for w in WIDTHS:
        ws = [1,w,w] + ([w] if "#d" in lhs else [])
        c, a, b, *other = [["in",i,v] for i,v in enumerate(ws)]
        if op == "G_BSWAP" and w % 16:
            continue
        if op in ("G_CTPOP","G_CTLZ","G_CTTZ","G_CTLS"):
            results = [v for v in WIDTHS if 2**v > w]
        elif op.startswith("G_TRUNC"):
            results = [v for v in WIDTHS if v < w]
        elif op in ("G_SEXT","G_ZEXT"):
            results = [v for v in WIDTHS if v > w]
        else:
            results = [1 if op.startswith("G_ICMP:") else w]
        for out in results:
            def apply(x):
                args = other + [x] if name.endswith("-l") else [x] + other
                return op, out, args
            src = apply(("G_SELECT",w,[c,a,b]))
            dst = "G_SELECT",out,[c,apply(a),apply(b)]
            yield ws, w, out, src, dst


def permutation_patterns():
    for op in ("bswap", "bitreverse"):
        f = "G_" + op.upper()
        yield "ctpop-of-"+op, f"(G_CTPOP ({f} ?a))", "(G_CTPOP ?a)", None
        yield op+"-involution", f"({f} ({f} ?a))", "?a", None
        for bit in ("and", "or", "xor"):
            g = "G_" + bit.upper()
            name = f"hoist-{op}-{bit}"
            yield name, f"({g} ({f} ?a) ({f} ?b))", f"({f} ({g} ?a ?b))", None
            yield name+"-const", f"({g} ({f} ?a) #c)", f"({f} ({g} ?a $0))", None
    for op in ("rotl", "rotr"):
        f = "G_" + op.upper()
        for bit in ("and", "or", "xor"):
            g = "G_" + bit.upper()
            yield f"factor-{op}-{bit}", f"({g} ({f} ?a #k) ({f} ?b #k))", f"({f} ({g} ?a ?b) #k)", None
    for op, dual in (("ctlz","cttz"), ("cttz","ctlz")):
        yield op+"-of-bitreverse", f"(G_{op.upper()} (G_BITREVERSE ?a))", f"(G_{dual.upper()} ?a)", None


def permutation_instances(name, lhs, rhs):
    for w in WIDTHS:
        if "bswap" in name and w % 16:
            continue
        a, b, k = [["in",i,w] for i in range(3)]
        op, inner = [token[1:] for token in lhs.split()[:2]]
        if name.endswith("-involution"):
            yield [w], w, w, (op,w,[(op,w,[a])]), a
        elif name.endswith(("-of-bitreverse","-of-bswap")):
            for out in WIDTHS:
                if 2**out > w:
                    yield [w], w, out, (op,out,[(inner,w,[a])]), (rhs.split()[0][1:],out,[a])
        else:
            # Quantify over the constant too. For a hoisted literal, $0 is
            # its inverse image under this same involution.
            args = [k] if "#k" in lhs else []
            def perm(x):
                return inner, w, [x, *args]
            src = op, w, [perm(a), b if "#c" in lhs else perm(b)]
            dst = perm((op, w, [a, perm(b) if "#c" in lhs else b]))
            yield [w] * (2+len(args)), w, w, src, dst


def computed_patterns():
    yield "udiv-pow2-to-lshr", "(G_UDIV ?a #c)", "(G_LSHR ?a $0)", None
    yield "urem-pow2-to-and", "(G_UREM ?a #c)", "(G_AND ?a $0)", None
    yield "add-negconst", "(G_ADD ?a #c)", "(G_SUB ?a $0)", None
    yield "mul-negconst", "(G_MUL ?a #c)", "(G_SUB 0 (G_MUL ?a $0))", None
    yield "mul-pow2-to-shl", "(G_MUL ?a #c)", "(G_SHL ?a $0)", None
    yield "shl-to-mul", "(G_SHL ?a #k)", "(G_MUL ?a $0)", None
    yield "factor-shl-add", "(G_ADD (G_SHL ?a #k) (G_SHL ?b #k))", "(G_SHL (G_ADD ?a ?b) #k)", None
    yield "sext-of-trunc-to-sextinreg", "(G_SEXT (G_TRUNC ?a))", "(G_SEXT_INREG:$0 ?a)", None
    yield "sextinreg-to-shifts", "(G_SEXT_INREG ?a)", "(G_ASHR (G_SHL ?a $0) $0)", None
    yield "extract-to-trunc-lshr", "(G_EXTRACT ?a)", "(G_TRUNC (G_LSHR ?a $0))", None


def computed_instances(name):
    for w in WIDTHS:
        a, b = ["in",0,w], ["in",1,w]
        if name.endswith("-negconst"):
            if w == 1:
                continue
            # Quantifying over the matched literal proves the identity even
            # outside the hook's negative, non-minimum constant domain.
            zero = literal(w,0)
            neg = ("G_SUB",w,[zero,b])
            if name == "add-negconst":
                yield [w,w], None, w, ("G_ADD",w,[a,b]), ("G_SUB",w,[a,neg])
            else:
                yield [w,w], None, w, ("G_MUL",w,[a,b]), ("G_SUB",w,[zero,("G_MUL",w,[a,neg])])
            continue
        if name == "extract-to-trunc-lshr":
            for out in WIDTHS:
                for offset in range(1,w-out+1):
                    shifted = ("G_LSHR",w,[a,literal(w,offset)])
                    yield [w], offset, out, (f"G_EXTRACT:{offset}",out,[a]), ("G_TRUNC",out,[shifted])
            continue
        for k in range(0 if name in ("factor-shl-add","urem-pow2-to-and") else 1,w):
            amount = literal(w,k)
            shl = ("G_SHL",w,[a,amount])
            if name == "udiv-pow2-to-lshr":
                yield [w], k, w, ("G_UDIV",w,[a,literal(w,1 << k)]), ("G_LSHR",w,[a,amount])
            elif name == "urem-pow2-to-and":
                yield [w], k, w, ("G_UREM",w,[a,literal(w,1 << k)]), ("G_AND",w,[a,literal(w,(1 << k)-1)])
            elif name == "factor-shl-add":
                src = ("G_ADD",w,[shl,("G_SHL",w,[b,amount])])
                yield [w,w], k, w, src, ("G_SHL",w,[("G_ADD",w,[a,b]),amount])
            elif name in ("mul-pow2-to-shl","shl-to-mul"):
                mul = ("G_MUL",w,[a,literal(w,1 << k)])
                src, dst = (mul,shl) if name == "mul-pow2-to-shl" else (shl,mul)
                yield [w], k, w, src, dst
            else:
                ext = (f"G_SEXT_INREG:{k}",w,[a])
                if name == "sext-of-trunc-to-sextinreg":
                    yield [w], k, w, ("G_SEXT",w,[("G_TRUNC",k,[a])]), ext
                else:
                    shift = literal(w,w-k)
                    yield [w], k, w, ext, ("G_ASHR",w,[("G_SHL",w,[a,shift]),shift])


def piece_patterns():
    yield "extract-zero-to-trunc", "(G_EXTRACT:0 ?a)", "(G_TRUNC ?a)", None
    yield "unmerge-0-to-trunc", "(G_UNMERGE_VALUES:0 ?a)", "(G_TRUNC ?a)", None
    yield "merge-zero-to-zext", "(G_MERGE_VALUES ?a 0)", "(G_ZEXT ?a)", None
    for count in (2,3,4):
        names = "abcd"[:count]
        parts = " ".join(f"(G_UNMERGE_VALUES:{i} ?a)" for i in range(count))
        yield f"merge-of-unmerge-{count}", f"(G_MERGE_VALUES {parts})", "?a", None
        args = " ".join("?"+c for c in names)
        for i, c in enumerate(names):
            lhs = f"(G_UNMERGE_VALUES:{i} (G_MERGE_VALUES {args}))"
            yield f"unmerge-of-merge-{i}-of-{count}", lhs, "?"+c, " ".join(names.replace(c,""))


def piece_instances(name, drops):
    for w in WIDTHS:
        for reverse in (False,True):
            g = Graph()
            guard = ["true"]

            def pair(a,b):
                return (b,a) if reverse else (a,b)

            def split(a,n):
                g.nodes.append(["G_UNMERGE_VALUES",[w]*n,[a]])
                return [["n",len(g.nodes)-1,i] for i in range(n)]

            if name.endswith("-to-trunc"):
                for wide in WIDTHS:
                    if wide <= w:
                        continue
                    g = Graph()
                    a = ["in",0,wide]
                    if name.startswith("extract-"):
                        parts = [("G_EXTRACT:0",w,[a])]
                    else:
                        n, rem = divmod(wide,w)
                        if rem or n > 8:
                            continue
                        # Emit the truncation first in the reverse DAG.
                        if reverse:
                            g.visit(("G_TRUNC",w,[a]))
                        parts = split(a,n)
                    outputs = [pair(parts[0],("G_TRUNC",w,[a])), *((x,x) for x in parts[1:])]
                    yield wide, w, reverse, g.dag([wide],guard,outputs)
                continue
            if name == "merge-zero-to-zext":
                a = ["in",0,w]
                output = pair(("G_MERGE_VALUES",2*w,[a,literal(w,0)]),("G_ZEXT",2*w,[a]))
                yield w, 2*w, reverse, g.dag([w],guard,[output])
                continue
            n = int(name[-1])
            if not drops:
                a = ["in",0,n*w]
                output = pair(("G_MERGE_VALUES",n*w,split(a,n)),a)
                yield n*w, n*w, reverse, g.dag([n*w],guard,[output])
                continue
            args = [["in",i,w] for i in range(n)]
            slot = int(name.split("-")[3])
            parts = split(g.visit(("G_MERGE_VALUES",n*w,args)),n)
            if reverse:
                atoms = [["defined",w,ord(c)-ord("a")] for c in drops.split()]
                guard = atoms.pop()
                for atom in reversed(atoms):
                    guard = ["and",atom,guard]
            outputs = [pair(parts[slot],args[slot]), *((x,x) for x in parts if x != parts[slot])]
            yield w, w, reverse, g.dag([w]*n,guard,outputs)


def cast_patterns():
    yield "ctpop-of-zext", "(G_CTPOP (G_ZEXT ?a))", "(G_CTPOP ?a)", None
    for outer, inner, result in (("sitofp","sext","sitofp"), ("sitofp","zext","uitofp"),
                                 ("uitofp","zext","uitofp")):
        lhs = f"(G_{outer.upper()} (G_{inner.upper()} ?a))"
        yield f"{outer}-of-{inner}", lhs, f"(G_{result.upper()} ?a)", None
    for outer, inner in (("trunc","trunc"),("zext","zext"),("sext","sext"),("sext","zext")):
        lhs = f"(G_{outer.upper()} (G_{inner.upper()} ?a))"
        yield f"{outer}-of-{inner}", lhs, f"(G_{inner.upper()} ?a)", None
    for ext in ("zext","sext"):
        lhs = f"(G_TRUNC (G_{ext.upper()} ?a))"
        for suffix, rhs in (("same","?a"),("narrow","(G_TRUNC ?a)"),("wide",f"(G_{ext.upper()} ?a)")):
            yield f"trunc-of-{ext}-{suffix}", lhs, rhs, None
    for cast in ("trunc","zext","sext"):
        f = "G_" + cast.upper()
        for op in ("and","or","xor"):
            g = "G_" + op.upper()
            lhs = f"({g} ({f} ?a) ({f} ?b))"
            yield f"hoist-{cast}-{op}", lhs, f"({f} ({g} ?a ?b))", None
            lhs = f"({g} ({f} ?a) #c)"
            yield f"hoist-{cast}-{op}-const", lhs, f"({f} ({g} ?a $0))", None
    yield "zext-of-trunc-to-and", "(G_ZEXT (G_TRUNC ?a))", "(G_AND ?a $0)", None


def cast_instances(name, lhs, rhs):
    def valid(op, src, dst):
        return dst < src if op == "G_TRUNC" else dst > src

    outer, inner = [token[1:] for token in lhs.split()[:2]]
    for w in WIDTHS:
        a = ["in",0,w]
        for mid in WIDTHS:
            if not valid(inner,w,mid):
                continue
            arg = (inner,mid,[a])
            if outer == "G_CTPOP":
                for out in WIDTHS:
                    if 2**out > mid:
                        yield [w], mid, out, (outer,out,[arg]), (outer,out,[a])
                continue
            if outer in ("G_SITOFP","G_UITOFP"):
                op = rhs.split()[0][1:]
                for out in (16,32,64):
                    yield [w], mid, out, (outer,out,[arg]), (op,out,[a])
                continue
            if name.startswith("hoist-"):
                b = ["in",1,w]
                constant = name.endswith("-const")
                if constant and inner == "G_TRUNC":
                    # The hook sign extends the matched narrow literal.
                    c = ["in",1,mid]
                    recipe = ("G_SEXT",w,[c])
                else:
                    # Every admissible extension literal is the extension
                    # of its low bits. Quantify over all such bit patterns.
                    c = (inner,mid,[b])
                    recipe = ("G_TRUNC",w,[c]) if constant else b
                src = (outer,mid,[arg,c])
                dst = (inner,mid,[(outer,w,[a,recipe])])
                yield [w,mid if constant and inner == "G_TRUNC" else w], mid, mid, src, dst
                continue
            for out in WIDTHS:
                if not valid(outer,mid,out):
                    continue
                if name == "zext-of-trunc-to-and":
                    if w != out:
                        continue
                    dst = ("G_AND",w,[a,literal(w,(1 << mid)-1)])
                elif rhs == "?a":
                    if w != out:
                        continue
                    dst = a
                else:
                    op = rhs.split()[0][1:]
                    if not valid(op,w,out):
                        continue
                    dst = (op,out,[a])
                yield [w], mid, out, (outer,out,[arg]), dst


def patterns():
    for kind in ("u","s"):
        yield kind+"div-one", f"(G_{kind.upper()}DIV ?a 1)", "?a", None
        yield kind+"rem-one", f"(G_{kind.upper()}REM ?a 1)", "0", "a"
    for side, keep, drop in (("l","a","b"),("r","b","a")):
        op = "G_FSH" + side.upper()
        yield f"fsh{side}-self-to-rot{side}", f"({op} ?a ?a ?c)", f"(G_ROT{side.upper()} ?a ?c)", None
        yield f"fsh{side}-zero", f"({op} ?a ?b 0)", "?"+keep, drop
    yield "clmul-one", "(G_CLMUL ?a 1)", "?a", None
    yield "clmul-zero", "(G_CLMUL ?a 0)", "0", "a"
    yield "clmulr-zero", "(G_CLMULR ?a 0)", "0", "a"
    yield "clmulh-zero", "(G_CLMULH ?a 0)", "0", "a"
    yield "abds-from-max-min", "(G_SUB (G_SMAX ?a ?b) (G_SMIN ?a ?b))", "(G_ABDS ?a ?b)", None
    yield "abdu-from-max-min", "(G_SUB (G_UMAX ?a ?b) (G_UMIN ?a ?b))", "(G_ABDU ?a ?b)", None
    yield "abs-of-abs", "(G_ABS (G_ABS ?a))", "(G_ABS ?a)", None
    yield "abs-from-smax-neg", "(G_SMAX ?a (G_SUB 0 ?a))", "(G_ABS ?a)", None
    yield "abs-from-select-slt", "(G_SELECT (G_ICMP:slt ?a 0) (G_SUB 0 ?a) ?a)", "(G_ABS ?a)", None
    yield "abs-from-select-sgt", "(G_SELECT (G_ICMP:sgt ?a -1) ?a (G_SUB 0 ?a))", "(G_ABS ?a)", None
    yield "select-true", "(G_SELECT -1 ?a ?b)", "?a", None
    yield "select-false", "(G_SELECT 0 ?a ?b)", "?b", None
    yield "select-same", "(G_SELECT ?c ?a ?a)", "?a", "c"
    yield "select-not", "(G_SELECT (G_XOR ?c -1) ?a ?b)", "(G_SELECT ?c ?b ?a)", None
    yield "select-bool", "(G_SELECT ?c -1 0)", "?c", None
    yield "select-bool-not", "(G_SELECT ?c 0 -1)", "(G_XOR ?c -1)", None
    yield "select-sext", "(G_SELECT ?c -1 0)", "(G_SEXT ?c)", None
    yield "select-zext", "(G_SELECT ?c 1 0)", "(G_ZEXT ?c)", None
    yield "add-self", "(G_ADD ?a ?a)", "(G_MUL ?a 2)", None
    yield "uaddsat-ones", "(G_UADDSAT ?a -1)", "-1", "a"
    for pred, negated in (("eq","ne"),("ult","uge"),("ule","ugt"),("slt","sge"),("sle","sgt")):
        for p,q in ((pred,negated),(negated,pred)):
            yield "not-icmp-"+p, f"(G_XOR (G_ICMP:{p} ?a ?b) -1)", f"(G_ICMP:{q} ?a ?b)", None
    for p in ("eq","ne"):
        for op in ("xor","sub"):
            yield f"icmp-{p}-{op}-zero", f"(G_ICMP:{p} (G_{op.upper()} ?a ?b) 0)", f"(G_ICMP:{p} ?a ?b)", None
    for op in ("add","sub","mul","and","or","xor","smin","smax","umin","umax","abds","abdu",
               "uavgfloor","uavgceil","savgfloor","savgceil","umulh","smulh","uaddsat","saddsat",
               "usubsat","ssubsat","rotl","rotr","clmul","clmulr","clmulh"):
        f = "G_" + op.upper()
        name = "select-factor-" + op
        lhs = f"(G_SELECT ?c ({f} ?a ?x) ({f} ?a ?y))"
        yield name, lhs, f"({f} ?a (G_SELECT ?c ?x ?y))", None
        if op in ("sub","usubsat","ssubsat","rotl","rotr"):
            lhs = f"(G_SELECT ?c ({f} ?x ?a) ({f} ?y ?a))"
            yield name+"-r", lhs, f"({f} (G_SELECT ?c ?x ?y) ?a)", None
    for outer, inner, unit in (
        ("add","mul","1"), ("or","and","-1"), ("xor","and","-1"), ("and","or","0"),
        ("smax","smin","smax"), ("smin","smax","smin"),
        ("umax","umin","-1"), ("umin","umax","0"),
    ):
        name = f"factor-{inner}-{outer}"
        f, g = "G_" + inner.upper(), "G_" + outer.upper()
        yield name, f"({g} ({f} ?a ?b) ({f} ?a ?c))", f"({f} ?a ({g} ?b ?c))", None
        yield name+"-id", f"({g} ({f} ?a ?b) ?a)", f"({f} ?a ({g} ?b {unit}))", None
    for name, inverse, lhs, rhs in (
        ("sub-to-add-neg","add-neg-to-sub","(G_SUB ?a ?b)","(G_ADD ?a (G_SUB 0 ?b))"),
        ("neg-add","add-negs","(G_SUB 0 (G_ADD ?a ?b))","(G_ADD (G_SUB 0 ?a) (G_SUB 0 ?b))"),
        ("neg-mul","mul-neg","(G_SUB 0 (G_MUL ?a ?b))","(G_MUL ?a (G_SUB 0 ?b))"),
    ):
        yield name, lhs, rhs, None
        yield inverse, rhs, lhs, None
    yield "neg-neg", "(G_SUB 0 (G_SUB 0 ?a))", "?a", None
    yield "neg-sub", "(G_SUB 0 (G_SUB ?a ?b))", "(G_SUB ?b ?a)", None
    yield "xor-ones-to-sub", "(G_XOR ?a -1)", "(G_SUB -1 ?a)", None
    yield "usubsat-left-zero", "(G_USUBSAT 0 ?a)", "0", "a"
    for op in ("uaddo","saddo","usubo","ssubo","umulo","smulo"):
        f = "G_" + op.upper()
        yield op+"-overflow-zero", f"({f}:1 ?a 0)", "0", "a"
        if "sub" in op:
            yield op+"-overflow-self", f"({f}:1 ?a ?a)", "0", "a"
            continue
        if "mul" in op:
            yield op+"-overflow-one", f"({f}:1 ?a 1)", "0", "a"
        for slot in (0,1):
            yield f"{op}-comm-{slot}", f"({f}:{slot} ?a ?b)", f"({f}:{slot} ?b ?a)", None
    for op in ("uadd","sadd","usub","ssub"):
        for slot in (0,1):
            f = "G_" + op.upper()
            yield f"{op}e-no-carry-{slot}", f"({f}E:{slot} ?a ?b 0)", f"({f}O:{slot} ?a ?b)", None
    yield "uaddo-carry-from-icmp", "(G_ICMP:ult (G_ADD ?a ?b) ?a)", "(G_UADDO:1 ?a ?b)", None
    yield "umulh-one", "(G_UMULH ?a 1)", "0", "a"
    yield "uaddsat-assoc", "(G_UADDSAT (G_UADDSAT ?a ?b) ?c)", "(G_UADDSAT ?a (G_UADDSAT ?b ?c))", None
    yield "usubo-overflow-to-icmp", "(G_USUBO:1 ?a ?b)", "(G_ICMP:ult ?a ?b)", None
    for op in ("shl","lshr","ashr"):
        yield op + "-zero", f"(G_{op.upper()} ?a 0)", "?a", None
    for p, q in zip(("eq","ne","ugt","uge","ult","ule","sgt","sge","slt","sle"),
                    ("eq","ne","ult","ule","ugt","uge","slt","sle","sgt","sge"),strict=True):
        value = "-1" if p == "eq" or p.endswith(("le","ge")) else "0"
        yield "icmp-"+p+"-self", f"(G_ICMP:{p} ?a ?a)", value, "a"
        yield "icmp-"+p+"-swap", f"(G_ICMP:{p} ?a ?b)", f"(G_ICMP:{q} ?b ?a)", None
    for op in ("abdu","uaddsat","saddsat","usubsat","ssubsat","ushlsat","sshlsat","rotl","rotr"):
        yield op+"-zero", f"(G_{op.upper()} ?a 0)", "?a", None
    for op in ("smulh","umulh"):
        yield op+"-zero", f"(G_{op.upper()} ?a 0)", "0", "a"
    for op in ("abds","abdu","usubsat","ssubsat","scmp","ucmp"):
        yield op+"-self", f"(G_{op.upper()} ?a ?a)", "0", "a"
    for op in ("uavgfloor","uavgceil","savgfloor","savgceil"):
        yield op+"-self", f"(G_{op.upper()} ?a ?a)", "?a", None
    for op in ("add","sub","mul"):
        for sign in ("u","s"):
            name = sign + op + "o"
            yield name+"-0-to-"+op, f"(G_{name.upper()}:0 ?a ?b)", f"(G_{op.upper()} ?a ?b)", None
    for op in ("umin","umax","smin","smax"):
        f = "G_" + op.upper()
        dual = op[0] + ("max" if op[1:] == "min" else "min")
        yield op+"-absorb-"+dual, f"({f} ?a (G_{dual.upper()} ?a ?b))", "?a", "b"
        yield op + "-self", f"({f} ?a ?a)", "?a", None
        for rel in ("le","ge","lt","gt"):
            pred = op[0]+rel
            args = "?a ?b" if (op[1:] == "min") == (rel[0] == "l") else "?b ?a"
            yield op+"-from-select-"+pred, f"(G_SELECT (G_ICMP:{pred} ?a ?b) {args})", f"({f} ?a ?b)", None
        for arg, label, low in ([("smin","signed-min",True),("smax","signed-max",False)]
                                if op[0] == "s" else [("0","zero",True),("-1","ones",False)]):
            drops = low == (op[1:] == "min")
            yield op+"-"+label, f"({f} ?a {arg})", arg if drops else "?a", "a" if drops else None
    for op in ("abdu","abds","uavgfloor","savgfloor","uavgceil","savgceil","umulh","smulh","uaddsat","saddsat"):
        f = "G_" + op.upper()
        yield op + "-comm", f"({f} ?a ?b)", f"({f} ?b ?a)", None
    for op in ("smin","smax","umin","umax","add", "mul", "and", "or", "xor"):
        f = "G_" + op.upper()
        yield op + "-comm", f"({f} ?a ?b)", f"({f} ?b ?a)", None
        yield op + "-assoc", f"({f} ({f} ?a ?b) ?c)", f"({f} ?a ({f} ?b ?c))", None
    for op, arg in (("add","0"), ("sub","0"), ("mul","1"), ("and","-1"),
                    ("or","0"), ("xor","0")):
        suffix = {"0":"zero", "1":"one", "-1":"ones"}[arg]
        yield op + "-" + suffix, f"(G_{op.upper()} ?a {arg})", "?a", None
    for op in ("and", "or", "sub", "xor"):
        drops = op in ("sub", "xor")
        yield op + "-self", f"(G_{op.upper()} ?a ?a)", "0" if drops else "?a", "a" if drops else None
    for op in ("and", "mul", "or"):
        c = "-1" if op == "or" else "0"
        yield op + ("-ones" if c == "-1" else "-zero"), f"(G_{op.upper()} ?a {c})", c, "a"


def divrem_patterns():
    for sign in ("u","s"):
        for slot, op in enumerate(("div","rem")):
            name = f"{sign}divrem-{slot}-to-{sign}{op}"
            yield name, f"(G_{sign.upper()}DIVREM:{slot} ?a ?b)", f"(G_{(sign+op).upper()} ?a ?b)", None


def safe_divisors(w, signed):
    # All safe divisors through i3. At larger widths include
    # the high bit, minus two and the largest unsigned value.
    limit = 1 << w
    divisors = range(1,limit) if w <= 3 else (1,2,3,limit//2,limit-2,limit-1)
    for d in divisors:
        if not signed or d != limit-1:
            yield d


def remainder_patterns():
    for sign in ("u","s"):
        lhs = f"(G_SUB ?a (G_MUL (G_{sign.upper()}DIV ?a ?b) ?b))"
        yield f"{sign}rem-from-{sign}div", lhs, f"(G_{sign.upper()}REM ?a ?b)", None


def remainder_instances(lhs, rhs):
    div = lhs.split()[3][1:]
    rem = rhs.split()[0][1:]
    for w in WIDTHS:
        x = ["in",0,w]
        for d in safe_divisors(w,div == "G_SDIV"):
            y = literal(w,d)
            product = "G_MUL",w,[(div,w,[x,y]),y]
            src, dst = ("G_SUB",w,[x,product]), (rem,w,[x,y])
            for reverse in (False,True):
                pair = (dst,src) if reverse else (src,dst)
                yield w, d, reverse, Graph().dag([w],["true"],[pair])


def division_patterns():
    for op in ("udiv","urem","sdiv","srem"):
        lhs = f"(G_{op.upper()} (G_SELECT ?c #a #b) #d)"
        yield "select-fold-"+op, lhs, "(G_SELECT ?c $0 $1)", None


def division_instances(lhs):
    op = lhs.split()[0][1:]
    for w in WIDTHS:
        ws = [1,w,w]
        c, a, b = [["in",i,v] for i,v in enumerate(ws)]
        for d in safe_divisors(w,op.startswith("G_S")):
            def apply(x):
                return op,w,[x,literal(w,d)]
            src = apply(("G_SELECT",w,[c,a,b]))
            dst = "G_SELECT",w,[c,apply(a),apply(b)]
            for reverse in (False,True):
                pair = (dst,src) if reverse else (src,dst)
                yield w, d, reverse, Graph().dag(ws,["true"],[pair])


def divrem_instances(lhs, rhs):
    pair, index = lhs.split()[0][1:].split(":")
    slot = int(index)
    single = rhs.split()[0][1:]
    for w in WIDTHS:
        for d in safe_divisors(w,pair == "G_SDIVREM"):
            args = [["in",0,w],literal(w,d)]
            for reverse in (False,True):
                g = Graph()
                replacement = (single,w,args)
                if reverse:
                    g.visit(replacement)
                i = len(g.nodes)
                g.nodes.append([pair,[w,w],args])
                projected = ["n",i,slot]
                other = ["n",i,1-slot]
                change = (replacement,projected) if reverse else (projected,replacement)
                yield w, d, reverse, g.dag([w],["true"],[change,(other,other)])


def range_patterns():
    # Equality and inequality have no constant result at a positive width.
    for pred in ("ult","ule","ugt","uge","slt","sle","sgt","sge"):
        yield f"icmp-{pred}-range", f"(G_ICMP:{pred} ?a #c)", "$0", "a"


def range_statements(lhs, w):
    pred = lhs.split()[0].split(":")[1]
    low, high = ("smin","smax") if pred.startswith("s") else ("0","-1")
    bound = low if pred[1:] in ("lt","ge") else high
    result = "1" if pred.endswith("e") else "0"
    return statements(lhs.replace("#c",bound), result, "a", w)


def fact_patterns():
    for op, other in (("add","or"),("or","add"),("xor","or")):
        yield f"{op}-disjoint-to-{other}", f"(G_{op.upper()} ?a ?b)", f"(G_{other.upper()} ?a ?b)", None
    yield "and-mask-of-known-zeros", "(G_AND ?a #c)", "?a", None
    yield "or-mask-of-known-ones", "(G_OR ?a #c)", "?a", None


def fact_statements(lhs, rhs, w):
    if "#c" in lhs:
        # A matched constant is defined. Quantify over its value with sound
        # facts, including the exact masks (zero = ~c, one = c) used by llc.
        i = int(lhs.startswith("(G_OR"))
        guard = ["and",["masks",w,i,1-i,True],["defined",w,1]]
    else:
        guard = ["masks",w,0,1,False]
    for d in statements(lhs.replace("#c","?b"),rhs,None,w):
        yield dict(d,guard=guard)


ROUNDTRIP = "fptrunc-of-fpext-same"


def roundtrip_jobs():
    # Unlike the legacy floating comparison, this profile observes NaN bits.
    jobs = []
    for w, mid, snan in [(16,32,0x7c01), (16,64,0x7c01), (32,64,0x7f800001)]:
        x = ["in",0,w]
        cast = ("G_FPTRUNC",w,[("G_FPEXT",mid,[x])])
        for pair in [(cast,x),(x,cast)]:
            dag = Graph().dag([w], ["true"], [pair])
            jobs.append(dict(dag=dag, samples=[[sample(w,snan)]]))
    return jobs


def check_roundtrip(evidence):
    certs = replay(roundtrip_jobs(), evidence)
    require(all(c["status"] == "refuted" for c in certs), "missing bitwise refutation")
    return certs


def match(lines):
    by_name = {line.partition(": ")[0]:line for line in lines}
    require(len(by_name) == len(lines), "duplicate rule")
    for name, lhs, rhs, drops in (*patterns(), *cast_patterns(), *fold_patterns(), *permutation_patterns(), *piece_patterns(), *computed_patterns(), *range_patterns(), *fact_patterns(), *remainder_patterns(), *division_patterns(), *divrem_patterns()):
        expected = f"{name}: {lhs} => {rhs}" + annotation(name,drops)
        require(by_name.pop(name, None) == expected, "changed rule " + name)
    require(by_name.pop(ROUNDTRIP, None) == f"{ROUNDTRIP}: (G_FPTRUNC (G_FPEXT ?a)) => ?a",
            "changed rule " + ROUNDTRIP)
    for name, line, _ in (*byte_casts(), *integer_trips()):
        require(by_name.pop(name, None) == line, "changed rule " + name)
    for line in (*LAWS, *PROJECTIONS, *EXTENSIONS):
        name = line.partition(": ")[0]
        require(by_name.pop(name, None) == line, "changed rule " + name)
    return sorted(by_name)


def statements(lhs, rhs, drops, w):
    if "?c" in lhs and "G_SELECT" in lhs:
        names = [x for x in "cabxy" if "?" + x in lhs]
        ws = [1] + [w] * (len(names)-1)
    else:
        names = [x for x in "abc" if "?" + x in lhs]
        ws = [w] * len(names)

    def parse(text, width):
        tokens = iter(text.replace("(", "( ").replace(")", " )").split())

        def visit(result_width):
            token = next(tokens)
            if token == "(":
                op = next(tokens)
                if op.partition(":")[0] in ("G_UADDE","G_SADDE","G_USUBE","G_SSUBE"):
                    args = [visit(w), visit(w), visit(1)]
                elif op in ("G_FSHL","G_FSHR"):
                    args = [visit(w), visit(w), visit(w)]
                elif op == "G_SELECT":
                    args = [visit(1), visit(w), visit(w)]
                elif op == "G_ABS":
                    args = [visit(w)]
                elif op in ("G_ZEXT","G_SEXT"):
                    args = [visit(1)]
                elif op.startswith("G_ICMP:"):
                    args = [visit(w),visit(w)]
                    result_width = 1
                else:
                    args = [visit(result_width),visit(result_width)]
                node = op, result_width, args
                require(next(tokens) == ")", "arity")
                return node
            if token.startswith("?"):
                i = names.index(token[1:])
                return ["in", i, ws[i]]
            if token in ("smin","smax"):
                return literal(w, (1 << (w-1)) - (token == "smax"))
            return literal(result_width, int(token))

        result = visit(width)
        require(next(tokens, None) is None, "trailing tokens")
        return result

    head = lhs.split()[0]
    width = 1 if head.startswith("(G_ICMP:") or lhs.startswith("(G_XOR (G_ICMP:") else w
    a = parse(lhs,width)
    b = parse(rhs,1 if head.endswith(":1") and not rhs.split()[0].endswith(":1") else width)
    guard = ["true"]
    if drops:
        index = names.index(drops)
        guard = ["defined",ws[index],index]
    carry = head == "(G_ICMP:ult" and b[0] == "G_UADDO:1"
    if carry or head.endswith((":0",":1")):
        # Rewriting either projection must leave the other observation intact.
        _, slot = (b if carry else a)[0].split(":")
        slot = int(slot)
        for reverse in (False,True):
            g = Graph()
            def visit(tree):
                if isinstance(tree,list) or not tree[0].endswith((":0",":1")):
                    return g.visit(tree)
                opcode, index = tree[0].split(":")
                require(int(index) == slot, "mismatched result slots")
                g.nodes.append([opcode,[w,1],tree[2]])
                return ["n",len(g.nodes)-1,slot]
            src, dst = (visit(t) for t in ((b,a) if reverse else (a,b)))
            if carry:
                # Couple the compared sum to the wrapped result of UADDO.
                total = g.visit(a[2][0])
                wrapped = ["n",(src if reverse else dst)[1],0]
                pair = (wrapped,total) if reverse else (total,wrapped)
                yield g.dag(ws,guard,[(src,dst),pair])
                continue
            original = dst if reverse else src
            other = ["n",original[1],1-slot]
            yield g.dag(ws,guard if reverse else ["true"],[(src,dst),(other,other)])
        return
    yield Graph().dag(ws, ["true"], [(a,b)])
    yield Graph().dag(ws, guard, [(b,a)])


def inventory():
    binary = OUT / "plugin/bin/llc"
    dump = subprocess.run([binary, "-mtriple=amdgcn-amd-amdhsa", "-x", "mir",
                           "-run-pass=gisel-egraph-combiner", "-gisel-egraph-print-rules",
                           "-o", "/dev/null", "-"], input="---\nname: f\nbody: |\n  bb.0:\n...\n",
                          capture_output=True, text=True, check=True, timeout=30).stderr
    rules, marker, canonicalizations = dump.partition(
        "# Enforced by canonicalization, not applied as rules:\n")
    require(marker and len(rules.splitlines()) == 523 and
            len(canonicalizations.splitlines()) == 55, "unexpected rule inventory")
    check_fold_dump(rules.splitlines())
    lines = rules.splitlines() + canonicalizations.splitlines()
    static = {line.partition(": ")[0] for line in canonicalizations.splitlines()}
    unsupported = sorted(set(match(lines)) - fold_signatures().keys())
    jobs = []
    rows = []
    for name, lhs, rhs, drops in patterns():
        for w in widths(name):
            for direction, d in zip(("forward","reverse"), statements(lhs,rhs,drops,w), strict=True):
                rows.append(dict(rule=name,width=w,direction=direction,
                                 canonicalization=name in static))
                jobs.append(d)
    mixed = [(name, cast_instances(name,lhs,rhs)) for name,lhs,rhs,_ in cast_patterns()]
    mixed.extend((name, fold_instances(name,lhs)) for name,lhs,_,_ in fold_patterns())
    mixed.extend((name, permutation_instances(name,lhs,rhs)) for name,lhs,rhs,_ in permutation_patterns())
    for name, instances in mixed:
        for ws, mid, out, src, dst in instances:
            for direction, pair in (("forward",(src,dst)),("reverse",(dst,src))):
                rows.append(dict(rule=name,width=out,inputWidth=ws[1] if name.startswith("select-fold-") else ws[0],
                                 intermediateWidth=mid,
                                 direction=direction,canonicalization=name in static))
                jobs.append(Graph().dag(ws, ["true"], [pair]))
    for name, _, _, drops in piece_patterns():
        for src, dst, reverse, dag in piece_instances(name,drops):
            rows.append(dict(rule=name,width=dst,inputWidth=src,
                             direction="reverse" if reverse else "forward",canonicalization=name in static))
            jobs.append(dag)
    for name, *_ in computed_patterns():
        for ws, parameter, out, src, dst in computed_instances(name):
            for direction, pair in (("forward",(src,dst)),("reverse",(dst,src))):
                rows.append(dict(rule=name,width=out,inputWidth=ws[0],parameter=parameter,
                                 direction=direction,canonicalization=name in static))
                jobs.append(Graph().dag(ws, ["true"], [pair]))
    for name, lhs, _, _ in range_patterns():
        for w in WIDTHS:
            for direction, d in zip(("forward","reverse"), range_statements(lhs,w), strict=True):
                rows.append(dict(rule=name,width=1,inputWidth=w,direction=direction,
                                 canonicalization=name in static))
                jobs.append(d)
    for name, lhs, rhs, _ in fact_patterns():
        # The disjoint hook excludes all-zero operands. At width one
        # there are no two disjoint nonzero values.
        for w in WIDTHS if "#c" in lhs else WIDTHS[1:]:
            for direction, d in zip(("forward","reverse"), fact_statements(lhs,rhs,w), strict=True):
                rows.append(dict(rule=name,width=w,direction=direction,
                                 canonicalization=name in static))
                jobs.append(d)
    for name, lhs, rhs, _ in (*remainder_patterns(), *division_patterns(), *divrem_patterns()):
        if name.startswith("select-fold-"):
            instances = division_instances(lhs)
        elif "-from-" in name:
            instances = remainder_instances(lhs,rhs)
        else:
            instances = divrem_instances(lhs,rhs)
        for w, d, reverse, dag in instances:
            rows.append(dict(rule=name,width=w,divisor=d,
                             direction="reverse" if reverse else "forward",canonicalization=name in static))
            jobs.append(dag)
    return digest(dump), unsupported, rows, jobs


def witness_inputs(rule, widths):
    if "-disjoint-to-" in rule:
        w = widths[0]
        return [sample(w,1,-2), sample(w,2,-3)]
    if "-mask-of-known-" in rule:
        w = widths[0]
        return [sample(w,1,-2,1), sample(w,1,-2,1)]
    # The negation identities are unconditional, but zero would not match
    # the hook. Minus one is negative and non-minimal at every admitted width.
    values = [sample(w,0) for w in widths]
    if rule in ("add-negconst","mul-negconst"):
        values[1] = sample(widths[1],-1)
    return values


def check_witnesses(rows, jobs):
    # Exhibit a defined input separately for each guard and orientation.
    for i in range(0,len(jobs),64):
        items = [dict(dag=d, samples=[witness_inputs(r["rule"],d["inputs"])])
                 for r,d in zip(rows[i:i+64],jobs[i:i+64],strict=True)]
        for item, result in zip(items, call("evalBatch",items), strict=True):
            witness, = result["rows"]
            outputs = witness["outputs"]
            require(witness["guard"] is True and witness["refines"] is True and
                    len(outputs) == len(item["dag"]["outputs"]) and
                    all(type(x) is str and x == y and x and all(c in "0123456789abcdef" for c in x)
                        for x,y in outputs), "missing defined witness")


def validate(graph, recheck=False):
    require(graph.get("scope") == SCOPE, "wrong e-graph scope")
    dump, unsupported, rows, jobs = inventory()
    require(graph["dump"] == dump and graph["unsupported"] == unsupported, "wrong e-graph dump")
    require(canonical(graph["laws"]) == canonical(laws()), "changed universal evidence")
    require(canonical(graph["byteCasts"]) == canonical(cast_evidence()), "changed byte casts")
    require(canonical(graph["integerTrips"]) == canonical(trip_evidence()), "changed integer round trips")
    require(canonical(graph["projections"]) == canonical(projection_evidence()), "changed projections")
    require(canonical(graph["extensions"]) == canonical(extension_evidence()), "changed exact extensions")
    require(canonical(graph["foldHooks"]) == canonical(fold_evidence()), "changed fold evidence")
    require(graph["refuted"].keys() == {ROUNDTRIP}, "changed refuted rules")
    check_roundtrip(graph["refuted"][ROUNDTRIP])
    for row, proof in zip(rows, graph["checks"], strict=True):
        require(all(canonical(proof[k]) == canonical(v) for k,v in row.items()),
                "e-graph mapping")
    check(jobs, graph["checks"])
    if recheck:
        check_witnesses(rows, jobs)
        expected = [dict(row, **proof) for row, proof in zip(rows, prove(jobs), strict=True)]
        require(canonical(expected) == canonical(graph["checks"]), "changed e-graph proof")
    return len(rows)


def report():
    path = OUT / "egraph.json"
    path.unlink(missing_ok=True)
    initial = proof_identity()
    dump, unsupported, rows, jobs = inventory()
    refutation = issue(roundtrip_jobs())
    check_roundtrip(refutation)
    check_witnesses(rows, jobs)
    proofs = prove(jobs, run_chunk=partial(checkpoint, OUT/"history.sqlite3", initial))
    for row, p in zip(rows,proofs,strict=True):
        row.update(p)
    require(initial == proof_identity(), "checker changed during e-graph replay")
    evidence = laws()
    casts = cast_evidence()
    trips = trip_evidence()
    projections = projection_evidence()
    extensions = extension_evidence()
    hooks = fold_evidence()
    path.write_bytes(canonical(dict(scope=SCOPE, dump=dump, **initial,
                                    unsupported=unsupported, foldHooks=hooks, checks=rows, laws=evidence, byteCasts=casts,
                                    integerTrips=trips, projections=projections, extensions=extensions,
                                    refuted={ROUNDTRIP: refutation})))
    covered = (len({r["rule"] for r in rows}) + len(evidence["theorems"]) + len(casts["statements"])
               + len(trips["rules"]) + len(projections["rules"]) + len(extensions["rules"]))
    unreachable = len(evidence["unreachable"])
    print("e-graph", covered, "/", covered + unreachable + 1 + len(unsupported) + len(hooks["witnesses"]), "entries,",
          len(hooks["witnesses"]), "additional fold hooks with", len(hooks["proofs"]), "typed witnesses,",
          len(rows), "directions,", len(evidence["theorems"]), "universal laws,",
          len(casts["statements"]), "byte casts,", len(trips["rules"]), "integer round trips,",
          len(projections["rules"]), "projections,", len(extensions["rules"]), "conditional extensions,",
          unreachable, "unreachable, 1 refuted")


if __name__ == "__main__":
    report()
