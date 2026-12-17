"""Convert acyclic, side-effect-free machine control flow to guarded values."""
import re

from mir import REGISTER, TYPE, bindings
from slices import OUTPUT, RETURN, check

LABEL = re.compile(r"bb\.(\d+)[^:]*:")
BRANCH = re.compile(r"G_BR %bb\.(\d+)")
COND = re.compile(rf"G_BRCOND ({REGISTER})\(([is]1)\), %bb\.(\d+)")
PHI = re.compile(rf"({REGISTER}):_\({TYPE}\) = G_PHI (.+)")


def flatten(lines):
    blocks = {}
    for line in lines:
        if label := LABEL.fullmatch(line):
            check(label[1] not in blocks, "duplicate block")
            blocks[label[1]] = []
            block = blocks[label[1]]
        else:
            check(blocks, "expected machine block")
            block.append(line)
    check(1 <= len(blocks) <= 64, "CFG block limit")
    keys = list(blocks)
    edges, preds, returns, code = {}, {k:set() for k in blocks}, {}, {}
    defined = set()
    for i, (key, body) in enumerate(blocks.items()):
        successors = None
        if body and body[0].startswith("successors:"):
            successors = set()
            for entry in body.pop(0).partition(":")[2].split(","):
                m = re.fullmatch(r"%bb\.(\d+)(?:\(0x[\da-fA-F]+\))?", entry.strip())
                check(m, "bad successor")
                successors.add(m[1])
        if body and body[0].startswith("liveins:"):
            check(i == 0, "non-entry physical live-in")
            body.pop(0)
        outputs = {}
        if body and re.fullmatch(RETURN, body[-1]):
            returns[key] = body.pop(), outputs
            destinations = []
        else:
            target = keys[i+1] if i+1 < len(keys) else None
            if body and (jump := BRANCH.fullmatch(body[-1])):
                target = jump[1]
                body.pop()
            destinations = [target]
            cond = None
            if body and (branch := COND.fullmatch(body[-1])):
                cond = branch[1], branch[2]
                destinations.insert(0, branch[3])
                body.pop()
            edges[key] = cond, destinations
        check(successors is None or set(destinations) == successors, "inconsistent CFG successors")
        for dest in destinations:
            check(dest in blocks, "unknown CFG destination")
            preds[dest].add(key)
        code[key] = []
        seen_non_phi = False
        copied = set()
        for line in body:
            if PHI.fullmatch(line):
                check(not seen_non_phi, "PHI after non-PHI")
            else:
                seen_non_phi = True
            if key in returns and (out := OUTPUT.fullmatch(line)):
                check(out[1] not in outputs, "duplicate return copy")
                outputs[out[1]] = out[2], out[3]
                copied.add(out[2])
                continue
            check(not outputs or "$" not in line, "physical use after return copy")
            lhs, eq, rhs = line.partition(" = ")
            check(eq and not re.search(r"::|\bG_[SU](?:DIV|REM)|\bG_BR", line),
                  "CFG needs pure, non-trapping instructions")
            defs = bindings(lhs)
            for name, _ in defs:
                check(name not in defined, "multiple SSA definitions")
                # Moving a return copy to the exit must not hide a forward use.
                check(name not in copied, "return copy before definition")
                defined.add(name)
            code[key].append((line, defs, rhs))

    # Expand the paths with fresh SSA names. A SELECT only observes its
    # chosen value, so poison on the untaken path cannot taint a return.
    result, visited = ["bb.0:"], set()
    visits = 0

    def walk(key, path, env):
        nonlocal visits
        visits += 1
        check(key not in path, "cyclic CFG")
        check(visits <= 128, "CFG path expansion limit")
        visited.add(key)
        env = env.copy()
        incoming = env.copy()

        def read(reg, table):
            check(reg in table, "non-dominating definition " + reg)
            return table[reg]

        for line, defs, rhs in code[key]:
            if phi := PHI.fullmatch(line):
                values = {}
                for item in re.split(r", (?=%(?!bb\.))", phi[3]):
                    m = re.fullmatch(rf"({REGISTER})\({TYPE}\), %bb\.(\d+)", item)
                    check(m and m[2] == phi[2] and m[3] not in values, "invalid PHI incoming value")
                    values[m[3]] = m[1]
                check(path and values.keys() == preds[key], "incomplete PHI predecessors")
                rhs = f"COPY {read(values[path[-1]], incoming)}({phi[2]})"
            else:
                check("$" not in rhs or (not path and re.fullmatch(r"COPY \$\w+", rhs)),
                      "physical register inside CFG")
                rhs = re.sub(REGISTER, lambda m: read(m[0], env), rhs)
            lhs = []
            for j,(name,ty) in enumerate(defs):
                env[name] = f"%p{len(result)}_{j}"
                lhs.append(f"{env[name]}:_({ty})")
            result.append(", ".join(lhs)+" = "+rhs)
        if key in returns:
            ret, outputs = returns[key]
            check(outputs, "missing CFG return value")
            return ret, {p:(read(reg,env),ty) for p,(reg,ty) in outputs.items()}
        cond, dest = edges[key]
        then_ret, yes = walk(dest[0], path+[key], env)
        if cond is None:
            return then_ret, yes
        else_ret, no = walk(dest[1], path+[key], env)
        check(then_ret == else_ret and yes.keys() == no.keys(), "different CFG return boundaries")
        merged = {}
        for p,(a,ty) in yes.items():
            b, other = no[p]
            check(ty == other, "different CFG return types")
            name = f"%select{len(result)}"
            result.append(f"{name}:_({ty}) = G_SELECT {read(cond[0],env)}({cond[1]}), {a}, {b}")
            merged[p] = name,ty
        return then_ret, merged

    ret, outputs = walk(keys[0], [], {})
    check(visited == blocks.keys(), "unreachable blocks")
    result.extend(f"{p} = COPY {reg}({ty})" for p,(reg,ty) in outputs.items())
    return result + [ret]
