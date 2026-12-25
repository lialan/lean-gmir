"""Edge obligations for aligned GMIR programs, shared by composition and replay.

Block and register numbers are those of the simulation, before undoing any
relabeling. A slot identifies a branch outcome (true first), including when
both targets coincide. The postcondition comes from the last step of this predecessor, or
from its entry for an empty block. Each memory case has its own such proof.
"""
from collections import defaultdict

from region_core.canon import canonical, require
from region_core.graph import cfg
from region_joins import edges


def exchanged(before, after):
    """A unique pairing of opposite slots by their successor blocks."""
    return (before[0] == after[0] == "brcond" and before[2] != before[4]
            and (before[2], before[4]) == (after[4], after[2]))


def obligations(old, new, proof=None):
    """Enumerate all aligned transfers, including distinct outcomes to one block."""
    from region_program import echo_inst

    successors = [[target for target, _, _ in edges(term)] for _, term in old.blocks]
    require(successors and all(0 <= t < len(successors) for row in successors for t in row),
            "composition.edgeProofs target range")
    roles = defaultdict(list)
    for loop in cfg.loops(0, successors)[0]:
        header = loop["header"]
        for kind, incoming in (("init", loop["entries"]), ("backedge", loop["latches"])):
            for b in incoming:
                roles[b, header].append([kind, header])
        for edge in loop["exits"]:
            roles[edge].append(["exit", header])

    rows = []
    for b, ((_, before), (_, after)) in enumerate(zip(old.blocks, new.blocks, strict=True)):
        left, right = edges(before), edges(after)
        require(before[0] == after[0], "composition.edgeProofs terminator")
        swap = exchanged(before, after)
        if proof and len(left) == 2 and before[2] == before[4] == after[2] == after[4]:
            steps = proof["blocks"][b]["steps"]
            post = steps[-1]["to"] if steps else proof["gamma"][b]
            swap = [before[1], after[1]] in proof["relations"][post].get("flips", [])
        block = []
        for slot, (target, phis, guard) in enumerate(left):
            other = 1 - slot if swap else slot
            dest, incoming, condition = right[other]
            require(target == dest, "composition.edgeProofs successor")
            block.append(dict(predecessor=b, slot=slot, targetSlot=other, successor=target,
                              guard=guard, targetGuard=condition, duties=roles[b, target],
                              oldPhi=list(map(echo_inst, phis)), newPhi=list(map(echo_inst, incoming))))
        rows.append(block)
    return rows


def check(doc, sides):
    """Require exact coverage, including the empty outgoing list at a return."""
    expected = obligations(sides["old"], sides["new"], doc if "names" in doc else None)
    require(canonical(doc.get("edgeProofs")) == canonical(expected), "composition.edgeProofs")


def jump(out, doc, sides, b, tag, post, memory=None):
    """Produce the proof consumed by BlockSim.mk or its choice, FP and memory counterparts."""
    from region_program import lean_inst, lean_list, lean_term

    old, new = (sides[s].blocks[b][1] for s in ("old", "new"))
    left, right = edges(old), edges(new)
    proofs = []
    for row in doc["edgeProofs"][b]:
        slot, target = row["slot"], row["successor"]
        xs = lean_list(map(lean_inst, left[slot][1]))
        ys = lean_list(map(lean_inst, right[row["targetSlot"]][1]))
        claim = f"edgeOK {post} {xs} {ys} (G {target})"
        if memory:
            given = memory
            if row["guard"]:
                _, c, taken = row["guard"]
                given = f"({memory}.taken {c} {str(taken).lower()})"
            claim = f"EdgeContract.memoryEdge {post} {given} {xs} {ys} (G {target}) (L {target})"
        proofs.append(f"edge_{tag}_{slot}")
        out.append(f"theorem {proofs[-1]} : {claim} = true := (by decide +kernel)")

    head = f"memoryTermOK contract G L {post} {memory}" if memory else f"termOK G {post}"
    rule = "(by decide +kernel)"  # Return tag, live observations and memory closure.
    if proofs:
        if len(proofs) == 1:
            lemma = "memoryDirect" if memory else "direct"
        else:
            swapped = doc["edgeProofs"][b][0]["targetSlot"] == 1
            if memory:
                lemma = "memoryExchanged" if swapped else "memoryBranch"
            else:
                lemma = "exchanged" if swapped else "branch"
            proofs.insert(0, "(by decide +kernel)")
        rule = f"EdgeContract.{lemma} " + " ".join(proofs)
    name = f"jump_{tag}"
    out.append(f"theorem {name} : {head} ({lean_term(old)}) ({lean_term(new)}) = true := {rule}")
    return name
