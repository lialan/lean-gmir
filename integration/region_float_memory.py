"""Functions with floating-point sites and memory accesses: the programs and the Lean text (Phase 2.9, D2). Trusted part.

`region_memory.programs` selects `FPMemoryProgram` for both sides if one of them has a floating-point site. An access has the
meaning of region_memory.py, and a site has the one of region_float.py. This file joins the two and gives no other meaning.

The claim is `GMIR.FPMemoryProgram.Refines` (GMIR/FPMemory.lean): it holds for each `FPEnv`, as `GMIR.FPProgram.Refines` does. A
refutation is `GMIR.FPMemoryProgram.RefutedIdle` (GMIR/FPMemoryRefute.lean): the claim is false for each `FPEnv` in which a rewrite flag of
one instruction alone permits nothing. Both compare the registers and the bytes of one execution.

A `MemoryComposition/v1` can have a step with the rule `fp`. Its field `fp` has the rule of region_float.py and the fields of this
rule. Each other step is a step of `MemorySim`, and `FPMemoryStep.memory` carries it over. RULES has the rules that a step can name. The
others need a constant of the old side, which a memory composition does not have.

These have no verdict:

* an operation with a range of its operands (region_partial.py) next to a site, because no theorem has both,
* a selection of the results of a flag (`composition.selection`), because `FPProgram.Refines.chosen` has no counterpart here.
"""
import float_env
from float_format import Gap
import region_float
import region_memory
from region_graph import architecture, graph_of, little_endian
from region_choice import is_site, lean_site
from region_core.canon import require
from region_float import FPProgram, echo_fp, fp_step, is_fp, lean_fp
from region_memory import DECIDE, MemoryProgram, echo_effect, lean_effect
from region_partial import REASON, needs_check
from region_program import Unsupported, echo_term, lean_inst, lean_list, lean_term

# The rule of a step -> the fields that the step has in addition.
RULES = {"site": (), "relax": (), "mark": (), "rewrite": (), "old": (), "new": (), "extend": (),
         "truncate": ("operand", "mate"), "twin": ("first", "mate"), "recanon": ("operand", "mate")}


class FPMemoryProgram(MemoryProgram, FPProgram):
    """One side as `GMIR.FPMemoryProgram`. MemoryProgram reads an access, and FPProgram each other instruction.

    The graph is a result of `region_float.with_sites`.
    """

    def echo(self):
        """The value that `FPMemoryProgram.json` prints."""
        def row(i):
            return dict(access=echo_effect(i[1])) if i[0] == "access" else echo_fp(i)
        return dict(schema="LeanFPMemoryProgram/v1", blocks=[
            dict(insts=[row(i) for i in insts], term=echo_term(term)) for insts, term in self.blocks])

    def lean(self):
        def row(i):
            return f".access {lean_effect(i[1])}" if i[0] == "access" else f".fp ({lean_fp(i)})"
        blocks = [f"⟨{lean_list(map(row, insts))}, {lean_term(term)}⟩" for insts, term in self.blocks]
        return f"⟨{lean_list(blocks)}, by decide +kernel, by decide +kernel⟩"

    def at(self, env):
        """`FPMemoryProgram.at`: the program that `run` can execute."""
        return region_float.Compiled([([i if i[0] == "access" else region_float.compiled(i, env) for i in insts], term)
                                      for insts, term in self.blocks])


def sites_of(text, name, side, other):
    """The graph of one side with a site for each operation with a choice."""
    try:
        modes = float_env.read(text, name)
    except Gap as exc:
        modes = str(exc)
    graph = region_float.with_sites(graph_of(text, name, side, other=lambda: other).doc, modes,
                                    region_float.environment(text, name), architecture(text) == "amdgcn")
    if any(ins["opKey"].startswith((region_float.HOLE, region_float.OTHER, region_float.PICK)) for ins in graph["instrs"]):
        raise Unsupported("fp-flags")  # The claim has no rule for a rewrite flag.
    return graph


def pair_of(texts, name):
    """Both sides of a claim from the raw snapshots, and the memory contract that the two graphs give."""
    old, new = texts
    graphs = [sites_of(old, name, "old", new), sites_of(new, name, "new", old)]
    memory = region_memory.memory_contract(graphs, ())
    if memory is None:
        raise Unsupported("no memory effect")
    order = little_endian(old)
    if order is None or little_endian(new) != order:
        raise Unsupported("unmodeled-byte-order")
    memory["layout"] = region_memory.LAYOUT if order else region_memory.BIG
    return [FPMemoryProgram(g, memory) for g in graphs], memory


def require_total(sides):
    """No theorem has an operation with a range next to a site."""
    if needs_check(*sides.values()):
        raise Unsupported(REASON + "an operation with a range next to a floating-point site and a memory access")


def definition(name, inst):
    """The Lean definition of an instruction without an access, and the instruction in the list of an `FPMemoryBlock`."""
    if is_fp(inst):
        return f"def {name} : FPInst := {lean_fp(inst)}", f".fp {name}"
    if is_site(inst):
        return f"def {name} : ChoiceInst := {lean_site(inst)}", f".fp (.base {name})"
    return f"def {name} : Inst := {lean_inst(inst)}", f".fp (.base (.det {name}))"


def listed(rows):
    """Named instructions (name, kind) as a list of `FPInst`."""
    texts = {"fp": "{}", "site": ".base {}", "pure": ".base (.det {})"}
    require(all(kind in texts for _, kind in rows), "memory step kind")
    return lean_list(texts[kind].format(n) for n, kind in rows)


def site_step(step, insts, rows, facts, at):
    """The proof of a step with the rule `fp`, and the facts after it.

    `insts` has the instructions of each side, `rows` their names and kinds, and `at` the relations before and after the step.
    """
    given = step["fp"]
    require(type(given) is dict and given.get("rule") in RULES and given.keys() == {"rule", *RULES[given["rule"]]}, "memory step site")
    # `region_float.fp_step` reads a step of a `Composition/v1`.
    inner = dict(kind="site") if given["rule"] == "site" else dict(given, kind="float")
    proof, then = fp_step(dict(inner, old=step["old"], new=step["new"], to=step["to"]), insts["old"], insts["new"], facts)
    before, memory, target, after = at
    return (f"FPMemoryStep.sites (env := env) (D := {before}) (D' := {target}) (J := {memory}) (J' := {after}) "
            f"(A := {listed(rows['old'])}) (B := {listed(rows['new'])}) ({proof.replace('.', 'FPSim.', 1)}) {DECIDE}"), then


def refutation(traps):
    """The theorem for `witness`. `traps` ("true" or "false") says if the new side has undefined behavior."""
    return f"theorem top : old.RefutedIdleOn contract new (EntryContract.Holds inputs) := FPMemoryProgram.refutedOn_of_refutes (w := witness) (trap := {traps}) legal {DECIDE}"
