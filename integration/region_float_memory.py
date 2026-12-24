"""Functions with floating-point sites and sequential memory: import, echo and Lean text (Phase 2.9, D2). Trusted part.

`FPMemoryProgram` is the program of GMIR/FPMemory.lean. Its accesses are the effects of region_memory.py, and its other
instructions are the ones of region_float.py. No rule is new here: region_float_access.py has already written each
floating-point load and store as an access of bits and a conversion.

The claims are `FPMemoryProgram.Refines` and `FPMemoryProgram.Refuted`, for each `FPEnv` and the memory contract of
region_memory.py. The contract keeps its assumption: one execution context, and no other agent changes or sees the memory.

A function whose operations have no choice does not need this class. `region_float.projected` gives it the integer
instructions, and region_memory.py decides it in the production path. The production path has no rule for a function with a
site and a memory effect, so it gives no verdict there.
"""
import float_env
from float_format import Gap
import region_float
import region_memory
from region_float import FPProgram, Unsupported, echo_fp, lean_fp
from region_graph import architecture, graph_of
from region_memory import MemoryProgram, echo_effect, lean_effect
from region_program import echo_term, lean_list, lean_term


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
    return [FPMemoryProgram(g, memory) for g in graphs], memory
