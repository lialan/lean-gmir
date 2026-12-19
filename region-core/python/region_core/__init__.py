"""Region extraction shared by every front end.

Nothing here reads MIR text, imports LLVM bindings or knows an opcode. An
adapter supplies FlowGraph/v1 documents and a small syntax object.
"""
