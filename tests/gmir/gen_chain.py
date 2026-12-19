"""Print the long-chain input of the region tests. Usage: gen_chain.py N"""
import sys
n = int(sys.argv[1])
print("""---
name: long_chain
legalized: true
tracksRegLiveness: true
body: |
  bb.0:
    liveins: $vgpr0, $vgpr1
""")
def emit(expr):
    reg = f"%{next(ids)}"
    print(f"    {reg}:_(s32) = {expr}")
    return reg

def chain(x, y):
    for i in range(n):
        op = ("G_XOR", "G_ADD")[i % 2]
        x = emit(f"{op} {x}, {y}")
    return x

ids = iter(range(2*n + 8))
x, y = emit("COPY $vgpr0"), emit("COPY $vgpr1")
x = chain(x, y)
m, p, zero = [emit(f"G_CONSTANT i32 {v}") for v in (255, 15, 0)]
a = emit(f"G_AND {x}, {m}")
b = emit(f"G_AND {a}, {p}")
c = emit(f"G_ADD {b}, {zero}")
print(f"    $vgpr0 = COPY {chain(c, y)}\n...")
