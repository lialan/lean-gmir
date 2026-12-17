"""Extract rewrites from pinned LLVM tests and llc pass traces."""
import re

from gisel import functions
from worker import require


def dumps(text):
    result = {}
    for name, block in re.findall(r"^# Machine code for function (\w+):[^\n]*\n.*?^(bb\..*?)^# End machine code for function \1\.", text, re.M | re.S):
        result.setdefault(name, []).append([s.strip() for s in block.splitlines() if s.strip()])
    return result


def normalize(lines):
    return [re.sub(r"(%\w+):(?:gpr|_)", r"\1", s)
            if " = " not in s else s.split(" = ")[0].replace(":gpr", ":_") +
            " = " + re.sub(r"(%\w+):(?:gpr|_)", r"\1", s.split(" = ")[1])
            for s in lines]


def reverse_pair(pair):
    header = ""
    for prefix in ("inputs ", "pre "):
        if pair.startswith(prefix):
            line, pair = pair.split("\n", 1)
            header += line + "\n"
    left, right = pair.split("=>\n")
    return header + right + "=>\n" + left


def rotations(read):
    from verify import rewrite
    for stage in ("legal", "rbs"):
        def load(side):
            text = read(stage + "-" + side + ".mir")
            if stage == "legal":
                return functions(text, "dump")
            return dumps(text)

        old, new = load("old"), load("new")
        names = ("rotl_s32", "rotr_s32") if stage == "legal" else (
            "rotl_i32", "rotr_i32", "rotl_i32_c", "rotr_i32_c")
        for name in names:
            if stage == "legal":
                pairs = [(stage, old[name], new[name])]
            else:
                pairs = [("before-rbs", old[name][0], new[name][0]),
                         ("after-rbs", old[name][1], new[name][1])]
            for cut, left, right in pairs:
                pair, model = rewrite(normalize(left), normalize(right))
                yield name + "-" + cut, pair, model

    # The narrow tests have identical normalized GMIR on both sides of
    # register bank selection. Check each distinct pair once.
    for stage, file, names in (
        ("rbs", "fsh.ll", ("rotl_i8", "rotr_i8", "rotl_i16", "rotr_i16")),
        ("funnel", "funnel-shift.ll", ("fshr_i8_const_fold_overshift_2",)),
    ):
        ir = read("llvm/test/CodeGen/AArch64/" + file)
        old, new = (dumps(read(stage + "-" + side + ".mir")) for side in ("old", "new"))
        for name in names:
            match = re.search(r"^define i(8|16) @" + name + r"\(", ir, re.M)
            require(match, "expected narrow return type")
            width = match[1]
            before, after = map(normalize, old[name])
            patched, selected = map(normalize, new[name])
            require(before == after and patched == selected, "bank selection changed " + name)
            # Only the old trace extends the shift count. Put it on the
            # target side for rewrite() to expose its arbitrary upper bits.
            pair, model = rewrite(patched, before)
            pair, count = re.subn(r"^ret (%\w+)$",
                                  rf"%narrow:_(i{width}) = G_TRUNC \1(i32)\nret %narrow",
                                  reverse_pair(pair), flags=re.M)
            require(count == 2, "expected a single return register on each side")
            yield name + "-rbs", pair, f"i{width} return, {model}"


def narrow_shift(width, left):
    """Reduce both masked counts modulo the return width, including negation."""
    amount = "(0#32 - s)" if left else "s"
    power = width.bit_length() - 1
    return f"""
  have count (a : Nat) : a &&& {width-1} < 32 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have reduce (a : Nat) : a &&& {width-1} = a % {width} := Nat.and_two_pow_sub_one_eq_mod _ {power}
  have upper (a b : Nat) : (a ||| b &&& 0xffffffff00000000) % {width} = a % {width} := by
    rw [show {width} = 2^{power} by rfl, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
    simp
  simp [count]
  simp only [reduce, Nat.mod_mod_of_dvd _ (show {width} ∣ 2^32 by decide),
    Nat.mod_mod_of_dvd _ (show {width} ∣ 2^64 by decide), upper]
  try rw [BitVec.or_comm (BitVec.setWidth {width} _ <<< _)]
  congr 2
  rename_i b x s
  have hb := s.isLt
  have hy := ((BitVec.setWidth 64 {amount}) ||| b &&& 0xffffffff00000000#64).isLt
  have hu := upper (BitVec.setWidth 64 {amount}).toNat b.toNat
  simp at hy hu
  omega
"""


def stores(read):
    """Project the actual shuffle and old stN operands onto stored word order."""
    old, new = (dumps(read(side + ".mir")) for side in ("old", "new"))
    require(old.keys() == new.keys() and len(old) == 4, "store coverage changed")
    for name, (before, after) in old.items():
        require(new[name] == [before, before], "patched combiner changed " + name)
        regs = {}
        for line in before:
            if m := re.fullmatch(r"(%\d+):_\(<(\d+) x i32>\) = COPY \$[dq](\d+)", line):
                n, pos = int(m[2]), int(m[3])
                regs[m[1]] = list(range(n*pos, n*(pos+1)))
            if "G_CONCAT_VECTORS" in line:
                dest, a, b = re.findall(r"%\d+", line)
                regs[dest] = regs[a] + regs[b]
        shuffle, = [s for s in before if "G_SHUFFLE_VECTOR" in s]
        result, a, b = re.findall(r"%\d+", shuffle)
        require("G_STORE " + result + ":" in before[-2], "unexpected store")
        src = list(map(int, shuffle.split("shufflemask(")[1][:-1].split(", ")))
        store = after[-2]
        k = int(re.search(r"neon\.st([234])\)", store)[1])
        parts = re.findall(r"%\d+", store)[:-1]
        require(len(parts) == k and before[-2].split(" :: ")[1] == store.split(" :: ")[1],
                "store boundary changed")
        dst = [i for group in zip(*(regs[r] for r in parts), strict=True) for i in group]
        width = len(regs[a])
        require(regs[a] + regs[b] == list(range(2*width)) and len(src) == len(dst), name)
        ty = f"<{width} x i32>"
        def side(mask):
            indices = ", ".join(map(str, mask))
            return (f"{result}:_(<{len(mask)} x i32>) = G_SHUFFLE_VECTOR {a}, {b}, "
                    f"shufflemask({indices})\nret {result}\n")
        yield name, f"inputs {a}:_({ty}), {b}:_({ty})\n" + side(src) + "=>\n" + side(dst)


def insertion(before, trace):
    """Cut at the operands and result of the first custom legalization."""
    original, = [s for s in before if " = G_INSERT_VECTOR_ELT " in s]
    erased, rest = trace.split(".. .. Erasing: ", 1)[1].split("\n", 1)
    require(erased == original, "unexpected erased instruction")
    lines = []
    for line in rest.splitlines():
        if not line.startswith(".. .. New MI: "):
            break
        lines.append(line.removeprefix(".. .. New MI: "))
    result, vec, elt, idx = re.findall(r"%\d+", original)
    ty, w, xlen = re.findall(r":_\(([^)]+)\)", original)
    scope = "insert"
    if "G_EXTRACT_SUBVECTOR" in lines[0]:
        first, last = lines.pop(0), lines.pop()
        inner, parent = re.findall(r"%\d+", first)
        out, base, tmp = re.findall(r"%\d+", last)
        require(parent == base == vec and out == result and "G_INSERT_SUBVECTOR" in last
                and first.endswith(", 0") and last.endswith(", 0"), "unexpected subvector")
        scope = "low subvector only"
        vec, result = inner, tmp
        ty = first.split(":_(")[1].split(")")[0]
    # Keep concrete index operands. Expose the vector and scalar as live-ins.
    inputs = [f"{vec}:_({ty})", f"{elt}:_({w})"]
    constants = {s.split(":")[0]: s.split("G_CONSTANT ")[1]
                 for s in before + lines if " = G_CONSTANT " in s}
    constants.pop(elt, None)
    if idx not in constants:
        inputs.append(f"{idx}:_({xlen})")
    def clean(s):
        lhs, rhs = s.split(" = ")
        rhs = re.sub(r"(%\d+):_(?:\([^)]+\))?", lambda m: constants.get(m[1], m[1]), rhs)
        if rhs.startswith("G_VSLIDEUP_VL "):
            require(rhs.endswith(", 2"), "unexpected tail policy")
            rhs = rhs[:-1] + "i32 2"
        return lhs + " = " + rhs
    target = [clean(s) for s in lines if " = G_CONSTANT " not in s]
    src = f"{result}:_({ty}) = G_INSERT_VECTOR_ELT {vec}, {elt}, {constants.get(idx, idx)}"
    return "\n".join(["inputs " + ", ".join(inputs), src, "ret " + result, "=>",
                      *target, "ret " + result, ""]), scope


def inserts(read, mask):
    for xlen in ((32, 64) if mask else (32,)):
        for kind in ("mir", "ll"):
            text = read(f"{xlen}-{kind}.log")
            before = dumps(text)
            for trace in text.split("Legalize Machine IR for: ")[1:]:
                name = trace.splitlines()[0]
                if ("i1_" if mask else "i64_") not in name:
                    continue
                pair, scope = insertion(before[name][0], trace)
                yield f"rv{xlen}-{name}", pair, scope


HASHES = {
    "253207": "be8cf7fed24c588572593a560f0b736f4b5aaf785d4e2cabbb11aed1e8152f06",
    "253220": "130eaf9271b0c8adb30e1a58fdd392568d4e6b52855eeed3eae2c3c908b4134a",
    "253355": "363d9cb151117940f9ddb31b84eeb47d0de96aba6785e05eb49be3a54225af28",
    "253498": "c672ccf06df3cada601cf2dfd2f2787a84618aaa4251f2fcc89548f33d900d8f",
}


def run(args, directory):
    import hashlib
    import io
    from zipfile import ZipFile
    from mir import read_rewrite
    from proof import AUDIT, Rejected, proof_source, search
    from verify import EXAMPLES, check, theorem

    require(set(args.snapshot) <= HASHES.keys(), "run 215500 and 233470 separately from trace snapshots")
    snapshots, dags, extra = {}, [], []
    for pr in dict.fromkeys(args.snapshot):
        raw = (EXAMPLES / ("pr-" + pr + ".zip")).read_bytes()
        require(hashlib.sha256(raw).hexdigest() == HASHES[pr], "fixture hash mismatch")
        rows = {}
        with ZipFile(io.BytesIO(raw)) as data:
            def read(name):
                return data.read(name).decode()

            info = dict(revision=read("revision"), cases=rows)
            snapshots[pr] = info
            if pr == "253355":
                pairs = ((k, p, "pre-patch store order") for k, p in stores(read))
            elif pr == "253498":
                pairs = rotations(read)
            else:
                pairs = inserts(read, pr == "253207")
            for key, pair, scope in pairs:
                file = f"{pr}-{key}.mir"
                (directory / file).write_text(pair)
                row = dict(file=file, scope=scope, sha256=hashlib.sha256(pair.encode()).hexdigest())
                rows[key] = row
                if pr == "253498":
                    # Reparse to get the canonical node order for the reverse rule.
                    dag = read_rewrite(pair)[1]
                    reverse = read_rewrite(reverse_pair(pair))[1]
                    if match := re.fullmatch(r"rot([lr])_i(8|16)-rbs", key):
                        finish = narrow_shift(int(match[2]), match[1] == "l")
                        extra.extend(theorem(d, finish=finish) for d in (dag, reverse))
                    else:
                        dags.extend([dag, reverse])
                    row.update(relation="equivalence", changed=any(a != b for a, b in dag["outputs"]))
                    continue
                names, dag, layout = read_rewrite(pair)
                proof = search(names, dag)
                if pr == "253355":
                    require(proof and "witness" in proof, "missing pre-patch witness")
                    row.update(before=proof, patched="NO_GMIR_CHANGE")
                else:
                    allowed = {"insertMask"} if pr == "253207" else {"slideZero", "slideInsert"}
                    require(proof and proof.get("model") in allowed, "unexpected legalization")
                    row.update(model=proof["model"])
                source = proof_source(names, dag, proof, layout)
                require(source.startswith("import GMIR\n") and source.endswith(AUDIT), "unexpected proof")
                extra.append(source.removeprefix("import GMIR\n").removesuffix(AUDIT))
        expected = {"253207": 42, "253220": 17, "253355": 4, "253498": 15}
        require(len(rows) == expected[pr], "incomplete trace for " + pr)
    try:
        axioms = check(dags, extra)
    except Rejected:
        return dict(status="UNKNOWN", pr=args.snapshot)
    for pr, info in snapshots.items():
        rows = info["cases"]
        if pr == "253355":
            info.update(prePatch="REFUTED", prePatchRefuted=len(rows), patchedUnchanged=len(rows))
        elif pr == "253498":
            info.update(status="PROVED", equivalent=len(rows), changed=sum(r["changed"] for r in rows.values()))
        elif pr == "253207":
            info.update(status="PROVED", equivalent=len(rows))
        else:
            info.update(status="PROVED", zeroIndexEqual=sum(r["model"] == "slideZero" for r in rows.values()),
                        slideRefinement=sum(r["model"] == "slideInsert" for r in rows.values()),
                        subvectorOnly=sum(r["scope"] != "insert" for r in rows.values()))
    return dict(status="CHECKED", snapshots=snapshots, axioms=axioms)
