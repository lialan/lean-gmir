"""Verify standalone GMIR rewrites and bundled LLVM PR models."""
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import tempfile
from zipfile import ZipFile

from gisel import computation, functions, options, output_dir, runs, verify
from mir import REGISTER, read_rewrite
from proof import Rejected, kernel
from worker import ROOT, require

EXAMPLES = ROOT / "examples"
DEMANDED_BITS_SHA256 = "2961bae8d3b41eaf19c97ceffb263518f3a307628b6cff80cc9afcc31dbf0ba6"


def scalar(text):
    _, dag, layout = read_rewrite(text)
    if layout and (
            layout.keys() != {"inputs", "outputs"}
            or any(n != 1 for _, n, _ in layout["inputs"])
            or any(n != 1 for n, _ in layout["outputs"])):
        return None
    widths = dag["inputs"]
    if dag["guard"] != ["true"]:
        if not widths or dag["guard"] != ["defined", widths[-1], len(widths) - 1]:
            return None
        widths = widths[:-1]
    return dag if 1 <= len(widths) <= 4 else None


def mask(width, value):
    """Express runs of set bits using constants with getLsbD lemmas."""
    def low(n):
        return f"((BitVec.allOnes {n}).setWidth {width})"

    parts = []
    for run in re.finditer("1+", bin(value)[2:][::-1]):
        start, end = run.span()
        if start == 0:
            parts.append(low(end))
        elif end == width:
            parts.append(f"~~~{low(start)}")
        else:
            parts.append(f"({low(end)} &&& ~~~{low(start)})")
    return " ||| ".join(parts)


def theorem(dag, *, finish=None):
    widths = dag["inputs"][:]
    guard = dag["guard"]
    defined = guard != ["true"]
    intro = ""
    if defined:
        width = widths.pop()
        intro = f"""
  simp only [rewrite, Guard.holds] at hg
  cases choice : e.read {width} {len(widths)}
  case poison => simp [choice] at hg"""
    cases = " <;> ".join(f"cases e.read {w} {i}" for i, w in enumerate(widths))
    # Simplification may truncate a literal before the bitwise proof.
    sizes = {w for _, ws, _ in dag["nodes"] for w in ws if w > 1}
    literals = {int(a[2], 16) for _, _, args in dag["nodes"] for a in args if a[0] == "lit"}
    masks = {(w, n % (1 << w)) for w in sizes for n in literals}
    facts = ", ".join(f"show {n}#{w} = {mask(w, n)} by rfl" for w, n in sorted(masks) if n)
    # For a power-of-two split, expose the bounds on the masked shift and
    # project the source flag checks onto both halves of the wide input.
    bounds = projection = ""
    for op, parts, _ in dag["nodes"]:
        if op != "G_UNMERGE_VALUES" or len(parts) != 2:
            continue
        n = parts[0]
        if parts[1] != n or n & (n - 1) or not {n, n - 1} <= literals:
            continue
        projection = f"flagBits {2*n} i, "
        bounds = f"""
  all_goals try
    rename_i s
    have bound : (s.toNat ||| {n}) &&& {n-1} < {n} := Nat.lt_succ_of_le Nat.and_le_right
    have lower : {n} ≤ s.toNat ||| {n} := Nat.right_le_or
    have mask_eq : (s.toNat ||| {n}) &&& {n-1} = (s.toNat ||| {n}) % {n} :=
      Nat.and_two_pow_sub_one_eq_mod _ {n.bit_length()-1}"""
        break
    start = f'''
def rewrite : Rule := gmir% r#"{json.dumps(dag)}"#

set_option linter.unusedSimpArgs false in
theorem verified : rewrite.Valid := by
  intro e he hg o h{intro}
  clear he hg
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [Expr.eval, Pieces.eval, Op.eval{", choice" if defined else ""}]
    {cases} <;>
      simp [rotate, extractBits, band, bor, bxor, add, sub, strict, resizeVal, choose, shift, compareVal, requireBit, Refines]{bounds}
'''
    if finish is not None:
        return start + finish
    return start + f'''  all_goals repeat' (splitCond <;> try simp_all [resizeVal, strict, Refines])
  all_goals try simp [Refines]
  all_goals
    try (rename_i hbad; apply hbad; simp [BitVec.ofBool])
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    try simp only [{facts}]
    try simp only [{projection}BitVec.getLsbD_rotateRight, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_or,
      BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_zero, BitVec.msb_eq_getLsbD_last] at *
    grind only [rotateHigh, BitVec.getLsbD_of_ge]
'''


def check(dags, extra=()):
    """Check all outputs together. A failed tactic leaves the batch inconclusive."""
    require(dags or extra, "empty batch")
    # Split the conditions in selects and poison checks before splitting
    # pattern matches on values. Only generated indices enter Lean names.
    source = """import GMIR
open GMIR
open Lean Elab Tactic in
elab "splitCond" : tactic => liftMetaTactic fun g => do
  let some (a, b) ← Meta.splitIfTarget? g | failure
  return [a.mvarId, b.mvarId]
set_option maxHeartbeats 1500000
theorem rotateHigh (a b : Nat) : (a ||| (b &&& 0xffffffff00000000)) % 32 = a % 32 := by
  rw [show 32 = 2^5 by rfl, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  simp
theorem flagBits (w : Nat) {a b : BitVec w} (i : Nat) :
    BitVec.ofBool (a == b) = 1#1 ↔
    a.getLsbD i = b.getLsbD i ∧ a.getLsbD (w / 2 + i) = b.getLsbD (w / 2 + i) ∧ a = b := by
  simp [BitVec.ofBool]
  grind
"""
    names = []
    for i, body in enumerate([theorem(dag) for dag in dags] + list(extra)):
        source += f"namespace Case{i}\n{body}\nend Case{i}\n"
        names.append(f"``Case{i}.verified")
    source += f"""
open Lean
run_cmd do
  let mut used := #[]
  for name in [{", ".join(names)}] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {{ax}}"
      unless used.contains ax do
        used := used.push ax
  IO.println (Json.mkObj [("checked", toJson (used.map Name.toString))]).compress
"""
    return kernel(source, replaying=True)


def fixture(lines):
    """Infer omitted COPY widths and collect physical outputs of pure SSA code."""
    require(lines, "missing SSA function")
    types, code, copies = {}, [], []
    for line in lines:
        if line.startswith((";", "#", "DBG_VALUE ")):
            continue
        if m := re.match(rf"({REGISTER}):_\((i\d+)\) = ", line):
            require(m[1] not in types, "duplicate definition")
            types[m[1]] = m[2]
            require(not copies or "$" not in line, "physical read after output")
        if m := re.fullmatch(rf"(\$\w+) = COPY ({REGISTER})(?:\((i\d+)\))?", line):
            ty = types[m[2]]
            require(m[3] in (None, ty), "output width mismatch")
            copies.append(f"{m[1]} = COPY {m[2]}({ty})")
        else:
            code.append(line)
    last = -1 if code[-1].startswith("RET_ReallyLR") else len(code)
    code[last:last] = copies
    return computation(code, fixture=True)


def rewrite(before, after):
    (ret, live, out), decl, src = fixture(before)
    (end, used, dest), _, dst = fixture(after)
    require(ret == end and out == dest and set(used) <= set(live), "register boundary changed")
    # The combiner may eliminate an input. Keep the original numbering.
    dst = re.sub(r"%in(\d+)", lambda m: f"%in{live.index(used[int(m[1])])}", dst)
    pair = decl + src + "=>\n" + dst
    if "G_ASSERT_ZEXT" in pair:
        # These two fixtures use the asserted input only through this definition.
        match = re.search(r"G_ASSERT_ZEXT (%in\d+), 16\n", src)
        require(match and len(re.findall(match[1] + r"\b", src + dst)) == 1
                and pair.count("G_ASSERT_ZEXT") == 1, "unexpected assertion")
        return pair.replace(match[0], f"G_AND {match[1]}, i32 65535\n"), "zext16"
    if "G_ANYEXT" not in pair:
        return pair, "direct"
    # One arbitrary, concrete upper part per side. Corresponding extensions
    # share it. Never couple multiple independent choices on the same side.
    pattern = r"(%\w+:_\(i(\d+)\)) = G_ANYEXT (%\w+\(i(\d+)\))"
    widths = {(int(w), int(n)) for _, w, _, n in re.findall(pattern, pair)}
    require(len(widths) == 1 and src.count("G_ANYEXT") <= 1 and dst.count("G_ANYEXT") == 1,
            "unexpected extension")
    w, n = widths.pop()
    require(n < w, "invalid extension")
    pair = pair.replace("\n", f", %choice:_(i{w})\npre %choice defined\n", 1)
    return re.sub(pattern, rf"%low:_(i{w}) = G_ZEXT \3\n%upper:_(i{w}) = G_AND %choice, i{w} -{1 << n}\n"
                  rf"\1 = G_OR %low, %upper", pair), "upper bits"


def demanded_bits(data, llc):
    for path in sorted(p for p in data.namelist() if p.startswith("inputs/")):
        file = Path(path).name
        arch, name = file.split("-", 1)
        text = data.read(path).decode()
        dump = data.read("after/" + file + ".out")
        if llc:
            flags = options(next(runs(text, mir=True)), mir=True)
            rel = Path("llvm/test/CodeGen") / arch / "GlobalISel" / name
            with tempfile.TemporaryDirectory() as temp:
                (Path(temp) / rel).parent.mkdir(parents=True)
                (Path(temp) / rel).write_text(text)
                fresh = subprocess.check_output([llc, *flags, rel, "-o", "-"], cwd=temp)
            require(fresh == dump, "llc output changed for " + file)
        before, after = functions(text, "dump"), functions(dump.decode(), "dump")
        require(before and before.keys() == after.keys(), file)
        for fn in before:
            if not name.endswith("trunc-xor-select.mir") and fn not in (
                    "xor_bypass_debug", "ashr_sext_inreg_keep", "ashr_sext_inreg_to_lshr"):
                continue
            key = arch + "_" + fn
            yield key, rewrite(before[fn], after[fn])


def verify_files(paths, directory):
    cache, results = {}, []
    for path in paths:
        text = path.read_bytes().decode()
        item = verify(directory, text, cache)
        if item["status"] == "UNKNOWN" and (dag := scalar(text)):
            try:
                axioms = check([dag])
            except Rejected:
                pass
            else:
                item.update(status="PROVED", axioms=axioms)
        results.append(dict(file=str(path), **item))
    states = {item["status"] for item in results}
    status = next(s for s in ("INVALID_INPUT", "UNSUPPORTED", "REFUTED", "UNKNOWN", "PROVED")
                  if s in states)
    return dict(status=status, results=results)


def verify_snapshots(args, directory):
    import pr_snapshots
    if set(args.snapshot) & pr_snapshots.HASHES.keys():
        return pr_snapshots.run(args, directory)
    require(set(args.snapshot) <= {"215500", "233470"}, "unknown offline snapshot")
    cases, negative = {}, {}
    if "233470" in args.snapshot:
        raw = (EXAMPLES / "demanded-bits.zip").read_bytes()
        require(hashlib.sha256(raw).hexdigest() == DEMANDED_BITS_SHA256, "fixture hash mismatch")
        with ZipFile(io.BytesIO(raw)) as data:
            cases.update(demanded_bits(data, args.llc.resolve() if args.llc else None))
            for name in ("bad-shared", "bad-unmasked"):
                negative[name] = data.read("controls/" + name + ".mir").decode()
        require(len(cases) == 51, "unexpected demanded-bits coverage")
    if "215500" in args.snapshot:
        shifts = EXAMPLES / "shift-ge32"
        for name in ("shl", "shl-nsw", "shl-nuw", "shl-nsw-nuw",
                     "lshr", "lshr-exact", "ashr", "ashr-exact"):
            cases[name] = ((shifts / (name + ".mir")).read_text(), "shift-ge32")
        negative["bad-sign-fill"] = (shifts / "controls/bad-sign-fill.mir").read_text()

    rows, dags = {}, []
    for key, (pair, model) in cases.items():
        (directory / (key + ".mir")).write_text(pair)
        dag = scalar(pair)
        require(dag, "unsupported scalar model " + key)
        rows[key] = dict(model=model, outputs=len(dag["outputs"]),
                         changed=any(s != t for s, t in dag["outputs"]),
                         sha256=hashlib.sha256(pair.encode()).hexdigest())
        dags.append(dag)
    try:
        axioms = check(dags)
    except Rejected:
        return dict(status="UNKNOWN", pr=args.snapshot, count=len(rows))

    controls = {}
    for name, pair in negative.items():
        result = verify(directory, pair, {})
        require(result["status"] == "REFUTED", name)
        controls[name] = result
    return dict(status="PROVED", pr=args.snapshot, regenerated=bool(args.llc), axioms=axioms,
                proved=rows, controls=controls)


def run_verification(args):
    directory = output_dir(args)
    report = verify_snapshots(args, directory) if args.snapshot else verify_files(args.files, directory)
    (directory / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    if "snapshots" in report:
        for data in report["snapshots"].values():
            data.pop("cases", None)
    if "proved" in report:
        rows = report["proved"]
        report["proved"] = len(rows)
        report["changed"] = sum(r["changed"] for r in rows.values())
        report["controls"] = {k: v["status"] for k, v in report["controls"].items()}
    return dict(output=str(directory), **report)
