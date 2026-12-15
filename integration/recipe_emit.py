"""Check the consumer's APInt expression and ordered checks at each width."""
import sys

from catalog import Graph, TOOL, literal
from coverage_report import ordinary_rows
from proof import kernel
from recipes import OPS
from worker import canonical, require

sys.path.insert(0, str(TOOL))
from girs import emit, ir

INFIX = dict(ADD="+", SUB="-", MUL="*", AND="&", OR="|", XOR="^")
SHIFTS = dict(SHL="<<<", LSHR=">>>", ASHR="BitVec.sshiftRight")


def symbolic(expr, widths, constants, mapping, index, amount=None):
    """Render only typed numeric fields and fixed grammar into Lean."""
    require(type(index) is int and index >= 0, "recipe index")
    require(all(type(w) is int and 0 < w <= 256 for w in mapping.values()), "recipe width")
    inputs = [mapping[w] for w in widths]
    binders, guards, checks = {}, [], []

    shifts = set()

    def bound(cpp, lean, w):
        checks.append(f"{cpp}.ult({w})")
        guards.append(f"({lean}).toNat < {w}")

    def visit(x):
        if ir.is_var(x):
            i = x[1]
            require(type(i) is int and 0 <= i < len(inputs) and i in constants, "unbound constant")
            w = inputs[i]
            binders[i] = f"(c{i} : BitVec {w}) (v{i} : e.read {w} {i} = .val c{i})"
            return ["in", i, w], f"C{i}", f"c{i}"
        w = mapping[x[1]]
        if ir.is_lit(x):
            k = x[2]
            require(k in ir.LITERALS, "unsupported literal")
            cpp = {"0":f"APInt::getZero({w})", "1":f"APInt({w}, 1)",
                   "-1":f"APInt::getAllOnes({w})"}[k]
            return literal(w, int(k)), cpp, f"({int(k) % (1 << w)}#{w})"
        require(x[0] in OPS, "recipe opcode")
        op = x[0][2:]
        args, cpp, lean = zip(*(visit(a) for a in x[2:]))
        tree = x[0], w, list(args)
        if op == "ZEXT":
            a, = cpp
            return tree, f"{a}.zext({w})", f"(BitVec.setWidth {w} {lean[0]})"
        a, b = cpp
        l, r = lean
        if op in INFIX:
            fn = INFIX[op]
            return tree, f"({a} {fn} {b})", f"({l} {fn*3 if fn in '&|^' else fn} {r})"
        if op in SHIFTS:
            if x not in shifts:
                shifts.add(x)
                bound(b, r, w)
            fn = SHIFTS[op]
            val = f"({fn} {l} {r}.toNat)" if op == "ASHR" else f"({l} {fn} {r}.toNat)"
            return tree, f"{a}.{op.lower()}({b})", val
        signed = op.startswith("S")
        if op.endswith("SAT"):
            fn = op[:-3].lower() + "_sat"
            conv = "toInt" if signed else "toNat"
            sign = "+" if "ADD" in op else "-"
            val = f"(sat {w} {str(signed).lower()} ({l}.{conv} {sign} ({r}.{conv} : Int)))"
            return tree, f"{a}.{fn}({b})", val
        yes, no = (l,r) if op.endswith("MIN") else (r,l)
        cond = "slt" if signed else "ult"
        return tree, f"APIntOps::{op.lower()}({a}, {b})", f"(if {l}.{cond} {r} then {yes} else {no})"

    tree, cpp, expected = visit(expr)

    def bits(w):
        return str(mapping[w])

    require(emit._cpp_const(expr, bits) == cpp, "wrong APInt expression")
    target = expr
    if amount is not None:
        # A nonconstant value shifted by this recipe requires one more check.
        w = mapping[amount]
        target = ("G_SHL", amount, ("var", len(inputs)), expr)
        bound(cpp, expected, w)
        tree = "G_SHL", w, [literal(w,0), tree]
        expected = f"(0#{w} <<< {expected}.toNat)"
    require(emit._cpp_recipe_checks(target, constants, bits) == checks, "wrong shift checks")
    dag = Graph().dag(inputs, ["true"], [(tree,tree)])
    args = list(binders.values()) + [f"(g{i} : {p})" for i,p in enumerate(guards)]
    return f'''
def rule{index} : Rule := gmir% r#"{canonical(dag).decode()}"#
def val{index} : Expr {tree[1]} := (rule{index}.outputs[0]'(by decide)).src
theorem result{index} (e : Env) {' '.join(args)} :
    val{index}.eval e = Value.val {expected} := by
  dsimp only [val{index}, rule{index}, getElem, List.get]
  simp only [Expr.eval, Op.eval, add, sub, band, bor, bxor, strict, shift,
    resizeVal, Bool.false_eq_true, ite_false, ite_true, *]
'''


def prove_all(jobs):
    require(jobs, "empty recipe batch")
    source = "import GMIR.Quote\nopen GMIR Lean\nset_option linter.unusedSimpArgs false\n"
    source += "".join(jobs)
    names = ", ".join(f"``result{i}" for i in range(len(jobs)))
    source += f'''
run_cmd do
  let mut all := #[]
  for name in [{names}] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected recipe axiom"
      unless all.contains ax do all := all.push ax
  IO.println (Json.mkObj [("checked", toJson (all.map Name.toString))]).compress
'''
    kernel(source)


def check_catalog(db):
    jobs = []
    for rule in db["rules"]:
        target = ir.from_json(rule["replacement_json"])
        constants = rule.get("const_vars", [])
        expressions = ir.computed_constants(target, constants)
        require(not ir.computed_amounts(target, constants), "unexpected computed shift in catalog")
        for role, widths, _ in ordinary_rows(rule):
            if role == "dnf":
                for expr in expressions:
                    jobs.append(symbolic(expr, rule["vw"], constants, dict(widths), len(jobs)))
    require(len(jobs) == 38, "computed constant schedules")
    prove_all(jobs)
