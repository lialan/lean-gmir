"""Lower only the two checked pilot DAG shapes to the consumer's matcher ABI."""
from catalog import JOINT, XOR, literal
from worker import canonical, require


def xor_domain():
    return [[XOR, [[8,w]], role] for w in (8,16,32,64) for role in ("dnf","commuted")]


def joint_domain():
    return [[JOINT, [[64,64]], "joint"]]


def check_domain(rows, expected):
    require(canonical([row[:3] for row in rows]) == canonical(expected)
            and all(row[3]["status"] == "proved" for row in rows), "pilot domain")


def ordinary(rows):
    check_domain(rows, xor_domain())
    forms = {}
    schedules = []
    for _, widths, role, cert in rows:
        (_, w), = widths
        dag = cert["dag"]
        x, z = ["in",0,w], ["in",1,w]
        args = [x,z] if role == "dnf" else [z,x]
        expected = dict(inputs=[w,w], nodes=[["G_XOR",[w],args]], guard=["zero",w,1],
                        outputs=[[["n",0,0],x]])
        require(canonical(dag) == canonical(expected),
                "unsupported XOR binding")
        op, results, refs = dag["nodes"][0]
        a, b = [ref[1] for ref in refs]
        kept = dag["outputs"][0][1][1]
        if role == "dnf":
            schedules.append("{" + ", ".join(map(str,dag["inputs"]+results)) + "}")
        suffix = "" if role == "dnf" else "_c1"
        forms[role] = f"""def {XOR}{suffix} : GICombineRule<
  (defs root:$dst),
  (match ({op} $dst, $x{a}, $x{b}),
         [{{ return gisynth::guard_{XOR}(MRI, Helper.getValueTracking(), ${{dst}}.getReg(), ${{x0}}.getReg(), ${{x1}}.getReg()); }}]),
  (apply (GIReplaceReg $dst, $x{kept}))>;
"""
    guard = f"""inline bool guard_{XOR}(const MachineRegisterInfo &MRI, GISelValueTracking *VT, Register Dst, Register X0, Register X1) {{
  DEBUG_WITH_TYPE("gisel-synth", dbgs() << "gisel-synth: matched: {XOR}\\n");
  unsigned W[3];
  if (!getScalarWidths(MRI, {{X0, X1, Dst}}, W))
    return false;
  static constexpr uint16_t V0[][3] = {{{", ".join(schedules)}}};
  if (!isVerifiedSchedule(W, V0))
    return false;
  if (!VT)
    return false;
  KnownBits K1 = VT->getKnownBits(X1);
  bool Pass = K1.Zero.isAllOnes();
  if (!Pass)
    return false;
  DEBUG_WITH_TYPE("gisel-synth", dbgs() << "gisel-synth: guard passed: {XOR}\\n");
  return true;
}}
"""
    return forms["dnf"] + forms["commuted"], guard


def joint(row):
    check_domain([row], joint_domain())
    name, _, _, cert = row
    d = cert["dag"]
    x, m, s, t = ["in",0,64], ["n",0,0], ["n",1,0], ["n",2,0]
    expected = dict(inputs=[64], guard=["defined",64,0], outputs=[[m,m],[s,t]],
                    nodes=[["G_AND",[64],[literal(64,15),x]], ["G_SUB",[64],[x,m]],
                           ["G_XOR",[64],[x,m]]])
    require(canonical(d) == canonical(expected), "unsupported joint binding")
    mask, anchor, replacement = d["nodes"]
    td = f"""def {name} : GICombineRule<
  (defs root:$root, gisynth_joint_plan:$plan),
  (match ({anchor[0]} $d0, $o0, $o1):$root,
         [{{ return gisynth::joint::rules::match_{name}(*${{root}}, MRI, ${{plan}}, JointEnv); }}]),
  (apply [{{ gisynth::joint::rules::apply_{name}(B, ${{plan}}); }}])>;
"""

    def ref(r):
        if r[0] == "lit":
            return f"lit({int(r[2],16)})"
        if r[0] == "in":
            return f"in({r[1]})"
        return f"src({r[1]}, {r[2]})"

    def node(n):
        op, _, args = n
        commute = "true" if op in ("G_XOR","G_AND") else "false"
        return ("    {TargetOpcode::" + op + ", -1, 1, 2, " + commute + ", {{" +
                ", ".join(map(ref,args)) + ", Ref()}}, {{0, 0}}, {{0, 0, 0}}},")

    # The retained AND is relaxed in place. Only the second output needs RAUW.
    (_, src, slot), (_, dst, index) = d["outputs"][1]
    cpp = f"""static const NodeDesc {name}_Src[] = {{
{node(mask)}
{node(anchor)}
}};
static const MatchStep {name}_Steps[] = {{
    {{{src}, Find::Anchor, Ref()}},
    {{0, Find::DefOf, src({src}, 1)}},
}};
static const Action {name}_Actions[] = {{
    Action::Relax,
    Action::Replace,
}};
static const NodeDesc {name}_Tgt[] = {{
{node(replacement)}
}};
static const OutputDesc {name}_Outputs[] = {{
    {{{src}, {slot}, tgt({dst-2}, {index}), 0}},
}};
static const uint8_t {name}_InputClass[] = {{
    0,
}};
static const uint16_t {name}_WidthMaps[] = {{
    {d["inputs"][0]},
}};
static const RuleDesc {name}_Rule = {{
    "{name}", {name}_Src, {name}_Steps, {name}_Actions, {name}_Tgt, {name}_Outputs, 1, {name}_InputClass, {1 << d["guard"][2]:#x}, 0x0, 1, {name}_WidthMaps, true}};
inline bool match_{name}(MachineInstr &Root, const MachineRegisterInfo &MRI, JointPlan &Plan, const MatchEnv &Env) {{
  return match({name}_Rule, Root, MRI, Plan, Env);
}}
inline void apply_{name}(MachineIRBuilder &B, const JointPlan &Plan) {{
  apply({name}_Rule, B, Plan);
}}

"""
    return td, cpp
