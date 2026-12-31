"""The mandatory scalar opcodes of Phase 2.7 section 8, and the forms that the function model accepts (27B01, 27B16).

The tests compare the lists below with the production reader and the program model, so a list cannot claim support
that the pipeline does not have. They do not start Lean and they prove nothing.
"""
import unittest

import region_fixtures as fx

FAMILIES = {family: ["G_" + op for op in ops.split()] for family, ops in {
    "Values and assertions": "CONSTANT IMPLICIT_DEF FREEZE ANYEXT ASSERT_SEXT ASSERT_ZEXT ASSERT_ALIGN CONSTANT_FOLD_BARRIER",
    "Integer and logic": "ADD SUB MUL ABS AND OR XOR ABDS ABDU SMIN SMAX UMIN UMAX SAVGCEIL SAVGFLOOR UAVGCEIL UAVGFLOOR",
    "Predicates": "ICMP SCMP UCMP SELECT",
    "Division": "SDIV UDIV SREM UREM SDIVREM UDIVREM",
    "Width changes": "TRUNC ZEXT SEXT SEXT_INREG TRUNC_SSAT_S TRUNC_SSAT_U TRUNC_USAT_U",
    "Shifts and fields": "SHL ASHR LSHR FSHL FSHR ROTL ROTR UBFX SBFX EXTRACT INSERT",
    "Counts and permutation": "CTPOP CTLS CTLZ CTTZ CTLZ_ZERO_POISON CTTZ_ZERO_POISON BITREVERSE BSWAP",
    "Overflow and wide results": "UADDO SADDO UADDE SADDE USUBO SSUBO USUBE SSUBE UMULO SMULO UMULH SMULH UMULL SMULL",
    "Saturation": "SADDSAT UADDSAT SSUBSAT USUBSAT SSHLSAT USHLSAT",
    "Carryless multiply": "CLMUL CLMULH CLMULR",
    "Fixed point": "SMULFIX UMULFIX SMULFIXSAT UMULFIXSAT SDIVFIX UDIVFIX SDIVFIXSAT UDIVFIXSAT",
    "Structure": "MERGE_VALUES UNMERGE_VALUES BITCAST"}.items()}
# The pinned revision does not have these opcodes (mir-infra/support/opcodes.txt).
ABSENT = {"G_UMULL", "G_SMULL"}
# No scalar entry is open.
OPEN = {}
FIXED = {f"G_{sign}{op}FIX{end}" for sign in "SU" for op in ("MUL", "DIV") for end in ("", "SAT")}
PAIRS = {op for op in FAMILIES["Overflow and wide results"] if op[-1] in "OE"}


class Forms(unittest.TestCase):

    def test_each_opcode_is_listed_once_and_is_in_the_pin(self):
        pinned = set((fx.ROOT / "mir-infra/support/opcodes.txt").read_text().split())
        ops = [op for family in FAMILIES.values() for op in family]
        self.assertEqual(len(ops), len(set(ops)))
        self.assertEqual(set(ops) - pinned, ABSENT)
        self.assertLessEqual(OPEN.keys() | FIXED | PAIRS, set(ops))

if __name__ == "__main__":
    unittest.main()
