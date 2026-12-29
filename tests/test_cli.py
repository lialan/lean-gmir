import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import COMMAND_LIMIT, real_library_check
else:
    from library_isolation import COMMAND_LIMIT, real_library_check

if __package__:
    from .bench_wordsym import cases as wordsym_inputs
else:
    from bench_wordsym import cases as wordsym_inputs

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin/gmir"
EX = ROOT / "examples"


class Commands(unittest.TestCase):
    @real_library_check
    def test_maximum_select(self):
        select = """%c:_(f32) = G_CONSTANT i32 0
%p:_(i1) = G_FCMP floatpred(olt), %x, %c
%r:_(f32) = G_SELECT %p, %c, %x
ret %r
"""
        maximum = """%c:_(f32) = G_CONSTANT i32 0
%r:_(f32) = G_FMAXIMUM %x, %c
ret %r
"""
        header = "fp32 ieee\ninputs %x:_(f32)\n"
        paired = os.environ.get("GMIR_MIR_ENGINE") == "paired"

        def check(text, status):
            self.path.write_text(text)
            evidence = self.cli("prove", self.path)["certificate"]
            if paired:
                body = evidence["body"]
                self.assertEqual(body["status"], status)
                self.package(body)
                dag, proof = body["dag"], body["proof"]
            else:
                self.assertEqual(evidence["rewrite"], text)
                dag, proof = evidence["binding"]["dag"], evidence["result"]
                self.assertEqual(dag["model"], "fpSelect")
                self.assertEqual(proof["status"], status)
                self.write_certificate(evidence)
            self.assertEqual(self.cli("replay", self.path)["status"], status)
            if not paired and proof.get("lane") == 1:
                for index in (0, 3, 4):
                    proof["witness"][index] ^= 1
                    self.write_certificate(evidence)
                    self.assertEqual(self.cli("replay", self.path, code=1)["diagnostic"], "REPLAY_REJECTED")
                    proof["witness"][index] ^= 1
            dag["outputs"][0][0][0] ^= 1
            if paired:
                self.reject(body)
            else:
                self.write_certificate(evidence)
                self.assertEqual(self.cli("replay", self.path, code=1)["diagnostic"], "REPLAY_REJECTED")
            return proof

        for old, new, status in [
                (maximum, select.replace("olt", "ole"), "PROVED"),
                (select.replace("olt", "ole"), maximum, "REFUTED"),
                (select, maximum, "REFUTED"),
                (select.replace("G_SELECT", "nsz G_SELECT"), maximum, "REFUTED"),
                (select.replace("olt", "ult"), maximum, "REFUTED")]:
            proof = check(header + old + "=>\n" + new, status)
            if old == select:
                self.assertEqual(proof["witness"][1], 0x80000000)
            if old == select.replace("olt", "ole"):
                # An unordered input passes through SELECT, but maximum quiets it.
                _, x, _, lhs, rhs = proof["witness"]
                self.assertEqual(lhs, x)
                self.assertEqual(x & 0x7fc00000, 0x7f800000)
                self.assertNotEqual(x & 0x003fffff, 0)
                self.assertTrue(rhs & 0x00400000)

        vector = """%a:_(f32) = G_CONSTANT i32 0
%b:_(f32) = G_CONSTANT i32 0x3f800000
%c:_(<2 x f32>) = G_BUILD_VECTOR %a, %b
%r:_(<2 x f32>) = G_FMAXIMUM %x, %c
ret %r
"""
        text = header.replace("f32)", "<2 x f32>)") + vector + "=>\n" + vector.replace("0x3f800000", "0x40000000")
        self.assertEqual(check(text, "REFUTED")["witness"][0], 1)

    @real_library_check
    def test_split_insert(self):
        text = """inputs %v:_(<2 x i16>), %x:_(i16), %i:_(i32)
%a:_(<2 x i16>) = G_INSERT_VECTOR_ELT %v, %x, %i
ret %a
=>
%b:_(<4 x i8>) = G_BITCAST %v
%lo:_(i8), %hi:_(i8) = G_UNMERGE_VALUES %x
%j:_(i32) = G_MUL %i, i32 2
%k:_(i32) = G_ADD %j, i32 1
%c:_(<4 x i8>) = G_INSERT_VECTOR_ELT %b, %lo, %j
%d:_(<4 x i8>) = G_INSERT_VECTOR_ELT %c, %hi, %k
%e:_(<2 x i16>) = G_BITCAST %d
ret %e
"""
        self.path.write_text(text)
        body = self.cli("prove", self.path)["certificate"]["body"]
        self.assertEqual(body["status"], "PROVED")
        inputs = self.work / "inputs.json"
        inputs.write_text(json.dumps({"%v": ["0000", "ffff"], "%x": "4321", "%i": "80000000"}))
        self.assertEqual(self.cli("eval", self.path, "--inputs", inputs)["outputs"],
                         [["poison", "4321"], ["poison", "ffff"]])
        self.package(body)
        self.assertEqual(self.cli("replay", self.path)["status"], "PROVED")
        self.path.write_text(text.replace("%lo, %j", "%hi, %j").replace("%hi, %k", "%lo, %k"))
        body = self.cli("prove", self.path)["certificate"]["body"]
        self.assertEqual(body["status"], "REFUTED")
        self.assertLess(int(body["proof"]["witness"]["%i"][0], 16), 2)
        self.package(body)
        self.assertEqual(self.cli("replay", self.path)["status"], "REFUTED")

    def test_dynamic_element_poison(self):
        assignment = self.work / "inputs.json"
        for op, ty, args in [("G_EXTRACT_VECTOR_ELT", "i8", "%v"),
                             ("G_INSERT_VECTOR_ELT", "<3 x i8>", "%v, i8 42")]:
            side = f"%r:_({ty}) = {op} {args}, %i\nret %r\n"
            text = "inputs %v:_(<3 x i8>), %i:_(i32)\n" + side + "=>\n" + side
            self.path.write_text(text)
            for index in ["00000000", "00000002", "00000003", "ffffffff", "poison"]:
                lanes = ["poison", "01", "02"]
                assignment.write_text(json.dumps({"%v": lanes, "%i": index}))
                values = ["poison"] * (1 if ty == "i8" else 3)
                if index in ("00000000", "00000002"):
                    k = int(index, 16)
                    values = [lanes[k]] if ty == "i8" else lanes[:k] + ["2a"] + lanes[k+1:]
                self.assertEqual(self.cli("eval", self.path, "--inputs", assignment)["outputs"], [[v, v] for v in values])

    def test_narrow_division(self):
        case = EX/"narrow-sdivrem.mir"
        for x,y,expected in [
            (-7,3,True), (7,-3,True), (0,0,False), (1 << 31,1,False),
            (-(1 << 31),-1,False), (-(1 << 31),1,True), (0,1 << 32,False),
            (None,2,False), (1,None,False),
        ]:
            def encode(v):
                return "poison" if v is None else f"{v % (1<<64):016x}"
            self.path.write_text(json.dumps({"%x":encode(x), "%y":encode(y)}))
            result = self.cli("eval",case,"--inputs",self.path)
            self.assertEqual(result["guard"],expected)
            if expected:
                q = abs(x)//abs(y) * (-1 if (x < 0) != (y < 0) else 1)
                self.assertEqual(result["outputs"], [[encode(v)]*2 for v in (q,x-q*y)])
        for old,new in [("pre sdivfits(%x, %y, 32)", ""), ("sdivfits","udivfits"),
                        (", 32)", ", 16)"), ("%a, %b","%b, %a")]:
            self.path.write_text(case.read_text().replace(old,new))
            self.assertEqual(self.cli("check",self.path,code=3)["reason"], "unsupported divisor")

        unsigned = (EX/"narrow-udivrem.mir").read_text()
        for old,new in [("%a, %b", "%ah, %b"), ("%a, %b", "%a, %bh")]:
            self.path.write_text(unsigned.replace(old,new))
            self.assertEqual(self.cli("check",self.path,code=3)["reason"], "unsupported divisor")
        for x,y,valid in [(0xffffffff,1,True), (1<<32,1,False), (1,0,False), (1,1<<32,False)]:
            self.path.write_text(json.dumps({"%x":f"{x:016x}", "%y":f"{y:016x}"}))
            result = self.cli("eval",EX/"narrow-udivrem.mir","--inputs",self.path)
            self.assertEqual(result["guard"],valid)
            if valid:
                self.assertEqual(result["outputs"], [[f"{v:016x}"]*2 for v in divmod(x,y)])

    @real_library_check
    def test_buffer_mask(self):
        text = (EX/"ptrmask-index.mir").read_text()
        for bad in [text.split("\n",1)[1], text.replace("-281474976710656","0"),
                    text.replace("ret %r\n=>", "ret %r, i64 0\n=>").rstrip() + ", %ext"]:
            self.path.write_text(bad)
            self.assertEqual(self.cli("check",self.path,code=3)["status"],"UNSUPPORTED")
        self.path.write_text(text.replace("i48","i47"))
        self.cli("check",self.path,code=2)
        self.path.write_text((EX/"ptrmask-p8.mir").read_text().replace("-281474976710656","0"))
        body = self.cli("prove",self.path)["certificate"]["body"]
        self.assertEqual(body["status"],"REFUTED")
        self.package(body)
        self.assertEqual(self.cli("replay", self.path)["status"], "REFUTED")

    @real_library_check
    def test_narrowing_and_masks_replay(self):
        for name in ("narrow-sdivrem","narrow-udivrem","ptrmask-index","ptrmask-p8",
                     "bfe-width","ubfx-mask"):
            with self.subTest(name=name):
                case = EX/(name+".mir")
                body = self.cli("prove",case)["certificate"]["body"]
                self.assertEqual(body["status"],"PROVED")
                self.package(body)
                self.assertEqual(self.cli("replay",self.path,"--rewrite",case)["status"],"PROVED")
        for width in (0,65):
            text = (EX/"bfe-width.mir").read_text().replace("i32 0, i32 64",f"i32 0, i32 {width}")
            self.path.write_text(text)
            self.cli("check",self.path,code=2)

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.path = self.work / "case.mir"

    def cli(self, *args, code=0):
        # The library check of the command has a limit of 1800 s (LIBRARY_LIMIT in integration/worker.py).
        result = subprocess.run([BIN, *args], cwd=self.work, capture_output=True,
                                timeout=COMMAND_LIMIT, text=True)
        self.assertEqual(result.returncode, code, (result.stdout, result.stderr))
        return json.loads(result.stdout if code != 1 else result.stderr)

    def test_dump(self):
        text = """inputs %0:_(i8)
; Quotient and remainder have distinct result registers.
%1:_(i8) = G_CONSTANT i8 -3
%2:_(i8) = G_SDIV %0(i8), %1
%3:_(i8) = G_SREM %0, %1
ret %2, %3
=>
%1:_(i8), %2:_(i8) = G_SDIVREM %0, i8 0xfd
ret %1, %2 ; keep both
"""
        self.path.write_text(text)
        expected = self.cli("check", EX/"divrem.mir")
        self.assertEqual(self.cli("check", self.path), expected)
        for old, new in [
            ("i8 -3", "i8 256"), ("i8 -3", "i8 -129"), ("i8 -3", "i9 -3"),
            ("%0(i8)", "%0(i16)"), ("%0(i8)", "%3"), ("ret %2, %3", "ret %2"),
            ("ret %1, %2", "ret %1, %3"), ("%1:_(i8),", "%2:_(i8),"),
            ("=>", ""), ("=>", "=>\n=>"), ("ret %1, %2", ""),
            ("ret %2, %3", "ret %2, %3\nret %2, %3"),
            ("G_SDIV %0", "G_SDIV exact %0"),
            ("=>", "=>\n%4:_(i8) = G_CONSTANT i8 0"),
        ]:
            with self.subTest(old=old, new=new):
                self.path.write_text(text.replace(old, new))
                self.assertEqual(self.cli("check", self.path, code=2)["status"], "INVALID_INPUT")

    def test_poison_flags(self):
        assignment_file = self.work / "inputs.json"
        for opcode, suffix, ty, good, bad in [
            ("nuw G_ADD", ", i8 1", "i8", 127, 255),
            ("nsw G_ADD", ", i8 1", "i8", 255, 127),
            ("nuw G_SUB", ", i8 1", "i8", 128, 0),
            ("nsw G_SUB", ", i8 1", "i8", 0, 128),
            ("nsw nuw G_MUL", ", i8 2", "i8", 63, 64),
            ("nuw G_SHL", ", i32 1", "i8", 64, 128),
            ("nsw G_SHL", ", i32 1", "i8", 128+64, 64),
            ("exact G_ASHR", ", i8 1", "i8", 254, 255),
            ("exact G_LSHR", ", i8 1", "i8", 2, 3),
            ("exact G_UDIV", ", i8 3", "i8", 255, 254),
            ("exact G_SDIV", ", i8 3", "i8", 253, 255),
            ("nuw G_TRUNC", "", "i4", 15, 16),
            ("nsw G_TRUNC", "", "i4", 255, 15),
            ("nneg G_ZEXT", "", "i16", 127, 128),
            ("nneg G_UITOFP", "", "f32", 127, 128),
            ("disjoint G_OR", ", i8 1", "i8", 2, 3),
            ("samesign G_ICMP intpred(ult),", ", i8 1", "i1", 1, 128),
        ]:
            with self.subTest(opcode=opcode):
                side = f"%r:_({ty}) = {opcode} %x(i8){suffix}\nret %r\n"
                self.path.write_text(side + "=>\n" + side.replace(opcode, opcode[opcode.index("G_"):]))
                for x in (good, bad):
                    assignment_file.write_text(json.dumps({"%x":f"{x:02x}"}))
                    (s,t), = self.cli("eval", self.path, "--inputs", assignment_file)["outputs"]
                    self.assertNotEqual(t, "poison")
                    self.assertEqual(s, t if x == good else "poison")
        for op in ("nuw nuw G_ADD", "inbounds G_ADD", "exact G_ADD", "samesign G_ADD"):
            self.path.write_text(f"%r:_(i8) = {op} %x(i8), i8 1\nret %r\n=>\nret %x\n")
            self.cli("check", self.path, code=2)

    @real_library_check
    def test_flag_direction(self):
        plain = "%r:_(i8) = G_MUL %x(i8), i8 2\nret %r\n"
        flagged = plain.replace("G_MUL", "nuw nsw G_MUL")
        for src, dst, status in [(plain, flagged, "REFUTED"), (flagged, plain, "PROVED")]:
            self.path.write_text(src + "=>\n" + dst)
            result = self.cli("prove", self.path)
            self.assertEqual(result["status"], status)
            self.package(result["certificate"]["body"])
            self.assertEqual(self.cli("replay", self.path)["status"], status)

    def test_inferred_inputs(self):
        text = """%r:_(i8) = G_XOR %9(i8), %2(i8)
ret %r
=>
ret %9
"""
        self.path.write_text(text)
        self.assertEqual(self.cli("check", self.path)["dag"]["inputs"], [8,8])
        self.path.write_text("pre zero(%2)\n" + text)
        self.assertEqual(self.cli("check", self.path), self.cli("check", EX/"xor.mir"))
        for old, new in [("%2(i8)", "%2"), ("%2(i8)", "%r(i8)"),
                         ("ret %r", "%2:_(i8) = G_ADD %r, %9\nret %2"),
                         ("ret %9", "ret %2(f8)"), ("ret %9", "ret %3(i8)"),
                         ("ret %9", "ret %r(i8)"), ("ret %9", "ret %9(i16)")]:
            self.path.write_text(text.replace(old, new))
            self.assertEqual(self.cli("check", self.path, code=2)["status"], "INVALID_INPUT")
        self.path.write_text("inputs %9:_(i8)\n" + text)
        self.assertEqual(self.cli("check", self.path, code=2)["status"], "INVALID_INPUT")
        self.path.write_text("ret %4(<2 x i8>)\n=>\nret %4")
        self.assertEqual(self.cli("check", self.path)["layout"]["inputs"], [["%4",2,8]])

    def test_text_guards(self):
        text = """inputs %x:_(s8), %y:_(s8)
pre defined(%x) && masks(%x, %y, false) && ult(%x, %y)
ret %x
=>
ret %y
"""
        self.path.write_text(text)
        self.assertEqual(self.cli("check", self.path)["dag"]["guard"],
                         ["and", ["defined",8,0],
                          ["and", ["masks",8,0,1,False], ["ult",8,0,1]]])
        for old, new in [("false", "0"), ("defined(%x)", "defined(%z)"),
                         ("ult(%x, %y)", "required(%x, 0x100)"),
                         ("ret %x", "pre %x broken\nret %x")]:
            self.path.write_text(text.replace(old, new))
            self.assertEqual(self.cli("check", self.path, code=2)["status"], "INVALID_INPUT")

    def test_known_bits(self):
        path = EX/"knownbits.mir"
        text = path.read_text()
        result = self.cli("check", path)
        self.assertEqual(result["dag"]["guard"], ["knownbits",8,0,"84","48"])
        bare = text.replace(" KnownBits:01??10??", "")
        for guard in ("pre %0(i8) KnownBits:01??10??", "pre %0 knownbits 01??10??",
                      "inputs %0:_(i8)\npre knownbits(%0, 01??10??)"):
            self.path.write_text(guard + "\n" + bare)
            self.assertEqual(self.cli("check", self.path), result)
        self.path.write_text("pre %0(i8) defined\npre %0 knownbits 01??10??\n" + bare)
        self.assertEqual(self.cli("check",self.path)["dag"]["guard"],
                         ["and",["defined",8,0],result["dag"]["guard"]])
        for bad in [text.replace("01??10??", bad) for bad in ("01??1!??","01??10?","01??1x??")]+[
                text.replace("ret %1", "ret %1 KnownBits:01001000"),
                text.replace("ret i8 0x48", "ret %0 KnownBits:01??10??"),
                "pre %0(i16) defined\n"+text, "pre %0 KnownBits:11??????\n"+text]:
            self.path.write_text(bad)
            self.assertEqual(self.cli("check",self.path,code=2)["status"], "INVALID_INPUT")
        vector = "ret %0(<2 x s5>) KnownBits:1?0??\n=>\nret %0"
        self.path.write_text(vector)
        self.assertEqual(self.cli("check",self.path)["dag"]["guard"],
                         ["and",["knownbits",5,0,"04","10"],["knownbits",5,1,"04","10"]])

    def test_known_eval(self):
        path = EX/"knownbits.mir"
        self.assertEqual(self.cli("eval",path,"--inputs",EX/"knownbits-inputs.json"),
                         dict(status="EVALUATED",guard=True,refines=True,outputs=[["48","48"]]))
        for value, expected in [("5b",False), (["5b","01011011"],True),
                                (["poison","01??10??"],True)]:
            self.path.write_text(json.dumps({"%0":value}))
            self.assertEqual(self.cli("eval",path,"--inputs",self.path)["guard"], expected)
        for value in (["5b","00??10??"],["5b","!1??10??"],["5b",1]):
            self.path.write_text(json.dumps({"%0":value}))
            self.assertEqual(self.cli("eval",path,"--inputs",self.path,code=2)["status"],
                             "INVALID_INPUT")

    @real_library_check
    def test_known_proof(self):
        path = EX/"knownbits.mir"
        weak = path.read_text().replace("01??10??","0???10??")
        for text, status in [(path.read_text(),"PROVED"), (weak,"REFUTED")]:
            self.path.write_text(text)
            body = self.cli("prove",self.path)["certificate"]["body"]
            self.assertEqual(body["status"], status)
            self.package(body)
            self.assertEqual(self.cli("replay",self.path)["status"], status)
            body["rewrite"] = text.replace("0???10??","01??10??") if text == weak else weak
            self.reject(body)

    @real_library_check
    def test_known_tuple(self):
        self.path.write_text("""pre %0 defined
%r:_(s8) = G_AND i8 0xcc, %0(s8) KnownBits:01??10??
%s:_(s8) = G_XOR %1(s8) KnownBits:00000000, %0 KnownBits:01??10??
ret %r, %s
=>
ret i8 0x48, %0
""")
        body = self.cli("prove",self.path)["certificate"]["body"]
        self.assertEqual(body["status"], "PROVED")
        self.package(body)
        self.assertEqual(self.cli("replay",self.path)["status"], "PROVED")
        body["proof"]["steps"][0][1] = -1
        self.reject(body)

    def test_slots(self):
        reply = self.cli("check", EX/"carry.mir")
        self.assertEqual(reply["status"], "CHECKED")
        self.assertEqual(reply["dag"]["outputs"], [
            [["n",0,0],["n",1,0]], [["n",2,0],["n",1,1]]])

    @real_library_check
    def test_split_limits(self):
        stmt = ["%parts","G_UNMERGE_VALUES",[1]*64,[["lit",64,"8000000000000001"]]]
        pairs = [[f"%parts.{i}",["lit",1,str(int(i in (0,63)))]] for i in range(64)]
        case = dict(inputs=[],guard=["true"],source=[stmt],target=[],outputs=pairs)
        self.path.write_text(json.dumps(case))
        proof = self.work/"split.gmir"
        self.assertEqual(self.cli("prove",self.path,"--certificate",proof)["status"],"PROVED")
        self.assertEqual(self.cli("replay",proof)["status"],"PROVED")
        for bad in ("64","00","-1","1.0"):
            pairs[-1][0] = "%parts."+bad
            self.path.write_text(json.dumps(case))
            self.assertEqual(self.cli("check",self.path,code=2)["status"],"INVALID_INPUT")
        pairs[-1][0] = "%parts.63"
        pairs.append(pairs[0])
        self.path.write_text(json.dumps(case))
        self.assertEqual(self.cli("check",self.path,code=3)["status"],"UNSUPPORTED")

    def test_tuple_budget(self):
        statements = [[f"%v{i}","G_ADD",[8],[f"%v{i-1}"]*2] for i in range(1,8)]
        pair = ["%v7",["lit",8,"00"]]
        case = dict(inputs=[["%v0",8]],guard=["true"],source=statements,target=[],outputs=[pair]*16)
        self.path.write_text(json.dumps(case))
        self.assertEqual(self.cli("check",self.path)["status"],"CHECKED")
        case["outputs"].append(pair)
        self.path.write_text(json.dumps(case))
        self.assertEqual(self.cli("check",self.path,code=3)["reason"],"expression budget")

    def test_eval(self):
        self.assertEqual(self.cli("eval", EX/"xor.mir", "--inputs", EX/"inputs.json"),
                         dict(status="EVALUATED", guard=True, refines=True, outputs=[["11","11"]]))
        for value, expected in [("01", False), ("poison", False), (["poison","ff","00"], True)]:
            self.path.write_text(json.dumps({"%x":"11","%y":value}))
            reply = self.cli("eval", EX/"xor.mir", "--inputs", self.path)
            self.assertIs(reply["guard"], expected)
        for bad in [{}, {"%x":"11","%y":["01","ff","00"]}]:
            self.path.write_text(json.dumps(bad))
            reply = self.cli("eval", EX/"xor.mir", "--inputs", self.path, code=2)
            self.assertEqual(reply["status"], "INVALID_INPUT")

    def test_shapes(self):
        original = """{
          "inputs": [["%x", 32], ["%y", 32]], "guard": ["true"],
          "source": [["%s", "G_ADD", [32], ["%x", "%y"]],
                     ["%c", "G_ICMP:ult", [1], ["%s", "%x"]]],
          "target": [["%pair", "G_UADDO", [32, 1], ["%x", "%y"]]],
          "outputs": [["%s", "%pair.0"], ["%c", "%pair.1"]]
        }"""
        self.path.write_text(original)
        self.assertEqual(self.cli("check", self.path), self.cli("check", EX/"carry.mir"))
        for old, new in [('"%pair.1"', '"%pair.2"'), ("[32, 1]", "[8, 1]"),
                         ('"%s", "%x"', '"%c", "%x"'), ('"%pair.0"', '"%s"'),
                         ('"inputs":', '"inputs": [], "inputs":'), ("[32]", "[true]")]:
            with self.subTest(old=old):
                self.path.write_text(original.replace(old, new))
                self.assertEqual(self.cli("check", self.path, code=2)["status"], "INVALID_INPUT")
        self.path.write_text(original.replace("G_ADD", "G_LOAD"))
        self.assertEqual(self.cli("check", self.path, code=3)["status"], "UNSUPPORTED")

    def test_scalar_profile(self):
        import sys
        sys.path.insert(0, str(ROOT / "integration"))
        self.addCleanup(sys.path.pop, 0)
        from generic_cases import probes, operation, probe_literals
        from mir import Unsupported, encode_inputs, lower
        from test_worker import evaluate
        count = 0
        for op, widths, results, values, expected in probes():
            with self.subTest(op=op):
                literals = probe_literals(op)
                case = operation("G_"+op, widths, results, [values], literals)
                names = ["%v"+str(i) for i in range(len(widths))]
                operands = names + case["dag"]["nodes"][0][2][len(names):]
                stmt = ["%r","G_"+op,results,operands]
                rewrite = dict(inputs=list(zip(names,widths)), guard=["true"],
                               source=[stmt],target=[stmt],
                               outputs=[[f"%r.{i}"]*2 for i in range(len(results))])
                dag = case["dag"]
                if op == "FPEXT" and widths == [16]:
                    with self.assertRaisesRegex(Unsupported, "fp-format-unknown"):
                        lower(json.dumps(rewrite))
                else:
                    self.assertEqual(lower(json.dumps(rewrite)), (names, dag))

                # The same probes in dump syntax must reach the identical Lean DAG.
                opcode, _, imm = op.partition(":")
                # A conversion needs the name of its format. An integer type of 16 bits gives none.
                letter = "f" if opcode in ("FPEXT", "FPTRUNC") else "i"
                inputs = ", ".join(f"{x}:_({letter}{w})" for x, w in zip(names, widths, strict=True))
                defs = ", ".join(f"%r{i}:_({letter}{w})" for i, w in enumerate(results))
                outputs = ", ".join(f"%r{i}" for i in range(len(results)))
                args = names + [f"i{w} {value}" for w, value in literals]
                if opcode in ("ICMP", "FCMP"):
                    kind = "intpred" if opcode == "ICMP" else "floatpred"
                    args.insert(0, f"{kind}({imm})")
                elif imm:
                    args.append(imm)
                side = f"{defs} = G_{opcode} {', '.join(args)}\nret {outputs}"
                text = f"inputs {inputs}\n{side}\n=>\n{side}\n"
                self.assertEqual(lower(text), (names, dag))
                bindings = {n: f"{v % (1 << w):0{(w+3)//4}x}" for n, w, v in zip(names, widths, values, strict=True)}
                row = evaluate(dag, encode_inputs(names, dag, bindings))
                self.assertEqual([int(a,16) for a,_ in row["outputs"]], expected)
                count += 1
        self.assertEqual(count, 89)

    @real_library_check
    def test_vector(self):
        case = EX/"vector.mir"
        result = self.cli("eval", case, "--inputs", EX/"vector-inputs.json")
        expected = ["00000003", "poison", "00000000", "00000009"]
        self.assertEqual(result["outputs"], [[v,v] for v in expected])
        self.assertEqual(result["layout"], dict(inputs=[["%x",4,32],["%y",4,32]], outputs=[[4,32]]))
        body = self.cli("prove", case)["certificate"]["body"]
        self.assertEqual(body["status"], "PROVED")
        self.assertEqual(body["layout"], result["layout"])
        self.package(body)
        self.assertEqual(self.cli("replay", self.path, "--rewrite", case)["status"], "PROVED")
        body["layout"]["outputs"] = [[2,32],[2,32]]
        self.reject(body)
        for values in [[], ["00000001"]*3, ["00"]*4, "00000001"]:
            bindings = json.loads((EX/"vector-inputs.json").read_text())
            bindings["%x"] = values
            self.path.write_text(json.dumps(bindings))
            self.assertEqual(self.cli("eval", case, "--inputs", self.path, code=2)["status"],
                             "INVALID_INPUT")

    @real_library_check
    def test_scalable(self):
        case = EX/"scalable.mir"
        result = self.cli("eval", case, "--inputs", EX/"scalable-inputs.json")
        self.assertEqual(result["vscale"], 2)
        self.assertEqual(result["layout"]["scalable"], 2)
        self.assertTrue(result["refines"])
        self.assertEqual(result["outputs"], [["0000000000001000"]*2, ["0000000000002004"]*2,
                                             ["poison","0000000000002ffc"], ["poison"]*2])
        self.assertEqual(self.cli("prove", case, "--certificate", self.path)["status"], "PROVED")
        self.assertEqual(self.cli("replay", self.path, "--rewrite", case)["status"], "PROVED")
        source = subprocess.check_output([BIN, "export-lean", case], cwd=self.work, text=True)
        self.assertIn("def proposition : Prop := rewrite.ScalableValid 2", source)
        exported = self.work/"Independent.lean"
        exported.write_text(source + "\nexample : rewrite.ScalableValid 2 := verified\n")
        subprocess.run(["lake", "env", "lean", exported], cwd=ROOT, check=True, timeout=90)

    @real_library_check
    def test_scalable_witness(self):
        self.path.write_text("""%r:_(<vscale x 2 x i8>) = G_ADD %a(<vscale x 2 x i8>), %b(<vscale x 2 x i8>)
ret %a, %r
=>
%r:_(<vscale x 2 x i8>) = nuw G_ADD %a, %b
ret %a, %r
""")
        result = self.cli("prove", self.path)
        self.assertEqual(result["status"], "REFUTED")
        proof = result["proof"]
        self.assertEqual(proof["output"], 2)
        self.assertEqual(proof["observed"]["vscale"], 1)
        assignment_file = self.work/"inputs.json"
        assignment_file.write_text(json.dumps(proof["witness"]))
        observed = self.cli("eval", self.path, "--inputs", assignment_file)
        self.assertEqual(proof["observed"], {k: observed[k] for k in proof["observed"]})
        body = result["certificate"]["body"]
        self.package(body)
        self.assertEqual(self.cli("replay", self.path)["status"], "REFUTED")
        body["proof"]["witness"]["%a"][1] = "00"
        self.reject(body)

    def test_scalable_shapes(self):
        case = EX/"scalable.mir"
        vals = json.loads((EX/"scalable-inputs.json").read_text())
        for n, m, code in [(0,0,2), (1,1,2), (2,4,2), (3,3,2), (258,258,3)]:
            vals["%index"], vals["%base"] = ["poison"]*n, ["poison"]*m
            self.path.write_text(json.dumps(vals))
            self.cli("eval", case, "--inputs", self.path, code=code)
        for n, code in [("0", 2), ("65", 3), ("4", 3)]:
            self.path.write_text(case.read_text().replace("vscale x 2", "vscale x "+n, 1))
            self.cli("check", self.path, code=code)
        for op in ["G_VECREDUCE_ADD %x", "G_EXTRACT_VECTOR_ELT %x, i32 0"]:
            side = f"%r:_(i8) = {op}\nret %r\n"
            self.path.write_text("inputs %x:_(<vscale x 1 x s8>)\n" + side + "=>\n" + side)
            self.cli("check", self.path, code=3)

    def test_scalable_partial_flags(self):
        text = (EX/"scalable.mir").read_text().replace("= G_MUL", "= nsw G_MUL")
        self.path.write_text(text)
        result = self.cli("prove", self.path)
        self.assertEqual(result["status"], "PROVED")
        self.assertEqual(result["proof"]["steps"], ["refineExpr"])
        self.path.write_text(text.replace("nuw nsw", "nuw"))
        self.assertEqual(self.cli("prove", self.path)["status"], "REFUTED")

    def test_scalable_gep(self):
        text = (EX/"scalable-gep.mir").read_text()
        inputs, sides = text.split("\n", 1)
        reference, actual = sides.split("=>\n")
        for rewrite, status in [(text, "PROVED"), (inputs + "\n" + actual + "=>\n" + reference, "PROVED"),
                                (text.replace("i64 12", "i64 13"), "REFUTED")]:
            with self.subTest(rewrite=rewrite):
                self.path.write_text(rewrite)
                self.assertEqual(self.cli("prove", self.path)["status"], status)

    def test_scalable_guard(self):
        self.path.write_text("""%r:_(<vscale x 1 x s8>) = G_XOR %x(<vscale x 1 x s8>), %y(<vscale x 1 x s8>) KnownBits:00000000
ret %r
=>
ret %x
""")
        assignment_file = self.work/"inputs.json"
        assignment_file.write_text('{"%x":["01","02"],"%y":[["00","00000000"],"01"]}')
        result = self.cli("eval", self.path, "--inputs", assignment_file)
        self.assertFalse(result["guard"])
        self.assertFalse(result["refines"])
        self.assertEqual(result["outputs"], [["01","01"],["03","02"]])
        assignment_file.write_text('{"%x":["01","02"],"%y":[["00","00000000"],["00","00000000"]]}')
        self.assertTrue(self.cli("eval", self.path, "--inputs", assignment_file)["guard"])
        self.assertEqual(self.cli("prove", self.path)["status"], "PROVED")

    @real_library_check
    def test_vector_routing(self):
        case = EX/"shuffle.mir"
        text = case.read_text()
        source = subprocess.check_output([BIN, "export-lean", case], cwd=self.work, text=True)
        self.assertIn("theorem verified : rewrite.Valid", source)
        exported = self.work/"Independent.lean"
        exported.write_text(source)
        subprocess.run(["lake", "env", "lean", exported], cwd=ROOT, check=True, timeout=90)
        self.path.write_text(text.replace("3, 0, 5, 3", "3, 0, 3, 5"))
        result = self.cli("prove", self.path)
        self.assertEqual(result["status"], "REFUTED")
        proof = result["proof"]
        self.assertEqual(proof["output"], 2)
        path = self.work/"witness.json"
        path.write_text(json.dumps(proof["witness"]))
        observed = self.cli("eval", self.path, "--inputs", path)
        self.assertEqual(observed["outputs"], proof["observed"]["outputs"])
        self.package(result["certificate"]["body"])
        self.assertEqual(self.cli("replay", self.path)["status"], "REFUTED")
        for old,new,code in [("5, 3)", "8, 3)", 2), ("5, 3)", "5)", 2),
                             ("G_SHUFFLE_VECTOR", "G_SHUFFLE_VECTOR:3.0.5.3", 2),
                             ("i32 3","i32 4",3),
                             ("<4 x i8>", "<vscale x 4 x i8>", 3),
                             ("<4 x i8>", "<4 x f32>", 2)]:
            self.path.write_text(text.replace(old,new))
            self.cli("check", self.path, code=code)
        # A register index is valid. Reading past the last lane must produce poison.
        self.path.write_text(text.replace("i32 0", "%a"))
        checked = self.cli("check", self.path)
        self.assertEqual(checked["status"], "CHECKED")
        self.assertEqual(checked["dag"]["nodes"][:2], [
            ["G_ICMP:ult", [1], [["in", 3, 8], ["lit", 8, "04"]]],
            ["require", [8], [["n", 0, 0], ["in", 3, 8]]]])

    def test_pointer_flags(self):
        assignment_file = self.work / "inputs.json"
        mask = (1 << 64) - 1
        for flags, base, off, poison in [
                ("nuw", 0, -1, False), ("nusw", 0, -1, True),
                ("nuw", 1, -1, True), ("nusw", 1, -1, False),
                ("nusw", mask, 1, True), ("nuw", mask, 1, True),
                ("inbounds", 0, 0, False), ("inbounds", 0, 16, True),
                ("inbounds", 15, 1, True), ("inbounds", 16, 16, False),
                ("inbounds", 32, -16, False), ("inbounds", 32, 1, True),
                ("inbounds", 33, -1, True), ("inbounds", 33, 0, False),
                ("nusw inbounds", 16, -1, True), ("nuw inbounds", 32, -1, True)]:
            with self.subTest(flags=flags, base=base, off=off):
                side = f"%r:_(p0) = G_PTR_ADD %p(p0), i64 {off}\nret %r\n"
                self.path.write_text(side.replace("G_PTR", flags+" G_PTR") + "=>\n" + side)
                inputs = {"%p":f"{base:016x}"}
                if "inbounds" in flags:
                    inputs.update({"%p.lo":f"{16:016x}", "%p.hi":f"{32:016x}"})
                assignment_file.write_text(json.dumps(inputs))
                value = f"{(base+off)&mask:016x}"
                self.assertEqual(self.cli("eval", self.path, "--inputs", assignment_file)["outputs"],
                                 [["poison" if poison else value, value]])

    @real_library_check
    def test_pointer_lanes(self):
        path = EX/"ptr.mir"
        result = self.cli("eval", path, "--inputs", EX/"ptr-inputs.json")
        self.assertEqual(result["outputs"], [["0000000000001010"]*2, ["poison","0000000000001014"]])
        self.assertEqual(self.cli("prove", path, "--certificate", self.path)["status"], "PROVED")
        self.assertEqual(self.cli("replay", self.path, "--rewrite", path)["status"], "PROVED")
        self.path.write_text("""%a:_(<2 x p0>) = inbounds G_PTR_ADD %x(<2 x p0>), %d(<2 x i64>)
%b:_(<2 x p0>) = inbounds G_PTR_ADD %a, %d
ret %b
=>
ret %x
""")
        assignment_file = self.work / "inputs.json"
        assignment_file.write_text(json.dumps({k:[f"{x:016x}" for x in v] for k,v in
                                      [("%x",[8,8]),("%d",[1,1]),("%x.lo",[4,4]),("%x.hi",[9,10])]}))
        outputs = self.cli("eval", self.path, "--inputs", assignment_file)["outputs"]
        self.assertEqual([s for s,_ in outputs], ["poison","000000000000000a"])

    def test_pointer_types(self):
        text = """%p:_(p0) = G_INTTOPTR %x(i32)
%q:_(p0) = G_PTRMASK %p, i64 -4
%r:_(i32) = G_PTRTOINT %q
ret %r
=>
%r:_(i32) = G_AND %x, i32 -4
ret %r
"""
        assignment_file = self.work / "inputs.json"
        assignment_file.write_text('{"%x":"fffffffb"}')
        self.path.write_text(text)
        self.assertEqual(self.cli("eval", self.path, "--inputs", assignment_file)["outputs"],
                         [["fffffff8"]*2])
        for old, new, code in [("G_PTRMASK", "G_ADD", 2), ("p0", "p1", 3),
                               ("G_INTTOPTR %x(i32)", "G_CONSTANT i64 0", 2),
                               ("i64 -4", "i32 -4", 2), ("G_PTRTOINT", "G_INTTOPTR", 2),
                               ("ret %r\n=>", "ret %q\n=>", 2),
                               ("G_PTRMASK", "nsw G_PTR_ADD", 2),
                               ("G_PTRMASK", "inbounds G_PTR_ADD", 3)]:
            self.path.write_text(text.replace(old, new))
            self.cli("check", self.path, code=code)

    def test_generic_types_before_lowering(self):
        for stmt in ("%r:_(i32) = G_BITCAST %x(i32)",
                     "%r:_(<2  x i8>) = G_BITCAST %x(<2 x i8>)",
                     "%r:_(i32) = G_ADD %x(i32), %y(f32)",
                     "%r:_(p0) = G_PTRMASK %p(p0), %m(f64)",
                     "%r:_(f64) = G_PTRTOINT %p(p0)",
                     "%r:_(<2 x p0>) = G_INTTOPTR %x(<2 x f64>)",
                     "%r:_(i32) = G_UMULL i16 2, %x(f16)",
                     "%r:_(i32) = G_SMULL i16 2, %x(f16)",
                     "%r:_(s16) = G_SMULL %x(i8), %x",
                     "%r:_(<2 x i16>) = G_UMULL %x(<2 x s8>), %x",
                     "%c:_(i32) = G_CONSTANT i32 1\n%r:_(f32) = G_FABS %c",
                     "%r:_(i48) = G_FABS %x(<3 x bf16>)",
                     "%r:_(<2 x f32>) = G_BUILD_VECTOR %x(i32), %y(f32)",
                     "%r:_(<2 x i32>) = G_SHUFFLE_VECTOR %x(<2 x f32>), %x, shufflemask(0, 1)",
                     "%r:_(i32) = G_MERGE_VALUES %x(i16), %y(f16)",
                     "%r:_(i1) = G_ICMP intpred(eq), %x(i32), %y(f32)"):
            with self.subTest(stmt=stmt):
                self.path.write_text(f"{stmt}\nret %r\n=>\n{stmt}\nret %r\n")
                self.assertEqual(self.cli("check",self.path,code=2)["status"], "INVALID_INPUT")
        for stmt in ("%r:_(f32) = G_BITCAST %x(i32)",
                     "%r:_(<2 x i16>) = G_BITCAST %x(<2 x f16>)",
                     "%r:_(s32) = G_ADD %x(i32), %y(s32)",
                     "%r:_(i16) = G_SMULL %x(i8), %y(s8)",
                     "%r:_(i32) = G_UMULL i16 2, %x(i16)",
                     "%r:_(i32) = G_SMULL i16 2, %x(s16)",
                     "%r:_(p0) = G_INTTOPTR %x(s64)",
                     "%r:_(f32) = G_FCOPYSIGN %x(f32), %y(f16)"):
            self.path.write_text(f"{stmt}\nret %r\n=>\n{stmt}\nret %r\n")
            self.cli("check",self.path)

    def test_vector_bitfields(self):
        for op in ("G_UBFX","G_SBFX"):
            side = f"""%a:_(<2 x i8>) = G_SPLAT_VECTOR i8 0
%b:_(<2 x i8>) = G_SPLAT_VECTOR i8 2
%r:_(<2 x i8>) = {op} %x(<2 x i8>), %a, %b
ret %r
"""
            self.path.write_text(side + "=>\n" + side)
            self.assertEqual(self.cli("check",self.path,code=2)["status"], "INVALID_INPUT")

    def test_vector_types(self):
        text = (EX/"vector.mir").read_text()
        for old, new, code in [("%x(<4 x i32>)", "%x(<2 x i64>)", 2),
                               ("%y:_(<4 x i32>)", "%y:_(i32)", 2),
                               ("%sum:_(<4 x i32>)", "%sum:_(<2 x i32>)", 2),
                               ("G_ADD", "G_FADD", 3), ("G_ADD", "G_FNEG", 2),
                               ("<4 x i32>", "<16 x i32>", 3)]:
            self.path.write_text(text.replace(old,new))
            self.cli("check", self.path, code=code)
        self.path.write_text("inputs %x:_(<2 x i8>), %y:_(i8)\nret %x\n=>\nret %y\n")
        self.cli("check", self.path, code=2)

    def test_discarded_lane(self):
        text = """inputs %x:_(<2 x i8>)
%d:_(<2 x i8>) = G_BUILD_VECTOR i8 2, i8 0
%v:_(<2 x i8>) = G_UDIV %x, %d
%a:_(i8) = G_EXTRACT_VECTOR_ELT %v, i32 0
ret %a
=>
ret i8 0
"""
        self.path.write_text(text)
        self.assertEqual(self.cli("check", self.path, code=3)["reason"], "unsupported divisor")
        self.path.write_text(text.replace("i8 0","i8 1"))
        self.assertEqual(len(self.cli("check", self.path)["dag"]["nodes"]), 1)

    def test_vector_results(self):
        side = """%r:_(<2 x i8>), %c:_(<2 x i1>) = G_UADDO %x, %y
%z:_(<2 x i8>) = G_SELECT %c, %r, %x
%v:_(<2 x i8>) = G_INSERT_VECTOR_ELT %z, i8 7, i32 0
%j:_(<4 x i8>) = G_CONCAT_VECTORS %v, %z
%a:_(i8) = G_VECREDUCE_ADD %j
ret %r, %c, %a
"""
        self.path.write_text("inputs %x:_(<2 x i8>), %y:_(<2 x i8>)\n" + side + "=>\n" + side)
        data = self.work/"inputs.json"
        data.write_text(json.dumps({"%x":["ff","02"],"%y":["02","03"]}))
        result = self.cli("eval",self.path,"--inputs",data)
        self.assertEqual(result["layout"]["outputs"], [[2,8],[2,1],[1,8]])
        self.assertEqual(result["outputs"], [[v,v] for v in ("01","05","1","0","0c")])

    def test_vector_index(self):
        def rewrite(width, op, insert=True):
            text = f"inputs %x:_(<4 x i8>), %i:_(i{width})\n"
            index = "%i"
            if op:
                text += f"%k:_(i32) = {op}\n"
                index = "%k"
            if insert:
                text += f"%v:_(<4 x i8>) = G_INSERT_VECTOR_ELT %x, i8 42, {index}\n"
            text += f"%r:_(i8) = G_EXTRACT_VECTOR_ELT %x, {index}\n"
            return text + f"ret %r, {'%v' if insert else '%x'}\n=>\nret i8 0, %x\n"

        self.path.write_text(rewrite(1, None))
        refused = self.cli("check", self.path, code=3)
        self.assertEqual(refused["status"], "UNSUPPORTED")
        self.assertEqual(refused["reason"], "index type cannot represent every lane")

        # Each row gives the input and the selected lane, or None for an invalid index.
        bounded = [("00000004", 0), ("00000005", 1), ("00000006", 2), ("00000007", 3)]
        cases = [
            (32, "G_AND %i, i32 3", True, bounded),
            (32, "G_UREM %i, i32 4", True, bounded),
            (32, "G_AND %i, i32 4", True, [("00000003", 0), ("00000004", None)]),
            (32, "G_UREM %i, i32 5", True, [("00000008", 3), ("00000004", None), ("00000005", 0)]),
            (32, "G_ADD %i, i32 0", True, [("00000003", 3), ("00000004", None), ("ffffffff", None)]),
        ]
        first_two = [("0", 0), ("1", 1)]
        all_lanes = first_two + [("2", 2), ("3", 3)]
        past_end = [("4", None), ("7", None)]
        for width, rows in [(1, first_two), (2, all_lanes), (3, all_lanes + past_end)]:
            cases.append((width, "G_ZEXT %i", True, rows))
            cases.append((width, None, False, rows))
            if width >= 2:
                cases.append((width, None, True, rows))

        path = self.work / "inputs.json"
        for width, op, insert, rows in cases:
            with self.subTest(width=width, op=op, insert=insert):
                self.path.write_text(rewrite(width, op, insert))
                self.assertEqual(self.cli("check", self.path)["status"], "CHECKED")
                for idx, pos in rows + [("poison", None)]:
                    # Keep all old lanes defined when every inserted lane must become poison.
                    lanes = ["10", "11", "12" if pos is None else "poison", "13"]
                    path.write_text(json.dumps({"%x": lanes, "%i": idx}))
                    result = self.cli("eval", self.path, "--inputs", path)
                    extracted = "poison" if pos is None else lanes[pos]
                    vector = lanes.copy()
                    if insert and pos is None:
                        vector = ["poison"] * 4
                    elif insert:
                        vector[pos] = "2a"
                    expected = [[extracted, "00"]] + [[v, old] for v, old in zip(vector, lanes, strict=True)]
                    self.assertTrue(result["guard"], idx)
                    self.assertEqual(result["outputs"], expected, idx)

    @real_library_check
    def test_vector_guard(self):
        self.path.write_text((EX/"xor.mir").read_text().replace("i8","<4 x i8>"))
        data = self.work/"inputs.json"
        row = {"%x":["01"]*4,"%y":[["00","ff","00"]]*4}
        for expected in [True,False]:
            data.write_text(json.dumps(row))
            self.assertEqual(self.cli("eval",self.path,"--inputs",data)["guard"], expected)
            row["%y"][-1] = "01"
        body = self.cli("prove", self.path)["certificate"]["body"]
        self.assertEqual(body["status"], "PROVED")
        self.package(body)
        self.assertEqual(self.cli("replay", self.path)["status"], "PROVED")
        body["proof"]["steps"][1][1] = 0
        self.reject(body)

    @real_library_check
    def test_intrinsic_profile(self):
        text = (EX/"mulhi.mir").read_text()
        result = self.cli("prove", EX/"mulhi.mir")
        self.assertEqual(result["status"], "PROVED")
        body = result["certificate"]["body"]
        self.assertEqual(body["dag"]["nodes"][-1][0],
                         "G_INTRINSIC:amdgcn-amd-amdhsa:gfx1100:ieee-preserve:llvm.amdgcn.mulhi.i24")
        self.package(body)
        self.assertEqual(self.cli("replay", self.path)["status"], "PROVED")
        for old, new in [("gfx1100","gfx900"), ("ieee-preserve","flush"),
                         ("amdgcn-amd-amdhsa","aarch64-linux-gnu"), ("mulhi.i24","rcp")]:
            changed = text.replace(old, new)
            self.path.write_text(changed)
            self.assertEqual(self.cli("check", self.path, code=3)["status"], "UNSUPPORTED")
            self.reject(dict(body, rewrite=changed))
        for bad in [text.split("\n",1)[1], text.replace("intrinsic(@", "intrinsic("),
                    text.replace("), %x, %y", "), %x")]:
            self.path.write_text(bad)
            self.assertEqual(self.cli("check", self.path, code=2)["status"], "INVALID_INPUT")

    @real_library_check
    def test_intrinsic_signedness(self):
        text = (EX/"amdgcn.mir").read_text()
        self.path.write_text(text.replace(".i24",".u24"))
        self.assertEqual(self.cli("prove", self.path)["status"], "PROVED")
        self.path.write_text(text.replace("mulhi.i24","mulhi.u24"))
        result = self.cli("prove", self.path)
        self.assertEqual(result["status"], "REFUTED")
        x, y = (int(result["proof"]["witness"][n][0], 16) % (1 << 24) for n in ("%x", "%y"))
        def signed(v):
            return v if v < 1 << 23 else v - (1 << 24)
        self.assertEqual(result["proof"]["observed"]["outputs"],
                         [[f"{(signed(x) * signed(y) >> 32) % (1 << 32):08x}", f"{x*y >> 32:08x}"]])
        self.package(result["certificate"]["body"])
        self.assertEqual(self.cli("replay", self.path)["status"], "REFUTED")

    @real_library_check
    def test_divrem(self):
        original = (EX/"divrem.mir").read_text()
        self.path.write_text(original)
        proof = self.work/"div.gmir"
        self.assertEqual(self.cli("prove",self.path,"--certificate",proof)["status"],"PROVED")
        self.assertEqual(self.cli("replay",proof)["status"],"PROVED")
        swapped = original.removesuffix("ret %q, %r\n") + "ret %r, %q\n"
        self.path.write_text(swapped)
        self.assertEqual(self.cli("prove",self.path)["status"],"REFUTED")
        for operand in ["i8 0", "i8 -1", "%x"]:
            self.path.write_text(original.replace("i8 -3", operand))
            self.assertEqual(self.cli("check",self.path,code=3)["status"],"UNSUPPORTED")
        for old,new in [("%r:_(i8) = G_SDIVREM", "%r:_(i1) = G_SDIVREM"), ("i8 -3", "i4 -3")]:
            self.path.write_text(original.replace(old,new))
            self.assertEqual(self.cli("check",self.path,code=2)["status"],"INVALID_INPUT")

    @real_library_check
    def test_extended_conversion(self):
        data = (EX/"convert.mir").read_text()
        for status in ("PROVED", "REFUTED"):
            self.path.write_text(data)
            proof = self.work/(status+".gmir")
            reply = self.cli("prove", self.path, "--certificate", proof)
            self.assertEqual(reply["status"], status)
            self.assertEqual(self.cli("replay",proof)["status"], status)
            if status == "REFUTED":
                self.assertEqual(reply["proof"]["output"], 1)
                import struct
                x = int(reply["proof"]["witness"]["%x"][0], 16)
                self.assertGreaterEqual(x, 128)
                self.assertEqual(reply["proof"]["observed"]["outputs"][1],
                                 [struct.pack(">e", v).hex() for v in (x, x - 256)])
            data = data.replace("ret %signed, %unsigned,", "ret %signed, %signed,")

    @real_library_check
    def test_sign_bits(self):
        path = EX/"sign.mir"
        for x, absolute in [("80000000","00000000"),("ff800123","7f800123"),("poison","poison")]:
            self.path.write_text(json.dumps({"%x":x}))
            row = self.cli("eval", path, "--inputs", self.path)
            self.assertEqual(row["outputs"], [[x,x],[absolute,absolute]])
        reply = self.cli("prove", path, "--certificate", self.path.with_suffix(".gmir"))
        self.assertEqual(reply["status"], "PROVED")
        self.assertEqual(self.cli("replay", self.path.with_suffix(".gmir"))["status"], "PROVED")

    @real_library_check
    def test_signaling_nan(self):
        # LangRef.md permits the unchanged NaN 0x7c01 as the result of the two conversions, so the removal has no
        # counterexample (`statement-half` in docs/phase29/ledger.json).
        self.assertEqual(self.cli("prove",EX/"nan.mir")["status"], "UNKNOWN")
        # The opposite direction adds the quiet NaN 0x7e01.
        old, new = (EX/"nan.mir").read_text().split("\n=>\n")
        head, old = old.split("\n", 1)
        path = self.work/"nan.mir"
        path.write_text(f"{head}{new}\n=>\n{old}\n")
        cert = self.work/"nan.gmir"
        result = self.cli("prove",path,"--certificate",cert)
        self.assertEqual(result["status"], "REFUTED")
        proof = result["proof"]
        (old, new), = proof["observed"]["outputs"]
        self.assertEqual(int(old, 16) & 0x7e00, 0x7c00)
        self.assertNotEqual(int(old, 16) & 0x1ff, 0)
        self.assertEqual(int(new, 16), int(old, 16) | 0x200)
        self.assertEqual(self.cli("replay",cert)["proof"], proof)
        self.path.write_text(json.dumps(proof["witness"]))
        graphs = [[[], [[0, 0]]], [[["G_FPEXT", [32], [[0, 0]]], ["G_FPTRUNC", [16], [[1, 0]]]], [[2, 0]]]]
        self.assertEqual(self.cli("eval",path,"--inputs",self.path),
                         dict(status="EVALUATED", layout=dict(conversionGraphs=graphs), **proof["observed"]))

    def test_fp_profile(self):
        def conversion(op, src, dst):
            self.path.write_text(json.dumps(dict(
                inputs=[["%x",src]], guard=["true"], target=[],
                source=[["%r",op,[dst],["%x"]]], outputs=[["%r",["lit",dst,"0"*((dst+3)//4)]]])))
        for op, src, dst in [("G_IS_FPCLASS:1024",32,1),("G_IS_FPCLASS:01",32,1),("G_FNEG",32,16),
                             ("G_FPEXT",32,16),("G_FPTRUNC",32,32),("G_FPTRUNC",16,64)]:
            conversion(op,src,dst)
            self.assertEqual(self.cli("check",self.path,code=2)["status"],"INVALID_INPUT")
        for op, src, dst in [("G_FPTOSI",8,64),("G_FPTOUI",128,32),("G_UITOFP",128,32),
                             ("G_FPEXT",16,128),("G_FPTOSI_SAT",8,32)]:
            conversion(op,src,dst)
            self.assertEqual(self.cli("check",self.path,code=3)["status"],"UNSUPPORTED")
        for op, src, dst in [("G_FPEXT",16,32),("G_FPTRUNC",32,16)]:
            conversion(op,src,dst)
            reply = self.cli("check",self.path,code=3)
            self.assertEqual(reply["status"], "UNSUPPORTED")
            self.assertIn("fp-format-unknown", reply["reason"])
        for op, src, dst in [("G_FPTOSI",32,64),("G_FPTOUI",16,32)]:
            conversion(op,src,dst)
            self.assertEqual(self.cli("check",self.path)["status"],"CHECKED")
        conversion("G_FPTOSI",32,32)
        data = self.work/"inputs.json"
        data.write_text('{"%x":"7fc00000"}')
        row = self.cli("eval",self.path,"--inputs",data)
        self.assertEqual(row["outputs"],[["poison","00000000"]])

    def test_fp_predicate_encoding(self):
        self.path.write_text("""inputs %x:_(f32), %y:_(f32)
%r:_(i1) = G_FCMP floatpred(ogt), %x, %y
ret %r
=>
%r:_(i1) = G_FCMP floatpred(olt), %y, %x
ret %r
""")
        nodes = self.cli("check", self.path)["dag"]["nodes"]
        self.assertEqual([node[0] for node in nodes], ["G_FCMP:ogt", "G_FCMP:olt"])
        for example, mask in [("normal-bits", 256), ("splat-class", 3)]:
            nodes = self.cli("check", EX / f"{example}.mir")["dag"]["nodes"]
            self.assertIn(f"G_IS_FPCLASS:{mask}", [node[0] for node in nodes])

    def test_invalid_operands(self):
        original = (EX/"unknown.mir").read_text()
        for statement, status, code in [("G_ABS %x, %y", "INVALID_INPUT", 2),
                                        ("G_EXTRACT %x, 0", "INVALID_INPUT", 2),
                                        ("G_SEXT_INREG %x, 13", "INVALID_INPUT", 2),
                                        ("G_UBFX %x, %y, %x", "UNSUPPORTED", 3),
                                        ("G_LOAD %x", "UNSUPPORTED", 3)]:
            self.path.write_text(original.replace("G_ADD %x, %y", statement))
            self.assertEqual(self.cli("check", self.path, code=code)["status"], status)

    @real_library_check
    def test_specializations(self):
        for example, old, width in [("xor",8,24), ("carry",32,13)]:
            with self.subTest(example=example):
                self.path.write_text((EX/f"{example}.mir").read_text().replace(str(old),str(width)))
                result = self.cli("prove", self.path)
                self.assertEqual(result["status"], "PROVED")
                body = result["certificate"]["body"]
                proof = body["proof"]
                self.assertIn("specialization", proof)
                self.package(body)
                self.assertEqual(self.cli("replay", self.path)["status"], "PROVED")
                proof["specialization"][0] = -1
                self.reject(body)

    @real_library_check
    def test_required_mask(self):
        original = (EX/"xor.mir").read_text()
        for mask, expected in [("fb","REFUTED"), ("ff","PROVED")]:
            with self.subTest(mask=mask):
                guard = f"defined(%x) && required(%y, 0x{mask})"
                self.path.write_text(original.replace("zero(%y)", guard))
                result = self.cli("prove", self.path)
                self.assertEqual(result["status"], expected)
                body = result["certificate"]["body"]
                self.package(body)
                self.assertEqual(self.cli("replay", self.path)["status"], expected)
                if expected == "REFUTED":
                    value, zero, one = body["proof"]["witness"]["%y"]
                    self.assertEqual((value, zero), ("04", "fb"))
                    self.assertIn(one, ("00", "04"))
                else:
                    body["proof"]["premise"] = -1
                    self.reject(body)

    @real_library_check
    def test_combined_guards(self):
        case = dict(inputs=[["%x",8],["%y",8]], source=[["%r","G_XOR",[8],["%x","%y"]]],
                    target=[], outputs=[["%r","%x"]])
        x, y = ["defined","%x"], ["defined","%y"]
        case["guard"] = ["and",["and",x,y],x]
        self.path.write_text(json.dumps(case))
        self.assertEqual(self.cli("check", self.path, code=3)["status"], "UNSUPPORTED")
        case["guard"] = ["and",x,["and",y,["and",x,y]]]
        self.path.write_text(json.dumps(case))
        self.assertEqual(self.cli("check", self.path)["status"], "CHECKED")
        for mask, expected in [("ff","PROVED"), ("fb","REFUTED")]:
            case["guard"] = ["and",x,["and",y,["required","%y",mask]]]
            self.path.write_text(json.dumps(case))
            body = self.cli("prove", self.path)["certificate"]["body"]
            self.assertEqual(body["status"], expected)
            self.package(body)
            self.assertEqual(self.cli("replay", self.path)["status"], expected)
            body["rewrite"] = body["rewrite"].replace(mask, "fe")
            self.reject(body)

    def test_truncate_sum(self):
        self.path.write_text(json.dumps(dict(
            inputs=[["%a",23],["%b",23]], guard=["true"],
            source=[["%x","G_TRUNC",[7],["%a"]], ["%y","G_TRUNC",[7],["%b"]],
                    ["%sum","G_ADD",[7],["%x","%y"]]],
            target=[["%z","G_ADD",[23],["%a","%b"]], ["%t","G_TRUNC",[7],["%z"]]],
            outputs=[["%sum","%t"]])))
        result = self.cli("prove", self.path)
        self.assertEqual(result["status"], "PROVED")
        self.assertIn("specialization", result["proof"])

    @real_library_check
    def test_constant_outputs(self):
        original = (EX/"fold.mir").read_text()
        for carry, expected in [("1","PROVED"), ("0","REFUTED")]:
            with self.subTest(carry=carry):
                self.path.write_text(original.replace("i1 1,", f"i1 {carry},"))
                result = self.cli("prove", self.path)
                self.assertEqual(result["status"], expected)
                if expected == "REFUTED":
                    self.assertEqual(result["proof"]["output"], 1)
                    self.assertEqual(result["proof"]["witness"], {})
                self.package(result["certificate"]["body"])
                self.assertEqual(self.cli("replay", self.path)["status"], expected)

    @real_library_check
    def test_nested_commutation(self):
        path = EX/"commute.mir"
        result = self.cli("prove", path)
        self.assertEqual(result["status"], "PROVED")
        self.package(result["certificate"]["body"])
        self.assertEqual(self.cli("replay", self.path)["status"], "PROVED")
        self.path.write_text(path.read_text().replace("G_ADD", "G_SUB"))
        bad = self.cli("prove", self.path)
        self.assertEqual(bad["status"], "REFUTED")
        self.assertEqual(bad["proof"]["output"], 0)

    @real_library_check
    def test_reassociation(self):
        case = dict(inputs=[["%x",13],["%y",13]], guard=["true"], source=[], target=[], outputs=[])
        for i, op in enumerate(("G_ADD", "G_MUL", "G_AND", "G_OR", "G_XOR")):
            a, b, c, d = (f"%{name}{i}" for name in "abcd")
            case["source"].extend([[a,op,[13],["%x","%y"]], [b,op,[13],[a,"%y"]]])
            case["target"].extend([[c,op,[13],["%y","%y"]], [d,op,[13],[c,"%x"]]])
            case["outputs"].append([b,d])
        self.path.write_text(json.dumps(case))
        result = self.cli("prove", self.path)
        self.assertEqual(result["status"], "PROVED")
        self.package(result["certificate"]["body"])
        self.assertEqual(self.cli("replay", self.path)["status"], "PROVED")
        case["target"][-2][3] = ["%x", "%y"]
        self.path.write_text(json.dumps(case))
        bad = self.cli("prove", self.path)
        self.assertEqual(bad["status"], "REFUTED")
        self.assertEqual(bad["proof"]["output"], 4)

    @real_library_check
    def test_product_congruence(self):
        path = EX/"products.mir"
        result = self.cli("prove", path)
        self.assertEqual(result["status"], "PROVED")
        self.assertEqual(result["proof"]["steps"], ["commuteCongr"]*2)
        self.package(result["certificate"]["body"])
        self.assertEqual(self.cli("replay", self.path)["status"], "PROVED")
        self.path.write_text(path.read_text().replace("G_MUL %z, %extend", "G_MUL %extend, %extend"))
        bad = self.cli("prove", self.path)
        self.assertEqual(bad["status"], "REFUTED")
        self.assertEqual(bad["proof"]["output"], 1)

        # A free product function can distinguish x*0 and y*0. On real
        # defined inputs both are zero, so no such model may be learned.
        zero = ["lit",13,"0000"]
        case = dict(inputs=[["%x",13],["%y",13]],
                    guard=["and",["defined","%x"],["defined","%y"]],
                    source=[["%p","G_MUL",[13],["%x",zero]]],
                    target=[["%q","G_MUL",[13],["%y",zero]]],
                    outputs=[["%p","%q"]])
        self.path.write_text(json.dumps(case))
        self.assertEqual(self.cli("prove", self.path)["strategy"], "semantics")

    @real_library_check
    def test_boolean_compare(self):
        rewrite = """inputs %lhs:_(i1), %rhs:_(i1)
%dst:_(i1) = G_ICMP intpred(sgt), %lhs, %rhs
ret %dst
=>
%inv:_(i1) = G_XOR %lhs, i1 -1
%dst:_(i1) = G_AND %inv, %rhs
ret %dst
"""
        for op, status in [("G_AND", "PROVED"), ("G_OR", "REFUTED")]:
            self.path.write_text(rewrite.replace("G_AND", op))
            cert = self.work / (op + ".gmir")
            result = self.cli("prove", self.path, "--certificate", cert)
            self.assertEqual(result["status"], status)
            replay = self.cli("replay", cert, "--rewrite", self.path)
            self.assertEqual((replay["status"], replay["replay"]), (status, "ACCEPTED"))

    @real_library_check
    def test_legalizer_controls(self):
        for name, old, new in [("narrow-shl", "nuw G_SHL", "nuw nsw G_SHL"),
                               ("orc-b", "?????1", "??????"),
                               ("ubfx-test", "i32 16", "i32 8"),
                               ("sext-shl-zero", "0x7fffffff", "-1"),
                               ("merge-bytes", "i32 8", "i32 7"),
                               ("min3-known", "ret i32 0", "ret i32 1")]:
            with self.subTest(name=name):
                self.path.write_text((EX / (name + ".mir")).read_text().replace(old, new))
                result = self.cli("prove", self.path)
                self.assertEqual(result["status"], "REFUTED")
                self.package(result["certificate"]["body"])
                self.assertEqual(self.cli("replay", self.path)["replay"], "ACCEPTED")

    @real_library_check
    def test_orc_byte_mask(self):
        self.path.write_text("""inputs %x:_(i32)
%a:_(i32) = G_OR %x, i32 1
%b:_(i32) = G_ORC_B %a
%c:_(i32) = G_AND %b, i32 255
ret %c
=>
ret i32 255
""")
        cert = self.work / "orc.gmir"
        self.assertEqual(self.cli("prove", self.path, "--certificate", cert)["status"], "PROVED")
        self.assertEqual(self.cli("replay", cert, "--rewrite", self.path)["replay"], "ACCEPTED")
        self.path.write_text(self.path.read_text().replace("G_OR %x, i32 1", "G_OR %x, i32 256"))
        self.assertEqual(self.cli("prove", self.path)["status"], "REFUTED")

    def test_target_bits(self):
        self.path.write_text(json.dumps({"%x": "0000000100008000"}))
        case = self.work / "orc.mir"
        case.write_text("%v:_(i64) = G_ORC_B %x(i64)\nret %v\n=>\nret i64 0\n")
        self.assertEqual(self.cli("eval", case, "--inputs", self.path)["outputs"][0][0],
                         "000000ff0000ff00")
        case.write_text(case.read_text().replace("i64", "i16"))
        self.assertEqual(self.cli("check", case, code=2)["status"], "INVALID_INPUT")
        case.write_text((EX/"min3-known.mir").read_text().replace("%x, %y, %z", "%x, %y"))
        self.assertEqual(self.cli("check", case, code=2)["status"], "INVALID_INPUT")

    @real_library_check
    def test_wordsym_batch(self):
        pair = EX/"wordsym-pair.mir"
        text = pair.read_text()
        m, n = 85, 51
        outer = (text.replace("i13 255", f"i13 {m}").replace("%b, i13 15", f"%b, i13 {n}")
                 .replace("%x, i13 15", f"%x, i13 {m & n}")
                 .replace("G_MUL %e, %z", "G_OR %e, %u").replace("G_MUL %r, %z", "G_OR %r, %u")
                 .replace("G_SUB %u, %v", "G_XOR %z, %v")
                 .replace("G_ADD %f", "G_SUB %f").replace("G_ADD %s", "G_SUB %s"))
        triple = outer.replace("i13", "i64")
        for outputs, value in [("%d, %h", "%e"), ("%r, %q", "%r")]:
            triple = triple.replace(f"ret {outputs}", "%i:_(i64) = G_AND %u, %v\n"
                                     f"%j:_(i64) = G_ADD {value}, %i\nret {outputs}, %j")

        def case(name, source):
            path = self.work/name
            path.write_text(source)
            return path

        legacy = EX/"unknown.mir"
        paths = [pair, case("outer", outer), case("triple", triple), legacy,
                 case("mask", text.replace("%x, i13 15", "%x, i13 14")),
                 case("sub", text.replace("%t:_(i13) = G_SUB %u, %v", "%t:_(i13) = G_SUB %v, %u")),
                 case("order", text.replace("ret %r, %q", "ret %q, %r")),
                 case("guard", legacy.read_text().replace("\n", "\npre %x defined\n", 1)), pair]
        out = self.work/"batch"
        rows = self.cli("verify", *paths, "--output", out)["results"]
        self.assertEqual([r["status"] for r in rows],
                         ["PROVED"] * 4 + ["REFUTED"] * 3 + ["PROVED", "PROVED"])
        for i, (path, row) in enumerate(zip(paths, rows, strict=True)):
            self.assertEqual(row["file"], str(path))
            self.assertEqual(row["replay"], "ACCEPTED")
            evidence = json.loads((out/row["certificate"]).read_bytes())
            if os.environ.get("GMIR_MIR_ENGINE") != "paired":
                self.assertEqual(evidence["rewrite"], path.read_text())
                self.assertEqual(evidence["result"]["status"], row["status"])
                if i < 3 or i == 8:
                    self.assertEqual(evidence["binding"]["wordSym"], "eq-v1")
                elif i in (3, 7):
                    self.assertNotIn("wordSym", evidence["binding"])
                    self.assertIn("theorem verified : rewrite.Valid", evidence["claim"])
                else:
                    self.assertEqual(evidence["result"]["witness"], row["witness"])
                    self.assertEqual(row["output"], int(i == 5))
                continue
            body = evidence["body"]
            self.assertEqual(body["rewrite"], path.read_text())
            if path == legacy:
                self.assertEqual(body["proof"], {"bitwise": True})
            elif i == 7:
                self.assertEqual(body["proof"], {"semantics": True})
            elif row["status"] == "PROVED":
                self.assertEqual(body["proof"], {"wordSym": "eq-v1"})
            else:
                self.assertIn("witness", body["proof"])
                if i == 5:
                    self.assertEqual(body["proof"]["output"], 1)
        self.assertEqual(rows[0], rows[-1])

    def test_wordsym_poison(self):
        pair = EX/"wordsym-pair.mir"
        inputs = dict(zip(("%x", "%y", "%z", "%u", "%v"), ("0001","0000","0001","0001","0000")))
        for name in inputs:
            self.path.write_text(json.dumps({**inputs, name: "poison"}))
            result = self.cli("eval", pair, "--inputs", self.path)
            first = "poison" if name in ("%x", "%y") else "0001"
            self.assertEqual(result["outputs"], [[first]*2, ["poison"]*2])

    @real_library_check
    def test_wordsym_certificate(self):
        if os.environ.get("GMIR_MIR_ENGINE") != "paired":
            pair, guarded = EX/"wordsym-pair.mir", EX/"wordsym-defined.mir"
            text = pair.read_text()
            bad = text.replace("%x, i13 15", "%x, i13 14")
            cert = self.native_wordsym_rejections(text, "eq-v1", "GMIR/WordSymSound.lean",
                                                  [(bad, "eq-v1")])
            result = self.cli("prove", guarded)
            defined = result["certificate"]
            self.assertEqual(defined["binding"]["wordSym"], "eq-v1")
            dag = defined["binding"]["dag"]
            self.assertEqual(dag["guard"], ["defined", 13, 0])
            self.assertEqual(result["assumptions"]["guard"], dag["guard"])
            self.assertEqual(defined["binding"]["inputs"], cert["binding"]["inputs"])
            self.assertEqual(dag["outputs"], cert["binding"]["dag"]["outputs"])
            for key in ("rewriteHash", "claim"):
                self.assertNotEqual(cert[key], defined[key])
            for evidence, other in ((cert, guarded), (defined, pair)):
                self.write_certificate(evidence)
                error = self.cli("replay", self.path, "--rewrite", other, code=1)
                self.assertEqual(error["diagnostic"], "REPLAY_REJECTED")
            defined["rewrite"] = text
            self.write_certificate(defined)
            self.assertEqual(self.cli("replay", self.path, code=1)["diagnostic"], "REPLAY_REJECTED")
            return
        import copy
        import sys
        from unittest.mock import patch
        sys.path.insert(0, str(ROOT / "integration"))
        self.addCleanup(sys.path.pop, 0)
        import proof
        pair = EX/"wordsym-pair.mir"
        original = self.cli("prove", pair)
        body = original["certificate"]["body"]
        self.assertEqual(body["proof"], {"wordSym": "eq-v1"})
        self.package(body)
        with patch("proof.search", side_effect=AssertionError), \
             patch("proof.candidates", side_effect=AssertionError):
            result, = proof.replay_many([(self.path.read_bytes(), pair.read_bytes())])
            self.assertEqual(result["replay"], "ACCEPTED")
        for tag in [{"wordSym": "eq-v2"}, {"wordSym": True}, {**body["proof"], "extra": 0}]:
            self.reject(dict(body, proof=tag))
        self.reject(dict(body, axioms=[]))
        self.package(dict(body, rewrite=body["rewrite"] + " "))
        error = self.cli("replay", self.path, "--rewrite", pair, code=1)
        self.assertEqual(error["diagnostic"], "REPLAY_REJECTED")
        self.reject(dict(body, rewrite=body["rewrite"].replace("ret %r, %q", "ret %q, %r")))
        altered = copy.deepcopy(body)
        altered["dag"]["outputs"][1][1] = altered["dag"]["outputs"][0][1]
        self.reject(altered)
        altered = copy.deepcopy(body)
        altered["dependencies"]["files"]["GMIR/WordSymSound.lean"] = "0"*64
        self.reject(altered)

        guarded = EX/"wordsym-defined.mir"
        result = self.cli("prove", guarded)
        defined = result["certificate"]["body"]
        self.assertEqual(defined["proof"], body["proof"])
        self.assertEqual(defined["dag"]["guard"], ["defined", 13, 0])
        self.assertEqual(result["assumptions"]["guard"], defined["dag"]["guard"])
        self.assertEqual(defined["inputs"], body["inputs"])
        self.assertEqual(defined["dag"]["outputs"], body["dag"]["outputs"])
        for key in ("rewriteSHA256", "statementSHA256"):
            self.assertNotEqual(original[key], result[key])
        for package, other in ((body, guarded), (defined, pair)):
            self.package(package)
            error = self.cli("replay", self.path, "--rewrite", other, code=1)
            self.assertEqual(error["diagnostic"], "REPLAY_REJECTED")
        self.reject(dict(defined, rewrite=pair.read_text()))

        # Rebuild even the source digest for a false claim. Only Lean can reject it.
        bad = pair.read_text().replace("%x, i13 15", "%x, i13 14")
        names, dag, layout = proof.read_rewrite(bad)
        _, forged = proof.certify(bad, names, dag, body["proof"], layout)
        self.package(dict(forged, axioms=body["axioms"]))
        with self.assertRaisesRegex(proof.Rejected, "Lean rejected proof"):
            proof.replay_many([(self.path.read_bytes(), bad.encode())])

    def wordsym_cases(self, names, tag):
        texts = dict(wordsym_inputs())
        paths = []
        for name in names:
            path = self.work/(name + ".mir")
            path.write_text(texts[name])
            paths.append(path)
        out = self.work/"batch"
        rows = self.cli("verify", *paths, "--output", out)["results"]
        for path, row in zip(paths, rows, strict=True):
            self.assertEqual(row["file"], str(path))
            self.assertEqual(row["replay"], "ACCEPTED")
            evidence = json.loads((out/row["certificate"]).read_bytes())
            if os.environ.get("GMIR_MIR_ENGINE") == "paired":
                self.assertEqual(evidence["body"]["rewrite"], path.read_text())
                self.assertEqual(evidence["body"]["proof"], {"wordSym": tag})
            else:
                self.assertEqual(evidence["format"], "NativeRewrite/v1")
                self.assertEqual(evidence["rewrite"], path.read_text())
                self.assertEqual(evidence["binding"]["wordSym"], tag)
                self.assertEqual(row["status"], "PROVED")
        return texts

    def native_wordsym_rejections(self, text, tag, module, invalid):
        import copy
        import hashlib

        self.path.write_text(text)
        cert = self.cli("prove", self.path)["certificate"]
        self.assertEqual(cert["binding"]["wordSym"], tag)
        self.write_certificate(cert)
        self.assertEqual(self.cli("replay", "--strict", self.path)["replay"], "ACCEPTED")

        def reject(evidence):
            self.write_certificate(evidence)
            error = self.cli("replay", self.path, code=1)
            self.assertEqual(error["diagnostic"], "REPLAY_REJECTED")
            return error["reason"]

        for bad in (tag + "0", [tag], {"wordSym": tag, "extra": 0}):
            reject(dict(cert, binding=dict(cert["binding"], wordSym=bad)))
        self.assertIn("collectAxioms", cert["claim"])
        reject(dict(cert, claim=cert["claim"].split("open Lean")[0]))
        if tag == "eq-v1":
            altered = copy.deepcopy(cert)
            outputs = altered["binding"]["dag"]["outputs"]
            outputs[1][1] = outputs[0][1]
            reject(altered)
            reject(dict(cert, rewrite=text.replace("ret %r, %q", "ret %q, %r")))
        altered = copy.deepcopy(cert)
        altered["model"]["sources"][module] = "0"*64
        reject(altered)
        reject(dict(cert, rewrite=text.replace("\n", "\npre %u defined\n", 1)))

        # Bind the changed rule and regenerate even the statement and proof
        # selector. A stale hash or a different model must not explain rejection.
        def encode(dag):
            return json.dumps(dag, sort_keys=True, separators=(",", ":"))

        lemmas = {"eq-v1": "check_sound", "refine-v1": "checkRefine_sound",
                  "guard-v1": "checkGuard_sound"}
        for bad, kind in invalid:
            self.path.write_text(bad)
            dag = self.cli("check", self.path)["dag"]
            binding = dict(cert["binding"], dag=dag, wordSym=kind)
            claim = cert["claim"].replace(encode(cert["binding"]["dag"]), encode(dag))
            claim = claim.replace(lemmas[tag], lemmas[kind])
            self.assertIn(encode(dag), claim)
            self.assertIn("WordSym." + lemmas[kind], claim)
            forged = dict(cert, rewrite=bad, rewriteHash=hashlib.sha256(bad.encode()).hexdigest(),
                          binding=binding, claim=claim)
            self.assertEqual(reject(forged), "rewrite claim rejected")
        return cert

    def wordsym_rejections(self, text, tag, module, invalid):
        if os.environ.get("GMIR_MIR_ENGINE") != "paired":
            return self.native_wordsym_rejections(text, tag, module, invalid)
        import copy
        import sys
        from unittest.mock import patch
        sys.path.insert(0, str(ROOT / "integration"))
        self.addCleanup(sys.path.pop, 0)
        import proof
        self.path.write_text(text)
        body = self.cli("prove", self.path)["certificate"]["body"]
        self.assertEqual(body["proof"], {"wordSym": tag})
        self.package(body)
        with patch("proof.search", side_effect=AssertionError), \
             patch("proof.candidates", side_effect=AssertionError):
            result, = proof.replay_many([(self.path.read_bytes(), text.encode())])
            self.assertEqual(result["replay"], "ACCEPTED")
        for bad in [{"wordSym": tag + "0"}, {"wordSym": [tag]}, {"wordSym": tag, "extra": 0}]:
            self.reject(dict(body, proof=bad))
        self.reject(dict(body, axioms=[]))
        altered = copy.deepcopy(body)
        altered["dependencies"]["files"][module] = "0"*64
        self.reject(altered)
        self.reject(dict(body, rewrite=text.replace("\n", "\npre %u defined\n", 1)))
        for bad, kind in invalid:
            names, dag, layout = proof.read_rewrite(bad)
            _, forged = proof.certify(bad, names, dag, {"wordSym": kind}, layout)
            self.package(dict(forged, axioms=body["axioms"]))
            with self.assertRaisesRegex(proof.Rejected, "Lean rejected proof"):
                proof.replay_many([(self.path.read_bytes(), bad.encode())])

    @real_library_check
    def test_wordsym_refine(self):
        tag = "refine-v1"
        texts = self.wordsym_cases(["wordsym-refine", "zero-and-left", "zero-and-right",
                                    "zero-mul-left", "zero-mul-right", "triple-32", "triple-64"], tag)
        for name, values, expected in [
            ("reverse", ["poison", "0001", "0001", "0000", "0000"], [["0001", "poison"]]*2),
            ("wrong-output", ["0001"]*4 + ["0000"], [["0001", "0001"], ["0002", "0000"]]),
            ("different-poison", ["0001", "poison"], [["0000", "poison"]]),
        ]:
            case = self.work/name
            case.write_text(texts[name])
            self.path.write_text(json.dumps(dict(zip(["%x","%y","%z","%u","%v"], values))))
            result = self.cli("eval", case, "--inputs", self.path)
            self.assertEqual(result["outputs"], expected)
            self.assertFalse(result["refines"])
        self.wordsym_rejections(texts["wordsym-refine"], tag, "GMIR/WordSymRefineSound.lean",
                                [(texts[k], tag) for k in ("wrong-output", "swapped", "reverse")])

    @real_library_check
    def test_wordsym_guard(self):
        tag = "guard-v1"
        texts = self.wordsym_cases(["wordsym-guard", "guard-8", "guard-32", "guard-64",
                                    "conjunction", "two-guards", "guard-defined", "guard-known"], tag)
        g = texts["wordsym-guard"]
        self.wordsym_rejections(g, tag, "GMIR/WordSymGuardSound.lean", [
            (g.replace("%t:_(i13) = G_SUB %u, %v", "%t:_(i13) = G_SUB %v, %u"), tag),
            (g.replace("ret %r, %q", "ret %q, %r"), tag),
            (texts["polarity"], tag), (texts["missing"], tag), (g, "eq-v1")])

    @real_library_check
    def test_wordsym_guard_witnesses(self):
        texts = dict(wordsym_inputs())
        paths = []
        for name in ("missing", "polarity", "wrong-input", "missing-second", "missing-known"):
            path = self.work/name
            path.write_text(texts[name])
            paths.append(path)
        out = self.work/"negative"
        rows = self.cli("verify", *paths, "--output", out)["results"]
        for path, row in zip(paths, rows, strict=True):
            self.assertEqual(row["status"], "REFUTED")
            self.assertEqual(row["replay"], "ACCEPTED")
            counter = row["counterexample"]
            self.path.write_text(json.dumps(counter["witness"]))
            result = self.cli("eval", path, "--inputs", self.path)
            self.assertTrue(result["guard"])
            self.assertFalse(result["refines"])
            self.assertEqual(result["outputs"], counter["observed"]["outputs"])
            self.assertEqual(counter["output"], int(path.name == "missing-second"))
        values = {"%x":"0001", "%y":"0001", "%z":"0001", "%u":"0000", "%v":"0000"}
        self.path.write_text(json.dumps(values))
        result = self.cli("eval", paths[0], "--inputs", self.path)
        self.assertEqual(result["outputs"], [["0002","0001"]]*2)
        for name in ("%x", "%y"):
            self.path.write_text(json.dumps({**values, name:["poison","1fff","0000"]}))
            result = self.cli("eval", EX/"wordsym-guard.mir", "--inputs", self.path)
            self.assertTrue(result["guard"])
            self.assertEqual(result["outputs"], [["poison","poison"]]*2)

    def test_fixed_proof_timeout_is_local(self):
        import sys
        from unittest.mock import patch
        sys.path.insert(0, str(ROOT / "integration"))
        self.addCleanup(sys.path.pop, 0)
        import proof
        items = [(text, *proof.read_rewrite(text)) for text in
                 ((EX/name).read_text() for name in ("add-zero.mir", "drop-nuw.mir", "policy-wave.mir"))]
        run = proof.run_cases

        def limited(sources):
            if len(sources) > 1 or "neutralRight" in sources[0] or "def claim" in sources[0]:
                raise subprocess.TimeoutExpired("lean", 90)
            return run(sources)

        traces = [[], [], []]
        with patch("proof.run_cases", limited):
            first, second, model = proof.prove_batch(items, traces)
        self.assertIsNone(model[1])
        self.assertIn("def proposition", model[0])
        self.assertEqual(traces[2][-1]["outcome"], "budget")
        self.assertIsNone(first[1])
        self.assertEqual(traces[0][-1]["outcome"], "budget")
        self.assertEqual(second[1]["body"]["status"], "PROVED")

    def test_wordsym_diagnostics(self):
        import sys
        from unittest.mock import patch
        sys.path.insert(0, str(ROOT / "integration"))
        self.addCleanup(sys.path.pop, 0)
        import proof
        text = (EX/"wordsym-pair.mir").read_text()
        item = (text, *proof.read_rewrite(text))
        with patch("proof.call", wraps=proof.call) as call:
            args = proof.read_rewrite((EX/"unknown.mir").read_text())
            self.assertEqual(next(proof.candidates(*args)), {"bitwise": True})
            call.assert_any_call("wordSymKind", [args[1]])
        with patch("proof.search", return_value={}), \
             patch("proof.statement", return_value="import GMIR\nopen GMIR\n"):
            with self.assertRaisesRegex(RuntimeError, "Lean returned 1"):
                proof.prove_many([item])
        with patch("proof.AUDIT", proof.AUDIT.replace("``propext, ", "")):
            with self.assertRaisesRegex(RuntimeError, "unexpected axiom propext"):
                proof.prove_many([item])

    @real_library_check
    def test_inconclusive_bitwise(self):
        # The input x = 8 violates the claim. An open goal must never produce a certificate.
        self.path.write_text("""inputs %x:_(i8)
%a:_(i8) = G_LSHR %x, i8 1
%b:_(i8) = G_AND %a, %x
%c:_(i8) = G_XOR %b, %x
%d:_(i8) = G_AND %c, i8 8
%e:_(i16) = G_ZEXT %d
%f:_(i16) = G_SHL %e, i16 1
ret %f
=>
ret i16 0
""")
        cert = self.work / "missing.gmir"
        result = self.cli("prove", self.path, "--certificate", cert, "--explain")
        self.assertEqual((result["status"], result["replay"]), ("REFUTED", "ACCEPTED"))
        self.assertEqual(result["proof"]["observed"]["outputs"], [["0010", "0000"]])
        self.assertTrue(cert.exists())

        # The same counterexample also satisfies the nonzero premise.
        self.path.write_text(self.path.read_text().replace("\n", "\npre %x nonzero\n", 1))
        gap, ok = self.cli("verify", self.path, EX/"add-zero.mir", "--equiv", "--explain",
                           "--output", self.work/"batch")["results"]
        self.assertEqual(gap["forward"]["status"], "REFUTED")
        self.assertEqual(gap["forward"]["replay"], "ACCEPTED")
        for direction in ("forward", "reverse"):
            self.assertEqual(ok[direction]["status"], "PROVED")
            self.assertEqual(ok[direction]["replay"], "ACCEPTED")

    @real_library_check
    def test_legalizer_proofs(self):
        for name in ("split-trunc", "narrow-shl", "min3-known", "max3-sign", "orc-b", "widen-rotr",
                     "normal-bits", "f16-to-i8", "f16-to-u8",
                     "merge-bytes", "sext-shl-zero", "merge-f16", "ubfx-test"):
            with self.subTest(name=name):
                case = EX / (name + ".mir")
                result = self.cli("prove", case)
                self.assertEqual(result["status"], "PROVED")
                self.package(result["certificate"]["body"])
                self.assertEqual(self.cli("replay", self.path, "--rewrite", case)["replay"], "ACCEPTED")

    @real_library_check
    def test_quantified_rewrites(self):
        for name in ("mask-insert", "slide-insert", "freeze-lanes",
                     "freeze-shuffle", "sdivfix", "sdivfix16", "udivfixsat",
                     "itobf16", "bf16-add",
                     "packed-fp8", "med3-nnan", "stack-capture"):
            with self.subTest(name=name):
                case = EX / (name + ".mir")
                result = self.cli("prove", case)
                self.assertEqual(result["status"], "PROVED")
                self.package(result["certificate"]["body"])
                self.assertEqual(self.cli("replay", self.path, "--rewrite", case)["replay"], "ACCEPTED")

    def check_replay(self, text, status):
        self.path.write_text(text)
        result = self.cli("prove", self.path)
        self.assertEqual(result["status"], status)
        rewrite = self.work / "original.mir"
        rewrite.write_text(text)
        self.write_certificate(result["certificate"])
        replay = self.cli("replay", self.path, "--rewrite", rewrite)
        self.assertEqual((replay["replay"], replay["status"]), ("ACCEPTED", status))

    def test_wave_users(self):
        wave = (EX/"wave-temporal.mir").read_text()
        small = wave.replace("wave 64", "wave 32").replace("i64", "i32").replace("sreg_64", "sreg_32")
        users = (EX/"phi-users.mir").read_text()
        pair = "divergent G_PHI, divergent G_PHI"
        scalar = users.replace("vgpr", "sgpr")
        for text in (wave, small, users, scalar.replace(pair, "none"), scalar.replace(pair, "other"),
                     scalar.replace(pair, "divergent G_PHI, uniform G_PHI"),
                     users.replace("G_CONSTANT i32", "G_FCONSTANT bits32"),
                     users.replace("32", "16"), users.replace("32", "64")):
            self.path.write_text(text)
            self.assertEqual(self.cli("check", self.path)["status"], "CHECKED")
        for text in (wave.replace("temporal %9", "temporal %8"), small.replace("SI_LOOP %3", "SI_LOOP %4"),
                     wave.replace("G_PHI %6", "G_PHI %1"), users.replace(pair, "none"), scalar,
                     users.replace(pair, "divergent G_PHI, other"), users.replace("divergent", "uniform"),
                     users.replace("uses %c", "uses %y"), users.replace("s32", "s8")):
            self.path.write_text(text)
            self.assertEqual(self.cli("check", self.path, code=3)["status"], "UNSUPPORTED")

    @real_library_check
    def test_wave_users_replay(self):
        self.check_replay((EX/"phi-users.mir").read_text(), "PROVED")
        self.check_replay((EX/"wave-temporal.mir").read_text(), "PROVED")

    def test_volatile_widening(self):
        text = (EX/"volatile-no-widen.mir").read_text()
        for good in (text, text.replace("3 x", "7 x").replace("4 x", "8 x").replace("i16", "i8")):
            self.path.write_text(good)
            self.assertEqual(self.cli("check", self.path)["status"], "CHECKED")
        for old, new in (("forbid", "allow"), ("align 8", "align 4"), ("align 8", "align 7"),
                         ("4 x", "3 x"), ("3 x", "4 x"), ("4 x i16", "4 x i8")):
            self.path.write_text(text.replace(old, new))
            self.assertEqual(self.cli("check", self.path, code=3)["status"], "UNSUPPORTED")

    @real_library_check
    def test_mips_replay(self):
        self.check_replay((EX/"mips-load.mir").read_text(), "PROVED")

    def test_mips(self):
        load = (EX/"mips-load.mir").read_text()
        store = (EX/"mips-store.mir").read_text()
        fold = (EX/"mips-fold.mir").read_text()
        micro = fold.replace("mips", "mips micro").replace("156", "2044").replace("159", "2047")
        for text in (load, store, fold, micro, load.replace("mips", "mips micro").replace("48019", "2045"),
                     store.replace("mips", "mips micro").replace("-872", "-2048").replace("-869", "-2045")):
            self.path.write_text(text)
            self.assertEqual(self.cli("check", self.path)["status"], "CHECKED")
        for text in (load.replace("3, %DEF", "3, %LWL"), load.replace("%addr, 0", "%p, 0"),
                     load.replace("48019", "32764"), store.replace("BE", "LE"),
                     load.replace("%LWL:", "%DEF:"), store.replace("SWL", "SWR"), store.replace("-872", "-32769"),
                     fold.replace("156", "32765").replace("159", "32768"),
                     micro.replace("2044", "2045").replace("2047", "2048")):
            self.path.write_text(text)
            self.assertEqual(self.cli("check", self.path, code=3)["status"], "UNSUPPORTED")

    @real_library_check
    def test_ds_replay(self):
        self.check_replay((EX/"ds-gds.mir").read_text(), "PROVED")

    def test_ds(self):
        lds, gds, const = [(EX/f"ds-{name}.mir").read_text() for name in ("lds", "gds", "constant")]
        plain = lds.replace(" init-m0", "").replace("$m0 = S_MOV_B32 -1\n", "")
        for text in (lds, gds, const, plain.replace("65532", "4"),
                     plain.replace("append", "consume").replace("APPEND", "CONSUME")):
            self.path.write_text(text)
            self.assertEqual(self.cli("check", self.path)["status"], "CHECKED")
        for text in (lds.replace("65532", "65536"), plain.replace("65532", "6"),
                     lds.replace("init-m0", ""), lds.replace("p3", "p2"),
                     lds.replace("65532, 0", "0, 0"), lds.replace("APPEND", "CONSUME"),
                     gds.replace("0, 1", "4, 1"), gds.replace("0, 1", "0, 0"),
                     gds.replace("addr, 16", "addr, 15"), gds.replace("gds", "no-gds"),
                     gds.replace("4096", "65536"), gds.replace("aligned-u16", "s32"),
                     const.replace("1052672", "16"), const.replace("p2 16", "p2 65552")):
            self.path.write_text(text)
            self.assertEqual(self.cli("check", self.path, code=3)["status"], "UNSUPPORTED")

    @real_library_check
    def test_x86_replay(self):
        self.check_replay((EX/"x86-mulh.mir").read_text(), "PROVED")

    def test_x86(self):
        for op, width, profiles in (
                ("G_ABS", 8, ("ssse3", "avx2", "avx512bw")),
                ("G_ABS", 16, ("ssse3", "avx2", "avx512bw")),
                ("G_ABS", 32, ("ssse3", "avx2", "avx512f")),
                ("G_ABS", 64, ("avx512vl", "avx512vl", "avx512f")),
                ("G_SMULH", 16, ("sse2", "avx2", "avx512bw")),
                ("G_UMULH", 16, ("sse2", "avx2", "avx512bw"))):
            for bits, profile in zip((128, 256, 512), profiles):
                inst = f"{op} <{bits // width} x s{width}>"
                self.path.write_text(f"x86 {profile}\n{inst}\n=>\nlegal {inst}")
                self.assertEqual(self.cli("check", self.path)["status"], "CHECKED")
        a, m = [(EX/f"x86-{name}.mir").read_text() for name in ("abs", "mulh")]
        for text in ("x86 avx\nG_ABS <16 x s8>\n=>\nlegal G_ABS <16 x s8>",
                     m, m.replace("32 x", "19 x"), m.replace("SMULH", "UMULH"),
                     a.replace("2 x", "1 x", 1).replace("legal", "pad")):
            self.path.write_text(text)
            self.assertEqual(self.cli("check", self.path)["status"], "CHECKED")
        for text in (a.replace("avx512vl", "avx512f"), a.replace("avx512vl", "avx2"),
                     m.replace("avx2", "sse2"), m.replace("split", "legal"),
                     m.replace("SMULH", "UMULH", 1), m.replace("s16", "s32"),
                     m.replace("16 x", "8 x"), m.replace("avx2", "avx512bw")):
            self.path.write_text(text)
            self.assertEqual(self.cli("check", self.path, code=3)["status"], "UNSUPPORTED")


    @real_library_check
    def test_asm_replay(self):
        self.check_replay((EX/"asm-half.mir").read_text(), "PROVED")

    def test_asm(self):
        half = (EX/"asm-half.mir").read_text()
        for text in (half, half.replace("f16", "bf16"), half.replace("; use", "; other")):
            self.path.write_text(text)
            self.assertEqual(self.cli("check", self.path)["status"], "CHECKED")
        for old, new in (("use", "other"), ("=v,v", "=s,v"), ("VGPR", "SGPR"),
                         ("sideeffect attdialect", "attdialect"), ("COPY %15", "COPY %14"),
                         ("G_ANYEXT", "G_ZEXT"), ("%bits(i16)", "%x(f16)"),
                         ("%low:_(i16)", "%low:_(f16)"), ("%x(f16)", "%x(bf16)"),
                         ("G_TRUNC", "G_FPTRUNC"), ("INLINEASM", "INLINEASM_BR")):
            self.assertIn(old, half)
            self.path.write_text(half.replace(old, new, 1))
            self.assertEqual(self.cli("check", self.path, code=3)["status"], "UNSUPPORTED")


    @real_library_check
    def test_interleave_replay(self):
        self.check_replay((EX/"st2.mir").read_text(), "PROVED")

    def check_invalid_mir(self, text, old, new):
        self.assertIn(old, text)
        self.path.write_text(text.replace(old, new))
        if os.environ.get("GMIR_MIR_ENGINE") == "paired":
            self.assertEqual(self.cli("check", self.path, code=3)["status"], "UNSUPPORTED")
        else:
            self.assertEqual(self.cli("check", self.path, code=2)["status"], "INVALID_INPUT")

    def test_interleave(self):
        for k in (2, 3, 4):
            text = (EX/f"st{k}.mir").read_text()
            self.path.write_text(text)
            self.assertEqual(self.cli("check", self.path)["status"], "CHECKED")
            self.check_invalid_mir(text, ", %p\n", ", %v\n")
            self.check_invalid_mir(text, "shufflemask(", "shufflemask(1, ")
            for old, new in [("store (", "volatile store ("), ("align 4", "align 1")]:
                self.assertIn(old, text)
                self.path.write_text(text.replace(old, new))
                self.assertEqual(self.cli("check", self.path, code=3)["status"], "UNSUPPORTED")

    @real_library_check
    def test_rewrite_counterexamples(self):
        # These rewrites are well-formed. The paired importer rejects their
        # shape, while the native importer can expose the changed observations.
        cases = [
            ("frexp-sext", "G_SEXT", "G_ZEXT", [[1], [[14336, 14336], [2**64 - 23, 65513]]]),
            ("frexp-sext", "G_SEXT %wide", "G_SEXT %r", [[1], [[14336, 14336], [2**64 - 23, 14336]]]),
            ("ldexp-sext", "G_SEXT", "G_ZEXT", [[65535, 65535], [[0x8000, 0x7F800000]]]),
        ]
        for k in (2, 3, 4):
            old, new = ("%y, %x", "%x, %y") if k == 2 else (f"st{k}), %a, %b", f"st{k}), %b, %a")
            lanes = [0, 0, 1, 0] if k == 2 else [1] + [0] * (4*k - 1)
            cases.append((f"st{k}", old, new, [
                {"X0": 4096, "initialByte": 0, "lanes": lanes, "shuffleChoice": "arbitrary"},
                {"address": 4096, "intrinsic": 0, "shuffle": 1},
            ]))
        paths = []
        for i, (name, old, new, _) in enumerate(cases):
            text = (EX/(name+".mir")).read_text()
            self.assertIn(old, text)
            path = self.work / f"{name}-{i}.mir"
            path.write_text(text.replace(old, new))
            paths.append(path)
        if os.environ.get("GMIR_MIR_ENGINE") == "paired":
            for path in paths:
                self.assertEqual(self.cli("check", path, code=3)["status"], "UNSUPPORTED")
            return
        batch = self.work / "batch"
        report = self.cli("verify", *paths, "--strict-ci", "--output", batch, code=4)
        self.assertEqual(report["libraryChecks"], 1)
        for path, case, row in zip(paths, cases, report["results"], strict=True):
            with self.subTest(path=path.name):
                replay = self.cli("replay", "--strict", "--rewrite", path, batch / row["certificate"])
                for result in (row, replay):
                    self.assertEqual(result["scope"], "Rewrite")
                    self.assertEqual(result["direction"], "new_refines_old")
                    self.assertEqual(result["status"], "REFUTED")
                    self.assertEqual(result["replay"], "ACCEPTED")
                    self.assertEqual(result["witness"], case[3])

    @real_library_check
    def test_pack_three(self):
        self.check_replay((EX/"pack-bf16.mir").read_text(), "PROVED")

    @real_library_check
    def test_pack_five(self):
        self.check_replay((EX/"pack-f16.mir").read_text(), "PROVED")

    def test_pack_limits(self):
        for name, old, new in [
                ("pack-bf16", "i32 65535", "i32 65534"),
                ("pack-f16", "%vMV1(i64), %vDEF(i64)", "%vDEF(i64), %vMV1(i64)"),
                ("bitcast-bf16", "G_BITCAST %a0", "G_FPTOSI %a0")]:
            text = (EX/(name+".mir")).read_text()
            self.assertIn(old, text)
            self.path.write_text(text.replace(old, new))
            self.assertEqual(self.cli("check", self.path, code=3)["status"], "UNSUPPORTED")
        self.assertEqual(self.cli("check", EX/"bitcast-bf16.mir")["status"], "CHECKED")

    # Three tests, because each case makes two library checks. The matrix runs the tests at the same time.
    def legalizer_replay(self, *names):
        for name in names:
            with self.subTest(name=name):
                self.check_replay((EX/(name+".mir")).read_text(), "PROVED")

    @real_library_check
    def test_legalizer_replay_fixed_point(self):
        self.legalizer_replay("udivfix-zero", "sdivfix-zero", "sdivfix-sext", "sdivfix-constant", "freeze-trunc",
                              "splat-class")

    @real_library_check
    def test_legalizer_replay_conversions(self):
        self.legalizer_replay("si64-bf16", "ui64-bf16", "frexp-trunc", "frexp-sext", "ldexp-sext", "bf16-aarch64")

    @real_library_check
    def test_legalizer_replay_registers(self):
        self.legalizer_replay("wave-counter", "readanylane", "sqadd-gpr", "sqadd-mixed", "uqadd-gpr", "volatile-v3i16")

    def test_neon_banks(self):
        mixed = (EX/"sqadd-mixed.mir").read_text()
        fpr = mixed.replace("$x1", "$d1").replace("gpr(i64)", "fpr(i64)")
        fpr = fpr.replace("gpr64all", "fpr64").replace("%tmp:fpr64 = COPY %rhs\n", "")
        self.path.write_text(fpr.replace("%tmp", "%rhs"))
        self.assertEqual(self.cli("check", self.path)["status"], "CHECKED")
        gpr = (EX/"uqadd-gpr.mir").read_text()
        for op in ("sqsub", "uqsub"):
            self.path.write_text(gpr.replace("uqadd", op).replace("UQADD", op.upper()))
            self.assertEqual(self.cli("check", self.path)["status"], "CHECKED")

    def test_aarch64_rounding(self):
        text = (EX/"bf16-aarch64.mir").read_text()
        for op in ("G_FADD", "G_FSUB", "G_FMUL", "G_FDIV"):
            with self.subTest(op=op):
                self.path.write_text(text.replace("G_FADD", op))
                self.assertEqual(self.cli("check", self.path)["status"], "CHECKED")
        self.path.write_text(text.replace("i32 32767", "i32 32768"))
        self.assertEqual(self.cli("check", self.path, code=3)["status"], "UNSUPPORTED")

    def test_readfirstlane_convergence(self):
        text = (EX/"readanylane.mir").read_text()
        self.path.write_text(text.replace("G_INTRINSIC_CONVERGENT", "G_INTRINSIC"))
        cert = self.work / "wrong.gmir"
        result = self.cli("prove", self.path, "--certificate", cert, code=3)
        self.assertEqual(result["status"], "UNSUPPORTED")
        self.assertIn("G_INTRINSIC_CONVERGENT", result["reason"])
        self.assertFalse(cert.exists())

    def test_legalizer_limits(self):
        self.check_invalid_mir((EX/"frexp-trunc.mir").read_text(), "i16", "i4")
        self.check_invalid_mir((EX/"uqadd-gpr.mir").read_text(), "fpr32", "fpr64")
        for name, old, new in [
                ("udivfix-zero", "%y, 0", "%y, 1"),
                ("sdivfix-zero", "G_SDIVFIX", "G_SDIVFIXSAT"),
                ("sdivfix-zero", "intpred(slt)", "intpred(sgt)"),
                ("sdivfix-sext", "%x, 16", "%x, 25"),
                ("sdivfix-sext", "i64 8", "i64 7"),
                ("sdivfix-constant", "i32 768", "i32 769"),
                ("sdivfix-constant", "i32 3", "i32 4"),
                ("sdivfix-constant", "intpred(slt)", "intpred(sgt)"),
                ("freeze-trunc", "%a:_(i96) = G_FREEZE %x\n%t:_(i32) = G_TRUNC %a",
                 "%t:_(i32) = G_TRUNC %x"),
                ("si64-bf16", "G_SUB %ls, i32 1", "G_SUB %ls, i32 0"),
                ("si64-bf16", "G_ASHR", "G_LSHR"),
                ("ui64-bf16", "G_UMIN i32 1", "G_UMIN i32 2"),
                ("ui64-bf16", "G_SUB i32 32", "G_SUB i32 31"),
                ("wave-counter", "uniform %8", "uniform %9"),
                ("wave-counter", "G_ADD %2", "G_ADD %1"),
                ("wave-counter", "SI_LOOP %3", "SI_LOOP %4"),
                ("wave-counter", "%10", "%0"),
                ("wave-counter", "wave 64", "wave 32"),
                ("readanylane", "pre uniform(%x)", ""),
                ("readanylane", "readfirstlane", "readlane"),
                ("readanylane", "i32", "i64"),
                ("bf16-aarch64", "G_FADD", "G_FREM"),
                ("sqadd-gpr", "fpr64", "gpr64all"),
                ("sqadd-gpr", "COPY %y", "COPY %x"),
                ("sqadd-mixed", "COPY %rhs", "COPY %lhs"),
                ("sqadd-mixed", "gpr64all", "fpr64"),
                ("sqadd-mixed", "%tmp", "%lhs"),
                ("sqadd-mixed", "SQADDv1i64", "UQADDv1i64"),
                ("sqadd-mixed", "%lhs, %tmp", "%tmp, %lhs"),
                ("uqadd-gpr", "COPY %sum", "COPY %a"),
                ("uqadd-gpr", "gpr32all = COPY %sum", "fpr32 = COPY %sum"),
                ("volatile-v3i16", "v3i16-as-halfwords", "v3i16"),
                ("volatile-v3i16", "align 2", "align 4"),
                ("volatile-v3i16", "i64 4", "i64 6"),
                ("volatile-v3i16", "<3 x", "<4 x"),
                ("volatile-v3i16", "%2(i16), %5(i16)", "%5(i16), %2(i16)")]:
            with self.subTest(name=name, new=new):
                text = (EX/(name+".mir")).read_text()
                self.assertIn(old, text)
                self.path.write_text(text.replace(old, new))
                self.assertEqual(self.cli("check", self.path, code=3)["status"], "UNSUPPORTED")

    @real_library_check
    def test_fixed_widths(self):
        text = (EX/"sdivfix16.mir").read_text()
        # Signed saturated division at scale zero omits the shift.
        zero = text.replace("%x, %y, 15", "%x, %y, 0")
        zero = zero.replace("%n:_(i32) = G_SHL %a, i32 15\n", "").replace("%n,", "%a,")
        zero = zero.replace(
            "%rem:_(i32) = G_SREM %a, %b",
            "%prod:_(i32) = G_MUL %q, %b\n%rem:_(i32) = G_SUB %a, %prod")
        self.check_replay(zero, "PROVED")
        unsigned = (EX/"udivfixsat.mir").read_text().replace("i32", "i8").replace("i64", "i16")
        # Without saturation LLVM gives a result only if the quotient fits. At the scale 8 it does not fit for all operands.
        self.check_replay(unsigned, "PROVED")
        plain = unsigned.replace("G_UDIVFIXSAT", "G_UDIVFIX").replace("G_TRUNC_USAT_U", "G_TRUNC")
        self.path.write_text(plain)
        self.assertIn("unspecified-result", self.cli("prove", self.path, code=3)["reason"])
        # Five bits in the dividend and three fraction bits fit.
        small = plain.replace("8\n", "3\n").replace("%x", "%v").replace("inputs %v", "inputs %x")
        mask = "%v:_(i8) = G_AND %x, i8 31\n"
        self.check_replay(small.replace("\n", "\n" + mask, 1).replace("=>\n", "=>\n" + mask), "PROVED")
        for bad in (zero.replace("G_MUL %q, %b", "G_MUL %q, %a"),
                    text.replace("i32", "i31"), text.replace(" 15", " 16"),
                    text.replace("G_SEXT", "G_ZEXT"), unsigned.replace("i16", "i15")):
            self.path.write_text(bad)
            self.assertEqual(self.cli("check", self.path, code=3)["status"], "UNSUPPORTED")

    @real_library_check
    def test_freeze_routing(self):
        text = (EX/"freeze-shuffle.mir").read_text()
        self.check_replay(text.replace("G_FREEZE %a", "G_FREEZE %x"), "REFUTED")
        self.check_replay(text.replace("%v, i32 1", "%v, i32 0"), "REFUTED")
        implicit = "%u:_(<2 x i32>) = G_IMPLICIT_DEF\n%f:_(<2 x i32>) = G_FREEZE %u"
        self.check_replay(text.replace("%f:_(<2 x i32>) = G_FREEZE %v", implicit), "PROVED")
        self.path.write_text(text.replace("%v, i32 1", "%v, i32 2"))
        self.assertEqual(self.cli("check", self.path, code=3)["status"], "UNSUPPORTED")

    @real_library_check
    def test_split_freeze(self):
        # The target freezes two definitions. Two freezes of one definition have no verdict.
        text = (EX/"freeze-lanes.mir").read_text()
        self.path.write_text(text.replace("%y:_(s1024) = G_IMPLICIT_DEF\n", "").replace("G_FREEZE %y", "G_FREEZE %x"))
        shared = self.cli("check", self.path, code=3)
        self.assertEqual((shared["status"], shared["reason"].split(":")[0]), ("UNSUPPORTED", "ambiguous-undefined-value"))
        self.path.write_text(text.replace("ret %a, %b, %a", "ret %a, %b, %b", 1))
        result = self.cli("prove", self.path)
        self.assertEqual(result["status"], "REFUTED")
        if os.environ.get("GMIR_MIR_ENGINE") != "paired":
            cert = result["certificate"]
            self.write_certificate(cert)
            replay = self.cli("replay", "--strict", self.path)
            self.assertEqual((replay["replay"], replay["status"]), ("ACCEPTED", "REFUTED"))
            self.assertEqual(replay["indices"], [1, 2])
            cert["result"]["witness"] = [0, 0]
            self.write_certificate(cert)
            self.assertEqual(self.cli("replay", self.path, code=1)["diagnostic"], "REPLAY_REJECTED")
            return
        body = result["certificate"]["body"]
        self.package(body)
        self.assertEqual(self.cli("replay", self.path)["status"], "REFUTED")
        body["proof"]["witness"] = [0, 0]
        self.reject(body)

    @real_library_check
    def test_wave_exit(self):
        case = EX/"wave-exit.mir"
        body = self.cli("prove", case)["certificate"]["body"]
        self.assertEqual(body["status"], "PROVED")
        self.package(body)
        self.assertEqual(self.cli("replay", self.path, "--rewrite", case)["replay"], "ACCEPTED")
        text = case.read_text().replace("64", "32")
        renamed = text.replace("bb.0", "bb.8").replace("bb.1", "bb.11").replace("bb.2", "bb.23")
        renamed = renamed.replace("%next(i32), %bb.11, %zero(i32), %bb.8",
                                  "%zero(i32), %bb.8, %next(i32), %bb.11")
        renamed = renamed.replace("%bb.23, %bb.11", "%bb.11, %bb.23")
        self.check_replay(renamed.replace("%next(i32), %bb.11", "%copy(i32), %bb.11", 1), "PROVED")
        for bad in (renamed.replace("bb.8", "bb.11"), renamed.replace("%bb.8", "%bb.11"),
                    renamed.replace("%next(i32), %bb.11", "%acc(i32), %bb.11", 1),
                    renamed.replace("G_BR %bb.23", "G_BR %bb.8")):
            self.path.write_text(bad)
            self.assertEqual(self.cli("check", self.path, code=3)["status"], "UNSUPPORTED")
        self.path.write_text(text.replace("SI_LOOP %next", "SI_LOOP %copy"))
        self.assertEqual(self.cli("check", self.path)["dag"]["model"], "waveExit")
        for old, new in [("wave 32", "wave 64"), ("G_PHI %copy", "G_PHI %counter"),
                         ("SI_LOOP %next", "SI_LOOP %acc"), ("COPY %next", "COPY %zero"),
                         ("%bb.1, %zero", "%bb.2, %zero"), ("uniform %exit", "uniform %acc"),
                         ("i32 0", "i32 1"), ("%copy:", "%next:")]:
            with self.subTest(new=new):
                self.path.write_text(text.replace(old, new))
                self.assertEqual(self.cli("check", self.path, code=3)["status"], "UNSUPPORTED")

    def test_model_boundaries(self):
        for name, old, new in [("widen-rotr", "65535", "65534"),
                               ("med3-nnan", "nnan ", ""),
                               ("stack-capture", "COPY %captured", "COPY $sp"),
                               ("stack-capture", "ADDRESS %captured", "ADDRESS %after"),
                               ("stack-capture", "%captured", "%after"),
                               ("packed-fp8", "-65536", "-65535"),
                               ("packed-fp8", "i32 0, i32 0", "i32 0, i32 1"),
                               ("mask-insert", "intpred(ne)", "intpred(eq)"),
                               ("slide-insert", "%hi, %m", "%lo, %m"),
                               ("slide-insert", "i32 2", "i32 1"),
                               ("sdivfix", "intpred(slt)", "intpred(sgt)"),
                               ("sdivfix", "i64 8", "i64 7"),
                               ("itobf16", "i32 -256", "i32 -512"),
                               ("itobf16", "33554431", "33554432"),
                               ("bf16-add", "32767", "32768"),
                               ("bf16-add", "pre quietpayload(%x, %y)", ""),
                               ("udivfixsat", "G_TRUNC_USAT_U", "G_TRUNC")]:
            with self.subTest(name=name, new=new):
                self.path.write_text((EX/(name+".mir")).read_text().replace(old, new))
                self.assertEqual(self.cli("check", self.path, code=3)["status"], "UNSUPPORTED")

    @real_library_check
    def test_verify_files(self):
        out = self.work/"checks"
        original = (EX/"unknown.mir").read_text()
        self.path.write_text(original.replace("\n", ", %a0:_(i8), %a1:_(i8), %a2:_(i8)\npre %x defined\n", 1))
        answer = self.cli("verify", EX/"add-zero.mir", EX/"weak.mir",
                          EX/"unknown.mir", self.path, "--output", out)
        self.assertEqual(answer["status"], "REFUTED")
        rows = answer["results"]
        self.assertEqual([r["status"] for r in rows],
                         ["PROVED", "REFUTED", "PROVED", "UNKNOWN"])
        for row in rows[:3]:
            self.assertEqual(row["replay"], "ACCEPTED")
            body = json.loads((out/row["certificate"]).read_bytes())["body"]
            self.assertEqual(body["rewrite"].encode(), Path(row["file"]).read_bytes())
            self.assertEqual(body["axioms"], row["axioms"])
            self.assertEqual(body["status"], row["status"])
        self.assertNotIn("certificate", rows[3])
        self.assertNotIn("replay", rows[3])
        self.assertEqual(json.loads((out/"report.json").read_text())["results"], rows)

    @real_library_check
    def test_verify_invalid(self):
        for text, code, status in [("missing", 2, "INVALID_INPUT"),
                                   ((EX/"xor.mir").read_text().replace("G_XOR", "G_LOAD"),
                                    3, "UNSUPPORTED")]:
            self.path.write_text(text)
            answer = self.cli("verify", self.path, "--output", self.work/status, code=code)
            self.assertEqual(answer["status"], status)

    @real_library_check
    def test_shared_bitwise_proof(self):
        case = EX/"unknown.mir"
        cert = self.work/"proof.gmir"
        reply = self.cli("prove", case, "--certificate", cert)
        self.assertEqual(reply["status"], "PROVED")
        self.assertEqual(reply["proof"], dict(bitwise=True))
        self.assertEqual(reply["replay"], "ACCEPTED")
        out = self.work/"checks"
        row, duplicate = self.cli("verify", case, case, "--output", out)["results"]
        self.assertEqual(row, duplicate)
        self.assertEqual(row["status"], reply["status"])
        self.assertEqual(row["replay"], reply["replay"])
        self.assertEqual((out/row["certificate"]).read_bytes(), cert.read_bytes())
        body = json.loads(cert.read_bytes())["body"]
        body["proof"]["bitwise"] = 1
        self.reject(body)

    @real_library_check
    def test_unknown(self):
        original = (EX/"unknown.mir").read_text()
        self.path.write_text(original.replace("\n", ", %a0:_(i8), %a1:_(i8), %a2:_(i8)\npre %x defined\n", 1))
        path = self.work / "missing.gmir"
        result = self.cli("prove", self.path, "--certificate", path)
        self.assertEqual(result["status"], "UNKNOWN")
        self.assertNotIn("certificate", result)
        self.assertFalse(path.exists())
        self.assertEqual(self.cli("replay", path, code=1)["diagnostic"], "TOOL_ERROR")

    @real_library_check
    def test_refutation(self):
        reply = self.cli("prove", EX/"weak.mir")
        self.assertEqual(reply["status"], "REFUTED")
        proof = reply["proof"]
        self.path.write_text(json.dumps(proof["witness"]))
        row = self.cli("eval", EX/"weak.mir", "--inputs", self.path)
        self.assertEqual(row, dict(status="EVALUATED", **proof["observed"]))
        self.assertTrue(row["guard"])
        self.assertFalse(row["refines"])
        body = reply["certificate"]["body"]
        self.package(body)
        self.assertEqual(self.cli("replay", self.path)["status"], "REFUTED")
        body["proof"]["witness"]["%y"] = ["00","ff","00"]
        self.reject(body)

    @real_library_check
    def test_forged_observation(self):
        import sys
        from unittest.mock import patch
        sys.path.insert(0, str(ROOT / "integration"))
        self.addCleanup(sys.path.pop, 0)
        from proof import Rejected, certify, kernel
        from mir import lower
        text = (EX/"weak.mir").read_text().replace("ret %r", "ret %r, %y").replace("ret %x", "ret %x, %y")
        names, dag = lower(text)
        row = dict(guard=True, refines=False, outputs=[["00","01"], ["01","01"]])
        proof = dict(witness={"%x":"01","%y":["01","fe","01"]}, output=0, observed=row)
        kernel(certify(text, names, dag, proof)[0])
        row["outputs"][1] = ["00","00"]
        source, _ = certify(text, names, dag, proof)
        with self.assertRaisesRegex(Rejected, "Lean rejected proof"):
            kernel(source, replaying=True)

    def write_certificate(self, evidence):
        self.path.write_text(json.dumps(evidence, ensure_ascii=False, sort_keys=True,
                                        separators=(",", ":")) + "\n")

    def package(self, body):
        import hashlib
        def encode(obj):
            return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()
        package = dict(body=body, sha256=hashlib.sha256(encode(body)).hexdigest())
        self.path.write_bytes(encode(package) + b"\n")

    def reject(self, body):
        self.package(body)
        self.assertEqual(self.cli("replay", self.path, code=1)["diagnostic"], "REPLAY_REJECTED")

    @real_library_check
    def test_expected_rewrite(self):
        import hashlib
        for name, other in [("xor", "weak"), ("weak", "xor")]:
            rewrite = EX / (name + ".mir")
            proof = self.work / (name + ".gmir")
            reply = self.cli("prove", rewrite, "--certificate", proof)
            body = json.loads(proof.read_bytes())["body"]
            checked = self.cli("replay", proof, "--rewrite", rewrite)
            self.assertEqual(checked["status"], reply["status"])
            self.assertEqual(checked["axioms"], body["axioms"])
            self.assertEqual(checked["rewriteSHA256"], hashlib.sha256(rewrite.read_bytes()).hexdigest())
            canonical = json.dumps(body["dag"], sort_keys=True, separators=(",", ":")).encode()
            self.assertEqual(checked["statementSHA256"], hashlib.sha256(canonical).hexdigest())
            self.path.write_bytes(rewrite.read_bytes() + b" ")
            for wrong in (EX / (other + ".mir"), self.path):
                error = self.cli("replay", proof, "--rewrite", wrong, code=1)
                self.assertEqual(error["diagnostic"], "REPLAY_REJECTED")
                self.assertIn("rewrite", error["reason"])

    @real_library_check
    def test_binding(self):
        result = self.cli("prove", EX/"carry.mir", "--certificate", self.path)
        self.assertEqual(result["status"], "PROVED")
        original = self.path.read_bytes()
        self.assertEqual(self.cli("replay", self.path)["status"], "PROVED")
        for corrupted in (original[:-4], b"{}", b"\xff", original.replace(b"PROVED", b"REFUTED")):
            self.path.write_bytes(corrupted)
            self.assertEqual(self.cli("replay", self.path, code=1)["diagnostic"], "REPLAY_REJECTED")
        for old, new in [("\n\n%s:", "\npre defined(%x)\n\n%s:"),
                         ("ret %s, %c", "ret %c, %s"),
                         ("%x:_(i32), %y:_(i32)", "%y:_(i32), %x:_(i32)")]:
            body = json.loads(original)["body"]
            body["rewrite"] = body["rewrite"].replace(old, new, 1)
            self.reject(body)
        body = json.loads(original)["body"]
        body["dependencies"]["lean"] = "other"
        self.reject(body)
        body = json.loads(original)["body"]
        body["rewrite"] = (EX/"weak.mir").read_text()
        body["dag"] = self.cli("check", EX/"weak.mir")["dag"]
        self.reject(body)

    @real_library_check
    def test_export_and_kernel(self):
        import hashlib
        case = EX/"neutral.mir"
        body = self.cli("prove", case)["certificate"]["body"]
        self.assertEqual(body["status"], "PROVED")
        source = subprocess.check_output([BIN, "export-lean", case], cwd=self.work, text=True)
        dag = json.loads(source.split('gmir% r#"', 1)[1].split('"#', 1)[0])
        self.assertEqual(dag, self.cli("check", case)["dag"])
        path = self.work/"Independent.lean"
        path.write_text(source + "\nexample : rewrite.Valid := verified\n")
        subprocess.run(["lake", "env", "lean", path], cwd=ROOT, check=True, timeout=90)
        # Substitute an inapplicable proof step and recompute both public hashes.
        body["proof"]["steps"][0] = "sameValue"
        forged = source.rstrip("\n").replace("simp only [Expr.eval]\n    exact neutralRight _ _ _ (by decide)",
                                             "exact sameValue _") + "\n"
        body["lean"] = hashlib.sha256(json.dumps(forged).encode()).hexdigest()
        self.package(body)
        error = self.cli("replay", self.path, code=1)
        self.assertEqual(error["diagnostic"], "REPLAY_REJECTED")
        self.assertIn("Lean rejected proof", error["reason"])
