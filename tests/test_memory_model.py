"""The identity of the memory model, and evidence that belongs to another model (28D08, 28D12 and 28D13).

`Model` makes evidence for a few pairs with the product. Then each test changes one part of the meaning: in the evidence, with
each digest computed again, or in the checker, as a later version of the tool would do. Strict replay must refuse the evidence.
"""
import contextlib
import json
import types
import unittest
from unittest.mock import patch

# This import gives the path of the product modules.
from byte_model import ModelPairs
import bulk_cases
import memory_cases
import region_fixtures as fx
import region_memory
import region_replay
import store_cases
import summary_cases
import test_memory
from flag_cases import PROVED, REFUTED
from region_core import contract, schema
from region_core.canon import RegionError, digest
from test_region_replay import edit, rebuild, reseal

# Name: the table that has the pair.
PAIRS = {"forward_apart": memory_cases, "frame_forward": memory_cases, "branch_used": memory_cases, "adjacent_byte": memory_cases,
         "order_apart": store_cases, "copy_two": bulk_cases, "copy_first_byte": bulk_cases, "region_keeps": summary_cases}
# One other value for each entry of the model. The first four are those of a concurrent model.
OTHER = dict(model="concurrent", scope="one-workgroup", interference="other-waves", observed="each event", modelVersion=4,
             layout="big-endian", stores="each space is its own", constants="each byte can change", aliases="no two pointers are equal",
             objects="each pointer is valid", copies="each byte alone", observation="each event", alias="no-alias",
             validity="assumed", bytes="with-undef")
# These entries depend on the pair, so they are not in `MODEL`: the name of the value in region_memory.py.
OUTSIDE = dict(observed="OBSERVED", layout="LAYOUT")


def another(key, value):
    """The checker with another value for one entry of the model."""
    return patch.object(region_memory, OUTSIDE[key], value) if key in OUTSIDE else patch.dict(region_memory.MODEL, {key: value})


def build():
    return {n: t.build()[n] for n, t in PAIRS.items()}


@fx.real_library_check
class Model(ModelPairs, unittest.TestCase):
    TABLE, IDS = types.SimpleNamespace(build=build, ID={"28D13": tuple(PAIRS)}), ("28D13",)
    PROOFS = ("forward_apart", "copy_two")

    def read(self, name, file):
        return json.loads((self.evidence(name) / file).read_bytes())

    @contextlib.contextmanager
    def saved(self, name):
        path = self.evidence(name)
        before = {p: p.read_bytes() for p in path.iterdir() if p.is_file()}
        try:
            yield path
        finally:
            for p, data in before.items():
                p.write_bytes(data)

    def refuse(self, path, reason, *what):
        """The comparison of the documents refuses the evidence for this reason, before Lean runs."""
        with self.subTest(what), self.assertRaisesRegex(region_replay.proof.Rejected, reason):
            region_replay.strict(path)

    # 28D12

    def test_the_model_is_in_each_document(self):
        profiles = {}
        for name in self.rows:
            made, manifest = self.read(name, "contract.json"), self.read(name, "manifest.json")
            memory, graphs = made["memory"], {s: self.read(name, f"graph.{s}.json") for s in ("old", "new")}
            self.assertEqual({k: memory[k] for k in region_memory.MODEL}, region_memory.MODEL)
            self.assertEqual(memory["interference"], self.rows[name]["memory"]["interference"])
            schema.check(made, "ComparisonContract/v3")
            self.assertEqual(made["semanticProfile"], "gmir-v1+sequential-memory-v3")
            self.assertEqual(made["entryPolicy"], "gmir-entry-v2")
            self.assertEqual(made["memoryModel"], "sequential-memory-v3")
            self.assertEqual(memory["interference"], "no-other-agent")
            self.assertEqual(made["executionScope"], "single-wave")
            self.assertEqual(made["direction"], "new_refines_old")
            self.assertEqual(made["registerMapping"], "shared-location-and-type")
            self.assertEqual(made["observationPolicy"], "ordered-exits-and-events-v1")
            for side in ("source", "target"):
                semantics = made[side]["semantics"]
                self.assertEqual(semantics["values"], "bits-or-poison")
                self.assertEqual(semantics["registers"], "shared-defined-physical-entry")
                self.assertEqual(semantics["undef"], "instruction-choice")
            profiles[name] = {r["profile"] for r in self.read(name, "regions.json")["regions"]}
            self.assertLessEqual(profiles[name], {made["semanticProfile"]}, name)
            self.assertEqual(manifest["memoryModel"], digest(memory))
            self.assertEqual(self.replays[name]["status"], "ACCEPTED")
            if self.rows[name]["status"] == PROVED:
                self.assertEqual(self.read(name, "memory.json")["model"], digest(memory))
            # The key of the claim has the complete contract.
            other = dict(made, memory=dict(memory, scope="other"))
            self.assertNotEqual(region_replay.function_key(made, graphs), region_replay.function_key(other, graphs))
        # A pair without a changed region has no entry there.
        self.assertTrue(any(profiles.values()), profiles)

    def test_each_entry_is_a_part_of_the_identity(self):
        self.assertEqual(set(OTHER), {*region_memory.MODEL, *OUTSIDE})
        graphs, made = test_memory.documents("f", *build()["forward_apart"][:2])
        for key, value in OTHER.items():
            with another(key, value):
                _, other = test_memory.documents("f", *build()["forward_apart"][:2])
            self.assertNotEqual(digest(made["memory"]), digest(other["memory"]), key)
            self.assertNotEqual(region_replay.function_key(made, graphs), region_replay.function_key(other, graphs), key)

    def test_the_schema_has_no_other_model(self):
        made = self.read("forward_apart", "contract.json")
        schema.check(made, "ComparisonContract/v3")
        for key, value in OTHER.items():
            # The contract of a big-endian target names its byte order, and no claim is possible (test_memory_contract.py).
            with self.assertRaises(RegionError, msg=key):
                schema.check(dict(made, memory=dict(made["memory"], **{key: "other" if key == "layout" else value})), "ComparisonContract/v3")
            less = dict(made, memory={k: v for k, v in made["memory"].items() if k != key})
            if key == "observed":
                # A pair with an effect without a model has no observation, and no claim.
                schema.check(less, "ComparisonContract/v3")
                self.assertEqual(contract.memory_gaps(less), ["memory-semantics"])
                continue
            with self.assertRaises(RegionError, msg=key):
                schema.check(less, "ComparisonContract/v3")
        # Evidence of the revision before this model has no complete identity.
        with self.assertRaises(RegionError):
            schema.check(dict(made, revision=made["revision"] - 1), "ComparisonContract/v3")

    # 28D13

    def test_a_checker_with_another_model_refuses_the_evidence(self):
        """A later version with another model, for example a concurrent one, can not use a sequential proof or refutation."""
        for name in (self.PROOFS[0], "adjacent_byte"):
            for key, value in OTHER.items():
                with another(key, value):
                    self.refuse(self.evidence(name), r"contract\.memory", name, key)
            with patch.object(region_memory, "PROFILE", "+concurrent-memory-v1"):
                self.refuse(self.evidence(name), r"contract\.semanticProfile", name, "profile")

    def change(self, name, change, reason, *what, checked=True):
        """Change the memory part of the contract and derive each other document and each digest again."""
        with self.saved(name) as path:
            def memory(d):
                change(d["memory"])
            edit(path, "contract.json", memory)
            model = digest(json.loads((path / "contract.json").read_bytes())["memory"])
            if (path / "memory.json").is_file():
                edit(path, "memory.json", lambda d: d.update(model=model))
                doc = json.loads((path / "memory.json").read_bytes())
                edit(path, "function.json", lambda d: d.update(composition=digest(doc)))
            with contextlib.ExitStack() as stack:
                if not checked:
                    # As if the schema permitted each value. Then the contract that replay derives is the barrier.
                    real = schema.check
                    stack.enter_context(patch.object(schema, "check", lambda d, n: d if n == "ComparisonContract/v3" else real(d, n)))
                rebuild(path)
                self.refuse(path, reason, name, *what)

    def test_a_claim_can_not_get_another_model(self):
        for key, value in OTHER.items():
            def other(memory, key=key, value=value):
                memory[key] = value
            self.change("forward_apart", other, r"contract\.memory", key, checked=False)
        # The visible range: a space less, and a hidden object that becomes visible or gets another name or size.
        self.change("forward_apart", lambda m: m.update(spaces=[]), r"contract\.memory", "spaces", checked=False)
        self.change("forward_apart", lambda m: m.update(pointers=[32]), r"contract\.memory", "pointers", checked=False)
        for key, value in dict(observed=True, size=1, object="$object.frame.1.000000000000.size16.align4.strong").items():
            self.change("frame_forward", lambda m: m["frames"][0].update({key: value}), r"contract\.memory", key, checked=False)

    def test_a_composition_of_another_model_is_refused(self):
        with self.saved("forward_apart") as path:
            edit(path, "memory.json", lambda d: d.update(model="0" * 64))
            doc = json.loads((path / "memory.json").read_bytes())
            edit(path, "function.json", lambda d: d.update(composition=digest(doc)))
            reseal(path)
            self.refuse(path, r"memory\.json\.model", "model")

    def test_a_hidden_access_stays_in_the_evidence(self):
        """No later load or caller can see the frame object, but the summary has each access of the old side."""
        doc = self.read("frame_forward", "memory.json")
        self.assertEqual([a["write"] for b in doc["summary"]["old"] for a in b["accesses"]], [True, True, False])
        self.assertEqual([a for b in doc["summary"]["new"] for a in b["accesses"]], [])

        def never(d):
            for b in d["summary"]["old"]:
                b["accesses"], b["edges"] = [], []
        self.rejected("frame_forward", "memory.json", never, "different summary")

    def test_an_unknown_effect_is_never_a_calculation(self):
        table = memory_cases.build()
        for name in ("effect_volatile_load", "effect_atomic_rmw", "effect_fence", "effect_no_operand"):
            pair = table[name]
            texts = [store_cases.module({name: x}) for x in pair[:2]]
            rows = [region_replay.project(t, name, s, other=lambda o=o: o) for t, s, o in zip(texts, ("old", "new"), texts[::-1])]
            docs = [r[2].doc for r in rows]
            profiles = [r[1] for r in rows]
            memory = region_memory.contract(*docs, profiles)
            self.assertEqual((memory["accesses"], "observed" in memory), ("unmodeled", False), name)
            self.assertEqual(contract.memory_gaps(dict(memory=memory)), ["memory-semantics"], name)
            self.assertTrue(region_memory.gap(*docs, profiles), name)
            # The semantic profile names the memory, so the pair has no key of a pure function.
            self.assertIn("-memory-", region_replay.semantic_profile(rows[0][2], rows[1][2]), name)

    # 28D08 and the effects of 28D13

    def test_a_changed_effect_is_refused(self):
        def key(old, new):
            def change(d):
                rows = [x for x in d["instrs"] if old in x["opKey"]]
                self.assertTrue(rows, old)
                rows[0]["opKey"] = rows[0]["opKey"].replace(old, new)
            return change

        def constant(d):
            row = next(x for x in d["instrs"] if x["opKey"] == "const" and x["reads"][0]["imm"].endswith("4"))
            row["reads"][0]["imm"] = row["reads"][0]["imm"][:-1] + "0"

        def order(d):
            block = next(b for b in d["blocks"] if sum(region_memory.is_access(x) for x in d["instrs"] if x["id"] in b["instrs"]) > 1)
            known = {x["id"]: x for x in d["instrs"]}
            first, second = [k for k, i in enumerate(block["instrs"]) if region_memory.is_access(known[i])][:2]
            block["instrs"][first], block["instrs"][second] = block["instrs"][second], block["instrs"][first]

        def guard(d):
            # The accesses of the block 1 go to the block 0, so they run without the condition.
            one, two = d["blocks"][:2]
            one["instrs"], two["instrs"] = one["instrs"] + two["instrs"], []

        def pure(d):
            next(x for x in d["instrs"] if region_memory.is_access(x))["effects"] = None
        for what, change in dict(space=key("addrspace 1", "addrspace 3"), size=key("(s32)", "(s16)"), address=constant, order=order,
                                 alignment=key("(s32)", "(s32), align 1"), pure=pure).items():
            for side in ("old", "new"):
                with self.subTest((what, side)):
                    self.rejected("forward_apart", f"graph.{side}.json", change, "graph.")
        self.rejected("branch_used", "graph.old.json", guard, "graph.")

        def identity(d):
            # The same place in another object of the frame.
            rows = [r for x in d["instrs"] for r in x["reads"] if r.get("loc", "").startswith("$object.frame.")]
            self.assertTrue(rows)
            for r in rows:
                r["loc"] = r["loc"].replace(".frame.", ".frame.7", 1)
        self.rejected("frame_forward", "graph.old.json", identity, "graph.")

    def test_a_changed_fact_is_refused(self):
        def memories(field):
            def change(d):
                self.assertTrue(any(m[field] for m in d["memories"]), field)
                for m in d["memories"]:
                    m[field] = []
            return change

        def offset(d):
            for m in d["memories"]:
                for f in m["facts"]:
                    f[3] += 1
        for change in (memories("held"), memories("facts"), offset):
            self.rejected("forward_apart", "memory.json", change, "Lean rejected")
        # The last one is the alias fact: the ranges of the copy have no common byte.
        for field in ("dirty", "aparts"):
            self.rejected("copy_two", "memory.json", memories(field), "Lean rejected")

    def test_a_changed_entry_state_is_refused(self):
        """The refutation names the permissions, the first memory and the registers. The kernel runs both sides from them."""
        def rights(d):
            d["memory"]["rows"] = []

        def level(d):
            for row in d["memory"]["rows"]:
                row[3] = 1

        def probe(d):
            self.assertTrue(d["memory"]["probes"])
            for x in d["memory"]["probes"]:
                x[1] += 64
        for change in (rights, level):
            self.rejected("adjacent_byte", "refutation.json", change, "Lean did not confirm")
        # Here both sides return, and one byte is the difference.
        for change in (rights, level, probe):
            self.rejected("copy_first_byte", "refutation.json", change, "Lean did not confirm")

    def test_the_table(self):
        self.assertEqual({x[2] for x in build().values()}, {PROVED, REFUTED})
        self.assertIsNone(contract.build.__kwdefaults__["memory"])


if __name__ == "__main__":
    unittest.main()
