"""Exercise the production proof path with the old input searches trapped."""
import unittest


class Evaluation(unittest.TestCase):
    def test_unbound(self):
        import family
        import families
        import region_partial
        import region_semantics
        import worker
        from region_core import exec as core

        with self.assertRaisesRegex(ValueError, "unbound"):
            worker.evaluate_for("check-model", {}, lambda: None)
        with self.assertRaisesRegex(ValueError, "unbound"):
            worker.exchange([("eval", [dict(dag={}, inputs=[], purpose="user-eval")])])
        with self.assertRaisesRegex(ValueError, "unbound"):
            core.run(None, {}, None)
        with self.assertRaisesRegex(ValueError, "unbound"):
            core.insert(0, 0, {}, 8)
        with self.assertRaisesRegex(ValueError, "unbound"):
            region_partial.follow(None, {})
        with self.assertRaisesRegex(ValueError, "unbound"):
            region_semantics.function("not", (), ("i1",), ("i1",))(1)
        with self.assertRaisesRegex(ValueError, "unbound"):
            region_semantics.traps("G_UDIV", ("i8", "i8"), [1, 0])
        with self.assertRaisesRegex(ValueError, "unbound"):
            families.split("G_ADD")[0].run(family.Shape([8], [8, 8], (), ""))(1, 2)
