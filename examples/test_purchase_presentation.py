"""Synthetic offers and fixed control ledgers. No real proof outcomes required."""
from copy import deepcopy
import unittest

if __package__:
    from . import purchase_presentation as d
else:
    import purchase_presentation as d


def models():
    return [d.policy.encode((19, 1, i, j)) for i, j in ((0, 2), (1, 2), (1, 3))]


def case(family):
    return dict(family=family, plan=dict(goals=[dict(header=" : p"), dict(line=9), dict(line=14)]))


def ledger(family, miss):
    arms = {
        "direct": dict(accepted=[1], work=18),
        "buy": dict(accepted=[2], work=20),
        "pass": dict(accepted=[1] if miss else [1, 2], work=10,
                     primary=["accepted", "failure" if miss else "accepted"]),
        "rescue": dict(accepted=[1, 2], work=40),
    }
    return dict(family=family, lines=[9, 14], arms=arms)


class PresentationTests(unittest.TestCase):
    def test_nested_colons_and_whitespace(self):
        prefix = " [C α] (x : α) (h : (x : α) = x) :\n    "
        body = "g (x : α) ↔ True"
        header = prefix + body + "  "
        variants = d.forms(header, models())
        for n, v in zip((0, 2, 1), variants, strict=True):
            text = prefix + "("*n + body + ")"*n + "  "
            self.assertEqual(v["header"], text)
            self.assertEqual(v["predicate"], d.ex.blocks.src.signature(text, infer=True))
        with self.assertRaises(ValueError):
            d.forms(" (x : α)", models())

    def test_actions_and_leaves(self):
        variants = d.forms(" : p", models())
        self.assertEqual(d.changed(variants, 1), list(d.p.LIVE))
        self.assertEqual(d.changed(variants, 2), [])
        same = models()
        same[0] = d.policy.encode((19, 1, 0, 0))
        self.assertNotIn("portfolio", d.changed(d.forms(" : p", same), 1))
        same[0] = d.policy.encode((22, 1, 0, 2))
        with self.assertRaises(ValueError):
            d.forms(" : p", same)

    def test_fixed_bills_and_actual_gate_opportunity(self):
        cases = [case("A"), case("B")]
        rows = [ledger("B", True), ledger("A", False)]
        before = deepcopy(rows)
        result = d.replay(rows, cases, models())
        self.assertEqual(rows, before)
        gate = result["double"]["gate"]
        self.assertEqual(gate["opportunities"], 1)
        self.assertEqual(gate["changes"], [["B", "pass", "rescue"]])
        self.assertEqual(gate["net"], 1000000 - 30)
        self.assertEqual(gate["added"], [["B", 14]])
        both = result["double"]["portfolio"]
        self.assertEqual((both["saved"], both["net"]), (-4, -4))
        self.assertEqual(both["lost"], [["A", 9], ["B", 9]])
        self.assertEqual(both["added"], [["A", 14], ["B", 14]])
        self.assertFalse(result["single"]["gate"]["changes"])
        with self.assertRaises(ValueError):
            d.replay(rows, cases[:1], models())
        rows[0]["lines"][0] += 1
        with self.assertRaises(ValueError):
            d.replay(rows, cases, models())


if __name__ == "__main__":
    unittest.main()
