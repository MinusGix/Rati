"""Synthetic checks for the retrospective within-file comparisons."""
from itertools import product
import unittest

if __package__:
    from . import alternative_conflicts as study
else:
    import alternative_conflicts as study

ap = study.ap


def request(line, solved, label=6):
    return ap.Request(line, label, tuple(x == "1" for x in solved), (10, 22, 17), False)


def block(qs, headers, passed=(), name="f"):
    file = ap.File(name, "hint", 41, 37, tuple(qs))
    return study.Block(file, headers, tuple(study.access(q, q.line in passed) for q in qs))


class ConflictTests(unittest.TestCase):
    def test_all_pairs_excluding_direct_and_pass(self):
        qs = [request(1, "001"), request(2, "010"), request(3, "010"), request(4, "010"),
              request(5, "110"), request(6, "010", 7), request(7, "011")]
        f = block(qs, [""]*len(qs), passed=[4])
        self.assertEqual(study.conflicts(f), [dict(label=6, expand=i, buy=1) for i in (2, 3)])

    def test_features(self):
        premise = " (ha : a ∉ s) : erase s a = s"
        left = " {f g : A} : a ∉ f.neLocus g ↔ f a = g a"
        right = " : s.erase a = s ↔ a ∉ s"
        self.assertEqual([study.feature("literal", 1, h) for h in (premise, left, right)], [1]*3)
        self.assertEqual([study.feature("prefix", 1, h) for h in (premise, left, right)], [0, 1, 0])
        for i, h in product((2, 3), (premise, left)):
            self.assertEqual(study.feature("both", i, h), ap.act.signal(3, left, h, i)//16)

    def test_hindsight_access_and_net(self):
        f = block([request(1, "001"), request(2, "010"), request(3, "000")],
                  [" : a ∉ s", " (h : a ∉ t) : erase s a = s", " : True"])
        fits = []
        rules = study.hindsight(f, fits)
        self.assertEqual(len(fits), len(study.SPLITS)+1)
        self.assertEqual(rules["literal"]["solved"], 1)
        self.assertEqual(rules["prefix"]["solved"], 2)
        # With an extra distinct label the optimizer can skip the costly miss.
        self.assertGreater(rules["unrestricted"]["net"], rules["prefix"]["net"])
        for item in rules.values():
            keys = sorted(set(item["labels"]))
            def value(actions):
                selected = [actions[keys.index(i)] for i in item["labels"]]
                return study.score([f], [selected])["net"]
            best = max(map(value, product(range(3), repeat=len(keys))))
            self.assertEqual(item["net"], best)

    def test_marginal_cost_when_other_actions_pay_later(self):
        first = block([request(1, "001"), request(2, "010"), request(3, "001", 7)],
                      [" : a ∉ s", " : P", " : Q"])
        second = block([request(4, "010"), request(5, "010", 8)], [" : P", " : Q"], name="g")
        third = block([request(6, "001", 7)], [" : P"], name="h")
        original = [0]*16
        original[6:9] = [1, 2, 1]
        files = [first, second, third]
        subset = study.conditional(files, original, "prefix")
        self.assertEqual([(f.lookup, f.setup) for f in subset], [(41, 0), (0, 37)])
        _, base, constant = study.references(files, original)
        # Even a file with no adjustable action contributes its fixed costs and proofs.
        self.assertIn(("h", 6), constant["proofs"])
        for plan in product(range(3), repeat=2):
            actual = study.apply_rule(files, original, "prefix", plan)
            variable = ap.simulate(subset, [*plan]+[0]*14)
            self.assertEqual(actual["net"], constant["net"]+variable["net"])
        switched = study.apply_rule(files, original, "coarse", [2])
        delta = study.contrast(switched, base)
        self.assertEqual(delta["added"], [("f", 1)])
        self.assertEqual(delta["lost"], [("f", 2), ("g", 4)])


if __name__ == "__main__":
    unittest.main()
