"""Small robust choices, checked by enumerating all actions and crossings."""
import copy
from fractions import Fraction as F
from itertools import combinations, product
import json
import os
from pathlib import Path
from random import Random
import unittest

if __package__:
    from . import activation_robust as rb
else:
    import activation_robust as rb


def sample():
    return [dict(expand=[a], buy=[b], expand_cost=[0], buy_cost=[0], seen=[[0]])
            for a, b in [(3, 0), (0, 1)]]


def random_table(random, width):
    blocks = random.randint(1, 4)
    return dict(expand=[random.randint(-4, 9) for _ in range(width)],
                buy=[random.randint(-4, 9) for _ in range(width)],
                expand_cost=[random.randint(0, 5) for _ in range(blocks)],
                buy_cost=[random.randint(0, 5) for _ in range(blocks)],
                seen=[[s for s in range(width) if random.randrange(2)] or [0]
                      for _ in range(blocks)])


def two_panels(columns):
    """A highest lower payoff is a vertex or a segment crossing the diagonal."""
    best = max(map(min, columns))
    for (x, y), (s, t) in combinations(columns, 2):
        if (x-y)*(s-t) < 0:
            p = (s-t)/((s-t)-(x-y))
            best = max(best, p*x + (1-p)*s)
    return best


class RobustTests(unittest.TestCase):
    def test_objectives_swap_the_lottery(self):
        study = rb.suite(sample())
        gain, regret = [study["joint"][k] for k in ("gain", "regret")]
        self.assertEqual((gain["num"], gain["den"], gain["weights"]), (3, 4, [1, 3]))
        self.assertEqual((regret["num"], regret["den"], regret["weights"]), (-3, 4, [1, 3]))
        self.assertEqual((gain["actions"], gain["mass"]), ([[1], [2]], [1, 3]))
        self.assertEqual((regret["actions"], regret["mass"]), ([[1], [2]], [3, 1]))
        self.assertEqual(study["purchase"]["gain"]["num"], 0)
        self.assertEqual(study["purchase"]["regret"]["num"], 0)

    def test_degeneracy_and_repeated_rows(self):
        for v in (0, 1, -5, F(1, 10**25)):
            value, prior, actions = rb.restricted_game([[v, v]]*3)
            self.assertEqual(value, v)
            self.assertTrue(rb.probability(prior) and rb.probability(actions))
        self.assertEqual(rb.restricted_game([[1, -1], [-1, 1]])[0], 0)
        with self.assertRaises(ValueError):
            rb.restricted_game([[1, 2], [3]])

    def test_lottery_costs_one_setup(self):
        # Independent coins on the two labels would spend setup with probability 3/4.
        arms = [[0, 1], [1, 0]]
        mass = [F(1, 2)]*2
        shared, weights = rb.nested(arms, mass)
        self.assertEqual(shared, [[1, 1], [0, 0]])
        self.assertEqual(weights, mass)
        self.assertEqual(rb.nested(shared, weights), (shared, weights))

    def test_coupling_for_every_block(self):
        rng = Random(511)
        for _ in range(45):
            actions = [[rng.randrange(3) for _ in range(5)] for _ in range(7)]
            mass = rb.probabilities([rng.randrange(1, 10) for _ in actions])
            new, weights = rb.nested(actions, mass)
            self.assertTrue(rb.probability(weights))
            self.assertLessEqual(len(weights), 11)
            for k in (1, 2):
                for mask in product([False, True], repeat=5):
                    ids = [i for i, on in enumerate(mask) if on]
                    expected = max((sum(p for a, p in zip(actions, mass) if a[i] == k)
                                    for i in ids), default=0)
                    actual = sum(p for a, p in zip(new, weights) if any(a[i] == k for i in ids))
                    self.assertEqual(actual, expected)

    def test_against_every_pure_pair_and_crossing(self):
        rng = Random(132)
        for _ in range(55):
            tables = [random_table(rng, 3) for _ in range(2)]
            ref = [3, -1]
            for menu, choices in (("purchase", (0, 2)), ("joint", (0, 1, 2))):
                cols = [rb.column(tables, ref, a) for a in product(choices, repeat=3)]
                best = two_panels(cols)
                answer = rb.robust(tables, ref, menu)
                self.assertEqual(F(answer["num"], answer["den"]), best)

    def test_invalid_certificates(self):
        tables = sample()
        cert = rb.robust(tables, [0, 0], "joint")
        for key, wrong in (("num", 2), ("den", 0), ("scale", 2), ("weights", [2, 1]),
                           ("mass", [4, 1]), ("actions", [[1], [1]])):
            with self.assertRaises(ValueError):
                rb.certify(tables, [0, 0], "joint", dict(cert, **{key: wrong}))
        bad = copy.deepcopy(cert)
        bad["allocation"][0][0][0] = 1
        with self.assertRaises(ValueError):
            rb.certify(tables, [0, 0], "joint", bad)
        with self.assertRaises(ValueError):
            rb.certify(tables, [0, 0], "purchase", cert)

    @unittest.skipUnless(os.environ.get("PURCHASE_RESULTS"), "Set PURCHASE_RESULTS to a full run")
    def test_panel_guarantees(self):
        folder = Path(os.environ["PURCHASE_RESULTS"]) / "robust"
        cases = json.loads((folder / "fit.json").read_text()) + json.loads(
            (folder / "ceilings.json").read_text())
        self.assertEqual([len(c["panels"]) for c in cases], [3, 4, 6, 5])
        for suite in cases:
            tables = [p["table"] for p in suite["panels"]]
            for menu in rb.MENUS:
                for mode in ("gain", "regret"):
                    reference = [0 if mode == "gain" else p[menu]["value"] for p in suite["panels"]]
                    cert = suite[menu][mode]
                    scores = rb.certify(tables, reference, menu, cert)
                    self.assertTrue(all(x >= 0 for x in scores) if mode == "gain" else
                                    all(x <= 0 for x in scores))


if __name__ == "__main__":
    unittest.main()
