"""Independent small enumerations for randomized one-route feedback."""
from fractions import Fraction
from itertools import product
import random
import unittest

if __package__:
    from . import acquisition_feedback as fb
else:
    import acquisition_feedback as fb


def row(name, leaf, buy, skip, group="test"):
    def arm(work):
        return dict(accepted=[], work=work)
    return dict(family=name, group=group, leaf=leaf,
                arms=dict(buy=arm(buy), **{"pass": arm(skip)}, direct=arm(3), rescue=arm(9)))


class FeedbackTest(unittest.TestCase):
    def test_count_all_assignments(self):
        rng = random.Random(893)
        for size in range(9):
            for _ in range(8):
                pairs = [(rng.randrange(-7, 6), rng.randrange(-5, 6)) for j in range(size)]
                prior = Fraction(rng.randrange(-5, 6), 3)
                center = Fraction(rng.randrange(-8, 7), 5)
                updates = fb.updates(prior, center, pairs)
                for key, c in (("raw", 0), ("centered", center)):
                    observed = [(2*(b-c), 2*(c-p)) for b, p in pairs]
                    forecasts = [(prior + sum(tosses))/(size+1) for tosses in product(*observed)]
                    model = updates[key]
                    self.assertEqual(model["mean"], sum(forecasts)/len(forecasts))
                    self.assertEqual(model["buy"], Fraction(sum(v > 0 for v in forecasts), 2**size))
                    self.assertEqual(model["tie"], Fraction(forecasts.count(0), 2**size))
                    for goal in (-3, 4):
                        mse = sum((v-goal)**2 for v in forecasts) / len(forecasts)
                        self.assertEqual(mse, (model["mean"]-goal)**2 + model["variance"])

    def test_half_and_shift(self):
        # Same examples as AcquisitionFeedback.lean.
        m = fb.updates(0, 0, [(1, 0)])
        self.assertEqual(m["raw"]["buy"], Fraction(1, 2))
        self.assertEqual(m["paired"]["buy"], 1)
        self.assertEqual((m["paired"]["mean"]+1)**2, Fraction(9, 4))
        self.assertEqual((m["raw"]["mean"]+1)**2 + m["raw"]["variance"], Fraction(5, 2))
        m = fb.updates(0, 0, [(1, 1)])
        self.assertEqual(m["paired"]["buy"], 0)
        self.assertEqual(m["raw"]["buy"], Fraction(1, 2))

    def test_common_cost(self):
        a = fb.updates(0, 0, [(1, -1)])
        b = fb.updates(0, -71, [(-70, -72)])
        self.assertEqual(a["centered"], b["centered"])
        self.assertEqual(b["centered"]["variance"], 0)
        self.assertGreater(b["raw"]["variance"], 1000)

    def test_identical_bills_and_strict_ties(self):
        self.assertEqual(fb.above_zero(0, [0]*32), (0, 1))
        self.assertEqual(fb.above_zero(Fraction(-1, 3), [Fraction(1, 3)]), (0, Fraction(1, 2)))
        self.assertEqual(fb.above_zero(1, [0]*12), (1, 0))

    def test_same_leaf_cancellation_and_audit_cost(self):
        earlier = [row("a", 1, 1, 3), row("b", 1, 2, 4)]
        later = [row("c", 1, 2, 3), row("d", 1, 3, 2), row("e", 2, 1, 5)]
        priors = {1: dict(prior=0, center=0), 2: dict(prior=-1, center=0)}
        out = fb.study(earlier, later, priors)
        self.assertEqual(out["half"], 2)
        self.assertEqual(out["oracle"], 5)
        self.assertEqual(out["audit"]["centered"]["net"], -5)
        self.assertEqual(out["methods"]["raw"]["vs_pass"], 0)
        self.assertEqual(out["folds"]["all"]["2"]["source"], 0)

    def test_partial_audits_against_complete_enumeration(self):
        rng = random.Random(602)
        for size in range(1, 7):
            for _ in range(5):
                rows = [row(str(i), 2, rng.randrange(1, 9), rng.randrange(1, 9)) for i in range(size)]
                gains = list(map(fb.pair, rows))
                prior, center = rng.randrange(-4, 6), Fraction(rng.randrange(-8, 9), 2)
                d = rng.choice([-52, -6, 0, 2, 43, 195])
                p = fb.updates(prior, center, gains)["centered"]["buy"]
                actual = fb.partial_audits(rows, prior, center, d, p)
                best = []
                for selected in product((False, True), repeat=size):
                    if not any(selected):
                        continue
                    outcomes = [[u-v] if pair else [2*(u-center), 2*(center-v)]
                                for (u, v), pair in zip(gains, selected, strict=True)]
                    trials = [prior+sum(r) > 0 for r in product(*outcomes)]
                    prob = Fraction(sum(trials), len(trials))
                    cost = sum(Fraction(-u-v, 2) for (u, v), flag in zip(gains, selected) if flag)
                    self.assertLessEqual((prob-p)*d, actual["ceiling"])
                    best.append((prob-p)*d - cost)
                self.assertEqual(actual["best"]["net"], max([0, *best]))
                self.assertLessEqual(max(best), actual["upper_nonempty"])
                self.assertEqual(max(best) < 0, actual["upper_nonempty"] < 0)
                self.assertEqual(actual["pruned"] + len(actual["checked"]), 2**size)
                emitted = fb.b.dump(fb.encode(actual))
                restored = fb.json.loads(emitted)["checked"]
                self.assertEqual([Fraction(x["net"]) for x in restored],
                                 [x["net"] for x in actual["checked"]])

    def test_conditional_pairing_need_not_obey_symmetry(self):
        # With the two source outcomes both 1, a fair, unpaired trial
        # contributes either +2 or -2. Pairing only Buy replaces +2 by 0.
        prior = 1
        chances = [sum(prior + k > 0 for k in (x+y for x in s for y in s))
                   for s in ((2, -2), (0, -2))]
        self.assertEqual(chances, [3, 1])
        fee = Fraction(3, 10)
        self.assertGreater(-Fraction(1, 4)-fee, -Fraction(3, 4))
        self.assertLess(-Fraction(1, 2)-fee, -Fraction(3, 4))

    def test_group_split_and_no_target_feedback(self):
        a, b = row("a", 0, 1, 4, "one"), row("b", 0, 3, 2, "two")
        c = row("c", 0, 1, 3, "one")
        priors = {0: dict(prior=0, center=3)}
        rows = [a, b, c]
        with self.assertRaisesRegex(ValueError, "overlap"):
            fb.study(rows, rows, priors)
        fit = fb.study(rows, rows, priors, lambda r: r["group"])
        forecast = fit["folds"]["one"]["0"]["forecasts"]
        self.assertEqual(forecast["paired"]["mean"], Fraction(-1, 2))
        c["arms"]["buy"]["work"] += 1000
        revised = fb.study(rows, rows, priors, lambda r: r["group"])
        self.assertEqual(forecast, revised["folds"]["one"]["0"]["forecasts"])
        self.assertNotEqual(fit["folds"]["two"], revised["folds"]["two"])


if __name__ == "__main__":
    unittest.main()
