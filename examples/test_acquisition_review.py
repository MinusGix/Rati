"""Independent checks of replay diagnostics and the invariant portfolio."""
import itertools
import json
import os
from pathlib import Path
import random
import unittest

if __package__:
    from . import acquisition_review as review, invariant_experiment as iv
else:
    import acquisition_review as review
    import invariant_experiment as iv

returns = review.acquisition_returns
RESULTS = os.environ.get("PURCHASE_RESULTS")


def bill(commands, proved=(), setup=0, fee=0, used=()):
    work = setup + fee + sum(commands)
    return dict(commands=commands, accepted=proved, setup=setup, fee=fee, used=used,
                other=0, rounding=round(work)-work, work=round(work))


class AcquisitionReview(unittest.TestCase):
    def test_credit_cut_at_zero_and_tied_histories(self):
        # Two switches at zero yield only two plans. A tie at full
        # credit does not yield a third. The other two never switch.
        nodes = [dict(next=[2, 3, 4, 5, 6]), None]
        rows = [None, None]
        for j, gross in enumerate([1, 2, 3, 3, 4]):
            nodes.append(dict(myopic=gross > 3, acquireNow=gross+1 > 3, reuse=True))
            rows.append(dict(n=1, cost=3, gross=gross, credit=1, signal=j))
        fit = dict(ledger=rows, model=dict(nodes=nodes), paths=[dict(labels=[x]) for x in range(5)])
        a = review.credit_cuts(fit, list("abcde"))
        self.assertEqual(a["strategies"], 2)
        self.assertEqual([x["cutoff"] for x in a["changes"]], ["0", "0"])
        self.assertEqual([x["train"] for x in a["changes"]], [["c"], ["d"]])
        nodes[3]["acquireNow"] = True
        with self.assertRaises(ValueError):
            review.credit_cuts(fit, list("abcde"))

    def test_credit_advances_only_before_second_purchase(self):
        early = bill([8, 7, 3], setup=10)
        late = bill([5, 9, 3], setup=10)
        accounts = dict(option={"x": early}, myopic={"x": late})
        arms = dict(option=dict(active=[1, 2, 3]), myopic=dict(active=[3]))
        cases = [dict(family="x", lines=[10, 20, 30], arms=arms)]
        s = returns.advances(cases, accounts)["totals"]
        self.assertEqual((s["first"], s["later"], s["setup"], s["net"]), (-3, 2, 0, -1))
        arms["myopic"]["active"] = [2]
        with self.assertRaises(ValueError):
            returns.advances(cases, accounts)

    def test_full_vector_and_signal_support_differ(self):
        def case(f, request, split="test"):
            goals = [dict(header=" : a ∆ a = ⊥"), dict(header=request)]
            return dict(family=f, split=split, plan=dict(goals=goals))

        train = [case("old", " : a = a", "train")]
        new = [case("new", " : b ≠ c")]
        s = review.input_support(train, new)["new"]
        self.assertEqual((s["first_signal"], s["signal_training_files"], s["vector_training_files"]),
                         (0, 1, 0))
        with self.assertRaises(ValueError):
            review.input_support(new, train)

    def test_failure_can_flip_payback(self):
        paid = bill([11, 2, 3], fee=5, setup=7)
        baseline = bill([14, 1, 9])
        s = returns.compare(paid, baseline, [1, 3])
        self.assertEqual((s["first_net"], s["later_gross"], s["active_net"]), (-4, 6, 2))
        self.assertEqual((s["crosses_up"], s["active_equal_miss"], s["net"]), (1, -7, -4))
        for wrong in ([0], [], [3, 1], [1, 1], [4]):
            with self.assertRaises(ValueError):
                returns.compare(paid, baseline, wrong)
        with self.assertRaises(ValueError):
            returns.compare(paid, dict(baseline, accepted=[2]), [1, 3])

    def test_proof_identity_and_even_medians(self):
        paid = bill([5.5, 1], (1,), setup=4, used=(1,))
        ref = bill([6, 1.5], (2,))
        x = returns.compare(paid, ref, [1, 2])
        self.assertEqual(x["first_added"], x["later_lost"])
        self.assertEqual((x["first_used"], x["crosses_down"], x["net"]), (1, 1, -2))
        with self.assertRaises(ValueError):
            returns.compare(paid, bill([6, 1.5], (1, 2)), [2])

    def test_upper_bounds_against_all_prefix_rules(self):
        rng = random.Random(8841)
        for _ in range(25):
            # At most six distinct prefixes, so enumerate every unowned rule.
            # With ownership one can always take the positive aggregate gains.
            traces = []
            for i in range(4):
                labels = tuple(rng.randrange(2) for _ in range(rng.randrange(1, 3)))
                gains = tuple(rng.randrange(-7, 7) for _ in labels)
                traces.append(dict(signals=labels, gross=gains, setup=rng.randrange(7)))
            data = [review.ap.Block(str(i), "g", "test", row["setup"], row["gross"],
                                    ((), row["signals"])) for i, row in enumerate(traces)]
            table = review.ap.panel(data, 1)
            paths = {row["signals"][:i] for row in traces for i in range(1, len(row["signals"])+1)}
            owned = {p: sum(r["gross"][len(p)-1] for r in traces if r["signals"][:len(p)] == p) > 0
                     for p in paths}

            def payoff(choice):
                total = 0
                for row in traces:
                    paid = False
                    for i, g in enumerate(row["gross"], 1):
                        if (owned if paid else choice)[row["signals"][:i]]:
                            total += g if paid else g - row["setup"]
                            paid = True
                return total

            upper = sum(max(0, sum(max(0, g) for g in r["gross"])-r["setup"]) for r in traces)
            result = review.ceilings(dict(table=table, oracle=review.ap.optimal(table),
                                          clairvoyant=upper, details=dict(enumerate(traces))))
            self.assertEqual(result["history"], max(payoff(dict(zip(paths, choices, strict=True)))
                                                    for choices in itertools.product(
                                                        (False, True), repeat=len(paths))))

    def test_candidate_count_hidden_from_prescan(self):
        rows = []
        for i in range(12):
            arms = {k: dict(work=10, accepted=[]) for k in review.bp.PLANS}
            arms["direct"]["work"] = 1 if i % 2 else 19
            rows.append(dict(key=str(i), family=str(i), group=str(i//2), arms=arms,
                             first=iv.policy.observe("", " : f = g", count=i % 2)))
        result = review.prescan(rows, rows)
        self.assertEqual({r["decision"] for r in result["decisions"].values()}, {"pass"})
        self.assertEqual((result["net"], result["potential"]), (0, 54))

    def test_decision_audit_with_rival_slack(self):
        # A and B have gains 3 separately, setup 4 shared, so pricing
        # them independently favors B over their union by one.
        gross = [0]*16
        gross[6] = gross[7] = 3
        table = dict(gross=gross, cost=[4], seen=[[6, 7]])
        exact = review.audit_rival(table, table)
        self.assertEqual((exact["regret"], exact["allowance"], exact["excess"]), (3, "0", "4"))
        self.assertTrue(exact["rival_optimal"])
        extra = review.audit_rival(table, dict(table, gross=[5] + gross[1:]))
        self.assertEqual((extra["rival_slack"], extra["regret"], extra["allowance"]), (5, 8, "4"))
        self.assertFalse(extra["rival_optimal"])

    def test_price_intersections(self):
        # Independent exact check at zero, every endpoint and each open cell.
        from fractions import Fraction

        def feasible(w, x):
            return (not w["blocked"] and x >= 0
                    and (w["above"] is None or x > Fraction(w["above"]))
                    and (w["below"] is None or x < Fraction(w["below"])))

        endpoints = [Fraction(-1), Fraction(0), Fraction(2, 3), Fraction(1), Fraction(2)]
        probes = endpoints + [(a+c)/2 for a, c in zip(endpoints, endpoints[1:])] + [3]
        choices = [None] + list(map(str, endpoints))
        sample = [dict(above=a, below=b, blocked=[]) for a, b in itertools.product(choices, repeat=2)]
        sample.append(dict(above=None, below=None, blocked=["pass"]))
        for x, y in itertools.product(sample, repeat=2):
            w = review.intersection(dict(x=x, y=y))
            valid = [feasible(x, p) and feasible(y, p) for p in probes]
            self.assertEqual([feasible(w, p) for p in probes], valid)
            self.assertEqual(w["possible"], any(valid))

    def test_unseen_choices_and_already_paid_fees(self):
        # No earlier decision on 1 or 2. Two neutral singleton extensions
        # can still win together exactly because their setup fee is shared.
        initial = dict(seen=[[0]], cost=[2], gross=[5, 0, 0])
        fit = review.support.complete(initial, initial, [0])
        self.assertEqual((fit["optima"], fit["optional"], fit["other_optima"]), (4, [1, 2], 0))

        def test(table):
            return review.support.extensions(dict(table=table, oracle=review.ap.optimal(table),
                                                  details={}), fit)
        shared = test(dict(seen=[[1, 2]], cost=[3], gross=[0, 3, 3]))
        self.assertEqual(shared["pair"], {"1/2": 3})
        self.assertEqual(set(shared["singleton"].values()), {0})
        self.assertEqual(shared["choices"][-1]["incremental"], 3)
        self.assertFalse(shared["constant"])
        contracted = test(dict(seen=[[0, 1, 2]], cost=[3], gross=[5, 0, 0]))
        self.assertEqual(contracted["pair"], {"1/2": 0})
        self.assertTrue(contracted["constant"])

    def test_shared_price_windows_only_where_measured(self):
        good = dict(above="3/4", below=None, blocked=[])
        bad = dict(above=None, below=None, blocked=["no"])
        data = {}
        for i in ("1", "2"):
            data[i] = {}
            for key in ("screen", "first", "reserve"):
                items = {"x": dict(full=good, robust=bad if key == "reserve" else good)}
                if key != "reserve":
                    items["y"] = dict(full=good, robust=good)
                data[i][key] = dict(windows=items)
        out = review.common_windows(data)
        self.assertTrue(out["both"]["x"]["robust"]["possible"])
        self.assertFalse(out["all"]["x"]["robust"]["possible"])
        self.assertNotIn("y", out["all"])

    def test_join_two_forecasts(self):
        row = dict(family="f", group="g", panel="reserve", requests=2, prediction_hb="0.003",
                   buy_minus_direct_hb="-3.217", buy_minus_pass_hb="1.000")
        entries = [dict(row, reference=ref, target=c, tree="3", selected="40/3",
                        action="buy", live=c-7) for ref, c in (("direct", -3217), ("pass", 1000))]
        review.attach_forecasts([row], entries[::-1])
        self.assertEqual(row["value_vs_direct_hb"], "-3.224")
        self.assertEqual(row["marginal_prediction_hb"], "0.013")
        with self.assertRaises(ValueError):
            review.attach_forecasts([row], [entries[0]]*2)
        with self.assertRaises(ValueError):
            review.attach_forecasts([dict(row, prediction_hb="3")], entries)

    def test_stable_offer_only(self):
        x = iv.policy.observe(" (f : α) : f = f", " : True")
        for k in range(20):
            y = iv.policy.observe(" (f : α) : " + "("*k + "f = f" + ")"*k, " : True")
            self.assertEqual(iv.reduced(x), iv.reduced(y))
            self.assertEqual(iv.reduced(x)[22:], x[22:])
        for malformed in [[], x[:22], [0]*19+[1]+[0]*26]:
            with self.assertRaises(ValueError):
                iv.reduced(malformed)
        with self.assertRaises(ValueError):
            iv.fit([dict(split="test")])
        with self.assertRaises(ValueError):
            iv.validate([iv.policy.encode(1), iv.policy.encode(2)])

    @unittest.skipUnless(RESULTS, "Set PURCHASE_RESULTS to a completed paired run")
    def test_every_offer_and_stable_control(self):
        root = Path(RESULTS)
        pair = json.loads((root / "invariant/policy.json").read_text())
        original = json.loads((root / "policy.json").read_text())
        self.assertEqual(original, json.loads((iv.b.ROOT / "examples/purchase_policy.json").read_text()))
        for key in ("screen", "first"):
            cases = iv.cases(key)
            where = root if key == "screen" else root / "prospective"
            reference = iv.p.load(where / "test", cases, original)
            paired = iv.runner.load(root / "invariant" / key, cases, pair, reference)
            for case, row, base in zip(cases, paired, reference, strict=True):
                self.assertEqual(row["arms"]["original"]["accepted"],
                                 base["arms"]["portfolio"]["accepted"])
                offer, first = case["plan"]["goals"][:2]
                for form in iv.presentation.forms(offer["header"], original):
                    self.assertEqual(iv.reduced(iv.policy.observe(form["header"], first["header"])),
                                     iv.reduced(base["first"]))


if __name__ == "__main__":
    unittest.main()
