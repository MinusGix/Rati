"""Check the inspection bound against every activation subset on small examples."""
import itertools
import json
import os
from fractions import Fraction
from pathlib import Path
import random
import unittest

if __package__:
    from . import inspection_oracle as oracle
else:
    import inspection_oracle as oracle

ip = oracle.ip


def file(name, setup, requests):
    # Give each goal zero proof change and use the measured search saving as its gross.
    return ip.File(name, "test", setup, tuple(
        ip.Query(i, j, hit, False, fee, 0, -gain, False)
        for i, (j, gain, hit, fee) in enumerate(requests)))


class InspectionOracleTests(unittest.TestCase):
    def test_two_requests_share_setup(self):
        rows = [file("x", 5, [(0, 4, True, 1), (1, 4, True, 1)]),
                file("y", 0, [(0, -9, False, 1), (1, -9, False, 1)])]
        score, cert = oracle.panel(rows)
        self.assertEqual([score[k] for k in ("cheap", "structural", "perfect", "free")],
                         [0, 0, 0, 3])
        self.assertEqual(score["multiplier"]["at"], "3/4")
        self.assertEqual(score["per_call"]["at"], "3/4")
        self.assertEqual(cert["factor"]["witness"], [0, 1])
        self.assertEqual(score["multiplier"]["witness"]["setup"], 5)
        self.assertEqual(score["multiplier"]["witness"]["checks"], 4)

    def test_cached_warning(self):
        # The first request would not activate the helper. Charge the query
        # at the second request and still charge one on the other, clear file.
        def q(i, warned=True):
            return ip.Query(i+10, i, False, warned, 2*i, 1 if i == 3 else 0,
                            ip.PRIZE*1000 if i == 3 else 2, False)

        pair = [ip.File("veto", "test", 10, (q(1), q(2), q(3))),
                ip.File("clear", "test", 5, (q(2, False),))]
        replay = oracle.warning(pair, [2, 3])
        self.assertEqual((replay["warnings"], replay["queries"], replay["fee"]), (1, 2, 8))
        self.assertEqual((replay["change"], replay["break_even"]), (4, "3/2"))
        self.assertEqual(replay["files"]["veto"]["lost"], [13])
        self.assertIsNone(oracle.warning(pair, [4])["break_even"])
        self.assertEqual(oracle.warning(pair[1:], [2])["break_even"], "0")
        with self.assertRaises(ValueError):
            oracle.warning([ip.File("bad", "test", 1, (q(1), q(2, False)))], [2])

    def test_no_distinction_or_no_need(self):
        rows = [file("x", 2, [(0, 4, True, 1), (0, 4, False, 2), (1, -1, True, 3)])]
        score, cert = oracle.panel(rows)
        self.assertEqual(score["free"], 6)
        self.assertEqual(score["cheap"], 6)
        self.assertEqual(score["multiplier"], dict(at="0", witness=None))
        self.assertIsNone(cert["flat"]["witness"])

    def test_upper_bound_and_price_by_enumeration(self):
        rng = random.Random(317)
        for _ in range(50):
            rows = [file(str(k), rng.randrange(6),
                         [(rng.randrange(3), rng.randrange(-9, 10), bool(rng.randrange(2)),
                           rng.randint(1, 6)) for _ in range(rng.randint(1, 3))])
                    for k in range(3)]
            score, _ = oracle.panel(rows)
            qs = [(f, q) for f in rows for q in f.queries]
            returns, bit_returns = [], []
            for take in itertools.product((False, True), repeat=len(qs)):
                uses = [x for x, b in zip(qs, take) if b]
                gross = sum(-q.work for f, q in uses)
                gross -= sum(f.setup for f in {f for f, q in uses})
                split = {q.label for _, q in uses} & {q.label for (_, q), b in zip(qs, take) if not b}
                billed = [q.inspection for _, q in qs if q.label in split]
                returns.append((gross, sum(billed), len(billed)))
                on = {q.signal for _, q in uses}
                off = {q.signal for (_, q), b in zip(qs, take) if not b}
                if on.isdisjoint(off):
                    bit_returns.append(returns[-1])
            baseline = max(g for g, d, n in returns if n == 0)
            self.assertEqual(score["cheap"], baseline)
            self.assertEqual(score["free"], max(g for g, d, n in returns))
            self.assertEqual(score["perfect"], max(g-d for g, d, n in returns))
            self.assertEqual(score["bit"]["free"], max(g for g, d, n in bit_returns))
            self.assertEqual(score["bit"]["paid"], max(g-d for g, d, n in bit_returns))
            for k, name in [(1, "multiplier"), (2, "per_call")]:
                prices = [Fraction(x[0]-baseline, x[k]) for x in returns if x[k]]
                self.assertEqual(Fraction(score[name]["at"]), max([0, *prices]))
                bit_prices = [Fraction(x[0]-baseline, x[k]) for x in bit_returns if x[k]]
                self.assertEqual(Fraction(score["bit"][name]), max([0, *bit_prices]))

    def test_a_different_ledger_does_not_pass(self):
        rows = [file("x", 1, [(0, 8, True, 1), (0, -9, False, 1)])]
        _, case = oracle.panel(rows)
        paid = case["paid"]
        self.assertEqual(paid["active"], [0])
        for change in (dict(active=[]), dict(setup=[1, 1]), dict(den=0), dict(tax=[0, -1]),
                       dict(tax=[3, -3]), dict(tax=[0, 0])):
            with self.assertRaises(ValueError):
                oracle.check(case, dict(paid, **change))

    @unittest.skipUnless(os.environ.get("PURCHASE_RESULTS"), "Set PURCHASE_RESULTS to a full run")
    def test_six_panel_certificates(self):
        folder = Path(os.environ["PURCHASE_RESULTS"]) / "inspection"
        evidence = json.loads((folder / "oracle-cases.json").read_text())
        report = json.loads((folder / "oracle.json").read_text())
        self.assertEqual(len(evidence), 6)
        for case in evidence:
            summary = report[case["panel"]]
            for key in ("free", "paid", "flat", "factor"):
                cert = case[key]
                score = oracle.check(case, cert)
                if key == "paid":
                    self.assertEqual(score["base"]-score["inspection"], summary["perfect"])
                if key in ("flat", "factor"):
                    self.assertEqual(score["base"], summary["cheap"])
                    self.assertFalse(score["split"])
                    if cert["num"] > 0:
                        tied = oracle.check(case, dict(cert, active=cert["witness"]))
                        self.assertTrue(tied["split"])


if __name__ == "__main__":
    unittest.main()
