"""Check the optional inspection reduction, the price path and the paid implementation."""
from copy import deepcopy
from fractions import Fraction
import json
import os
from pathlib import Path
from random import Random
import unittest

if __package__:
    from . import inspection_experiment as e
else:
    import inspection_experiment as e

ip = e.ip
RESULTS = os.environ.get("PURCHASE_RESULTS")


def query(j, yes, proofs=1, work=0, fee=10):
    return ip.Query(7, j, yes, False, fee, proofs, work, False)


def file(index, queries, setup=10):
    return ip.File(str(index), "train", setup, queries)


def masks(n):
    return [[i for i in range(n) if bits >> i & 1] for bits in range(1 << n)]


def brute(files, active, price, free=False):
    result = 0
    for f in files:
        on = False
        for q in f.queries:
            if q.signal in active:
                result += 1000*price*q.proofs-q.work
                if not on:
                    on = True
                    result -= f.setup
            if not free and sum(int(2*q.label+k in active) for k in range(2)) == 1:
                result -= q.inspection
    return result


def synthetic(rng):
    return [file(i, [query(rng.randrange(3), bool(rng.randrange(2)), rng.randrange(2),
                           rng.randrange(-20, 500), rng.randrange(60))
                     for _ in range(rng.randint(1, 8))], rng.randrange(300)) for i in range(4)]


class InspectionPolicy(unittest.TestCase):
    def test_every_mask_against_request_account(self):
        rng = Random(47)
        for _ in range(8):
            files = synthetic(rng)
            table = ip.panel(files)
            for price in (Fraction(0), Fraction(1, 3), Fraction(4), Fraction(5000)):
                for free in (False, True):
                    network = ip.reduction(table, price, free)
                    scores = []
                    for mask in masks(6):
                        score = brute(files, mask, price, free)
                        scores.append((score, mask))
                        self.assertEqual(score, ip.evaluate(ip.line(table, mask, free=free), price))
                        self.assertEqual(score*price.denominator, ip.ap.value(network, mask))
                    best = max(s for s, _ in scores)
                    least = set.intersection(*(set(m) for s, m in scores if s == best))
                    fit = ip.solve(table, price, free=free)
                    self.assertEqual(fit["active"], sorted(least))

    def test_whole_path(self):
        rng = Random(64)
        for _ in range(12):
            files = synthetic(rng)
            path = ip.path(ip.panel(files))
            end = Fraction(0)
            previous = set()
            for piece in path["segments"]:
                start = Fraction(piece["start"])
                self.assertEqual(start, end)
                end = Fraction(piece["end"])
                self.assertGreaterEqual(end, start)
                self.assertLessEqual(previous, set(piece["active"]))
                previous = set(piece["active"])
                for price in (start, (start+end)/2, end):
                    self.assertEqual(ip.evaluate(piece["bill"], price),
                                     max(brute(files, m, price) for m in masks(6)))
            self.assertEqual(end, 5000)

    def test_inspect_only_in_the_middle(self):
        files = [file(0, [query(0, False, work=100), query(0, True, work=500)])]
        pieces = ip.path(ip.panel(files))["segments"]
        self.assertEqual([p["active"] for p in pieces], [[], [0], [0, 1]])
        self.assertEqual([p["bill"]["inspection"] for p in pieces], [0, 20, 0])
        self.assertEqual([p["end"] for p in pieces], ["13/100", "12/25", "5000"])

    def test_charge_for_skips_and_share_setup(self):
        files = [file(0, [query(1, True), query(1, False), query(1, True)], setup=7)]
        table = ip.panel(files)
        self.assertEqual(ip.line(table, [3]), dict(extra=2, work=0, setup=7, inspection=30))
        self.assertEqual(ip.line(table, [2, 3])["inspection"], 0)
        self.assertEqual(ip.line(table, [])["inspection"], 0)
        self.assertEqual(ip.solve(table)["active"], [2, 3])

    def test_zero_price_tie_and_negative_slope(self):
        table = ip.panel([file(0, [query(0, True, work=0, fee=0)], setup=0)])
        self.assertEqual(ip.solve(table, 0)["active"], [])
        self.assertEqual(ip.path(table)["segments"][0]["end"], "0")
        table["counts"][0] = -1
        with self.assertRaises(ValueError):
            ip.path(table)

    def test_pay_to_observe_before_use(self):
        model = dict(shared=[0], repeated=[], inspect=[1, 2, 3], free=[])
        ip.validate(model)
        for name in ("inspect", "matched", "eager"):
            self.assertEqual(ip.instruction(model, name, 0, False), (True, 0))
            self.assertEqual(ip.instruction(model, name, 1, False),
                             (name == "eager", 1 if name == "matched" else 2))
        for x in (True, False):
            self.assertEqual(ip.instruction(model, "rule", 2, x), (True, 2 if x else 0))
        self.assertFalse(ip.checked(dict(hit=True, recursive=True)))
        for bad in (None, dict(hit=1, recursive=False), dict(hit=True, recursive=False, proof=42)):
            with self.assertRaises(ValueError):
                ip.checked(bad)

    def test_reject_changed_observation(self):
        c = dict(plan=dict(goals=[{}, {}]))
        rows = [dict(index=1, sample=k, answer=dict(hit=False, recursive=False), inspection=8+k)
                for k in range(3)] + [dict(verified=2)]
        self.assertEqual(ip.observations(c, rows)[0][1], 9)
        for field, v in [("answer", dict(hit=True, recursive=False)), ("inspection", 0),
                         ("sample", 0), ("index", 2)]:
            data = deepcopy(rows)
            data[1][field] = v
            with self.assertRaises(ValueError):
                ip.observations(c, data)


@unittest.skipUnless(RESULTS, "set PURCHASE_RESULTS to the full replay directory")
class InspectionReplay(unittest.TestCase):
    def test_original_controls_and_paired_costs(self):
        out = Path(RESULTS) / "inspection"
        record = json.loads((out / "results.json").read_bytes())
        arms = record["summary"]["arms"]
        self.assertEqual(arms["eager"]["calls"], record["summary"]["requests"])
        self.assertEqual(arms["inspect"]["calls"], arms["matched"]["calls"])
        self.assertEqual(arms["inspect"]["solved"], arms["eager"]["solved"])
        self.assertEqual(arms["shared"]["calls"], 0)
        self.assertEqual(arms["matched"]["paid"], 0)
        self.assertEqual(arms["inspect"]["paid"], record["simulation"]["inspect"]["paid"])

    def test_reject_tampered_trace(self):
        out = Path(RESULTS) / "inspection"
        model = json.loads((out / "policy.json").read_bytes())
        c = e.fresh.cases()[0]
        path = out / "test" / c["family"].replace("/", ".") / "trials.jsonl"
        rows = [json.loads(s) for s in path.read_text().splitlines()]
        ip.decode(c, model, rows)
        for field, value in [("answer", None), ("inspection", 0), ("fee", 0),
                             ("action", 3), ("work", 0)]:
            wrong = deepcopy(rows)
            next(r for r in wrong if r["arm"] == ip.ARMS.index("eager"))[field] = value
            with self.assertRaises(ValueError):
                ip.decode(c, model, wrong)


if __name__ == "__main__":
    unittest.main()
