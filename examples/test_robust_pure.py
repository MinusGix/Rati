"""Deterministic certificates, checked against explicit pure choices."""
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random
from unittest import TestCase

if __package__:
    from . import robust_pure as rp
else:
    import robust_pure as rp


def row(expand, buy, seen, fees):
    return dict(expand=expand, buy=buy, seen=seen, expand_cost=fees[0], buy_cost=fees[1])


def panel(rng, n, width):
    seen = [[s for s in range(width) if rng.randrange(2)] for _ in range(n)]

    def gross():
        return [rng.randint(-20, 30) if any(s in b for b in seen) else 0 for s in range(width)]
    return row(gross(), gross(), seen, [[rng.randrange(10) for _ in seen] for _ in range(2)])


class PureTests(TestCase):
    def test_search_covers_every_choice(self):
        rng = Random(274)
        for i in range(36):
            width = 1+i % 5
            tables = [panel(rng, n, width) for n in (1, 2, 3)]
            for mask, choices in (("joint", [0, 1, 2]), ("purchase", [0, 2]), ("lookup", [0, 1])):
                work = [rp.ap.restrict(t, mask, False) for t in tables]
                refs = [rp.ap.optimum(t, mask)["value"] for t in tables] if i % 2 else [0]*3
                cert = rp.search(work, refs)
                cap = F(cert["num"], cert["den"])
                self.assertLessEqual(set(cert["actions"]), set(choices))
                self.assertEqual(min(rp.rb.column(tables, refs, cert["actions"])), cap)
                exact = max(min(rp.rb.column(tables, refs, a))
                            for a in product(choices, repeat=width))
                self.assertEqual(cap, exact)
                # Follow every path, including unavailable actions with zero gross.
                for a in product(range(3), repeat=width):
                    t, split = cert["tree"], set()
                    while isinstance(t, list):
                        s, *children = t
                        self.assertNotIn(s, split)
                        split.add(s)
                        t = children[a[s]]
                    self.assertLessEqual(rp.rb.column(work, refs, a)[t], cap)

    def test_exclude_subsidies_and_malformed_panels(self):
        t = row([1], [2], [[0]], [[3], [4]])
        for bad in (dict(t, expand_cost=[-1]), dict(t, buy=[]),
                    dict(t, seen=[[1]]), dict(t, seen=[])):
            with self.assertRaises(ValueError):
                rp.search([bad], [0])
        with self.assertRaises(ValueError):
            rp.search([], [])

    def test_small_gross_can_be_ruled_out_in_one_split(self):
        # Splitting signal 0 first would overlook the cheaper witness.
        a = row([900, -1], [0, 0], [[0, 1]], [[10], [10]])
        b = row([0, 1], [0, -1], [[0, 1]], [[2], [3]])
        self.assertEqual(rp.search([a, b], [0, 0])["tree"], [1, 1, 1, 1])

    def test_setup_paid_only_once(self):
        t = row([5, 5], [3, 3], [[0, 1]], [[8], [9]])
        cert = rp.search([t, t], [0, 0])
        self.assertEqual((cert["num"], cert["den"], cert["actions"]), (2, 1, [1, 1]))

    def test_incompatible_pure_choices(self):
        game = rp.study.diagnostic()
        tables, refs = rp.restrict(game["panels"], "joint", False)
        self.assertEqual(rp.search(tables, refs)["num"], 0)
        self.assertEqual(game["joint"]["gain"]["num"], 750)
        self.assertEqual(rp.lookup(game)["joint"]["gain"]["num"], 0)

    def test_finite_run_against_all_draws(self):
        rng = Random(281)
        mass = [1, 7, 2]
        for size in range(7):
            for _ in range(4):
                table = [[rng.randrange(-7, 8) for _ in mass] for _ in range(size)]
                signs = rp.signs(table, mass)
                values, counts = [], [0, 0, 0]
                mean = 0
                for draws in product(range(len(mass)), repeat=size):
                    v = sum(row[i] for row, i in zip(table, draws, strict=True))
                    w = prod(mass[i] for i in draws)
                    values.append(v)
                    counts[0 if v < 0 else 2 if v > 0 else 1] += w
                    mean += v*w
                for k, total in zip(("loss", "tie", "win"), counts, strict=True):
                    self.assertEqual(F(signs[k]), F(total, sum(counts)))
                self.assertEqual(F(signs["mean"]), F(mean, sum(counts)))
                self.assertEqual((signs["minimum"], signs["maximum"]), (min(values), max(values)))

    def test_independent_draws_and_exact_rare_loss(self):
        # Each file can lose one, with chance 1/n. Losing both has probability 1/n².
        n = 10**50
        result = rp.signs([[-1, 1]]*2, [1, n-1])
        self.assertEqual(F(result["loss"]), F(1, n*n))
        self.assertEqual(F(result["tie"]), F(2*(n-1), n*n))
        with self.assertRaises(ValueError):
            rp.signs([[1, 2]], [0, 1])

    def test_lookup_relaxation(self):
        t = row([13], [100], [[0]], [[5], [6]])
        game = rp.lookup(rp.rb.suite([t, t]))
        self.assertEqual(game["joint"]["gain"]["num"], 8)
        self.assertEqual(game["joint"]["gain"]["actions"], [[1]])
        for p in game["panels"]:
            self.assertEqual(p["joint"]["value"], 8)
            self.assertEqual(p["table"]["buy_cost"], [6])
        self.assertEqual(t["buy"], [100])
