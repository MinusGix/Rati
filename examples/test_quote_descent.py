"""Check the update order, rational certificates and the hybrid-quote diagnostic."""
from fractions import Fraction as F
from math import lcm
import unittest

if __package__:
    from . import quote_descent as critic, quote_study
else:
    import quote_descent as critic
    import quote_study


class Descent(unittest.TestCase):
    def test_single_world(self):
        # Before update t (starting at zero), u = (t/2,-t/2).
        rows, v = [[0, 1]], [F(1, 2)]*2
        for t, candidate in critic.trace(rows, v, [1, 2, 3, 4, 256], exact=True):
            a = F(t-1, 2*t)
            self.assertEqual(candidate, ((a, -a), (1,)))
            result = critic.check(rows, v, candidate)
            self.assertEqual(result["worst"], a)
            self.assertEqual(result["lower"], F(1, 2) if t > 1 else 0)
            self.assertEqual(result["upper"], F(1, 2))
            self.assertGreaterEqual(result["robust"], F(1, 4)-F(14, t))

    def test_clip_both_signs(self):
        # u[0] runs through 0, 1, 7/4, 5/2. The second component is its negative.
        rows, v, tau = [[0, 1]], [1, 0], F(1, 4)
        exact = list(critic.trace(rows, v, [4], tau, exact=True))
        self.assertEqual(exact, list(critic.trace(rows, v, [4], tau)))
        _, h = exact[0]
        self.assertEqual(h.portfolio, (F(21, 32), F(-21, 32)))
        self.assertEqual(critic.check(rows, v, h, tau)["robust"], F(63, 64))

    def test_weight_snapshots(self):
        # At t=2 the distribution is (1/3, 2/3), averaged with the initial tie.
        _, h = next(critic.trace([[0], [1]], [1], [2], exact=True))
        self.assertEqual(h, ((F(1, 4),), (F(5, 12), F(7, 12))))
        # When one score trails by more than one its weight is zero.
        _, h = next(critic.trace([[0]*3, [1]*3], [1]*3, [4], exact=True))
        self.assertEqual(h.weights, (F(1, 8), F(7, 8)))

    def test_reverse_trade_and_rounding(self):
        result = critic.check([[0, 1]], [1, 0], ((-1, 1), (1,)), F(1, 2))
        self.assertEqual((result["lower"], result["worst"], result["robust"]), (0, -2, -3))
        candidate = critic.rounded([0.1], [0.1, 0.9])
        self.assertEqual(candidate.portfolio, (F(0.1),))
        self.assertEqual(sum(candidate.weights), 1)
        self.assertNotEqual(candidate.weights, (F(0.1), F(0.9)))
        result = critic.check([[0], [1]], [1], candidate)
        self.assertEqual(result["upper"], candidate.weights[0])
        for bad in ([0, 0], [-0.1, 1.1]):
            with self.assertRaises(ValueError):
                critic.rounded([1], bad)

    def test_invalid_inputs(self):
        for rows, q, ts, tau in (([], [0], [1], 0), ([[1]], [0, 1], [1], 0),
                                 ([[0]], [1], [], 0), ([[1]], [0], [1, True], 0),
                                 ([[0]], [0], [0], 0), ([[2]], [1], [1], 0),
                                 ([[1]], [-1], [1], 0), ([[1]], [0], [1], 2),
                                 ([[1]], [0], [1], 0.1)):
            with self.subTest(rows=rows, q=q, ts=ts, tau=tau), self.assertRaises(ValueError):
                list(critic.trace(rows, q, ts, tau))
        for bad in (([], [1]), ([3], [1]), ([0.0], [1]), ([1], [1.0]),
                    ([0], []), ([0], [1, 0]), ([0], [2])):
            with self.assertRaises(ValueError):
                critic.check([[0]], [1], bad)
        with self.assertRaises(ValueError):
            critic.check([[0], [1]], [1], ([0], [-1, 2]))

    def test_hybrid(self):
        data = critic.demo()
        self.assertEqual(data["rule"], "proportional")
        self.assertEqual(data["exact_left_denominator_bits"], {2: 32, 4: 203, 8: 3579})
        d = data["distance"]
        self.assertEqual(d, F(4835048234943441, 131473346471000000))
        self.assertEqual([r["t"] for r in data["steps"]], list(critic.HORIZONS))
        for r in data["steps"]:
            self.assertLessEqual(r["lower"], d)
            self.assertGreaterEqual(r["upper"], d)
            self.assertTrue(r["switch"] and r["meets_reference"])
            self.assertEqual(r["robust"], r["worst"])
        last = data["steps"][-1]
        self.assertEqual(last["theorem_lower"], d*d-F(32, 65536))
        self.assertGreater(last["theorem_lower"], 0)
        self.assertGreater(last["robust"], F(1, 400))
        # The averaged mixture need not get closer at each horizon.
        self.assertGreater(last["upper"], min(r["upper"] for r in data["steps"]))

    def test_tolerance_covers_the_hybrid(self):
        data = critic.demo(tau=F(1, 20), horizons=[256])
        self.assertLess(data["distance"], data["tau"])
        step, = data["steps"]
        self.assertEqual(step["theorem_lower"], -F(32, 256))
        self.assertGreater(step["worst"], 0)
        self.assertLess(step["robust"], 0)

    def test_priority_weights(self):
        scores = [F(i, 4) for i in range(4)]
        self.assertEqual(critic.response(scores, 1, True), [F(1, 4), F(1, 2), F(1, 4), 0])
        self.assertEqual(critic.response(scores[::-1], 1, True), [1, 0, 0, 0])
        # The initial tie goes to world zero. Then scores are 0 and 1/2.
        for exact in (False, True):
            rows = [[0], [1]]
            outputs = dict(critic.trace(rows, [F(1, 2)], [1, 2], exact=exact, priority=True))
            self.assertEqual(outputs[1], ((0,), (1, 0)))
            self.assertEqual(outputs[2], ((F(1, 4),), (F(3, 4), F(1, 4))))

    def test_grid_against_fraction_update(self):
        # Independent prefix-sum formula, including clipping and non-dyadic inputs.
        hybrid = critic.audit.demo()
        for rows, q, tau in (([[0, 1]], [1, 0], F(1, 4)),
                            ([[0], [F(1, 3)], [1]], [F(3, 5)], F(1, 7)),
                            (hybrid["rows"], hybrid["hybrid"], 0)):
            u = [F(0)]*len(q)
            h, mass = u.copy(), [F(0)]*len(rows)
            for t, out in critic.trace(rows, q, range(1, 9), tau, exact=True, priority=True):
                s = [sum(a*b for a, b in zip(u, row)) for row in rows]
                r = [max(0, 1+x-max(s)) for x in s]
                w = [min(x, max(0, 1-sum(r[:i]))) for i, x in enumerate(r)]
                mass = [x+y for x, y in zip(mass, w)]
                for j, v in enumerate(q):
                    h[j] += u[j]
                    p = sum(a*row[j] for a, row in zip(w, rows))
                    u[j] += v-p-tau*max(-1, min(1, u[j]))
                self.assertEqual(out.portfolio, tuple(2*x/t**2 for x in h))
                self.assertEqual(out.weights, tuple(x/t for x in mass))

    def test_priority_hybrid_grid(self):
        data = critic.audit.demo()
        rows, q, tau = data["rows"], data["hybrid"], F(1, 100)
        d = lcm(tau.denominator, *(x.denominator for row in (*rows, q) for x in row))
        times = (2, 4, 8, 64, 256)
        ts = [i for t in times for i in (t, t+1)]
        run = dict(critic.trace(rows, q, ts, tau, exact=True, priority=True))
        for t in times:
            b = d**(2*t)
            for x, y in zip(run[t].portfolio, run[t+1].portfolio):
                self.assertEqual((t*t*b) % x.denominator, 0)
                # H(t+1)-H(t) recovers u after t updates.
                state = ((t+1)**2*y - t*t*x)/2
                self.assertEqual(b % state.denominator, 0)
            self.assertTrue(all((t*b) % w.denominator == 0 for w in run[t].weights))
            result = critic.check(rows, q, run[t], tau)
            self.assertGreaterEqual(result["robust"], (data["distance"]-tau)**2-F(32, t))
        self.assertGreater(result["robust"], 0)

    def test_priority_hybrid_diagnostic(self):
        data = critic.demo(priority=True)
        self.assertEqual(data["rule"], "priority")
        self.assertEqual(data["exact_left_denominator_bits"],
                         {2: 1, 4: 151, 8: 387, 64: 3664, 256: 14883})
        self.assertEqual([s["switch"] for s in data["steps"]], [False]*2 + [True]*7)
        self.assertTrue(all(r["meets_reference"] for r in data["steps"]))
        self.assertLess(data["steps"][3]["worst"], 0)
        self.assertGreater(data["steps"][-1]["robust"], F(1, 400))

    def test_reverse_priority_remaps_weights(self):
        data = critic.demo(priority=True, reverse=True)
        self.assertEqual(data["iteration_order"], data["worlds"][::-1])
        self.assertEqual(data["steps"][0]["weights"], (0, 1))
        self.assertEqual(data["exact_left_denominator_bits"][2], 31)
        rows = critic.audit.demo()["rows"]
        for step in data["steps"]:
            self.assertTrue(step["switch"])
            for name in ("right", "union"):
                col = data["claims"].index(name)
                value = sum(row[col]*w for row, w in zip(rows, step["weights"]))
                self.assertEqual(step[name], value)

    def test_two_price_objectives(self):
        pilot = critic.audit.demo()
        p, z, early, late = quote_study.projection(pilot)
        self.assertEqual(p, F(7019944185466287, 31925357016448214))
        self.assertGreater(abs(z[1]-pilot["hybrid"][1]), pilot["distance"])
        uniform = pilot["corrected"]
        self.assertLess(uniform[2]-uniform[3], F(1, 40))
        self.assertGreater(z[2]-z[3], F(1, 40))
        self.assertEqual((early, late), (8, 429))

        # Actual priority decisions bracket both crossings exactly.
        times = (early-1, early, late-1, late)
        a, b = pilot["rows"]
        for t, c in critic.trace([a, b], pilot["hybrid"], times, priority=True, exact=True):
            w, u = c.weights
            margin = w*(a[2]-a[3])+u*(b[2]-b[3])
            self.assertEqual(margin > 0, t >= early)
            self.assertEqual(margin > F(1, 40), t >= late)

    def test_checked_iteration_against_projection(self):
        trial = critic.demo(horizons=(1, 4, 64, 4096), priority=True)
        data = critic.audit.demo()
        _, z, _, _ = quote_study.projection(data)
        quote_study.compare(trial, data, z)
        trial["steps"][-1]["weights"] = (1, 0)
        with self.assertRaises(ValueError):
            quote_study.compare(trial, data, z)

    def test_first_exact_positive_returns(self):
        data = critic.audit.demo()
        q = data["hybrid"]
        rows = data["rows"]
        for ordered, priority, target in ((rows, False, 3), (rows, True, 105),
                                           (rows[::-1], True, 105)):
            path = critic.trace(ordered, q, range(1, target+1), exact=True, priority=priority)
            winning = [t for t, c in path if critic.check(ordered, q, c)["worst"] > 0]
            self.assertEqual(winning, [target])

    def test_exact_order_comparison(self):
        pilot = critic.audit.demo()
        rows, q = pilot["rows"], pilot["hybrid"]
        # At zero tolerance on this panel the two mixtures differ while
        # their corresponding portfolios have identical worst listed profit.
        results = []
        for ordered in (rows, rows[::-1]):
            run = critic.trace(ordered, q, (64, 128, 256), exact=True, priority=True)
            results.append([critic.check(ordered, q, c) for _, c in run])
        for a, b in zip(*results):
            self.assertNotEqual(a["upper"], b["upper"])
            self.assertEqual(a["worst"], b["worst"])
        self.assertLess(results[0][0]["worst"], 0)
        self.assertGreater(results[0][1]["worst"], 0)


if __name__ == "__main__":
    unittest.main()
