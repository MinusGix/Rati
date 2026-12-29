"""Regression tests for the proof-search opportunity calculation."""
import json
from math import inf
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

if __package__:
    from . import proof_analysis as a
else:
    import proof_analysis as a


class ProofAnalysis(unittest.TestCase):
    def test_deadline_is_on_successful_attempts(self):
        raw = {("f", 1): {"rfl": [
            {"status": status, "heartbeats": work}
            for status, work in (("accepted", 3), ("failure", 1), ("accepted", 7))
        ]}}
        item = a.costs(raw, "heartbeats")[("f", 1)]["rfl"]
        self.assertEqual(item.completion, 7)
        self.assertEqual(item.work, 3)
        raw[("f", 1)]["rfl"][0]["status"] = "capped"
        self.assertEqual(a.costs(raw, "heartbeats")[("f", 1)]["rfl"].completion, inf)

    def test_fixed_selection_and_savings(self):
        def task(rfl=inf, simp=inf, grind=inf):
            result = {m: a.Cost(inf, 4) for m in a.METHODS}
            for m, time in zip(a.METHODS, (rfl, simp, grind)):
                result[m] = a.Cost(time, 4 if time == inf else time)
            return result
        dev = {("d", 1): task(2, 1, 1), ("d", 2): task(2, 2)}
        self.assertEqual(a.select(dev, 2), "simp")
        test = {("a", 1): task(2, 5), ("b", 1): task(3), ("c", 1): task()}
        result = a.score(test, 5, "simp")
        self.assertEqual(result["coverage"]["simp"], 1)
        self.assertEqual(result["oracle"], 2)
        self.assertEqual(result["extra"], [["b", 1, "rfl"]])
        self.assertEqual((result["matched_fixed"], result["matched_best"]), (5, 2))
        self.assertEqual(result["break_even"], 1)
        self.assertEqual(result["interval"], [0, 3])

    def test_miss_savings_charge_one_try(self):
        # A full-menu miss, a solvable goal missed by the fixed method,
        # and a success. Only the first contributes to hard_savings.
        failed = {m: a.Cost(inf, 17) for m in a.METHODS}
        failed["simp"] = a.Cost(inf, 1)
        slow = {**failed, "grind": a.Cost(8, 8)}
        win = {**slow, "rfl": a.Cost(9, 9)}
        s = a.score({("a", 1): failed, ("b", 1): slow, ("c", 1): win}, 10, "rfl")
        self.assertEqual((s["total_work"], s["hard_fixed"], s["hard_best"]), (29, 10, 1))
        self.assertEqual(s["hard_savings"], 3)
        self.assertEqual(s["break_even"], 1/3)

    def test_tight_cutoff(self):
        goals = {("d", i): {"rfl": a.Cost(t, 5)} for i, t in enumerate((1, 2000, 2001, a.inf))}
        self.assertEqual(a.tight_cutoff(goals, "rfl", 10, 1000), 3)
        self.assertEqual(a.tight_cutoff(goals, "rfl", 2, 1000), 2)
        self.assertEqual(a.tight_cutoff(goals, "rfl", 0, 1000), 0)

    def test_whole_family_resampling(self):
        self.assertEqual(a.family_interval([1, 1, 1, 1]), [4, 4])
        self.assertEqual(a.family_interval([0, 3]), [0, 6])

    def test_frontier_and_family_ceiling(self):
        def goal(action, t=1):
            return {m: a.Cost(t if action == m else inf, t) for m in a.METHODS}

        # Only a within-file choice can reach all three. Every file can
        # reach one with a fixed action, but no single action can cover both.
        goals = {("a", 1): goal("rfl"), ("a", 2): goal("grind"),
                 ("b", 1): goal("simp", 3), ("c", 1): goal(None)}
        self.assertEqual(a.frontier(goals), [(0, 0, 0, 0), (1, 1, 1, 2), (3, 1, 2, 3)])
        self.assertEqual(a.ceilings(goals, 2), (1, 1, 2))
        self.assertEqual(a.frontier({("a", 1): goal(None)}), [(0, 0, 0, 0)])

    def test_validation(self):
        expected = {(f, i+1): ("fixed", 0) for f in a.FAMILIES["dev"] for i in range(10)}
        rows = [dict(split="dev", family=f, line=line, method=m, repeat=j,
                     position=(k-j) % len(a.METHODS), source_sha256="fixed",
                     status="failure", cap=200000, heartbeats=2000, wall_ns=1)
                for f, line in expected for j in range(3) for k, m in enumerate(a.METHODS)]
        with TemporaryDirectory() as tmp:
            data = Path(tmp) / "dev.jsonl"

            def check(attempts):
                data.write_text("\n".join(map(json.dumps, attempts)))
                return a.load(data, "dev", expected=expected)

            self.assertEqual(len(check(rows)), 40)
            for bad in (rows[:-1], rows + [rows[0]]):
                with self.assertRaises(ValueError):
                    check(bad)
            for key, value in (("family", a.FAMILIES["test"][0]), ("source_sha256", "changed"),
                               ("status", "infrastructure"), ("status", "accepted"),
                               ("heartbeats", -1), ("wall_ns", 0), ("cap", 123),
                               ("line", 99), ("repeat", False), ("position", 2)):
                with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                    check([{**rows[0], key: value}] + rows[1:])


if __name__ == "__main__":
    unittest.main()
