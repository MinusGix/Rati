"""Invariants for the paid controls and the finite-information calculation."""
from copy import deepcopy
from fractions import Fraction
from itertools import combinations, product
import os
from pathlib import Path
import unittest

if __package__:
    from . import residual_benchmark as b, residual_report as report, residual_experiment as experiment
else:
    import residual_benchmark as b
    import residual_report as report
    import residual_experiment as experiment


def fixture():
    """One fallback rescue. The two matched arms pay the fine fee."""
    goal = dict(line=7, header=" : True", offset=2)
    arms = [dict(name=k, tree=t) for k, t in b.CONTROL.items()]
    cfg = dict(family="file", task="ordinary", split="train", arms=arms,
               plan=dict(repeats=4, goals=[goal]))
    records = [dict(phase="controls", passed=7)]
    for rep, pos in product(range(4), repeat=2):
        arm = arms[(2+rep+pos) % 4]["name"]
        success = arm in ("full", "observe")
        obs = None
        if arm in ("observe", "decline"):
            obs = dict(features=[0, 1, 1] + [0]*9 + [5] + [0]*9,
                       go=success, cheapHb=1, fineHb=2, totalHb=5)
        records.append(dict(phase="trial", arm=arm, line=7, repeat=rep, position=pos,
                            observation=obs, bill=dict(
                                status="accepted" if success else "failure",
                                heartbeats=(20 if success else 10) + (2 if obs else 0),
                                wall_ns=20, used=False)))
    return cfg, records


class MeasurementTests(unittest.TestCase):
    def test_control_normalization_and_rejection(self):
        cfg, data = fixture()
        rows = b.audit(cfg, data)["rows"]
        record, = report.records(rows)
        self.assertEqual((record["short"], record["full"], record["bill"]), (10, 20, 2))
        self.assertTrue(record["rescue"])
        for change in (
            lambda d: d.pop(),
            lambda d: d[0].update(passed=6),
            lambda d: d[2].update(line=8),
            lambda d: d[3].update(position=2, repeat=1),
            lambda d: d[1]["bill"].update(status="capped"),
            lambda d: d[1]["bill"].update(used=True),
            lambda d: d[1].update(observation=None),
            lambda d: d[1]["observation"].update(fineHb=0),
            lambda d: d[1]["observation"].update(totalHb=50),
            lambda d: d[2]["observation"].update(go=True),
            lambda d: d[2]["observation"]["features"].__setitem__(12, 4),
            lambda d: d[1]["bill"].update(status="failure"),
        ):
            bad = deepcopy(data)
            change(bad)
            with self.assertRaises(ValueError):
                b.audit(cfg, bad)

    def test_abort_before_decision_is_charged(self):
        cfg, data = fixture()
        for d in data[1:]:
            d["observation"] = None
            d["bill"].update(status="depth", diagnostic="Tactic `simp` failed with a nested error:\n"
                             "maximum recursion depth has been reached")
        file = b.audit(cfg, data)
        self.assertEqual(report.records(file["rows"]), [])
        self.assertEqual(report.compare([file], "full")["hb"], 20)
        self.assertEqual(report.compare([file], "full")["depth"], ["file:7"])
        for d in data[1:]:
            if d["arm"] == "observe":
                d["bill"]["status"] = "failure"
        with self.assertRaisesRegex(ValueError, "abort parity"):
            b.audit(cfg, data)

    def test_hindsight_against_enumeration(self):
        # A mixed fine group, a signed loss, and two distinct cheap cells.
        labels = [(0, 0), (0, 0), (0, 1), (1, 0), (1, 1)]
        for bits in range(32):
            batch = [dict(cheap=[a], fine=[a, c], rescue=bool(bits & (1 << i)), short=5,
                          full=5 + delta, bill=1)
                     for i, ((a, c), delta) in enumerate(zip(labels, [8, -3, 4, -4, 2], strict=True))]
            best = {}
            for plan in product((0, 1), repeat=2):
                cost = sum(plan[a] for a, _ in labels)
                for go in product((0, 1), repeat=4):
                    stop = [r for r, (a, c) in zip(batch, labels, strict=True)
                            if not go[2*a + plan[a]*c]]
                    if any(r["rescue"] for r in stop):
                        continue
                    gain = sum(r["full"] - r["short"] for r in stop) - cost
                    best[plan] = max(best.get(plan, -cost), gain)
            out = report.hindsight(batch)
            self.assertEqual(out["coarse"], best[0, 0])
            self.assertEqual(out["always"], best[1, 1])
            self.assertEqual(out["free"], best[1, 1] + len(batch))
            self.assertEqual(out["selective"], max(best.values()))

    def test_audit_probabilities(self):
        for n in range(9):
            for losses, size in product(range(n+1), repeat=2):
                draws = list(combinations(range(n), size))
                count = sum(all(i >= losses for i in draw) for draw in draws)
                self.assertEqual(Fraction(report.chance(n, losses, size)), Fraction(count, len(draws)))
                if losses == 1:
                    self.assertEqual(Fraction(count, len(draws)), Fraction(n-size, n))


if os.getenv("RESIDUAL_RESULTS"):
    class ReplayTests(unittest.TestCase):
        def test_recompute(self):
            files, model = experiment.verify(Path(os.environ["RESIDUAL_RESULTS"]))
            self.assertEqual(len(files), 63)
            self.assertEqual(len(report.flatten(files)), 794)
            self.assertEqual(model, b.json.loads((b.ROOT / "examples/residual_policy.json").read_text()))
