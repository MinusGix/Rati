"""Exhaustive small histories, sparse support and replay integrity."""
from copy import deepcopy
import json
import os
from pathlib import Path
import random
import unittest

if __package__:
    from . import option_experiment as e, purchase_diagnostics as bills
else:
    import option_experiment as e
    import purchase_diagnostics as bills

ap, op = e.ap, e.op
RESULTS = os.environ.get("PURCHASE_RESULTS")


def example(i, signals, gains, fee):
    return ap.Block(str(i), str(i), "train", fee, tuple(gains), ((0,)*len(signals), tuple(signals)))


def build(data):
    pool = ap.panel(data, 1)
    model = dict(scope=1, repeated=[i for i in range(4) if pool["gross"][i] > pool["per_use"][i]],
                 sunk=[i for i in range(4) if pool["gross"][i] > 0],
                 shared=ap.optimal(pool)["active"])
    return op.fit(data, model)


def exhaustive(data):
    """Every deterministic history plan on realized paths.

    At an observable history all paths have the same previous choices, so
    a bit per distinct observable history suffices for initial non-ownership.
    """
    histories = sorted({r.signals[1][:j+1] for r in data for j in range(len(r.gains))})

    def score(mask):
        selected = {v for i, v in enumerate(histories) if mask >> i & 1}
        result = 0
        for r in data:
            positions = [i for i in range(len(r.gains)) if r.signals[1][:i+1] in selected]
            result += sum(r.gains[i] for i in positions) - (r.setup if positions else 0)
        return result

    return max(score(mask) for mask in range(1 << len(histories)))


class OptionTests(unittest.TestCase):
    def test_backward_pass_against_exhaustive_plans(self):
        rng = random.Random(661572)
        for _ in range(100):
            data = []
            for i in range(3):
                n = rng.choice([1, 2, 3])
                data.append(example(i, [rng.randrange(2) for _ in range(n)],
                                    [rng.randrange(-3, 7) for _ in range(n)], rng.randrange(9)))
            self.assertEqual(exhaustive(data), build(data)["optimum"])

    def test_continuation_credit_requires_continuation(self):
        paid = example(0, [2, 3], [3, 3], 5)
        x = build([paid])
        self.assertEqual(x["optimum"], 1)
        self.assertEqual(x["replay"]["myopic"]["value"], 0)
        self.assertEqual(x["ledger"][2]["credit"], 3)
        ended = example(1, [2], [4], 5)
        y = build([paid, ended])
        self.assertEqual(y["ledger"][2]["credit"], 3)
        self.assertEqual(y["optimum"], 0)
        self.assertFalse(y["model"]["nodes"][2]["acquireNow"])  # Tie
        with self.assertRaises(ValueError):
            op.fit([ap.Block("t", "t", "test", 5, (1,), ((0,), (2,)))], y["model"]["pooled"])

    def test_unknown_stays_unknown_and_keeps_ownership(self):
        data = [example(0, [1, 2], [8, 1], 7)]
        m = build(data)["model"]
        self.assertEqual(list(op.path(m, "option", [1, 0, 2])),
                         [(2, False, 2), (1, True, 0), (1, True, 2)])
        self.assertEqual(list(op.path(m, "option", [0, 2])), [(1, False, 0), (1, False, 0)])
        other = deepcopy(m)
        other["nodes"][1]["next"][2] = 3
        with self.assertRaises(ValueError):
            op.validate(other)
        other = deepcopy(m)
        other["nodes"][0]["next"][0] = 2
        with self.assertRaises(ValueError):
            op.validate(other)
        other = deepcopy(m)
        other["nodes"][2]["reuse"] = False
        with self.assertRaises(ValueError):
            op.validate(other)

    def test_central_rotation_retains_its_own_setup_and_retry(self):
        def step(cmd, setup=0, retry=0):
            return dict(primary=dict(work=cmd), setup=setup, fee=1, work=cmd+setup+retry+1,
                        retry=dict(work=retry) if retry else None)
        a = bills.central([[step(6)], [step(1, 3, 1)], [step(9)], [step(1)]])
        self.assertEqual((a["work"], a["commands"], a["setup"], a["rounding"]), (6, [4], 1.5, -0.5))
        c = bills.central([[step(7)]])
        annotate = lambda x: {"k": dict(x, accepted=[], used=[])}
        pair = bills.contrast(annotate(a), annotate(c))
        self.assertEqual((pair["net"], pair["equal_miss_work"]), (2, -1))
        with self.assertRaises(ValueError):
            bills.contrast(annotate(dict(a, work=3)), annotate(c))

    def test_shadow_inventory_is_simulated(self):
        m = build([example(0, [1, 1], [4, 4], 6)])["model"]
        goals = [dict(header=t) for t in [" : foo = bar", " : True", " : False"]]
        rows = [dict(label=1, action=1, cursor=2+j, ownedBefore=bool(j), setup=0, fee=1, work=4,
                     paid=False, primary=dict(status="failure", work=3, used=False, message="miss"))
                for j in range(2)]
        flags, _ = e.account(m, "shadow", goals, rows)
        self.assertEqual(flags["active"], [1, 2])
        self.assertIsNone(flags["purchase"])
        for edit in (dict(ownedBefore=False), dict(cursor=1), dict(fee=0), dict(paid=True)):
            with self.assertRaises(ValueError):
                e.account(m, "shadow", goals, [rows[0], dict(rows[1], **edit)])


@unittest.skipUnless(RESULTS, "Set PURCHASE_RESULTS to a completed three-policy experiment")
class HistoryReceipts(unittest.TestCase):
    def test_frozen_deployment(self):
        root = Path(RESULTS)
        model = e.lock(root)
        cases = e.ex.phase_cases("test")
        base = e.p.load(root / "test", cases, e.ex.lock(root)[2])
        rows = e.runner.load(root / "option/test", cases, model, base)
        self.assertEqual(len(rows), 57)
        self.assertEqual(sum(len(r["lines"]) for r in rows), 436)
        trial = root / "option/test" / cases[0]["family"].replace("/", ".") / "trials.jsonl"
        data = list(map(json.loads, trial.read_text().splitlines()))
        data[0]["cursor"] = -1
        with self.assertRaises(ValueError):
            e.decode(cases[0], model, data)


if __name__ == "__main__":
    unittest.main()
