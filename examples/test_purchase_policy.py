"""Small exhaustive oracles and adversarial replay tests for the acquisition study."""
from copy import deepcopy
from fractions import Fraction
import itertools
import json
import os
from pathlib import Path
import random
import unittest

if __package__:
    from . import activation_experiment as trigger, activation_overlap as costs, activation_prices as prices
    from . import bound_purchase as bound, purchase_report as report
else:
    import activation_experiment as trigger
    import activation_overlap as costs
    import activation_prices as prices
    import bound_purchase as bound
    import purchase_report as report

ap, p, ex = trigger.ap, trigger.p, trigger.ex
policy = ex.policy
PURCHASE = os.environ.get("PURCHASE_RESULTS")
BOUNDS = os.environ.get("BOUND_RESULTS")


def point(name, x, gain, group=None):
    return policy.Point(name, group or name, tuple(x) + (0,)*(46-len(x)), tuple(gain))


def brute(data, depth, minimum):
    """Consider both subtrees of every legal split without the optimizer's bitset compression."""
    ans = max(sum(column) for column in zip(*(p.gain for p in data), strict=True))
    if not depth:
        return ans
    for j in range(3):
        for t in {p.x[j] for p in data}:
            left = [p for p in data if p.x[j] <= t]
            right = [p for p in data if p.x[j] > t]
            if all(len({p.group for p in part}) >= minimum for part in (left, right)):
                ans = max(ans, brute(left, depth-1, minimum) + brute(right, depth-1, minimum))
    return ans


class ValueTests(unittest.TestCase):
    def test_all_thresholds(self):
        rng = random.Random(425)
        for k in (1, 2, 3):
            for _ in range(12):
                rows = [point(str(i), [rng.randrange(3) for _ in range(3)],
                              [rng.randint(-8, 7) for _ in range(4)], str(i//2)) for i in range(10)]
                model = policy.Trainer(rows).fit(range(4), scope=1, depth=2, min_groups=k)
                self.assertEqual(policy.reward(model, rows), brute(rows, 2, k))

    def test_support_is_by_group(self):
        data = [point(str(i), [i % 2], (i % 2, 1-i % 2), str(i % 2)) for i in range(40)]
        model = policy.Trainer(data).fit((0, 1), scope=1, depth=2, min_groups=2)
        self.assertEqual(model, policy.encode(0))
        with self.assertRaises(ValueError):
            policy.select(policy.Trainer(data), data, (0, 1))

    def test_scope_and_integrity(self):
        self.assertEqual(len(policy.FEATURES), len(policy.observe("", "")))
        for m in [dict(scope=0, nodes=[[0, 0, 1, 2], [0, 0, 1, 1], [0, 0, 2, 2]]),
                  dict(scope=1, nodes=[[22, 0, 1, 2], [0, 0, 1, 1], [0, 0, 2, 2]]),
                  dict(scope=2, nodes=[[0, 0, 1, 1], [0, 0, 2, 2]]),
                  dict(scope=2, nodes=[[0, 0, 0, 1], [0, 0, 1, 1]]),
                  policy.encode(3)]:
            with self.assertRaises(ValueError):
                policy.validate(m, (1, 2))
        a = policy.observe(" : Foo Foo + bar = β", " : Foo = XY", count=7, index=9)
        self.assertEqual([a[21], *a[43:]], [7, 9, 1, 2])

    def test_test_labels_rejected(self):
        with self.assertRaises(ValueError):
            policy.fit([dict(split="test")], p.FIXED, p.LIVE, p.MENUS)
        with self.assertRaises(ValueError):
            ap.extract(None, dict(split="test"))

    def test_group_assignment(self):
        data = ex.cases()
        groups = {}
        for r in data:
            self.assertEqual(groups.setdefault(r["group"], r["split"]), r["split"])
            if r["prior"]:
                self.assertEqual(r["split"], "train")
        for name, counts in zip(("train", "val", "test"),
                                ((103, 44, 770), (17, 11, 120), (57, 22, 436)), strict=True):
            selected = [r for r in data if r["split"] == name]
            self.assertEqual((len(selected), len({r["group"] for r in selected}),
                              sum(len(r["plan"]["goals"])-1 for r in selected)), counts)

    def test_sign_shift_and_ties(self):
        for h, k, c in itertools.product(range(-3, 4), range(-3, 4), (-100, 0, 100)):
            data = [point("train", [], (0, h))]
            model = policy.Trainer(data).fit((0, 1), 0, 0, 1)
            fit = dict(model=model, cells=policy.cells(model, data), menu=[0, 1])
            out = policy.transfer(fit, [point("test", [], (c, k+c))])
            self.assertEqual(Fraction(out["bound"]), abs(k-h))
            self.assertEqual(out["regret"], abs(k) if (h > 0) != (k > 0) else 0)
            self.assertEqual(policy.choose(model, [])[0], int(h > 0))

    def test_forecast_baseline_is_training_mean(self):
        data = [point("a", [0], (0, 4)), point("b", [1], (0, -2))]
        m = policy.Trainer(data).fit((0, 1), 1, 1, 1)
        f = dict(menu=[0, 1], model=m, cells=policy.cells(m, data))
        q = [point("c", [0], (0, 2)), point("d", [1], (0, -1))]
        x = report.forecast(q, ("pass", "buy"), lambda _: f)["buy"]
        self.assertEqual((x["gain"], x["prediction"], x["constant"]), ("1/2", "1", "1"))
        self.assertEqual((x["squared"], x["constant_squared"]), ("5/2", "5/2"))
        self.assertEqual((x["right_sign"], x["constant_right_sign"]), (2, 1))
        with self.assertRaises(ValueError):
            report.forecast(data, ("pass", "buy"), lambda _: f)

    def test_repricing_obeys_raw_unit(self):
        arm = dict(accepted=[1, 2], work=2000001)
        self.assertEqual(policy.utility(arm), -1)
        self.assertEqual(policy.utility(arm, 0), -2000001)


class ActivationTests(unittest.TestCase):
    def test_exhaustive_min_cut(self):
        rng = random.Random(712)
        for width in range(1, 8):
            for _ in range(18):
                costs = [rng.randrange(7) for _ in range(11)]
                t = dict(gross=[rng.randrange(-11, 16) for _ in range(width)], cost=costs,
                         seen=[[i for i in range(width) if rng.randrange(3) == 0] for _ in costs])
                result = ap.optimal(t)
                sets = [{i for i in range(width) if mask >> i & 1} for mask in range(1 << width)]
                answer = max(ap.value(t, s) for s in sets)
                ties = [s for s in sets if ap.value(t, s) == answer]
                self.assertEqual(result["reward"], answer)
                self.assertEqual(result["active"], sorted(set.intersection(*ties)))

    def test_same_frequency_different_activation(self):
        t = dict(gross=[2, 2], seen=[[0, 1], []], cost=[3, 3])
        self.assertEqual(ap.optimal(t)["reward"], 1)
        self.assertEqual(ap.optimal(t)["active"], [0, 1])
        self.assertEqual(ap.optimal(dict(t, seen=[[0], [1]]))["active"], [])
        for shares in ([[0, 0], [1, 1]], [[2, 2], [0, 0]], [[0, 0], [0, 0]], [[-1, 1], [0, 0]]):
            with self.assertRaises(ValueError):
                ap.certify(t, [0, 1], shares)

    def test_recover_prices_and_known_gross(self):
        rng = random.Random(3319)
        for n in range(1, 8):
            p = [rng.randrange(-6, 8) for i in range(n)]
            t = dict(gross=p, cost=[rng.randrange(9) for j in range(9)],
                     seen=[[i for i in range(n) if rng.randrange(3)] for j in range(9)])
            expected = [ap.value(t, [s for s in range(n) if i >> s & 1]) for i in range(1 << n)]
            self.assertEqual(prices.vector(t), expected)
            self.assertEqual(prices.audit(expected, p)["total"], 0)
            shifted = [v+7 for v in expected]
            self.assertEqual(prices.recover(expected), prices.recover(shifted))
            self.assertEqual(prices.price_study(dict(train=t))["full"]["predicted"], max(expected))
        cliff = prices.audit([0]*7+[1], [1, 1, 1])
        self.assertEqual(cliff["excess"], 1)
        t = dict(gross=[7]*3, cost=[6]*4, seen=[[0], [1], [2], [0, 1, 2]])
        checks = prices.price_study(dict(train=t))
        self.assertEqual(checks["full"]["active"], [])
        t = dict(gross=[7]*3, cost=[6], seen=[[0, 1, 2]])
        checks = prices.price_study(dict(train=t))
        self.assertEqual(checks["pair"]["checks"]["violating"], 3)
        self.assertEqual(checks["capped"]["checks"]["violating"], 0)

    def test_interval_endpoints_and_interior(self):
        # Unit fees allow enumeration of every possible count of unserved blocks.
        for n in range(1, 7):
            for covered in range(n+1):
                for total in range(n+1):
                    values = set()
                    for ids in itertools.combinations(range(n), total):
                        seen = [[7 if j < covered else 14]+([6] if j in ids else [])
                                for j in range(n)]
                        p = [0]*16
                        p[6] = 3
                        r = costs.describe(dict(gross=p, cost=[1]*n, seen=seen))
                        values.add(r["actual"])
                    self.assertEqual(sorted(values), list(range(r["low"], r["high"]+1)))

    def test_change_only_one_pair(self):
        table = dict(gross=[0]*16, cost=[5, 4, 3, 2],
                     seen=[[6, 7, 14], [6, 14, 15], [6, 14], [6, 7, 14, 15]])
        table["gross"][6] = 4
        before = costs.describe(table)
        after = costs.switch(table, 2)["changed"]
        self.assertEqual((before["actual"], after["actual"]), (1, -1))
        with self.assertRaises(ValueError):
            costs.switch(table, 4)

    def test_repeated_use_counts(self):
        r = ap.Block("a", "g", "train", 5, (3, 3, 2), ((0, 0, 0),))
        t = ap.panel([r], 0)
        self.assertEqual(t, dict(gross=[8], seen=[[0]], cost=[5], per_use=[15]))
        self.assertEqual(ap.optimal(t)["reward"], 3)
        with self.assertRaises(ValueError):
            ap.validate(dict(scope=1, shared=[0], repeated=[1], sunk=[0, 1]))

    def test_robust_radius_against_every_competitor(self):
        """Independent exact ratios on all subsets, including ties and radius one."""
        rng = random.Random(33241)
        for _ in range(50):
            data = []
            for i in range(5):
                signals = tuple(rng.randrange(4) for _ in range(4))
                gains = tuple(rng.randrange(-4, 6) for _ in range(4))
                data.append(ap.Block(str(i), str(i), "train", rng.randrange(4), gains,
                                     ((0,)*4, signals)))
            table = ap.panel(data, 1)
            active = ap.optimal(table)["active"]
            stats, proof = trigger.sensitivity.radius(data, 1, active)
            threshold = Fraction(1)
            for mask in range(16):
                alt = [i for i in range(4) if (mask >> i) & 1]
                margin = ap.value(table, active)-ap.value(table, alt)
                for row in data:
                    atom = ap.panel([row], 1)
                    more = ap.value(atom, alt)-ap.value(atom, active)
                    if more > 0:
                        threshold = min(threshold, Fraction(margin, margin+len(data)*more))
            self.assertEqual(threshold, Fraction(stats["radius"]))
            self.assertEqual(threshold, Fraction(proof["num"], proof["den"]))
            self.assertEqual(len(proof["checks"]), len(data))
            for i, check in enumerate(proof["checks"]):
                t = trigger.sensitivity.endpoint(data, 1, i, threshold)
                self.assertEqual(ap.certify(t, active, check["allocation"]), check["reward"])

    def test_local_equivalents_precede_imported_lemmas(self):
        info = bound.panel.metadata()["set"]
        self.assertEqual(bound.earlier(info), ["Set.union_subset_iff", "le_inf_iff"])
        info["existing"].reverse()
        self.assertEqual(bound.earlier(info)[0], "Set.union_subset_iff")

    def test_literals_and_binders(self):
        offer = " {α : Type} [Foo α] (x : α) : bar x + 1 = 0"
        self.assertEqual(ap.lhs(offer).strip(), "bar x + 1")
        self.assertEqual(ap.signal(1, offer, " : foo x = x", 1), 1)
        self.assertEqual(ap.signal(1, offer, " : foo x = bar y", 1), 2)
        self.assertEqual(ap.signal(1, offer, " : 1 = bar y + x", 1), 3)
        self.assertEqual(ap.signal(3, " : x ↔ y", " : p ↔ q", 1), 4+16+32)
        self.assertEqual(ap.signal(0, "", "", 1), 0)


class LedgerTests(unittest.TestCase):
    def test_gate_has_only_its_own_first_miss(self):
        goals = [dict(header=s) for s in (" : x = x", " : True", " : False", " : True")]
        choose = [policy.encode(0), policy.encode(1), policy.encode(3)]
        miss = dict(status="failure", message="unsolved goals", work=3, used=False)
        ok = dict(status="accepted", message="", work=4, used=False)
        x = policy.observe(goals[0]["header"], goals[2]["header"], index=2)
        common = dict(primary=ok, retry=None, fee=0, leaf=None, setup=0, paid=False, action=1,
                      observation=None, work=4)
        rows = [common, dict(common, primary=miss, retry=dict(ok, used=True), fee=2, leaf=0,
                             setup=5, paid=True, action=3, observation=x, work=14),
                dict(common, action=3, paid=True)]
        status, bill = p.account(rows, 6, goals, choose)
        self.assertEqual((status["purchase"], status["used"], bill["work"]), (2, [2], 22))
        for j, change in [(0, dict(fee=1)), (1, dict(work=13)), (1, dict(observation=x[:-1])),
                          (1, dict(setup=0)), (1, dict(retry=None)), (2, dict(setup=5, work=9)),
                          (2, dict(primary=dict(ok, used=True)))]:
            altered = deepcopy(rows)
            altered[j].update(change)
            with self.assertRaises(ValueError):
                p.account(altered, 6, goals, choose)

    def test_activation_skips_after_purchase(self):
        model = dict(scope=1, shared=[3], repeated=[], sunk=[2, 3])
        goals = [dict(header=s) for s in (" : foo x = x", " : foo y = y", " : bar z = z")]
        ok = dict(status="accepted", used=True, work=3, message="")
        rows = [dict(action=2, label=3, paid=True, setup=4, work=8, fee=1, primary=ok),
                dict(action=0, label=1, paid=True, setup=0, work=4, fee=1, primary=dict(ok, used=False))]
        status, charges = trigger.account(model, "shared", goals, rows)
        self.assertEqual(status["active"], [1])
        self.assertEqual(charges["setup"], 4)
        with self.assertRaises(ValueError):
            trigger.account(model, "shared", goals, [rows[0], dict(rows[1], primary=ok)])

    def test_equal_totals_can_hide_lost_proofs(self):
        make = lambda i: dict(work=100, trials=[98, 101], accepted=[i])
        row = dict(family="One", lines=[8, 10], arms=dict(buy=make(1), direct=make(2)))
        pair = report.paired([row], "buy", "direct")
        self.assertEqual((pair["net"], pair["added"], pair["lost"]), (0, [("One", 8)], [("One", 10)]))
        self.assertEqual((pair["worst"], pair["best"]), (-3, 3))

    def test_cross_run_baselines_never_mix_rotations(self):
        make = lambda work: dict(accepted=[1], work=work)
        def row(**arms):
            return dict(family="a", group="g", lines=[1], arms={k: make(v) for k, v in arms.items()})
        first = row(direct=55, buy=85, **{"pass": 85}, rescue=95)
        second = row(direct=80, buy=90, shared=60)
        self.assertTrue(report.frontier([second], "shared", trigger.FIXED)["possible"])
        paired = report.paired_controls([second], [first], ["shared"])
        f = report.frontier(paired, "shared", p.FIXED)
        self.assertFalse(f["possible"])
        self.assertEqual(f["blocked"], ["direct"])
        first["lines"] = [2]
        with self.assertRaises(ValueError):
            report.paired_controls([second], [first], ["shared"])

    def test_open_price_interval(self):
        plan = lambda n, c: dict(work=c, accepted=list(range(n)))
        row = dict(arms=dict(direct=plan(1, 1), pass_=plan(3, 1200001), paid=plan(2, 300001)))
        span = report.frontier([row], "paid", ("direct", "pass_"))
        self.assertEqual((span["possible"], span["above"], span["below"]), (True, "300", "900"))
        row["arms"]["pass_"]["work"] = 600001
        self.assertFalse(report.frontier([row], "paid", ("direct", "pass_"))["possible"])
        row["arms"]["direct"] = plan(2, 200001)
        self.assertEqual(report.frontier([row], "paid", ("direct",))["blocked"], ["direct"])

    def test_excluding_a_requested_group(self):
        def row(i):
            arms = {k: dict(accepted=[], work=10+s) for s, k in enumerate(bound.PLANS)}
            return dict(family=str(i), group=str(i//2), first=[i]+[0]*45, arms=arms)
        rows = [row(i) for i in range(14)]
        a = bound.fold(rows, "0")
        rows[0]["arms"]["complete"]["accepted"] = list(range(100))
        self.assertEqual(bound.fold(rows, "0"), a)
        self.assertNotEqual(bound.fold(rows, "1"), a)

    def test_shared_substitution_is_training_based(self):
        fit = dict(cells={"1": dict(sums=[1, 0, 12, -2])})
        make = lambda work: dict(work=work, accepted=[])
        arms = {k: make(w) for k, w in zip(p.FIXED, (80, 50, 40, 60), strict=True)}
        arms["portfolio"] = dict(make(43), action=2, leaf=1)
        row = dict(family="x", group="g", arms=arms)
        d = report.decomposition([row], p.FIXED, "portfolio", range(4), (0, 1), lambda _: fit)
        self.assertEqual((d["selection"], d["purchase"], d["premium"], d["margin"]),
                         (-40, 40, 3, -3))


@unittest.skipUnless(PURCHASE, "Set PURCHASE_RESULTS to a completed joint run")
class PurchaseReceiptTests(unittest.TestCase):
    def test_ledger_edits(self):
        root = Path(PURCHASE)
        case = ex.phase_cases("test")[0]
        folder = case["family"].replace("/", ".")
        for base, decode in ((root, lambda m, rs: p.decode(case["plan"], rs, m)),
                             (root / "activation", lambda m, rs: trigger.decode(case, m, rs))):
            model = json.loads((base / "policy.json").read_text())
            path = base / "test" / folder / "trials.jsonl"
            rows = [json.loads(line) for line in path.read_text().splitlines()]
            decode(model, rows)
            for i, change in [(0, dict(position=1)), (0, dict(work=0)), (0, dict(paid=not rows[0]["paid"])),
                              (-1, dict(verified=0))]:
                bad = deepcopy(rows)
                bad[i].update(change)
                with self.assertRaises(ValueError):
                    decode(model, bad)

    def test_all_causal_histories_and_certificates(self):
        root = Path(PURCHASE)
        _, _, models = ex.lock(root)
        cases = ex.phase_cases("test")
        ref = p.load(root / "test", cases, models)
        fit = json.loads((root / "activation/fit.json").read_text())
        for candidate in fit["candidates"]:
            table, cert = candidate["table"], candidate["certificate"]
            self.assertEqual(ap.certify(table, cert["active"], cert["allocation"]), cert["reward"])
        rows = trigger.load(root, trigger.lock(root), ref)
        self.assertEqual(sum(len(r["lines"]) for r in rows), 436)


@unittest.skipUnless(BOUNDS, "Set BOUND_RESULTS to a completed bounds run")
class BoundReceiptTests(unittest.TestCase):
    def test_failed_acquisition_and_retrieval(self):
        root = Path(BOUNDS)
        info = bound.panel.metadata()["monoid"]
        items = dict(bound.panel.streams())["monoid"]
        path = root / "dev/monoid/trials.jsonl"
        rows = [json.loads(s) for s in path.read_text().splitlines()]
        result = bound.decode(info, items, rows)
        self.assertEqual(result["arms"]["all"]["bought"], [])
        self.assertGreater(result["arms"]["all"]["failed"], 0)
        for i, change in [(1, dict(bills=[0, 0])), (1, dict(helpers=["ratiMined0"])),
                          (6, dict(found=[None, None])), (6, dict(lookup=0))]:
            bad = deepcopy(rows)
            bad[i].update(change)
            with self.assertRaises(ValueError):
                bound.decode(info, items, bad)

    def test_replay_all_held_out_folds(self):
        root = Path(BOUNDS)
        rows, _, models = bound.lock(root)
        test = bound.load(root / "test", models)
        self.assertEqual(list(bound.signatures(rows)), list(bound.signatures(test, True)))
        self.assertEqual(sum(len(r["lines"]) for r in test), 172)


if __name__ == "__main__":
    unittest.main()
