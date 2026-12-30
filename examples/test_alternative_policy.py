"""Independent small-instance checks for competing reusable resources."""
from itertools import product
import json
import os
from pathlib import Path
from random import Random
import unittest

if __package__:
    from . import alternative_experiment as trial, alternative_report as report
else:
    import alternative_experiment as trial
    import alternative_report as report

ap = trial.ap


class AlternativeTests(unittest.TestCase):
    def test_optimum_and_preferences(self):
        rng = Random(47)
        for _ in range(160):
            n, width = rng.randrange(1, 6), rng.randrange(1, 6)
            masks = [sorted(rng.sample(range(width), rng.randrange(1, width+1))) for _ in range(n)]
            t = dict(seen=masks)
            for k in ("buy", "expand"):
                t[k] = [rng.randrange(-3, 8) for _ in range(width)]
                t[k+"_cost"] = [rng.randrange(6) for _ in range(n)]

            def priority(actions):
                value = sum(t[ap.FIXED[a]][s] for s, a in enumerate(actions) if a)
                for i, mask in enumerate(masks):
                    for a in {actions[s] for s in mask} - {0}:
                        value -= t[ap.FIXED[a]+"_cost"][i]
                return -value, sum(a != 0 for a in actions), actions

            for model, menu in zip(ap.TRAINED, [(0, 1, 2), (0, 1), (0, 2)], strict=True):
                result = ap.optimum(t, model)
                best = min(map(priority, product(menu, repeat=width)))
                self.assertEqual(result["actions"], list(best[2]))
                self.assertEqual(result["value"], -best[0])

    def test_shared_fees_do_not_justify_choosing_twice(self):
        t = dict(seen=[[0, 1]], expand=[5, 3], buy=[6, 0], expand_cost=[4], buy_cost=[3])
        f = ap.optimum(t)
        self.assertEqual((f["actions"], f["value"]), ([1, 1], 4))
        with self.assertRaises(ValueError):
            ap.certify(t, [0, 2], f["proof"])
        f["proof"][0][0][0] = 5
        with self.assertRaises(ValueError):
            ap.certify(t, f["actions"], f["proof"])

    def test_hindsight_upper_and_common_outcomes(self):
        rng = Random(16)
        for _ in range(60):
            queries = tuple(ap.Request(i, i, tuple(rng.choices([True, False], k=3)),
                                       tuple(rng.choices(range(4), k=3)), False) for i in range(4))
            f = ap.File("a", None, 2, 3, queries)
            for equal in (False, True):
                def gain(x):
                    gross = sum(q.gain(a) for a, q in zip(x, queries) if not equal or q.extra(a))
                    return gross-2*(1 in x)-3*(2 in x)

                opt = report.opportunity(f, equal)
                base = max(map(gain, product(range(2), repeat=4)))
                best = max(map(gain, product(range(3), repeat=4)))
                self.assertEqual((opt["best"], opt["incremental"]), (best, best-base))

    def test_buy_value_depends_on_allowed_information(self):
        # Lookup serves the first goal if separately targeted. Giving both
        # requests the same label would lose a proof on the second.
        f = ap.File("a", "d", 1, 1, (
            ap.Request(1, 0, (False, True, True), (2, 2, 2), True),
            ap.Request(2, 0, (True, False, True), (2, 2, 2), False)))
        self.assertEqual(report.opportunity(f)["incremental"], 0)
        fit = ap.fit([f])
        self.assertEqual(fit["joint"]["value"]-fit["lookup"]["value"], ap.PRICE-1)

    def test_proof_access_is_separate_from_citation(self):
        # Include a shared line number. Request order disambiguates goals.
        records = [
            dict(family="x", request=j, line=37, panel="test", joint=k,
                 proved_direct=0, proved_buy=1, proved_expand=e, cites_helper=int(j == 2))
            for j, (k, e) in enumerate([("expand", 0), ("buy", 0), ("expand", 1)], 1)]
        arms = {k: dict(accepted=accepted, used=[2] if k == "buy" else [])
                for k, accepted in [("direct", []), ("pass", [1]),
                                    ("buy", [1, 2, 3]), ("rescue", [1, 2])]}
        controls = [dict(family="x", lines=[37]*3, arms=arms)]
        access = report.proof_access(records, controls)
        self.assertEqual(sum(row["requests"] for row in access["test"]), 3)
        self.assertEqual([r["beyond_direct_pass"] for r in records], ["free", "buy", "both"])
        self.assertEqual([r["joint_proved"] for r in records], [0, 1, 1])
        controls[0]["lines"][1] = 38
        with self.assertRaises(ValueError):
            report.proof_access(records, controls)

    def test_an_empty_answer_is_cached(self):
        arm = [[1]*16, [1]*16, [2]*16, [1]*16, [0]*16]
        head = [dict(header=" : a = b")]*3
        j = ap.act.signal(2, head[0]["header"], head[1]["header"], 1)
        r = dict(action=1, label=j, paid=False, checked=True, setup=0, hint=None,
                 lookup=3, fee=1, work=9, primary=dict(status="failure", used=False,
                                                      work=5, message="miss"))
        flags, costs = trial.account(arm, "joint", head, [r, dict(r, lookup=0)])
        self.assertIsNone(flags["hint"])
        self.assertEqual(costs["lookup"], 3)
        for change in (dict(checked=False), dict(hint="x"), dict(lookup=2), dict(work=4),
                       dict(paid=True), dict(action=0), dict(label=None)):
            row = dict(r, lookup=0)
            row.update(change)
            with self.assertRaises(ValueError):
                trial.account(arm, "joint", head, [r, row])

    @unittest.skipUnless(os.environ.get("PURCHASE_RESULTS"), "Set PURCHASE_RESULTS to full run")
    def test_archived_alternatives(self):
        out = Path(os.environ["PURCHASE_RESULTS"]) / "alternative"
        report_data = json.loads((out / "results.json").read_bytes())
        live = report_data["summary"]
        for key, item in live["arms"].items():
            self.assertEqual(sum(item["actions"].values()), live["requests"])
            if key != "rescue":
                self.assertEqual(item["retries"], 0)
        self.assertEqual(live["strict_win"], all(live["joint_vs"][k]["net"] > 0
                                                 for k in (*live["fixed"], "lookup", "purchase")))
        fits = json.loads((out / "ceilings.json").read_bytes())
        for name, fit in zip(("train", "val", *trial.PANELS, "third"), fits, strict=True):
            panel = report_data["panels"][name]
            for kind in ap.TRAINED:
                model = ap.optimum(fit["table"], kind)
                self.assertEqual(model, fit[kind])
                self.assertEqual(model["value"], panel["ceilings"][kind])
            self.assertEqual(sum(panel["outcomes"].values()), panel["requests"])
            self.assertEqual(sum(r["requests"] for r in panel["access"]), panel["requests"])
            if name == "third":
                self.assertEqual(sum(r["requests"]*r["joint_proved"] for r in panel["access"]),
                                 live["arms"]["joint"]["solved"])


if __name__ == "__main__":
    unittest.main()
