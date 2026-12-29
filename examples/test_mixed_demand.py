"""Test counterfactual pairing, observed information and price checks."""
from fractions import Fraction
import json
import os
from pathlib import Path
import unittest

if __package__:
    from . import mixed_demand as m, support_triggers as support
    from . import continuation_benchmark as c
else:
    import mixed_demand as m
    import support_triggers as support
    import continuation_benchmark as c


class DemandTests(unittest.TestCase):
    def test_only_two_requests_move(self):
        streams = dict(m.streams())
        self.assertEqual(len(streams), 10)
        for name in ("join19", "join10", "join1", "finset"):
            first, second = streams[name+"-join"], streams[name+"-meet"]
            self.assertEqual(sorted(first), sorted(second))
            self.assertEqual(len(set(first)), len(first))
            self.assertEqual([i for i, (g, h) in enumerate(zip(first, second, strict=True)) if g != h],
                             [0, 6 if name == "finset" else 1])
            for data in (first, second):
                files, _ = m.files(name, data)
                for request in files["requests.jsonl"].splitlines():
                    self.assertEqual(set(json.loads(request)), {"header", "predicate"})
                self.assertNotIn("theorem sup_le_iff", files["prefix.lean"])
                self.assertNotIn("theorem union_subset_iff", files["prefix.lean"])

    def test_same_signal_different_prices(self):
        # Correct single purchase saves two over the pair. Being wrong
        # loses six. The live policy pays one more in either state.
        costs = {}
        for key in m.SKEW:
            join = key.startswith("join19")
            good = join == key.endswith("join")
            costs[key] = dict(pair=10, join=8 if join else 16, meet=16 if join else 8,
                              first=9 if good else 17, **{"pass": 20, "all": 14})
        result = m.thresholds(costs)
        self.assertEqual(Fraction(result["free"]), Fraction(3, 4))
        self.assertEqual(Fraction(result["live"]), Fraction(7, 8))
        for row in costs.values():
            row["pass"] = 1
        with self.assertRaisesRegex(ValueError, "different fixed plan"):
            m.thresholds(costs)

    def test_separate_synthetic_panels(self):
        core = {cfg["family"] for cfg in c.configs()}
        wrappers = list(c.configs(wrappers=True))
        screen = list(c.configs(wide=True))
        self.assertEqual(sum(len(x["goals"]) for x in wrappers if x["split"] == "wrappers"), 206)
        self.assertEqual(sum(len(x["goals"]) for x in screen), 1031)
        files = [x["family"] for x in wrappers+screen]
        self.assertEqual(len(files), len(set(files)))
        self.assertFalse(core.intersection(files))
        pair = c.residual_wrappers.synthetic()
        x, y = [c.b.statement_features(g["header"], False) for g in pair["goals"]]
        self.assertEqual(x, y)

    def test_trigger_controls_count_real_statements_once(self):
        panels = dict(support.panels())
        self.assertEqual(len(panels[support.FAMILY]["goals"]), 22)
        self.assertEqual(sum(len(p["variants"]) for p in panels.values()), 3)
        other = dict(support.transfer_panels())
        self.assertEqual([p["goals"][0]["target"] for p in other.values()], ["support_eq_empty"]*3)
        for plan in (*panels.values(), *other.values()):
            arms = [a["label"] for a in plan["actions"]]
            self.assertEqual(len(arms), len(set(arms)))
            self.assertEqual(tuple(arms[:4]), c.ROUTES)
            with self.assertRaisesRegex(ValueError, "Incomplete"):
                support.decode(plan, [])

    def test_fixed_snapshots_for_zero_facts(self):
        basis = dict(support.basis_panels())
        references = dict([next(support.panels()), *support.transfer_panels()])
        self.assertEqual(basis.keys(), references.keys())
        for name, plan in basis.items():
            source = references[name]
            self.assertEqual(plan["sha256"], source["sha256"])
            self.assertEqual(plan["goals"], [dict(g, offset=0) for g in source["goals"]
                                             if g["target"] == "support_eq_empty"])
            self.assertFalse(plan["variants"])
            self.assertEqual(len(plan["goals"]), 1)
            self.assertEqual(len({a["label"] for a in plan["actions"]}), 6)
            for arm in plan["actions"]:
                self.assertNotIn("support_eq_empty", arm["script"])
        with self.assertRaisesRegex(ValueError, "single panel"):
            support.select(transfer=True, basis=True)

    def test_namespace_lookup_respects_declaration_order(self):
        panels = dict(support.portable_panels())
        self.assertEqual(len(panels), 7)
        early = set()
        for k, plan in panels.items():
            actions = {a["label"]: a["script"] for a in plan["actions"]}
            self.assertEqual(actions["unfold"], "simp [support]")
            for script in actions.values():
                self.assertNotIn("support_eq_empty", script)
                self.assertNotIn("have hz", script)
            if k in dict(support.LATE):
                self.assertNotIn("mem_support_iff", actions["secondary"])
            else:
                self.assertIn("mem_support_iff", actions["secondary"])
                early.add(actions["secondary"])
        self.assertEqual(len(early), 1)


if os.getenv("MIXED_RESULTS"):
    class StreamReceiptTests(unittest.TestCase):
        def test_inspect_before_and_after(self):
            traces = m.verify(Path(os.environ["MIXED_RESULTS"]))
            for label, row in traces.items():
                for arm in row["arms"].values():
                    self.assertEqual(row["targets"], arm["accepted"])
                first, each, after = [row["arms"][k] for k in ("first", "each", "after")]
                self.assertEqual(first["inspect"], row["targets"][:1])
                self.assertEqual(after["inspect"], [])
                self.assertEqual(each["purchases"], after["purchases"])
                if label.startswith("join") or label == "meet20":
                    self.assertEqual(each["inspect"], row["targets"])
            self.assertLess(Fraction(m.reliability(traces)["free"]),
                            Fraction(m.reliability(traces)["live"]))

        def test_reject_premature_use_and_unpaid_inspection(self):
            key = "join19-meet"
            goals = dict(m.streams())[key]
            rows = [json.loads(s) for s in (Path(os.environ["MIXED_RESULTS"]) / key /
                                            "trials.jsonl").read_text().splitlines()]
            i = next(i for i, r in enumerate(rows) if r.get("arm") == "after" and r.get("line") == 1)
            self.assertEqual(rows[i-1]["used"], [])
            rows[i-1]["used"] = rows[i]["helpers"]
            with self.assertRaisesRegex(ValueError, "Impossible dependency"):
                m.decode(goals, rows)
            rows[i-1]["used"] = []
            next(r for r in rows if r.get("inspect"))["pre"] = 0
            with self.assertRaisesRegex(ValueError, "Wrong controller"):
                m.decode(goals, rows)

if os.getenv("TRIGGER_RESULTS"):
    class TriggerReceiptTests(unittest.TestCase):
        def test_one_equivalence_two_directions(self):
            cases = support.verify(Path(os.environ["TRIGGER_RESULTS"]))[support.FAMILY]["cases"]
            self.assertFalse(cases["171"]["rewritten"]["ok"])
            self.assertTrue(cases["171"]["rewrite_first"]["ok"])
            for key in ("171", "nonzero"):
                self.assertTrue(cases[key]["right"]["ok"])
                self.assertFalse(cases[key]["left"]["ok"])
            self.assertFalse(any(cases["nonzero"][a]["ok"] for a in c.ROUTES))


if os.getenv("BASIS_RESULTS"):
    class BasisReceiptTests(unittest.TestCase):
        def test_joint_rewrite(self):
            receipt = support.verify(Path(os.environ["BASIS_RESULTS"]), basis=True)
            accepted = {a: {k for k, d in receipt.items() if d["real"][a]["accepted"]}
                        for a in receipt[support.FAMILY]["real"]}
            self.assertFalse(accepted["neither"] | accepted["zero"])
            self.assertEqual(accepted["support"], {support.FAMILY})
            self.assertEqual(accepted["zero_right"], set(receipt) - {
                "Algebra/FreeAbelianGroup/Finsupp"})
            self.assertEqual(accepted["both"], set(receipt))
            self.assertEqual(accepted["direct"], set(receipt))


if os.getenv("PORTABLE_RESULTS"):
    class PortableReceiptTests(unittest.TestCase):
        def test_common_commands_and_unfold_control(self):
            panel = support.verify(Path(os.environ["PORTABLE_RESULTS"]), portable=True)
            solved = {a: {k for k, d in panel.items() if d["real"][a]["accepted"]}
                      for a in panel[support.FAMILY]["real"]}
            self.assertFalse(solved["original"] | solved["rewritten"])
            self.assertEqual(solved["unfold"], set(dict(support.LATE)) | {
                "Algebra/MvPolynomial/Basic"})
            self.assertEqual(solved["secondary"], set(panel) - {
                "Algebra/FreeAbelianGroup/Finsupp"})
            for a in ("secondary_first", "unfold_first"):
                self.assertEqual(solved[a], solved["unfold"] | solved["secondary"])
