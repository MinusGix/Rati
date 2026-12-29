"""Check how the live hint selector is billed and what its input contains."""
import json
import os
from pathlib import Path
import unittest

if __package__:
    from . import bundle_search as bundle, mined_bounds as mined
else:
    import bundle_search as bundle
    import mined_bounds as mined


class BundleTests(unittest.TestCase):
    def test_no_supplied_lemma(self):
        plans = [cfg["plan"] for cfg in [*bundle.configs(), *bundle.configs(True)]]
        self.assertEqual([len(p["goals"]) for p in plans], [1, 2, 2, 21])
        for plan in plans:
            self.assertEqual(plan["suppliedProof"], "")
            self.assertIsNone(plan["unfoldKey"])
            for name in bundle.join_hints.HINTS:
                self.assertNotIn(name, " ".join(plan["predicates"]))
        self.assertEqual(plans[-1]["goals"], bundle.join_hints.plan()["goals"])

    def test_unseen_candidate_in_prefix(self):
        for cfg, path, prefix in mined.inputs():
            g = cfg["plan"]["goals"][0]
            lines = path.read_text().splitlines()
            self.assertEqual(prefix.splitlines()[:-1], lines[:g["start"]-1])
            self.assertEqual(prefix.splitlines()[-1], "theorem ratiMarker : True := by trivial")
            self.assertNotIn(f'theorem {g["target"]} ', prefix)

    def test_setup_once_per_arm(self):
        goals = [dict(offset=i, line=i+1) for i in range(3)]
        plan = dict(repeats=2, goals=goals)
        rows = []
        for r in range(2):
            for g in goals:
                for pos in range(2):
                    buy = bool((r + g["offset"] + pos) % 2)
                    row = dict(repeat=r, position=pos, buy=buy, wall_ns=1)
                    if g["offset"] == 0:
                        row.update(phase="prepare", rules=list(bundle.join_hints.HINTS),
                                   heartbeats=10 if buy else 2)
                    else:
                        row.update(phase="later", line=g["line"], used=buy,
                                   heartbeats=4 if buy else 9)
                    rows.append(row)
        result = bundle.matched(plan, rows)
        self.assertEqual(result["net"], [-3, 2])
        self.assertEqual(result["paid"]["hb"], 18)
        rows[2]["used"] = not rows[2]["used"]
        with self.assertRaisesRegex(ValueError, "dependency"):
            bundle.matched(plan, rows)
        rows[0]["rules"] = []
        with self.assertRaisesRegex(ValueError, "independently"):
            bundle.matched(plan, rows)


if os.getenv("BUNDLE_RESULTS"):
    class MeasuredBundles(unittest.TestCase):
        def test_independent_selections(self):
            out = Path(os.environ["BUNDLE_RESULTS"])
            results = bundle.verify(out)
            self.assertEqual(len(results["targets"]), 5)
            self.assertEqual(len(results["block"]["targets"]), 20)
            cfg = next(bundle.configs())
            _, log = bundle.b.paths(out, cfg)
            rows = [json.loads(s) for s in log.read_text().splitlines()]
            for r in rows:
                if r["arm"] == "retry":
                    r.update(scanned=0, lookup=0, roles=[])
            with self.assertRaisesRegex(ValueError, "Retry"):
                bundle.decode(cfg, rows)

if os.getenv("MINED_RESULTS"):
    class MinedBoundsTests(unittest.TestCase):
        def test_generated_library(self):
            report = mined.verify(Path(os.environ["MINED_RESULTS"]))
            example = report[bundle.join_hints.FAMILY]
            self.assertEqual(example["deferred"], [example["match"]])
            self.assertEqual(len(example["checked"]["types"]), 4)
            for arm in example["arms"].values():
                self.assertEqual(arm["accepted"], list(bundle.join_hints.LINES[1:]))
            for phase in ("all_paid", "focus_paid", "requested"):
                arm = example["arms"][phase]
                self.assertEqual(set(map(tuple, arm["dependencies"].values())), {(example["match"],)})
                base = "all" if phase == "all_paid" else "focus"
                self.assertEqual(arm["net"][-1], example["arms"][base]["hb"] - arm["hb"])

        def test_mining_rejects_omissions(self):
            cfg, _, _ = next(mined.inputs())
            _, log = bundle.b.paths(Path(os.environ["MINED_RESULTS"]), cfg)
            rows = [json.loads(s) for s in log.read_text().splitlines()]
            def check(message):
                with self.assertRaisesRegex(ValueError, message):
                    mined.decode(cfg["plan"], rows)
            first = next(x for x in rows if x["phase"] == "later" and x["buy"] and x["filter"])
            first["selected"] = []
            check("Invalid operation filter")
            next(x for x in rows if x["phase"] == "requested")["helpers"] = []
            check("Missing requested helper")
            next(x for x in rows if x["phase"] == "setup" and x["buy"])["success"].pop()
            check("Changed or failed candidate")
