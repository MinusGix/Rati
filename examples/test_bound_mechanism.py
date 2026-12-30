"""Adversarial receipts for the matched bound controls. No Lean runs here."""
import unittest

if __package__:
    from . import bound_mechanism as m
else:
    import bound_mechanism as m


ITEMS = [("one", " : True"), ("two", " : True")]


def sample(reverse=False, n=2):
    info = dict(lines=[41, 49], proposals=n, existing=[],
                ops=["join", "meet"][:n], sources=["intro", "elim"][:n],
                established=[True, False][:n])
    rows = []

    def history(arm):
        return dict(tried=list(range(n)) if arm else [],
                    bills=[11, 16][:n] if arm else [],
                    helpers=["ratiMined0"] if n and arm == 1 else [])

    for rep in range(3):
        for pos in range(2):
            arm = (pos+rep+reverse) % 2
            rows.append(dict(phase="open", arm=arm, action=arm, rep=rep, position=pos,
                             fee=0, lookup=0, found=[], observation=None, leaf=None,
                             work=8+arm*27+rep, scan=4, ops=info["ops"],
                             sources=info["sources"],
                             rules=[["l", "r", x] for x in info["sources"]],
                             **history(arm)))
    for j in (1, 2):
        for rep in range(3):
            for pos in range(3):
                arm = (rep+j+(2-pos if reverse else pos)) % 3
                cost = (50, 20, 45)[arm]
                rows.append(dict(phase="step", index=j, arm=arm, rep=rep, position=pos,
                                 selected=[0] if n and j == 1 else [], inspect=False,
                                 work=cost+1, pre=1, search=cost,
                                 status="accepted" if j == 1 else "failure",
                                 message="" if j == 1 else "unsolved goals",
                                 used=["ratiMined0"] if j == 1 and arm == 1 and n else [],
                                 **history(arm)))
    rows.append(dict(phase="checked", names=[k for k, _ in ITEMS]))
    return info, rows


class MechanismTests(unittest.TestCase):
    def test_same_paid_opening(self):
        for reverse in (True, False):
            info, rows = sample(reverse)
            arms = m.decode(info, ITEMS, rows, reverse)
            for arm in ("all", "blinded"):
                self.assertEqual(arms[arm]["setup"], 27)
                self.assertEqual(arms[arm]["failed"], 16)
                self.assertEqual([t["opening"] for t in arms[arm]["trials"]], [35, 36, 37])
            result = m.summarize({"probe": dict(arms=arms)})
            self.assertEqual(result["paid_state"]["search"]["saved"], 10)
            self.assertEqual(result["paid_state"]["work"]["saved"], -17)
            self.assertEqual(result["explicit_names"]["work"]["saved"], 50)
            self.assertEqual(result["combined"]["work"]["saved"], 33)
            self.assertEqual(arms["all"]["used"], [[41, ["ratiMined0"]]])
            self.assertEqual(arms["blinded"]["used"], [])

    def test_empty_and_implicit(self):
        info, rows = sample(n=0)
        self.assertEqual(m.decode(info, ITEMS, rows, False)["all"]["bought"], [])
        info, rows = sample()
        for r in rows:
            if r.get("index") == 1:
                r["selected"] = []
                if r["arm"] == 2:
                    r["used"] = ["ratiMined0"]
        arms = m.decode(info, ITEMS, rows, False)
        self.assertEqual(arms["blinded"]["unlisted"], [[41, ["ratiMined0"]]])

    def test_integrity(self):
        for change in [dict(helpers=["ratiMined0"]), dict(used=["ratiMined1"]),
                       dict(bills=[11]), dict(work=1), dict(selected=[]), dict(position=9)]:
            info, rows = sample()
            next(r for r in rows if r.get("index") == 1 and r["arm"] == 2).update(change)
            with self.assertRaises(ValueError):
                m.decode(info, ITEMS, rows, False)
        info, rows = sample()
        rows[-1]["names"].reverse()
        with self.assertRaises(ValueError):
            m.decode(info, ITEMS, rows, False)

    def test_equal_count_different_proofs(self):
        info, rows = sample()
        for r in rows:
            if r.get("index") and r["arm"] == 2:
                r["status"], r["message"] = ("accepted", "") if r["index"] == 2 else ("failure", "miss")
        arms = m.decode(info, ITEMS, rows, False)
        contrast = m.summarize({"p": dict(arms=arms)})["explicit_names"]
        self.assertEqual(contrast["added"], [("p", 41)])
        self.assertEqual(contrast["lost"], [("p", 49)])


if __name__ == "__main__":
    unittest.main()
