"""Audit the discrepancy between simplifier guidance and a stored dependency."""
import unittest

if __package__:
    from . import acquisition_guide as guide
else:
    import acquisition_guide as guide


def tiny(order="forward"):
    plan = dict(goals=[dict(line=n) for n in (112, 115, 118)])
    rows = []
    routes = guide.ROUTES if order == "forward" else guide.ROUTES[::-1]
    n = len(routes)
    for index in (1, 2):
        for rep in range(n):
            for pos in range(n):
                name = routes[(rep+pos+index) % n]
                if name == "buy" and index == 2 and not rep:
                    rows.append(dict(rechecked=True, proof="eq", suggestion=["ratiSourceHelper"]))
                paid = name in ("buy", "blind")
                ok = name == "buy" and index == 2
                setup = 7 if paid and index == 1 else 0
                rows.append(dict(route=name, index=index, rep=rep, position=pos, paid=paid, setup=setup,
                                 work=setup+11+rep, primary=dict(work=10, used=False,
                                     message="" if ok else "unsolved goals",
                                     status="accepted" if ok else "failure")))
    return [*rows, dict(verified=3)], order, plan


class GuideTest(unittest.TestCase):
    def test_both_rotation_orders(self):
        first = guide.decode(*tiny())
        self.assertEqual(first, guide.decode(*tiny("reverse")))
        arms, _ = first
        self.assertEqual(arms["buy"]["work"], 37)
        self.assertEqual(arms["buy"]["accepted"], [118])
        self.assertEqual(arms["buy"]["used"], [])
        self.assertEqual(arms["blind"]["setup"], 7)
        self.assertEqual(arms["pass"]["setup"], 0)

    def test_bad_dependency_or_charge(self):
        for effect in ("proof", "suggestion", "rechecked", "work", "used", "paid", "position"):
            rows, order, plan = tiny()
            if effect in ("proof", "suggestion", "rechecked"):
                row = next(r for r in rows if "rechecked" in r)
                row[effect] = {"proof": "ratiSourceHelper", "suggestion": [], "rechecked": False}[effect]
            else:
                row = next(r for r in rows if r.get("route") == "buy" and r["index"] == 2)
                if effect == "used":
                    row["primary"]["used"] = True
                else:
                    row[effect] = {"work": 1, "paid": False, "position": 20}[effect]
            with self.assertRaises(ValueError, msg=effect):
                guide.decode(rows, order, plan)


if __name__ == "__main__":
    unittest.main()
