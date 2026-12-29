"""Local interventions on the only original-only goal in the wider screen.

    python3 -B examples/support_triggers.py run NEW_DIRECTORY
    python3 -B examples/support_triggers.py verify DIRECTORY

The generated formulations have their own checked predicates. Never count
them as independent source statements or add them to any coverage total.
"""
import argparse
import json
from pathlib import Path
import os
from statistics import median
import subprocess

if __package__:
    from . import residual_benchmark as b, residual_wide as wide, source_reuse
else:
    import residual_benchmark as b
    import residual_wide as wide
    import source_reuse

FAMILY = "Data/Finsupp/Defs"
OTHERS = (
    ("Data/DFinsupp/Defs", (874,),
     "f1220ca80ed61210525dd325bfa0c30891ee1f1ee450ddcd73da3a91cc55f865"),
    ("Data/Finsupp/Order", (242,),
     "74b7b6c94ca9f81a532cd84c423724d4a376850c1fde997e1aeb3fecaa165a47"),
    ("Data/DFinsupp/Order", (221, 225),
     "e68ecd63766d8f1e8c888df1fef95a0bd964fbafaeae00b08549f78f35fdddce"),
)


def menu(key):
    scripts = {
        "original": "(solve | simp) | grind",
        "rewritten": "((try simp) <;> grind)",
        "rewrite_first": "(solve | (simp <;> grind)) | grind",
        "original_first": "(solve | simp) | grind | (simp <;> grind)",
        "only": f"((try simp only [{key}]) <;> grind)",
        "except": f"((try simp [-{key}]) <;> grind)",
        "left": f"((try simp) <;> grind [= {key}])",
        "right": f"((try simp) <;> grind [=_ {key}])",
        "only_right": f"((try simp only [{key}]) <;> grind [=_ {key}])",
    }
    return [dict(label=k, script="first | rfl | " + t) for k, t in scripts.items()]


def variants(dependent):
    domain = "Π₀ i, β i" if dependent else "α →₀ M"
    shared = " {f g : " + domain + "} : f = g ↔ f.support = g.support ∧ ∀ x"
    for label, tail in [("membership", " ∈ f.support, f x = g x"),
                        ("nonzero", ", f x ≠ 0 → f x = g x")]:
        if label == "membership" and not dependent:
            continue  # Already the natural goal on line 171.
        h = shared + tail
        yield dict(label=label, header=h, predicate=source_reuse.signature(h, infer=True))


def panels():
    cfg = next(c for c in wide.configs() if c["family"] == FAMILY)
    keep = tuple(g["line"] for g in cfg["goals"] if g["line"] > 158)
    for family, lines, digest in ((FAMILY, keep, cfg["sha256"]), *OTHERS):
        src = b.sources.MATHLIB / (family + ".lean")
        b.require(b.sha(src) == digest, f"Changed source in {family}")
        by_line = {g["line"]: g for g in b.sources.eligible(src.read_text().splitlines())}
        goals = [dict(by_line[n], offset=i) for i, n in enumerate(lines)]
        dep = family.startswith("Data/DFinsupp/")
        rule = ("DFinsupp" if dep else "Finsupp") + ".mem_support_iff"
        point = (874 if dep else 171) if family.endswith("Defs") else 0
        yield family, dict(source="Mathlib." + family.replace("/", "."), sha256=digest,
                           actions=menu(rule), goals=goals, cap=200000, probe=point,
                           variants=list(variants(dep)) if point else [])


TRANSFER = (
    ("Data/DFinsupp/Defs", "DFinsupp", OTHERS[0][2]),
    ("Algebra/FreeAbelianGroup/Finsupp", "FreeAbelianGroup",
     "da1e5724fcef80b7923333a1df5e8570d6eed7bb0fff41d404839a837337edb9"),
    ("Algebra/MvPolynomial/Basic", "MvPolynomial",
     "1923a96fb14b85577eded07f6cc8820d31a319ecd5f53165f1389ae9b752e9b4"),
)


def transfer_panels():
    """Same theorem names in source order, selected after seeing the Finsupp results."""
    for family, ns, digest in TRANSFER:
        src = b.sources.MATHLIB / (family + ".lean")
        b.require(b.sha(src) == digest, f"Changed source in {family}")
        goals = [g for g in b.sources.eligible(src.read_text().splitlines())
                 if g["target"] in ("mem_support_iff", "support_eq_empty")]
        b.require([g["target"] for g in goals] == ["mem_support_iff", "support_eq_empty"],
                  "Need the membership equivalence before the empty support goal")
        yield family, dict(source="Mathlib." + family.replace("/", "."), sha256=digest,
                           actions=menu(ns + ".mem_support_iff"), goals=[dict(goals[1], offset=0)],
                           cap=200000, probe=0, variants=[])


def basis_panels():
    """Intervene on the two sides of support_eq_empty at the same four source snapshots.

    The coefficient descriptions are hand-written, not mined. The first four arms
    form a factorial experiment with a common grind fallback. The last two
    distinguish a change in trigger from an explicit reduction to reflexivity.
    """
    descriptions = [
        ("Finsupp", "f = 0 ↔ ∀ i, f i = 0", "⟨by rintro rfl i; rfl, fun h => Finsupp.ext h⟩"),
        ("DFinsupp", "f = 0 ↔ ∀ i, f i = 0", "⟨by rintro rfl i; rfl, fun h => DFinsupp.ext h⟩"),
        ("FreeAbelianGroup", "a = 0 ↔ ∀ i, FreeAbelianGroup.coeff i a = 0",
         "⟨by rintro rfl i; exact map_zero _, by intro h; "
         "apply (FreeAbelianGroup.equivFinsupp X).injective; "
         "rw [map_zero]; apply Finsupp.ext; exact h⟩"),
        ("MvPolynomial", "p = 0 ↔ ∀ d, p.coeff d = 0", "MvPolynomial.eq_zero_iff"),
    ]
    targets = (next(panels()), *transfer_panels())
    for (family, plan), (ns, predicate, proof) in zip(targets, descriptions, strict=True):
        goal, = (g for g in plan["goals"] if g["target"] == "support_eq_empty")
        key = ns + ".mem_support_iff"
        zero = f"have hz : {predicate} := {proof}; "
        left = f"Finset.eq_empty_iff_forall_notMem, {key}, ne_eq, not_not"
        scripts = {
            "neither": "grind",
            "support": f"simp only [{left}] <;> grind",
            "zero": zero + "rw [hz] <;> grind",
            "both": zero + f"simp only [{left}, hz] <;> grind",
            "zero_right": zero + f"rw [hz] <;> grind [=_ {key}]",
            "direct": zero + f"simp only [{left}, hz]",
        }
        actions = [dict(label=k, script=v) for k, v in scripts.items()]
        yield family, dict(plan, goals=[dict(goal, offset=0)], probe=0, variants=[], actions=actions)


LATE = (
    ("Algebra/Polynomial/Basic", "41c3d4b25e8a2ce7dd98481b56e1c459d2e51c5079d2c7f272fad4f600ee82b3"),
    ("Algebra/SkewMonoidAlgebra/Basic",
     "8e0fd7657819657fdd721c9aaffea1277a9dd3f01948d4417a36be00aa6586fb"),
    ("Algebra/SkewPolynomial/Basic",
     "70f04387da0faeb83168cfcdbc6797430b5889b9e65ee1e359649b8a920c8c2b"),
)


def late_panels():
    """Additional controls. The membership lemma comes *after* the target."""
    for family, digest in LATE:
        src = b.sources.MATHLIB / (family + ".lean")
        b.require(b.sha(src) == digest, f"Changed source in {family}")
        text = src.read_text()
        goal, = (g for g in b.sources.eligible(text.splitlines()) if g["target"] == "support_eq_empty")
        b.require(text.index("support_eq_empty") < text.index("mem_support_iff"),
                  "Changed source order")
        yield family, dict(source="Mathlib." + family.replace("/", "."), sha256=digest,
                           goals=[dict(goal, offset=0)], cap=200000, probe=0, variants=[])


def portable_panels():
    """Keep the tactic fixed and use the local namespace for lemma resolution."""
    unfold = "simp [support]"
    coords = ("simp only [Finset.eq_empty_iff_forall_notMem, mem_support_iff, ne_eq, not_not]; "
              "constructor <;> [ (intro h; first | (ext i; simpa using h i) | grind); "
              "(rintro rfl i; simp) ]")
    for family, plan in (*basis_panels(), *late_panels()):
        goal, = plan["goals"]
        src = b.sources.MATHLIB / (family + ".lean")
        prefix = src.read_text().splitlines()[:goal["start"]-1]
        early = any("theorem mem_support_iff " in line or "lemma mem_support_iff " in line
                    for line in prefix)
        b.require(early == (family not in dict(LATE)), "Check availability of mem_support_iff")
        subject = goal["header"].split(".support = ∅")[0].split()[-1]
        b.require(subject.isidentifier(), "Expected a variable before .support")
        unpack = f"rcases {subject} with ⟨⟩; simp [support]"
        secondary = coords if early else unpack
        scripts = {
            "original": "first | rfl | (solve | simp) | grind",
            "rewritten": "first | rfl | ((try simp) <;> grind)",
            "unfold": unfold,
            "secondary": secondary,
            "unfold_first": f"first | (solve | {unfold}) | ({secondary})",
            "secondary_first": f"first | (solve | {secondary}) | ({unfold})",
        }
        actions = [dict(label=k, script=v) for k, v in scripts.items()]
        yield family, dict(plan, actions=actions)


def select(transfer, basis, portable=False):
    b.require(transfer + basis + portable <= 1, "Select a single panel")
    if portable:
        return portable_panels()
    if basis:
        return basis_panels()
    return transfer_panels() if transfer else panels()


def collect(out, family, plan):
    config, log = b.paths(out, dict(family=family))
    config.write_text(b.dump(plan))
    src = b.sources.MATHLIB / (family + ".lean")
    cmd = ["lake", "env", "lean", "-j1", "--run", "examples/SupportTriggers.lean", src,
           config.resolve()]
    result = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                            env=dict(os.environ, LEAN_NUM_THREADS="1"), cwd=b.ROOT)
    if result.returncode:
        raise RuntimeError(f"{family}: {result.stdout[-1000:]}")
    log.write_text("".join(b.dump(json.loads(s[3:])) for s in result.stdout.splitlines()
                           if s.startswith("C1 ")))
    print("Checked", family, flush=True)


def decode(plan, rows):
    actions = [a["label"] for a in plan["actions"]]
    n = len(actions)
    schedule = []
    for g in plan["goals"]:
        schedule.append((str(g["line"]), g["offset"]))
        if g["line"] == plan["probe"]:
            schedule.extend((item["label"], i+1) for i, item in enumerate(plan["variants"]))
    b.require(len(schedule) == len(plan["goals"]) + len(plan["variants"])
              and len(rows) == len(schedule)*n*n, "Incomplete trigger experiment")
    it = iter(rows)
    cases = {}
    for label, offset in schedule:
        trials = {name: [] for name in actions}
        for rep in range(n):
            for pos in range(n):
                a = actions[(offset+rep+pos) % n]
                r = next(it)
                b.require((r["goal"], r["arm"], r["repeat"], r["position"]) == (label, a, rep, pos)
                          and r["status"] in ("accepted", "failure")
                          and b.nat(r["heartbeats"]) and r["heartbeats"] > 0, "Bad trigger trial")
                trials[a].append(r)
        case = {}
        for a, data in trials.items():
            b.require(len({r["status"] for r in data}) == 1, "Unstable trigger outcome")
            case[a] = dict(ok=data[0]["status"] == "accepted",
                           hb=round(median(r["heartbeats"] for r in data)))
        b.require(label not in cases, "Repeated trigger trial")
        cases[label] = case
    totals = {}
    actual = [str(g["line"]) for g in plan["goals"]]
    for a in actions:
        totals[a] = dict(accepted=[k for k in actual if cases[k][a]["ok"]],
                         hb=sum(cases[k][a]["hb"] for k in actual))
    return dict(cases=cases, real=totals)


def verify(out, create=False, transfer=False, basis=False, portable=False):
    by_file, hashes = {}, {}
    expected = {out / "summary.json"}
    for family, plan in select(transfer, basis, portable):
        config, log = b.paths(out, dict(family=family))
        b.require(config.read_text() == b.dump(plan), "Changed trigger plan")
        by_file[family] = decode(plan, [json.loads(s) for s in log.read_text().splitlines()])
        hashes[family] = b.sha(log)
        expected.update((config, log))
    path = out / "summary.json"
    result = dict(by_file=by_file, sha256=hashes)
    if create:
        with path.open("x") as f:
            f.write(b.dump(result))
    b.require(set(out.iterdir()) == expected and path.read_text() == b.dump(result),
              "Changed trigger receipts")
    return by_file


def report(data):
    for k, panel in data.items():
        print(k, "real goals", *(a + "=" + str(len(r["accepted"])) for a, r in panel["real"].items()))
        for label, case in panel["cases"].items():
            if label.isdigit() and k == FAMILY and label != "171":
                continue
            print(" ", label, "proved by", [a for a, run in case.items() if run["ok"]])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("run", "verify"))
    parser.add_argument("out", type=Path)
    panel = parser.add_mutually_exclusive_group()
    panel.add_argument("--transfer", action="store_true", help="Three other empty-support goals")
    panel.add_argument("--basis", action="store_true", help="Separate membership and zero facts")
    panel.add_argument("--portable", action="store_true", help="Use shared proof scripts")
    args = parser.parse_args()
    if args.action == "run":
        args.out.mkdir(parents=True, exist_ok=False)
        for module, config in select(args.transfer, args.basis, args.portable):
            collect(args.out, module, config)
    report(verify(args.out, create=args.action == "run", transfer=args.transfer,
                  basis=args.basis, portable=args.portable))
