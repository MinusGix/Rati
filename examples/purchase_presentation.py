"""Exploratory sensitivity to redundant parentheses in an anonymous offer.

    python3 -B examples/purchase_presentation.py inspect POLICY
    LEAN_NUM_THREADS=1 lake env python3 -B examples/purchase_presentation.py run POLICY NEW_DIR
    python3 -B examples/purchase_presentation.py verify POLICY NEW_DIR

These commands never read proof outcomes. The separate replay(rows, cases,
models) function prices hypothetical decisions on existing fixed ledgers.
Never change the header used to prove the helper or any proof request.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import prospective_blocks, purchase_experiment as ex
else:
    import prospective_blocks
    import purchase_experiment as ex

p, b, policy = ex.p, ex.b, ex.policy
FORMS = ("original", "double", "single")


def split(header):
    """Locate the top-level colon with the same helper used to construct the predicate."""
    decl = ex.blocks.src.signature(header, infer=True)
    binders, _, rest = decl.partition(":= (")
    body = rest.removesuffix(" : Prop)")
    tail = header[len(binders)+1:]
    b.require(body and header.startswith(binders + ":") and body == tail.strip(),
              "Cannot isolate proposition")
    before, _, after = tail.partition(body)
    return dict(binders=binders, beforeBody=before, proposition=body, afterBody=after)


def forms(header, models):
    b.require(len(models) == len(p.MENUS), "Need all three models")
    for model, menu in zip(models, p.MENUS, strict=True):
        policy.validate(model, menu)
        b.require(model["scope"] <= 1, "Request-dependent model")
    t = split(header)
    variants = []
    for n in (0, 2, 1):
        text = (t["binders"] + ":" + t["beforeBody"] + "("*n + t["proposition"]
                + ")"*n + t["afterBody"])
        x = policy.observe(text, "")[:policy.LIMIT[1]]
        variants.append(dict(header=text, predicate=ex.blocks.src.signature(text, infer=True),
                             choices=[list(policy.choose(m, x)) for m in models]))
    return variants


def changed(variants, index):
    """Count action changes only, including potential Gate choices before a miss is known."""
    return [k for k, a, c in zip(p.LIVE, variants[0]["choices"], variants[index]["choices"],
                                  strict=True) if a[0] != c[0]]


def replay(rows, cases, models):
    """One sample at a time. Hold proof commands and costs fixed, omitting decision fees.

    Gate chooses on its own first Pass miss. Without a miss there is no
    decision, and both presentations use Pass. Gains are raw heartbeats.
    """
    by_family = {r["family"]: r for r in rows}
    b.require(len(by_family) == len(rows) == len(cases) and
              set(by_family) == {c["family"] for c in cases}, "Mismatched panel")
    result = {f: {k: dict(opportunities=0, changes=[], added=[], lost=[], saved=0, net=0)
                  for k in p.LIVE} for f in FORMS[1:]}
    for case in cases:
        row = by_family[case["family"]]
        goals = case["plan"]["goals"]
        b.require(row["lines"] == [g["line"] for g in goals[1:]], "Wrong requests")
        variants = forms(goals[0]["header"], models)
        arms = row["arms"]
        b.require(len(arms["pass"]["primary"]) == len(row["lines"]), "Incomplete Pass ledger")
        for i, key in enumerate(p.LIVE):
            if key == "gate" and all(s == "accepted" for s in arms["pass"]["primary"]):
                continue
            before = p.FIXED[variants[0]["choices"][i][0]]
            for f, variant in zip(FORMS[1:], variants[1:], strict=True):
                cell = result[f][key]
                cell["opportunities"] += 1
                after = p.FIXED[variant["choices"][i][0]]
                if before == after:
                    continue
                cell["changes"].append([case["family"], before, after])
                a, c = arms[before], arms[after]
                cell["net"] += policy.utility(c)-policy.utility(a)
                cell["saved"] += a["work"]-c["work"]
                for label, old, new in (("added", a, c), ("lost", c, a)):
                    for j in sorted(set(new["accepted"])-set(old["accepted"])):
                        cell[label].append([case["family"], row["lines"][j-1]])
    return result


def check(case, models, variants, path, run):
    plan = case["plan"]
    inputs, _ = p.files(plan, ())
    text = inputs["prefix.lean"]
    header = plan["goals"][0]["header"]
    cfg = dict(source=plan["source"], start=plan["goals"][0]["start"], models=models,
               **split(header))
    b.require(variants[0]["predicate"] == plan["predicates"][0], "Wrong original predicate")
    expected = dict(source=cfg["source"], start=cfg["start"], forms=variants)
    meta = dict(source_sha256=plan["sha256"], prefix_sha256=sha256(text.encode()).hexdigest(),
                config_sha256=ex.digest(cfg))
    if run and not path.exists():
        with TemporaryDirectory(dir=path.parent) as d:
            prefix, config = Path(d).resolve() / "prefix.lean", Path(d).resolve() / "probe.json"
            prefix.write_text(text)
            config.write_text(b.dump(cfg))
            proc = subprocess.run(["lean", "-j1", "--run", "examples/PurchasePresentation.lean",
                                   prefix, config], cwd=b.ROOT, env=dict(os.environ, LEAN_NUM_THREADS="1"),
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if proc.returncode or "PANIC" in proc.stdout:
            raise RuntimeError(f"{case['family']}: {proc.stdout[-1200:]}")
        receipt, = [json.loads(s[3:]) for s in proc.stdout.splitlines() if s.startswith("C1 ")]
        b.require(receipt == expected, f"Lean choice drift in {case['family']}")
        path.write_text(b.dump(dict(meta, receipt=receipt)))
        print("Checked", case["family"], flush=True)
    b.require(path.read_text() == b.dump(dict(meta, receipt=expected)), "Changed type or decision check")


def panel(cases, models, folder=None, run=False):
    if folder and run:
        folder.mkdir(parents=True, exist_ok=True)
    checked = []
    counts = {f: Counter(dict.fromkeys(p.LIVE, 0)) for f in FORMS[1:]}
    for case in cases:
        variants = forms(case["plan"]["goals"][0]["header"], models)
        hits = []
        for i, f in enumerate(FORMS[1:], 1):
            flips = changed(variants, i)
            hits.extend(flips)
            counts[f].update(flips)
            counts[f]["any"] += int(bool(flips))
        if hits:
            name = case["family"].replace("/", ".") + ".json"
            checked.append(name)
            if folder:
                check(case, models, variants, folder / name, run)
    if folder:
        b.require(sorted(f.name for f in folder.iterdir()) == sorted(checked), "Wrong probe files")
    return dict(offers=len(cases), changed_union=len(checked), conditional_flips=counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("inspect", "run", "verify"))
    parser.add_argument("policy", type=Path)
    parser.add_argument("out", type=Path, nargs="?")
    args = parser.parse_args()
    if bool(args.out) != (args.action != "inspect"):
        parser.error("Supply an output directory for run and verify only")
    models = json.loads(args.policy.read_bytes())
    samples = {"screen": ex.phase_cases("test"), "first": prospective_blocks.cases()}
    summary = {k: panel(cases, models, args.out / k if args.out else None, args.action == "run")
               for k, cases in samples.items()}
    if args.out:
        for name, obj in (("summary", summary), ("policy", models)):
            path = args.out / (name + ".json")
            ex.persist(path, obj, args.action == "run" and not path.exists())
    print(b.dump(summary), end="")


if __name__ == "__main__":
    main()
