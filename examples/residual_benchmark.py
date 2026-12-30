"""Measure and audit paired residual search. See residual_experiment.py for the CLI."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
from statistics import median
import subprocess

if __package__:
    from . import residual_blocks as blocks, residual_sources as sources, stop_benchmark
else:
    import residual_blocks as blocks
    import residual_sources as sources
    import stop_benchmark

ROOT = sources.ROOT
RUNNER = "examples/ResidualBenchmark.lean"
CONTROL = {"short": [], "full": [], "observe": [[0, 0, 1, 1]], "decline": [[0, 0, 0, 0]]}
RESIDUAL = ("cheap", "rich", "selective")
LEARNED = (*RESIDUAL, "budgeted", "statement")
CHEAP = 10
SIZE = 22


def require(ok, what):
    if not ok:
        raise ValueError(what)


def dump(obj):
    return json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n"


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def plans(challenge=False):
    src = sources
    if challenge:
        if __package__:
            from . import residual_challenge as src
        else:
            import residual_challenge as src
    for spec, (split, family, goals) in zip(src.SOURCES, src.entries(), strict=True):
        yield dict(split=split, family=family, task="ordinary", plan=dict(
            source="Mathlib." + family.replace("/", "."), sha256=spec[3], cap=200000,
            unfoldKey=None, goals=goals, predicates=[], suppliedProof=""))
    if challenge:
        return
    for split, family, p in blocks.entries():
        plan = {k: v for k, v in p.items() if k not in ("repeats", "routes")}
        yield dict(split=split, family=family, task="reuse", plan=plan)


def configs(phase, trees=None):
    require(phase in ("dev", "test", "challenge") and (phase != "dev") == (trees is not None),
            "Only evaluation splits take frozen policies")
    if trees is not None:
        require(set(trees) == set(LEARNED), "Incomplete frozen policy")
        for tree in trees.values():
            stop_benchmark.validate_tree(tree)
        require(all(node[0] < CHEAP for node in trees["cheap"]), "Fine query in cheap tree")
    for item in plans(challenge=phase == "challenge"):
        if item["split"] not in (("train", "val") if phase == "dev" else (phase,)):
            continue
        actions = dict(CONTROL)
        if item["task"] == "reuse":
            actions.update(direct=[], unbought=[])
        if trees is not None:
            actions.update((name, trees[name]) for name in LEARNED)
        yield dict(item, plan=dict(item["plan"], repeats=len(actions)),
                   arms=[dict(name=a, tree=t) for a, t in actions.items()])


def paths(out, cfg):
    stem = out / cfg["family"].replace("/", ".")
    return Path(str(stem) + ".json"), Path(str(stem) + ".jsonl")


def collect(out, cfg):
    """One fresh, single-threaded Lean process. Commit the log only on success."""
    config, log = paths(out, cfg)
    config.write_text(dump(cfg))
    source = sources.MATHLIB / (cfg["family"] + ".lean")
    call = ["lake", "env", "lean", "-j1", "--run", RUNNER, source, config.resolve()]
    p = subprocess.run(call, cwd=ROOT, env=dict(os.environ, LEAN_NUM_THREADS="1"),
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if p.returncode:
        config.with_suffix(".error").write_text(p.stdout)
        raise RuntimeError(f'{cfg["family"]} Lean replay failed\n{p.stdout[-1200:]}')
    data = [json.loads(s[3:]) for s in p.stdout.splitlines() if s.startswith("C1 ")]
    log.write_text("".join(map(dump, data)))
    return cfg["family"]


def run(out, phase, trees=None, workers=1):
    out.mkdir(parents=True, exist_ok=False)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for family in pool.map(lambda c: collect(out, c), configs(phase, trees)):
            print(phase, family, flush=True)


def decide(tree, features):
    """Evaluate one path and check whether it needed any fine feature."""
    need = False
    i = 0
    for _ in tree:
        feature, cut, left, right = tree[i]
        if left == right:
            return bool(left), need
        need |= feature >= CHEAP
        i = left if features[feature] <= cut else right
    raise ValueError("Decision tree cycle")


def nat(x):
    return type(x) is int and x >= 0


def bill_ok(bill):
    return (bill["status"] in ("accepted", "failure", "depth")
            and (bill["status"] != "depth" or bill["diagnostic"].startswith(
                "Tactic `simp` failed with a nested error:\nmaximum recursion depth has been reached"))
            and all(nat(bill[k]) and bill[k] > 0 for k in ("heartbeats", "wall_ns"))
            and type(bill["used"]) is bool and (not bill["used"] or bill["status"] == "accepted"))


def summary(bills):
    results = {(b["status"], b["used"]) for b in bills}
    require(len(results) == 1 and all(map(bill_ok, bills)), "Unstable or invalid trial")
    status, used = results.pop()
    return dict(ok=status == "accepted", used=used, depth=status == "depth",
                hb=round(median(b["heartbeats"] for b in bills)),
                ns=round(median(b["wall_ns"] for b in bills)))


def statement_features(header, reuse):
    record = stop_benchmark.features_of(header, int(reuse))
    return [record[k] for k in stop_benchmark.FEATURES]


def audit_goal(cfg, goal, by_arm):
    tag = f'{cfg["family"]}:{goal["line"]}'
    reuse = cfg["task"] == "reuse"
    bills = {a: summary([t["bill"] for t in rows]) for a, rows in by_arm.items()}
    short, full = bills["short"]["ok"], bills["full"]["ok"]
    require(not short or full, f"{tag} native prefix changed")
    xs = None
    aborted = bills["short"]["depth"]
    require(all(b["depth"] == aborted for arm, b in bills.items()
                if arm not in ("direct", "unbought")), f"{tag} abort parity")
    if not short and not aborted:
        logged = by_arm["observe"][0]["observation"]
        require(logged is not None, f"{tag} missing observation")
        xs = logged["features"]
        require(len(xs) == SIZE and all(map(nat, xs)) and xs[0] == int(reuse)
                and xs[1] <= 1 and xs[2] > 0 and sum(xs[3:CHEAP]) <= 1
                and 0 < xs[12] <= 512, f"{tag} invalid residual")
    for item in cfg["arms"]:
        arm, tree = item["name"], item["tree"]
        rows = by_arm[arm]
        charges = bills[arm]
        require(not charges["used"] or (reuse and arm not in ("unbought", "direct")),
                f"{tag} impossible proof dependency")
        obs = [t["observation"] for t in rows]
        if not tree or short or aborted:
            require(all(o is None for o in obs), f"{tag} spurious observation on {arm}")
            if tree and short:
                require(charges["ok"], f"{tag} lost a prefix success on {arm}")
            continue
        if arm == "statement":
            expected = statement_features(goal["header"], reuse)
            go, _ = decide(tree, expected)
            fine = False
        else:
            go, read = decide(tree, xs)
            fine = read or arm in ("rich", "observe", "decline")
            expected = xs if fine else xs[:CHEAP]
        for o, trial in zip(obs, rows, strict=True):
            require(o is not None and o["features"] == expected and o["go"] is go,
                    f"{tag} wrong observation or decision on {arm}")
            require(all(nat(o[k]) for k in ("cheapHb", "fineHb", "totalHb"))
                    and (o["fineHb"] > 0) == fine and o["cheapHb"] > 0
                    and o["cheapHb"] + o["fineHb"] <= o["totalHb"] <= trial["bill"]["heartbeats"],
                    f"{tag} invalid decision bill on {arm}")
        require(charges["ok"] == (go and full), f"{tag} fallback parity on {arm}")
        charges.update(go=go, fine=fine, inspect=round(median(o["totalHb"] for o in obs)),
                       fee=round(median(o["fineHb"] for o in obs)))
        # Compare the paired force-go and force-stop paths before adding
        # the fee for closer inspection on precisely the paths that need it.
        charges["net"] = round(median(t["bill"]["heartbeats"] - o["fineHb"]
                                      for t, o in zip(rows, obs, strict=True)))
    return dict(id=tag, family=cfg["family"], line=goal["line"], split=cfg["split"],
                task=cfg["task"], header=goal["header"], stress=sources.stress(goal),
                features=xs, bills=bills)


def audit(cfg, records):
    """Enforce the complete Latin-square schedule, including failed attempts."""
    p = cfg["plan"]
    n, goals = p["repeats"], p["goals"]
    place = cfg["family"]
    require(records and records[0] == {"phase": "controls", "passed": 7}, f"{place} controls")
    start = 1
    setup = None
    if cfg["task"] == "reuse":
        charges = []
        for rep, record in enumerate(records[1:n+1]):
            require(record["phase"] == "setup" and record["repeat"] == rep
                    and record["line"] == goals[0]["line"], f"{place} setup")
            charges.append(record["bill"])
        require(len(charges) == n, f"{place} missing setup")
        setup = summary(charges)
        require(setup["ok"] and not setup["used"], f"{place} failed setup")
        goals = goals[1:]
        start += n
    require(len(records) == start + n*n*len(goals), f"{place} incomplete schedule")
    trials, rows = iter(records[start:]), []
    for goal in goals:
        by_arm = defaultdict(list)
        for rep in range(n):
            for pos in range(n):
                arm = cfg["arms"][(goal["offset"] + rep + pos) % n]["name"]
                record = next(trials)
                require((record["phase"], record["line"], record["repeat"],
                         record["position"], record["arm"]) ==
                        ("trial", goal["line"], rep, pos, arm), f"{place} action order")
                by_arm[arm].append(record)
        rows.append(audit_goal(cfg, goal, by_arm))
    return dict(family=place, task=cfg["task"], split=cfg["split"], setup=setup, rows=rows)


def load(out, phase, trees=None):
    samples, expected = [], set()
    for cfg in configs(phase, trees):
        config, log = paths(out, cfg)
        require(config.read_text() == dump(cfg), f"Changed configuration {config}")
        samples.append(audit(cfg, [json.loads(line) for line in log.read_text().splitlines()]))
        expected.update((config, log))
    require(set(out.iterdir()) == expected, "Extra files in measurement directory")
    return samples
