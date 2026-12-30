"""A3. Meter a stop/continue decision inside the Lean proof-search loop.

Run from the repository root with the pinned Mathlib modules installed:
  lake build examples.ProofBenchCore examples.StopTree
  python3 examples/stop_benchmark.py manifest
  python3 examples/stop_benchmark.py train --out RUN
  python3 examples/stop_benchmark.py val --out RUN
  python3 examples/stop_benchmark.py test --policy TREE.json --out RUN

The default policy continues after every miss, measuring full features and
providing supervised labels for training. Every staged continuation restarts
from the same saved command state and repays elaboration. The fused baseline
avoids the restart. The rows charge unsuccessful searches and decisions.
Source replay, reading/validating a fixed policy, logs and independent Python
checks are experiment setup. See ProofBenchmark for heartbeat units.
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
    from . import proof_benchmark as a2
else:
    import proof_benchmark as a2

ROOT = a2.ROOT
METHODS = ("fused", "always", "policy")
SINGLE = ("fused", "prefix", "single")
REPEATS = 3
GOALS = 15
FEATURES = ("length", "binders", "arrows", "forall", "exists", "iff", "eq", "ne",
            "le", "lt", "member", "and", "or", "not", "dot", "mul", "add",
            "numeral", "colon", "open", "upper", "prefix_hb")
ALWAYS = [[0, 0, 1, 1]]
CONTROL = [[6, 0, 1, 2], [0, 0, 0, 0], [0, 0, 1, 1]]
CONTROLS = (" : (1 : Nat) = 1", " : False", " : (1 : Nat) = 1",
            " (n : Nat) : n + 1 = 1 + n", " : False", " (n : Nat) : n + 1 = 1 + n")
SOURCES = (
    ("train", "Data/Set/Disjoint", 26,
     "ae366941cc4d32677685cdc6a28e3b6e1be061df7485f6b09caadf20268529c9"),
    ("train", "Data/Nat/Sqrt", 33,
     "1e61ada5495ef1986e06fdffc14ae7a5163e839baae71ade5e39118889786bf5"),
    ("train", "Order/MinMax", 24,
     "3b84e780670e9ddb11d8c29cb626e699f5c537740e64a31da685dc3652bb9803"),
    ("train", "Data/List/Dedup", 18,
     "3ee2da9aca1630409b9d86e6c90652bb674d77bd19604c3556d5b14c6663c34e"),
    ("train", "Order/Interval/Set/SuccPred", 18,
     "7c707ae3547992b827d32b118e2b698efd3feb886cc283c8f8a1f637fd72ccbe"),
    ("train", "Algebra/Ring/Int/Parity", 42,
     "7b77f433ceaaf27765de3411d6d63e302a86be6fe4ba36e161237b3a7a79bb97"),
    ("train", "Logic/Function/Iterate", 27,
     "5daf4df746480c9b8b5b60b8e7fc3e6a789249eb9fd9d660266626429ade6bff"),
    ("train", "Order/Defs/PartialOrder", 24,
     "c551e636b3f853c46203252d509fda76cca57072cfd5644e28e2496296cc5a48"),
    ("val", "Order/SuccPred/ENat", 18,
     "cc4dd8e0a64b4719bf27cf5f2beee4bde29e5b04187bba9f33b1150bd29ada0f"),
    ("val", "Data/Nat/Find", 17,
     "f3dd1ca6e3e70aeef1790994b4c51b95641b3e16cd41414d5abd591b9011adb0"),
    ("val", "Algebra/Group/Int/Units", 16,
     "fef3540fb95f704de5dfe459850dbb1639e6e50be4d43c19948ed7bd18290562"),
    ("val", "Order/Filter/Ker", 18,
     "7ff0810baaeb12dd62b4839d82daefcc0426cafa564f68f7041a61db014929b7"),
    ("val", "Order/UpperLower/Principal", 18,
     "3599d5931d371706a42ffbc746df107da1389df2f3ad146ad17f6273243d34a0"),
    ("test", "Data/PNat/Defs", 18,
     "0f4107cb04d39fc6cff8944fcee6c7392c90e54f9a8160e0dec39a8b51ee674f"),
    ("test", "Order/FixedPoints", 27,
     "840f8f83e8df581e766b8caf53e762214aaed13b0095b6be251d5a7da30ee087"),
    ("test", "Algebra/Order/Ring/Basic", 17,
     "5ca4613360d0f8f87b994d3f439154450363f19bfdfa3d8ada905b502c73faae"),
    ("test", "Topology/NhdsSet", 29,
     "d77777e6c1ea74e3f2750b3c9d58abac504db327eede4ea7ffd6ed29ffb2f072"),
    ("test", "Data/Finsupp/Fin", 16,
     "082d4a1363e8eef81262faef11d52ceddcd5e8a2f3d85914b801626bf9929a84"),
    ("test", "Combinatorics/SimpleGraph/Dart", 17,
     "e617fba25b6097474139f25417f54f8900c9daa868db9aa97d64712b2389ff8a"),
    ("test", "Data/Nat/Bits", 31,
     "4b6c23ac47002e34d2d82c8967ac78015c36700853d121bcd617f894732566f4"),
    ("test", "Algebra/Order/Group/Abs", 29,
     "7ee1b8dc36a470cef66c2f27858a8bcafa82f6903f5401c3a48a1b3a305020b1"),
    ("test", "Order/Cofinal", 17,
     "437a7e293801e413fdb6c4366215f67ba3c0436eda8d6a3370bd57f4a8dbd597"),
    ("test", "Algebra/GroupWithZero/Divisibility", 16,
     "c83d9e66b45c1964cb0a1115b15bcdcb22e60c387935931f1ea503f770598db4"),
)


def sample(family, number, count, digest):
    data = (a2.MATHLIB / f"{family}.lean").read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Source has changed: {family}")
    lines = data.decode().splitlines()
    eligible = []
    for i, line in enumerate(lines):
        match = a2.HEADER.match(line)
        if not match or line.count(" :=") != 1:
            continue
        target, header = match.groups()
        if any(x in header for x in (": have", ": let", "--", "/-")):
            continue
        start = i
        while start and lines[start - 1].startswith("@[") and lines[start - 1].endswith("]"):
            start -= 1
        if start and lines[start - 1].endswith(("-/", " in", "-/]")):
            continue
        # The A2 eligibility filter can count a previous inline theorem
        # ending in a bracket as an attribute. Keep eligibility fixed, but
        # never start replay before that theorem has been added.
        for j in range(start, i):
            if a2.HEADER.match(lines[j]):
                start = j + 1
        eligible.append(dict(line=i + 1, start=start + 1, target=target, header=header))
    if len(eligible) != count or count < GOALS:
        raise ValueError(f"Eligibility drift in {family}")
    return [dict(eligible[j * (count - 1) // (GOALS - 1)], offset=(number + j) % len(METHODS))
            for j in range(GOALS)]


def manifest():
    for number, (split, family, count, digest) in enumerate(SOURCES):
        yield dict(split=split, family=family, source_sha256=digest,
                   methods=METHODS, features=FEATURES,
                   goals=sample(family, number, count, digest))


def validate_tree(tree):
    """Forward-only, reachable binary tree with natural number thresholds."""
    if not isinstance(tree, list) or not 1 <= len(tree) <= 4095:
        raise ValueError("Bad tree size")
    seen = {0}
    for i, row in enumerate(tree):
        if (not isinstance(row, list) or len(row) != 4
                or any(type(x) is not int or x < 0 for x in row) or i not in seen):
            raise ValueError(f"Bad or unreachable node {i}")
        feature, _, left, right = row
        if row in ([0, 0, 0, 0], [0, 0, 1, 1]):
            continue
        if (feature >= len(FEATURES) or left == right or left in seen or right in seen
                or not i < left < len(tree) or not i < right < len(tree)):
            raise ValueError(f"Invalid child index or feature at node {i}")
        seen.update((left, right))


def decision(tree, features):
    i = 0
    while True:
        feature, cut, left, right = tree[i]
        if left == right:
            return bool(left)
        i = left if features[FEATURES[feature]] <= cut else right


def features_of(header, prefix_hb):
    """Independent check of the vector actually used by Lean."""
    sets = ("{[", "→↦", "∀", "∃", "↔", "=", "≠", "≤", "<", "∈", "∧", "∨", "¬",
            ".", "*", "+", "0123456789", ":", "(", "ABCDEFGHIJKLMNOPQRSTUVWXYZ")
    values = [len(header), *(sum(c in symbols for c in header) for symbols in sets), prefix_hb]
    return dict(zip(FEATURES, values, strict=True))


def validate(goals, rows, tree):
    index = {(r["line"], r["method"], r["repeat"]): r for r in rows}
    headers = {g["line"]: g["header"] for g in goals}
    offsets = {g["line"]: g["offset"] for g in goals}
    headers.update(enumerate(CONTROLS))
    offsets.update(dict.fromkeys(range(len(CONTROLS)), goals[0]["offset"]))
    expected = {(line, method, rep) for line in headers for method in METHODS for rep in range(REPEATS)}
    if len(index) != len(rows) or set(index) != expected:
        raise ValueError(f"Missing or repeated observations: {expected ^ set(index)}")
    for (line, method, rep), r in index.items():
        cap = 1 if line == 2 else 200000
        pos = (METHODS.index(method) - offsets[line] - rep) % len(METHODS)
        status, prefix = r["status"], r["prefix_status"]
        hb, decision_hb, grind_hb = r["prefix_hb"], r["decision_hb"], r["grind_hb"]
        if (r["cap"] != cap or r["position"] != pos or r["wall_ns"] <= 0
                or min(hb, decision_hb, grind_hb) < 0 or r["heartbeats"] <= 0
                or hb + decision_hb + grind_hb > r["heartbeats"]
                or status not in ("accepted", "failure", "stopped", "capped")
                or r["continued"] != (grind_hb > 0)
                or (r["heartbeats"] > cap * 1000 and status != "capped")):
            raise ValueError(f"Invalid measurement: {r}")
        if method == "fused":
            if prefix != "none" or hb or r["continued"] or status == "stopped":
                raise ValueError(f"Unexpected stage in fused action: {r}")
        else:
            if hb <= 0 or prefix not in ("accepted", "failure", "capped"):
                raise ValueError(f"Missing prefix or unknown outcome: {r}")
            if prefix != index[line, "always", rep]["prefix_status"]:
                raise ValueError(f"Prefix outcome changed: {r}")
            if prefix != "failure" and (r["continued"] or status != prefix):
                raise ValueError(f"Continuation without prefix failure: {r}")
            if method == "always" and status != "capped" and r["continued"] != (prefix == "failure"):
                raise ValueError(f"Invalid always-continue action: {r}")
            if r["continued"] and status == "stopped":
                raise ValueError(f"Stop still charged for grind: {r}")
        if method == "policy" and prefix == "failure" and hb < cap * 1000:
            expected_features = features_of(headers[line], hb)
            if decision_hb <= 0 or r["features"] != expected_features:
                raise ValueError(f"Incorrect or unmetered features: {r}")
            choice = decision(CONTROL if line in (4, 5) else tree, expected_features)
            if status != "capped" and (choice != r["continued"] or choice == (status == "stopped")):
                raise ValueError(f"Wrong tree decision: {r}")
        elif decision_hb or r["features"]:
            raise ValueError(f"Unexpected feature computation: {r}")
        if method != "policy" and status != index[line, method, 0]["status"]:
            raise ValueError(f"Unstable reference: {r}")
        if line < len(CONTROLS):
            expected_status = ("accepted", "failure", "capped", "accepted", "failure", "accepted")[line]
            if method == "policy" and prefix == "failure" and not r["continued"]:
                expected_status = "stopped"
            if status != expected_status:
                raise ValueError(f"Control failed: {r}")
            if method == "policy" and line in (4, 5) and r["continued"] != (line == 5):
                raise ValueError(f"Branch control failed: {r}")


def validate_single(goals, rows, tree):
    """Check single-command outcomes against paired reference trials."""
    if any(node[0] == len(FEATURES) - 1 for node in tree):
        raise ValueError("Cannot read prefix time in advance")
    methods = SINGLE
    headers = {g["line"]: g["header"] for g in goals}
    offsets = {g["line"]: g["offset"] for g in goals}
    headers.update(enumerate(CONTROLS))
    offsets.update(dict.fromkeys(range(len(CONTROLS)), goals[0]["offset"]))
    index = {(r["line"], r["method"], r["repeat"]): r for r in rows}
    expected = {(line, m, rep) for line in headers for m in methods for rep in range(REPEATS)}
    if len(index) != len(rows) or set(index) != expected:
        raise ValueError("Missing or repeated single-command trial")
    for (line, m, rep), r in index.items():
        feats = features_of(headers[line], 0) if m == "single" else {}
        allow = decision(CONTROL if line in (4, 5) else tree, feats) if feats else m == "fused"
        if (type(r["allowed"]) is not bool or r["allowed"] != allow or r["features"] != feats
                or any(type(r[k]) is not int for k in (
                    "position", "repeat", "line", "heartbeats", "decision_hb", "wall_ns", "cap"))
                or r["position"] != (methods.index(m) - offsets[line] - rep) % len(methods)
                or r["cap"] != (1 if line == 2 else 200000) or r["wall_ns"] <= 0
                or not 0 <= r["decision_hb"] < r["heartbeats"]
                or (r["decision_hb"] > 0) != (m == "single")):
            raise ValueError(f"Invalid action or cost: {r}")
        status = r["status"]
        if (status not in ("failure", "accepted", "capped")
                or (status == "capped") != (line == 2)
                or (status != "capped" and r["heartbeats"] > r["cap"] * 1000)
                or status != index[line, "fused" if allow else "prefix", 0]["status"]):
            raise ValueError(f"Unstable or censored single-command result: {r}")
        if line < len(CONTROLS):
            expected_status = ("accepted", "failure", "capped",
                               "accepted" if allow else "failure", "failure",
                               "accepted" if allow else "failure")[line]
            if status != expected_status:
                raise ValueError(f"Single-command control failed: {r}")


def measure(entry, tree, policy_digest, work, single=False):
    family, goals = entry["family"], entry["goals"]
    inputs, policy = work / "goals.json", work / "policy.json"
    inputs.write_text(json.dumps(goals), encoding="utf-8")
    policy.write_text(json.dumps(tree), encoding="utf-8")
    path = a2.MATHLIB / f"{family}.lean"
    module = "Mathlib." + family.replace("/", ".")
    process = subprocess.run(
        ["lake", "env", "lean", "-j1", "--run", "examples/StopBenchmark.lean",
         *(["--single"] if single else []), path, module, inputs, policy, str(REPEATS)], cwd=ROOT,
        env={**os.environ, "LEAN_NUM_THREADS": "1"},
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=240)
    if process.returncode or "PANIC" in process.stdout:
        raise RuntimeError(f"Instrumentation failed for {family}:\n{process.stdout[-1400:]}")
    rows = []
    for line in process.stdout.splitlines():
        if not line.startswith("A3 "):
            continue
        r = json.loads(line[3:])
        features = dict(zip(FEATURES, r["features"], strict=True)) if r["features"] else {}
        rows.append(dict(r, features=features, split=entry["split"], family=family,
                         source_sha256=entry["source_sha256"], policy_sha256=policy_digest))
    (validate_single if single else validate)(goals, rows, tree)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("split", choices=["manifest", "train", "val", "test"])
    parser.add_argument("--single", action="store_true", help="also charge the choice on cheap successes")
    parser.add_argument("--policy", type=Path)
    parser.add_argument("--out", type=Path, help="output directory")
    args = parser.parse_args()
    if args.split == "manifest":
        for entry in manifest():
            print(json.dumps(entry, ensure_ascii=False))
        return
    if args.out is None:
        parser.error("Specify --out DIRECTORY")
    if args.split == "test" and not args.policy:
        parser.error("Specify the frozen --policy TREE.json on test")
    encoded = args.policy.read_bytes() if args.policy else json.dumps(ALWAYS).encode()
    tree = json.loads(encoded)
    validate_tree(tree)
    digest = sha256(encoded).hexdigest()
    observations = []
    with TemporaryDirectory() as work:
        for entry in manifest():
            if entry["split"] != args.split:
                continue
            rows = measure(entry, tree, digest, Path(work), args.single)
            outcomes = Counter(r["status"] for r in rows if r["line"] >= len(CONTROLS)
                               and r["method"] == ("single" if args.single else "policy")
                               and r["repeat"] == 0)
            print(entry["family"], outcomes, flush=True)
            observations.extend(rows)
    args.out.mkdir(parents=True, exist_ok=True)
    for suffix in ("", "_controls"):
        mode = "single" if args.single else "a3"
        path = args.out / f"{mode}_{args.split}{suffix}.jsonl"
        with path.open("w", encoding="utf-8") as out:
            for row in observations:
                if (row["line"] < len(CONTROLS)) == bool(suffix):
                    print(json.dumps(row, sort_keys=True), file=out)
        print(path)


if __name__ == "__main__":
    main()
