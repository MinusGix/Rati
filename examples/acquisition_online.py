"""Optimal randomized purchase date when the prover never learns the horizon.

The possible list of signed gains is known, its stopping point is not.
A buyer can skip uses and pays only on the first activation. The opponent
chooses a prefix privately, before seeing the buyer's coin. Also evaluate
a stronger opponent that sees actions and can stop as soon as it sees a
purchase. These are per-file opportunity costs, not trained predictions.

    python3 -B examples/acquisition_online.py demo
    python3 -B examples/acquisition_online.py write STUDY
    python3 -B examples/acquisition_online.py verify STUDY
"""
import argparse
from fractions import Fraction as Q
from itertools import accumulate
import json
from math import lcm
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import acquisition_horizon as horizon
else:
    import acquisition_horizon as horizon

b, ex, p = horizon.b, horizon.ex, horizon.p
METHODS = ("observed", "equal_misses", "equal_outcomes")


def strategies(c, g):
    """Buyer CDF and adversary mass function, in request order.

    CDF entry i is the chance of having bought by the end of request i
    on a run reaching it. The last entry can be less than one. At an
    unprofitable date the buyer can always wait.
    """
    prefix = list(accumulate(g, initial=0))
    n, d = len(g), prefix[-1]-c
    cdf = [Q(0)]*n
    survival = [Q(1)]*n
    if d > 0:
        # Critical prefixes end before the fee has been repaid and
        # begin with enough value left to justify paying it in full.
        m = sum(prefix[i+1] < c and prefix[i] < d for i in range(n))
        if m == 0:
            cdf = [Q(1)]*n
        else:
            # At the last critical date equalize its loss with the
            # final loss. Propagate equality to each earlier endpoint.
            q = min(prefix[m], d)
            cdf[m-1] = Q(q, c-prefix[m]+q)
            for i in range(m-1, 0, -1):
                cdf[i-1] = cdf[i] * Q(c-g[i], c)
            tail = prefix[-1]-prefix[m]
            cdf[m:] = [Q(1) if tail > c else cdf[m-1]]*(n-m)
            # Make all the critical purchase dates equally attractive.
            # The last step also accounts for never buying if tail <= c.
            for i in range(m-1):
                survival[i+1] = survival[i]*Q(c-g[i], c)
            survival[m:] = [survival[m-1]*Q(c-g[m-1], min(c, tail))]*(n-m)
        # Defer mass on initial zeros until the first profitable use.
        for i, gain in enumerate(g):
            if gain:
                break
            cdf[i] = Q(0)
    mass = [x-y for x, y in zip(survival, survival[1:]+[0], strict=True)]
    return cdf, mass


def evaluate(c, g, cdf, mass):
    """Check the upper and lower bounds using the entire regret matrix.

    Column j is the first purchase date, with the last column denoting
    never. Row i is the last request. A single adaptive stopping rule
    achieves each column maximum after observing the date of purchase.
    """
    n = len(g)
    b.require(n and len(cdf) == len(mass) == n and 0 <= cdf[0] and cdf[-1] <= 1
              and cdf == sorted(cdf) and min(mass) >= 0 and sum(mass) == 1, "Invalid lottery")
    prob = [v-u for u, v in zip([0]+cdf, cdf+[1], strict=True)]
    prefix = list(accumulate(g, initial=0))
    loss = [[max(0, s-c) - (s-prefix[j]-c if j < t else 0)
             for j in range(n+1)] for t, s in enumerate(prefix[1:], 1)]
    columns = list(zip(*loss, strict=True))
    pure = [max(z) for z in columns]
    b.require(pure == [z[min(j, n-1)] for j, z in enumerate(columns)], "Adaptive stop failed")

    def mean(z, weights):
        return sum(v*w for v, w in zip(z, weights, strict=True) if w)

    upper = max(mean(z, prob) for z in loss)
    lower = min(mean(z, mass) for z in columns)
    b.require(0 <= lower == upper <= min(pure), "Unmatched purchase and stopping strategies")
    # A deterministic optimum might tie at a zero date. Prefer to wait.
    date = next(i+1 for i, v in enumerate(pure)
                if v == min(pure) and (i == n or g[i]))
    return upper, min(pure), date


def solve(setup, gross):
    b.require(b.nat(setup) and gross and all(type(z) is int for z in gross), "Invalid gain path")
    g = [max(0, z) for z in gross]
    cdf, mass = strategies(setup, g)
    risk, deterministic, date = evaluate(setup, g, cdf, mass)
    _, values = horizon.advantages(setup, gross)
    first = horizon.minimax(values[0], values[-1])[1]
    first_gain = next((z for z in g if z), 0)
    b.require(first <= risk and (risk > 0) == (0 < first_gain < setup < sum(g))
              and all(z or cdf[i] == (cdf[i-1] if i else 0) for i, z in enumerate(g)),
              "Inconsistent online risk")
    scale = lcm(*(x.denominator for x in (*cdf, *mass, risk)))
    witness = dict(setup=setup, gains=g, scale=scale, cdf=[int(z*scale) for z in cdf],
                   mass=[int(z*scale) for z in mass], risk=int(risk*scale),
                   pure=deterministic, date=date)
    result = dict(online=str(risk), first=str(first), pure=deterministic, date=date)
    return result, witness


def record(info, paths, certificates, seen):
    """Median first, then every pair of control rotations for that work rule."""
    row = dict(split=info["split"], lines=info["lines"], source=info["source"])
    offset = 0
    for name in METHODS:
        lower = info[name]["flexible"]
        count = lower["rotations"] + 1
        runs = paths[offset:offset+count]
        offset += count
        ref, values = [], []
        for item in runs:
            key = item["setup"], tuple(item["gross"])
            if key not in seen:
                result, witness = solve(*key)
                seen[key] = len(certificates), result
                certificates.append(witness)
            index, result = seen[key]
            ref.append(index)
            values.append(result)
        b.require(values[0]["first"] == lower["regret"] and len(ref) == count,
                  "Inconsistent first-move measurement")
        rotations = [Q(v["online"]) for v in values[1:]]
        row[name] = dict(values[0], cases=ref,
                         positive=sum(z > 0 for z in rotations),
                         strictly_higher=sum(Q(v["online"]) > Q(v["first"]) for v in values[1:]),
                         minimum=str(min(rotations)), maximum=str(max(rotations)))
    b.require(offset == len(paths), "Unexpected number of control rotations")
    return row


def stream(root, run):
    paths = []
    previous = json.loads((root / f"horizon-{run}.json").read_bytes())["files"]
    replay = root / f"replay{run}"
    for label in ("anchors", "dev", *horizon.trial.PANELS):
        for family, info in horizon.panel(replay, label, paths):
            b.require(info == previous.pop(family), "Horizon ledger changed")
            yield family, info, tuple(paths)
            paths.clear()
    b.require(not previous, "Missing prior file")
    if __package__:
        from . import inspection_blocks
    else:
        import inspection_blocks
    folder = replay / "inspection"
    manifest = json.loads((folder / "results.json").read_bytes())["controls"]
    for entry in p.load(folder / "controls", inspection_blocks.cases()):
        family = entry["family"]
        b.require(entry["digest"] == manifest.pop(family), "Changed second-ranked file")
        info = horizon.rotation(entry, folder / "controls", p.FIXED, None, paths)
        yield family, dict(info, split="second", source=entry["digest"]), tuple(paths)
        paths.clear()
    b.require(not manifest, "Missing second-ranked file")


def summarize(files):
    def statistics(rows):
        online = [Q(z["online"]) for z in rows]
        first = [Q(z["first"]) for z in rows]
        return dict(files=len(rows), positive=sum(z > 0 for z in online),
                    first_positive=sum(z > 0 for z in first),
                    strictly_higher=sum(x > y for x, y in zip(online, first, strict=True)),
                    all_pairs=sum(Q(z["minimum"]) > 0 for z in rows),
                    mean_online=str(sum(online)/len(rows)), mean_first=str(sum(first)/len(rows)),
                    mean_pure=str(Q(sum(z["pure"] for z in rows), len(rows))))

    names = sorted({v["split"] for v in files.values()})
    return {name: {k: statistics([t[k] for t in files.values() if t["split"] == name])
                   for k in METHODS} for name in names}


def certify(path, certificates):
    b.require(certificates and all(c["setup"] > 0 for c in certificates), "Positive fee required")
    command = ["lake", "env", "lean", "-j1", "--run", "examples/OnlineCertificate.lean",
               str(path.resolve())]
    proc = subprocess.run(command, cwd=b.ROOT, capture_output=True, text=True)
    b.require(not proc.returncode, proc.stderr+proc.stdout)
    b.require(json.loads(proc.stdout) == dict(checked=len(certificates),
              positive=sum(c["risk"] > 0 for c in certificates)), "Different lottery results")


def process(root, run, create):
    files, certificates, seen = {}, [], {}
    for family, info, paths in stream(root, run):
        b.require(family not in files, "Repeated online file")
        files[family] = record(info, paths, certificates, seen)
    summary = summarize(files)
    path = root / f"online-cases-{run}.json"
    ex.persist(path, certificates, create)
    certify(path, certificates)
    ex.persist(root / f"online-{run}.json", dict(summary=summary, files=files), create)
    print("Measurement", run, len(files), "files,", len(certificates), "purchase lotteries")
    for label, s in summary.items():
        print(label, "positive risk with revelation, hidden horizon, equal outcomes",
              s["observed"]["first_positive"], s["observed"]["positive"],
              s["equal_outcomes"]["positive"])


def demo():
    # The first gain being zero can hide all remaining difficulty when
    # the remaining horizon is disclosed immediately after the decision.
    paths = [(3, [1]*6), (3, [-1, 1, 1, 4]), (3, [3, -1, 2])]
    certs = []
    for c, gross in paths:
        v, w = solve(c, gross)
        print("Setup", c, "possible sequence", gross)
        print("  First decision", v["first"], "online", v["online"], "adaptive", v["pure"])
        for k in ("cdf", "mass"):
            print(" ", k, *[str(Q(x, w["scale"])) for x in w[k]])
        certs.append(w)
    with TemporaryDirectory() as d:
        path = Path(d) / "online.json"
        ex.persist(path, certs, True)
        subprocess.run(["lake", "build", "examples.OnlineCertificate"], cwd=b.ROOT, check=True)
        certify(path, certs)
    print("Lean verified both lotteries for every example")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("demo", "write", "verify"))
    parser.add_argument("root", nargs="?", type=Path)
    args = parser.parse_args()
    if (args.action == "demo") == bool(args.root):
        parser.error("Supply a study directory for write or verify only")
    if args.action == "demo":
        demo()
    else:
        for run in (1, 2):
            process(args.root, run, args.action == "write")


if __name__ == "__main__":
    main()
