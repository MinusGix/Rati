"""Audit the two development worlds and check both critics at nine horizons.

    lake build examples.QuoteLearning examples.QuoteCertificate
    python3 -B examples/quote_study.py demo
    python3 -B examples/quote_study.py write RESULTS
    python3 -B examples/quote_study.py verify RESULTS

'write' and 'verify' also use both raw training replays under RESULTS.
The demo uses only the two ledgers in examples/ActivationQuotes.lean.
"""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

if __package__:
    from . import quote_descent as critic
else:
    import quote_descent as critic


ROOT = Path(__file__).resolve().parents[1]
CHECK = ("lake", "env", "lean", "-j1", "--run", "examples/QuoteCertificate.lean")
RULES = ("proportional", "priority", "reverse")


def record(path, result, create):
    text = json.dumps(result, default=str, sort_keys=True, separators=(",", ":")) + "\n"
    if create:
        with path.open("x", encoding="utf-8") as f:
            f.write(text)
    elif path.read_text(encoding="utf-8") != text:
        raise ValueError(f"Different recomputed trace in {path.name}")
    return path


def negative(audit, sample):
    """An impossible price guarantee must fail on the first step."""
    with TemporaryDirectory() as scratch:
        data = json.loads(sample.read_text())
        data["steps"][0]["robust"] = "1"
        path = record(Path(scratch) / "bad.json", data, True)
        trial = run([*CHECK, audit, path], cwd=ROOT, text=True, capture_output=True)
        if trial.returncode == 0 or "Invalid certificate at step 1" not in trial.stdout+trial.stderr:
            raise ValueError("Expected rejection of inflated profit at step 1")
        print("Inflated profit rejected", flush=True)

def projection(audit):
    """Two-row certificate. The price scale is 500 configured heartbeats per file."""
    (a, b), v = audit["rows"], audit["hybrid"]
    axis = [x-y for x, y in zip(a, b, strict=True)]
    q = sum(x*x for x in axis)
    if not 0 < q <= 1:
        raise ValueError("The two-row rate requires separation in (0,1]")
    p = sum((x-y)*r for x, y, r in zip(v, b, axis, strict=True))/q
    if not 0 <= p <= 1:
        raise ValueError("Orthogonal projection outside the segment")
    z = tuple(x+p*r for x, r in zip(b, axis, strict=True))
    for row in (a, b):
        if sum((x-y)*(r-y) for x, y, r in zip(v, z, row, strict=True)) > 0:
            raise ValueError("Invalid supporting normal")
    # Charge 12.5 to the narrower purchase as a separate sensitivity check.
    # The margin is intercept - slope * (first-row weight).
    intercept, slope = b[2]-b[3], axis[3]-axis[2]
    if slope <= 0:
        raise ValueError("First row should favor Union relative to Right")

    def threshold(fee):
        def wins(t):
            upper = p+(1-p)*(1-(1-q)**t)/(t*q)
            return fee < intercept-slope*upper
        if not wins(1024):
            return None
        lo, hi = 0, 1024
        while lo+1 < hi:
            middle = (lo+hi)//2
            if wins(middle):
                hi = middle
            else:
                lo = middle
        return hi

    return p, z, threshold(F(0)), threshold(F(1, 40))


def compare(trial, audit, z):
    """Check the observed bounds without treating floats as exact updates."""
    tau = trial["tau"]
    a, b = audit["rows"]
    for step in trial["steps"]:
        t = step["t"]
        if step["robust"] < max(0, step["upper"]-tau)**2 - F(32, t):
            raise ValueError(f"Missed the computed correction bound at step {t}")
        if not tau:
            w, u = step["weights"]
            sq = sum((w*x+u*y-r)**2 for x, y, r in zip(a, b, z, strict=True))
            if sq > F(7, t):
                raise ValueError(f"Missed the squared projection bound at step {t}")


def panel(dest, create, root=None):
    key = root.name if root else "pilot"
    data = critic.audit.demo(root)
    audit = record(dest / f"{key}.json", data, create)
    p, z, original, priced = projection(data)
    print(f"{key} training weight by uniform error {float(data['weights'][0]):.5%}, "
          f"by squared error {float(p):.5%}, first guaranteed Right at {original}, "
          f"with surcharge at {priced}", flush=True)
    samples = []
    for percent in ((0,) if root else (0, 1, 5)):
        for rule in RULES:
            trial = critic.demo(root, F(percent, 100), priority=rule != "proportional",
                                reverse=rule == "reverse")
            compare(trial, data, z)
            path = dest / f"{key}-{percent}-{rule}.json"
            samples.append(record(path, trial, create))
            s = trial["steps"][-1]
            print(f"{key:8} {rule:13} {percent}%  {float(s['lower']):.7f}  "
                  f"{float(s['upper']):.7f}  {float(s['robust']):+.7f}  "
                  f"{float(s['theorem_lower']):+.7f}  {s['switch']}", flush=True)
    run([*CHECK, audit, *samples], cwd=ROOT, check=True)
    if root is None:
        negative(audit, samples[0])


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("action", choices=("demo", "write", "verify"))
    parser.add_argument("directory", nargs="?", type=Path)
    args = parser.parse_args()
    if (args.action == "demo") == bool(args.directory):
        parser.error("Supply the results directory only for write or verify")
    print("Panel    Rule         Tau  Distance bounds        Floor       Reference   Switch",
          flush=True)
    if not args.directory:
        with TemporaryDirectory() as scratch:
            panel(Path(scratch), True)
        return
    create = args.action == "write"
    root = args.directory.resolve()
    dest = root / "quote-runs"
    if create:
        dest.mkdir()
    panel(dest, create)
    for i in (1, 2):
        panel(dest, create, root / f"replay{i}")


if __name__ == "__main__":
    main()
