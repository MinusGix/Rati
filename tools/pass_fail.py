#!/usr/bin/env python3
"""Ask the monitor what a log of passes and failures depends on.

  python3 tools/pass_fail.py LOG.csv --outcome result --bad failed,error [--group job]

LOG.csv has a line with names and then one line for each run, IN THE ORDER IN WHICH THEY RAN. All
other columns are questions: things that were known before the run, such as the machine, the branch
or the hour. Leave out with --skip what was only known afterwards, such as the duration.

No model of the failures is needed. Two ideas are made up: "it fails 0.1 % of the time" and
"99.9 %". Their mixes cover every steady rate between them.

Runs in one job often fail together. Then they are fewer pieces of evidence than they seem, and
luck in a few jobs can look like a rule. So name the column with the job as --group. The runs of a
job are then put next to each other, and a question has to say more than where a job begins. As each
job may have its own rate, there are then six ideas, from 0.1 % to 99.9 %. More ideas need more
runs, because there is more to learn about each answer. Choose others with --rates.

Build the monitor first with `lake build monitor`. It says what predicts failures, and not why.
"""
import argparse, collections, csv, os, re, subprocess, sys

RATES = [0.001, 0.999]
RATES_IN_JOBS = [0.001, 0.01, 0.1, 0.5, 0.9, 0.999]
MONITOR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../.lake/build/bin/monitor")


def word(x):
    return re.sub(r"[\s,]+", "_", str(x).strip()) or "none"


def is_number(x):
    try:
        return abs(float(x)) < float("inf")
    except ValueError:
        return False


def table(bad, questions, group=None, rates=None):
    """The input for the monitor. `bad` says for each run if it failed, and `questions` maps names
    to answers. A name that begins with # holds numbers. `group` names the job of each run."""
    rates = rates or (RATES_IN_JOBS if group else RATES)
    line = {b: ",".join(f"{r if b else 1 - r:.6g}" for r in rates) for b in (False, True)}
    names = [f"{100 * r:g}%" for r in rates]
    names += [n if n[0] == "#" else "?" + word(n) for n in questions]
    columns = list(questions.values())
    if group:
        names.append("@job")
        columns.append(group)
    return "\n".join([",".join(names)] + [",".join([line[b], *(word(c[i]) for c in columns)])
                                          for i, b in enumerate(bad)]) + "\n"


def ask(bad, questions, group=None, rates=None, bits="10", monitor=MONITOR):
    """Runs the monitor. Returns what it prints, the questions it found, and if it is certain."""
    out = subprocess.run([monitor, "--bits", bits], input=table(bad, questions, group, rates),
                         capture_output=True, text=True)
    if out.returncode not in (0, 1):
        sys.exit(out.stderr or out.stdout)
    found = re.search(r"^Found: (.*)$", out.stdout, re.M)
    found = re.findall(r"(\S+) \([+-]?\d+ bits\)", found[1]) if found else []
    return out.stdout, found, "\nCERTAIN" in out.stdout


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    p.add_argument("log")
    p.add_argument("--outcome", required=True, help="the column that says how the run ended")
    p.add_argument("--bad", required=True, help="what it says after a failure, separated by commas")
    p.add_argument("--group", help="the column that says which runs belong together")
    p.add_argument("--skip", default="", help="columns to leave out, separated by commas")
    p.add_argument("--rates", help="rates of failure to start from, such as 0.001,0.1,0.999")
    p.add_argument("--bits", default="10", help="certain means: wrong with at most 1 in 2^BITS")
    a = p.parse_args()
    rates = [float(x) for x in a.rates.split(",")] if a.rates else None
    if rates and (len(rates) < 2 or not all(0 < r < 1 for r in rates)):
        sys.exit("--rates needs at least two rates between 0 and 1")
    with open(a.log, newline="") as f:
        rows = list(csv.DictReader(f))
    if not rows:
        sys.exit("the log is empty")
    skip = {a.outcome, a.group, *a.skip.split(",")} - {None, ""}
    for c in skip - set(rows[0]):
        sys.exit(f"there is no column {c}")
    group = None
    if a.group:
        first = {}
        for r in rows:
            first.setdefault(r[a.group], len(first))
        rows.sort(key=lambda r: first[r[a.group]])
        group = [r[a.group] for r in rows]
    bad = [r[a.outcome] in a.bad.split(",") for r in rows]
    if not any(bad):
        sys.exit(f"no run has one of the outcomes {a.bad} in the column {a.outcome}")
    questions = {}
    for c in rows[0]:
        if c not in skip:
            x = [r[c] or "" for r in rows]
            many = len(set(x)) > 12 and all(is_number(v) for v in x)
            questions["#" + word(c) if many else c] = x
    text, found, _ = ask(bad, questions, group, rates, a.bits)
    print(f"{sum(bad)} of {len(bad)} runs failed.\n")
    print(text)
    if found:
        by = {word(n).lstrip("#"): v for n, v in questions.items()}
        count = collections.defaultdict(lambda: [0, 0])
        for i, b in enumerate(bad):
            k = count[tuple(word(by[q][i]) for q in found)]
            k[0] += b
            k[1] += 1
        often = sorted(count.items(), key=lambda x: -x[1][1])[:20]
        print("How often it failed, for the answers with the most runs:")
        for k, (b, n) in sorted(often, key=lambda x: -x[1][0] / x[1][1]):
            print(f"  {b / n:6.1%}  {b:5d} of {n:<6d}", ", ".join(map(" ".join, zip(found, k))))


if __name__ == "__main__":
    main()
