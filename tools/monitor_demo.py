#!/usr/bin/env python3
"""Real input for the monitor: two small models of characters read text of this repository.

    python3 tools/monitor_demo.py OUTDIR
    lake build monitor
    .lake/build/bin/monitor OUTDIR/lean.csv

One model has learned from prose in `docs/`, and one from Lean code without comments. Both predict the
next character from the last four. The files are read from a fixed commit, so the numbers in
`docs/threads/MARKETS_IN_GENERAL.md` stay the same. No external dependencies.

    lean.csv      Lean files with their comments: the models are right in turns
    docs.csv      other docs: mostly prose, with pieces that look like code
    average.csv   characters drawn from the average of the two models: they are right both at once
    prose.csv     characters drawn from the prose model: one idea is right throughout
"""
import collections
import pathlib
import random
import re
import subprocess
import sys

COMMIT = "1ad8fbb"
ROOT = pathlib.Path(__file__).resolve().parent.parent
ORDER = 4
LETTERS = [chr(i) for i in range(32, 127)] + ["\n", None]  # `None` is every other character.
INDEX = {c: i for i, c in enumerate(LETTERS)}
SIZE = len(LETTERS)


def git(*args):
    return subprocess.run(["git", "-C", str(ROOT), *args], check=True, capture_output=True).stdout


def read(*paths):
    return "".join(git("show", f"{COMMIT}:{p}").decode(errors="ignore") for p in paths)


def files(folder, ending):
    names = git("ls-tree", "--name-only", COMMIT, folder + "/").decode().split("\n")
    return sorted(n for n in names if n.endswith(ending))


def encode(text):
    return [INDEX.get(c, SIZE - 1) for c in text]


class Model:
    """Counts what follows the last 0 to 4 characters, and mixes these counts (Witten and Bell)."""

    def __init__(self, text):
        self.counts = [collections.defaultdict(collections.Counter) for _ in range(ORDER + 1)]
        xs = encode(text)
        for i, x in enumerate(xs):
            for k in range(min(ORDER, i) + 1):
                self.counts[k][tuple(xs[i - k:i])][x] += 1

    def chances(self, past, wanted=range(SIZE)):
        out = [1 / SIZE] * len(wanted)
        for k in range(min(ORDER, len(past)) + 1):
            seen = self.counts[k].get(tuple(past[len(past) - k:]))
            if not seen:
                break
            total, kinds = seen.total(), len(seen)
            out = [(seen[x] if x in seen else 0) / (total + kinds) + kinds * p / (total + kinds)
                   for x, p in zip(wanted, out)]
        return [0.999 * p + 0.001 / SIZE for p in out]  # No chance is 0.


def draw(chances, length, seed):
    rng, xs = random.Random(seed), []
    for _ in range(length):
        xs.append(rng.choices(range(SIZE), chances(xs[-ORDER:]))[0])
    return xs


def main():
    out = pathlib.Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    docs = files("docs", ".md")
    held_out = docs[::9]
    plain = re.sub(r"`[^`]*`|\$[^$]*\$|\|.*", "", read(*(d for d in docs if d not in held_out)))
    code = read(*files("Rati/Bargaining", ".lean"), *files("Rati/Physics", ".lean"))
    code = re.sub(r"--.*", "", re.sub(r"/-.*?-/", "", code, flags=re.S))
    models = Model(plain[:900000]), Model(code[:900000])

    def average(past):
        return [(p + q) / 2 for p, q in zip(*(m.chances(past) for m in models))]

    streams = {
        "lean": encode(read(*(f"Rati/Market/{f}.lean" for f in ("Asking", "Shocks", "Caution")))),
        "docs": encode(read(*held_out)[:60000]),
        "average": draw(average, 20000, 1),
        "prose": draw(models[0].chances, 20000, 2),
    }
    for name, xs in streams.items():
        with open(out / f"{name}.csv", "w") as f:
            f.write("prose,code\n")
            for i, x in enumerate(xs):
                past = xs[max(0, i - ORDER):i]
                f.write(",".join(repr(m.chances(past, [x])[0]) for m in models) + "\n")
        print(f"{out / name}.csv: {len(xs)} characters")


if __name__ == "__main__":
    main()
