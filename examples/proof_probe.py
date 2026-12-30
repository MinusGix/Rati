"""Does a tactic selector have room to help on real statements?

Run from the Rati checkout after building Mathlib.Data.Finset.Card.
This is a feasibility check on one pinned source file. It never rewrites
Mathlib or substitutes an attempt for an original proof. It measures which
tactics close goals, not whether the underlying statements are true.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / ".lake/packages/mathlib/Mathlib/Data/Finset/Card.lean"
DIGEST = "300b99474dc58cca9b8724362a1a4673a217b2c66a0a7153ccc8eeb684ab51fa"
# A fixed sample of simple one-line headers, not a general Lean parser.
HEADER = re.compile(r"^(?:@\[.*?\] )?(?:theorem|lemma) \S+((?: [({\[].*[)}\]])?) : (.+?) :=")
METHODS = {"rfl": "rfl", "simp": "simp", "grind": "grind", "cascade": "(first | rfl | grind)"}


def probes(key, args, goal):
    # The left branch must completely solve the original proposition. Lean
    # rolls back its trace on failure. The right branch only records a miss.
    return "".join(f"""set_option maxHeartbeats 200000 in
example{args} : ({goal}) ∨ True := by
  first
  | trace "probe {key} {name} 1"
    left
    solve | {tactic}
  | trace "probe {key} {name} 0"
    exact Or.inr True.intro

""" for name, tactic in METHODS.items())


def instrument():
    data = SOURCE.read_bytes()
    if sha256(data).hexdigest() != DIGEST:
        raise ValueError("Different Mathlib source. Review the sampling rule before comparing.")
    lines = data.decode().splitlines()
    insertions, keys = {}, []
    for i, line in enumerate(lines):
        match = HEADER.match(line)
        if not match or line.count(" :=") != 1:
            continue
        j = i
        while j and lines[j - 1].startswith("@[") and lines[j - 1].endswith("]"):
            j -= 1
        if j and lines[j - 1].endswith(("-/", " in")):
            continue  # Leave nearby documentation and scoped commands attached.
        keys.append(str(i + 1))
        insertions[j] = probes(keys[-1], *match.groups())
    if len(keys) != 87 or len(insertions) != len(keys):
        raise ValueError(f"Unexpected sample size {len(keys)}")
    # Check both directions of the trace convention in the same module.
    first = min(insertions)
    insertions[first] = (probes("yes", "", "(1 : ℕ) = 1") + probes("no", "", "False")
                         + insertions[first])
    return keys, "".join(insertions.get(i, "") + s + "\n" for i, s in enumerate(lines))


def run():
    keys, source = instrument()
    with TemporaryDirectory() as temp:
        path = Path(temp) / "CardProbe.lean"
        path.write_text(source, encoding="utf-8")
        process = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if process.returncode:
        raise RuntimeError(process.stdout)
    outcomes = {}
    for line in process.stdout.splitlines():
        if line.startswith("probe "):
            _, key, name, bit = line.split()
            if (key, name) in outcomes or bit not in ("0", "1"):
                raise ValueError(f"Invalid or duplicate result {line}")
            outcomes[key, name] = int(bit)
    expected = {(k, m) for k in keys + ["yes", "no"] for m in METHODS}
    if set(outcomes) != expected:
        raise ValueError("Incomplete or unexpected tactic results")
    if any(outcomes["yes", m] != 1 or outcomes["no", m] != 0 for m in METHODS):
        raise ValueError("Trace control failed")
    return {int(k): tuple(outcomes[k, m] for m in METHODS) for k in keys}


if __name__ == "__main__":
    rows = run()
    print(f"{len(rows)} goals. Both trace controls passed.")
    print(*METHODS, "  count")
    for row, count in sorted(Counter(rows.values()).items()):
        print(*row, "   ", count)
    print("Best fixed single tactic", max(map(sum, list(zip(*rows.values()))[:3])))
    print("Best single tactic per goal in hindsight", sum(max(row[:3]) for row in rows.values()))
    print("Fixed two-tactic cascade", sum(row[3] for row in rows.values()))
