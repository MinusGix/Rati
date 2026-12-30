"""Metered requests with an irreversible one-time purchase and independent controls."""
from collections.abc import Callable
from dataclasses import dataclass
from concurrent.futures import ThreadPoolExecutor
import json
import os
from statistics import median
import subprocess

if __package__:
    from . import purchase_benchmark as p
else:
    import purchase_benchmark as p

b = p.b


def account(rows, expected):
    """Reconstruct the bill including inspections on skipped requests."""
    active, labels, accepted, used, primary, constrained = [], [], [], [], [], []
    first = None
    for i, (r, (action, label)) in enumerate(zip(rows, expected, strict=True), 1):
        report = r["primary"]
        if label is not None:
            labels.append(label)
        if action:
            active.append(i)
        buy = first is None and action == 2
        if buy:
            first = i
        b.require(r["action"] == action and r["paid"] is (first is not None)
                  and r["label"] == label and (r["setup"] > 0) == buy
                  and (r["fee"] > 0) == (label is not None), "Unapproved action or charge")
        p.check_receipt(report, action == 2)
        b.require(all(b.nat(r[k]) for k in ("work", "fee", "setup")) and
                  r["work"] >= r["setup"] + r["fee"] + report["work"], "Unpaid activation")
        status = report["status"]
        primary.append(status)
        if status == "accepted":
            accepted.append(i)
        if status in ("depth", "capped"):
            constrained.append([i, "primary", status])
        if report["used"]:
            used.append(i)
    return (dict(primary=primary, constrained=constrained, used=used, accepted=accepted,
                 purchase=first, labels=labels, active=active),
            {k: sum(r[k] for r in rows) for k in ("work", "fee", "setup")})


def decode(case, model, rows, names, reconstruct):
    goals = case["plan"]["goals"]
    n = len(names)
    b.require(len(rows) == (len(goals)-1)*n*n+1 and rows[-1] == dict(verified=len(goals)),
              "Missing trial or source check")
    stream = iter(rows)
    grouped = [[[] for _ in names] for _ in names]
    for index in range(1, len(goals)):
        for rep in range(n):
            for pos in range(n):
                arm = (rep+pos+index) % n
                r = next(stream)
                b.require((r["index"], r["arm"], r["rep"], r["position"]) == (index, arm, rep, pos),
                          "Incorrect activation rotation")
                grouped[arm][rep].append(r)
    arms = {}
    for i, name in enumerate(names):
        copies = [reconstruct(model, name, goals, seq) for seq in grouped[i]]
        flags = copies[0][0]
        b.require(all(f == flags for f, _ in copies), f"Outcome drift on {name}")
        charges = {k: round(median(c[k] for _, c in copies)) for k in copies[0][1]}
        commands = [round(median(r["primary"]["work"] for r in same))
                    for same in zip(*grouped[i], strict=True)]
        arms[name] = dict(flags, **charges, commands=commands,
                          trials=[c["work"] for _, c in copies])
    return arms


def check_controls(arms, reference):
    """The selected action must give the exact independently replayed proof outcome."""
    for name, a in arms.items():
        for j, status in enumerate(a["primary"], 1):
            active = j in a["active"]
            key = ("pass" if name in ("matched", "shadow") else "buy") if active else "direct"
            ref = reference[key]
            b.require(status == ref["primary"][j-1] and
                      (j in a["used"]) == (j in ref["used"]), "Counterfactual proof drift")


@dataclass(frozen=True)
class Runner:
    program: str
    validate: Callable
    decode: Callable

    def files(self, case, model):
        self.validate(model)
        inputs, args = p.files(case["plan"], ())
        return {**inputs, "models.json": b.dump(model)}, args

    def read_block(self, out, case, model):
        inputs, _ = self.files(case, model)
        log = out / "trials.jsonl"
        b.require(set(out.iterdir()) == {log, *(out / k for k in inputs)}
                  and all((out / k).read_text() == v for k, v in inputs.items()), "Input mismatch")
        rows = [json.loads(s) for s in log.read_text().splitlines()]
        return dict(family=case["family"], group=case["group"], digest=b.sha(log),
                    arms=self.decode(case, model, rows), lines=[g["line"] for g in case["plan"]["goals"][1:]])

    def collect(self, root, case, model):
        out = root / case["family"].replace("/", ".")
        if (out / "trials.jsonl").exists():
            self.read_block(out, case, model)
            print("Verified", out.name, flush=True)
            return
        inputs, args = self.files(case, model)
        out.mkdir(parents=True, exist_ok=False)
        for k, text in inputs.items():
            (out / k).write_text(text)
        cmd = ["lake", "env", "lean", "-j1", "--run", self.program,
               str(out.resolve()), *map(str, args)]
        proc = subprocess.run(cmd, cwd=b.ROOT, env=dict(os.environ, LEAN_NUM_THREADS="1"),
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if proc.returncode:
            (out / "error.log").write_text(proc.stdout)
            raise RuntimeError(f"{out.name}: {proc.stdout[-1200:]}")
        rows = [json.loads(s[3:]) for s in proc.stdout.splitlines() if s.startswith("C1 ")]
        (out / "trials.jsonl").write_text("".join(map(b.dump, rows)))
        self.decode(case, model, rows)
        print("Checked", out.name, flush=True)

    def measure(self, out, cases, model, jobs):
        b.require(jobs > 0, "Need a worker")
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            list(pool.map(lambda c: self.collect(out, c, model), cases))

    def load(self, out, cases, model, reference):
        b.require(set(out.iterdir()) == {out / c["family"].replace("/", ".") for c in cases},
                  "Missing or unexpected block")
        rows = []
        for c, r in zip(cases, reference, strict=True):
            row = self.read_block(out / c["family"].replace("/", "."), c, model)
            b.require(row["family"] == r["family"], "Control block mismatch")
            check_controls(row["arms"], r["arms"])
            rows.append(row)
        return rows
