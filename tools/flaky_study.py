#!/usr/bin/env python3
"""The monitor on real test runs, next to what the authors of a study found in them.

  python3 tools/flaky_study.py FOLDER tests|shuffled|projects

Silva and others ran the tests of 52 projects 300 times in each of 16 settings that limit the CPU,
the memory, the disk or the network ("The Effects of Computational Resources on Flaky Tests",
https://arxiv.org/abs/2310.12132). FOLDER is their unpacked archive `Analysis and Processed Test
Results.tgz` from https://zenodo.org/records/13711427 (CC BY 4.0, not included here).

  tests      each of their 608 flaky tests: do the limits matter? The archive only has the counts,
             so the runs are put in a random order, as if they had nothing to do with each other.
  shuffled   the same after the failures have been dealt out at random: nothing is to be found.
  projects   whole runs of a project, by job: does a run end in an unusual way? Here the archive
             says which ten runs were one job.
"""
import collections
import concurrent.futures
import csv
import random
import sys

from pass_fail import ask

LIMITS = {"CPU": "cpu", "Mem": "memory", "Blkio": "disk", "Net": "network"}
# These were left out in the study, too.
LEFT_OUT = {"c4904af", "ae28c3d", "185ab60", "675d6aeb", "b19048b7", "ac7204ab", "fa3909c"}


def limits(setting):
    everything, nothing = setting[:2] == "16", setting[:2] == "01"
    return ["limited" if everything or k in setting and not nothing else "free" for k in LIMITS]


def questions(settings):
    return dict(zip(LIMITS.values(), zip(*map(limits, settings))))


def read(folder, name):
    with open(f"{folder}/{name}", newline="") as f:
        return list(csv.DictReader(f))


def tests(folder, shuffled):
    count = collections.defaultdict(dict)
    for r in read(folder, "results-java.csv"):
        if r["sha"] not in LEFT_OUT and r["throttConf"] < "17":
            count[r["project"], r["module"], r["classname"] + "#" + r["methodname"]][
                r["throttConf"]] = int(r["count_runs"]), int(r["count_failures_or_errors"])
    for name in "results-py.csv", "results-js.csv":
        for r in read(folder, name):
            if r["config"] < "17":
                count[r["project"], "", r["testname"]].setdefault(
                    r["config"], (int(r["runs"]), int(r["failures"])))

    def one(r):
        key = r["project"], r["module"], r["testname"]
        rng = random.Random(str(key))
        # Like the authors, we leave out settings in which every run failed.
        runs = [(s, i < k) for s, (n, k) in count[key].items() if k < 300 or s[:2] == "01"
                for i in range(n)]
        rng.shuffle(runs)
        bad = [b for _, b in runs]
        if shuffled:
            rng.shuffle(bad)
        _, found, certain = ask(bad, questions([s for s, _ in runs]))
        up = (int(r["maxFailures"]) - int(r["baselineFailures"])) / int(r["runs"])
        return r["RAFT"] == "TRUE", bool(found), certain, up, r["project"]

    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        out = list(pool.map(one, read(folder, "RAFTTests.csv")))
    for say, raft in ("yes", True), ("no", False):
        x = [o for o in out if o[0] == raft]
        print(f"the study says {say:3s} {len(x)} tests, the monitor finds something in "
              f"{sum(o[1] for o in x)} and is certain in {sum(o[2] for o in x)}")
    for low, high in (0, 0.05), (0.05, 0.1), (0.1, 0.3), (0.3, 2):
        x = [o for o in out if o[0] and low <= o[3] < high]
        print(f"  yes, and failures rise by {low:.0%} to {min(high, 1):.0%} of the runs: {len(x)} "
              f"tests, found {sum(o[1] for o in x)}, certain {sum(o[2] for o in x)}")


def projects(folder):
    jobs = collections.defaultdict(lambda: collections.defaultdict(list))
    for name in "build-results-py.csv", "build-results-js.csv":
        with open(f"{folder}/{name}", newline="") as f:
            for r in csv.reader(f):
                # project, module, commit, setting, job, run in the job, number of the job, passed,
                # failed, skipped, seconds
                if len(r) > 9 and r[3] < "17" and r[8]:
                    jobs[r[0]][r[3], r[4], r[6]].append((int(r[5]), float(r[8])))

    def one(item):
        project, all_jobs = item
        usual = collections.Counter(k for (s, _, _), runs in all_jobs.items() if s[:2] == "01"
                                    for _, k in runs)
        if not usual:
            return None
        usual = usual.most_common(1)[0][0]
        keys = sorted(all_jobs)
        random.Random(project).shuffle(keys)
        runs = [(key, k != usual) for key in keys for _, k in sorted(all_jobs[key])]
        bad = [b for _, b in runs]
        if not 20 <= sum(bad) <= len(bad) - 20:
            return None
        group = [job for (_, job, _), _ in runs]
        asked = questions([s for (s, _, _), _ in runs])
        few = ask(bad, asked, group)
        more = ask(bad, asked | {"job_number": [n for (_, _, n), _ in runs]}, group)
        return project, sum(bad), len(bad), few, more

    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        for x in pool.map(one, sorted(jobs.items())):
            if x:
                project, k, n, few, more = x
                print(f"{project}: {k} of {n} runs are unusual")
                for text, found, certain in few, more:
                    print("    ", "certain:" if certain else "hint:   ", ", ".join(found) or "-",
                          "(and something else)" if "SOMETHING ELSE" in text else "")


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[2] not in ("tests", "shuffled", "projects"):
        sys.exit(__doc__)
    if sys.argv[2] == "projects":
        projects(sys.argv[1])
    else:
        tests(sys.argv[1], sys.argv[2] == "shuffled")
