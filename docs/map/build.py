#!/usr/bin/env python3
"""Build docs/map/index.html from agent.map and template.html. No dependencies.

    python3 docs/map/build.py          write the page
    python3 docs/map/build.py --check  only validate the source

Stops if a cited theorem, file, document or option does not exist, so the page cannot
outlive the library it describes.
"""
import collections
import fnmatch
import json
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
BEGUN = ["none", "barely", "partly"]
REACH = ["restates", "example", "model", "broad"]
VERDICTS = ["breaks", "depends", "holds", "unknown"]
errors = []


def fail(where, what):
    errors.append(f"agent.map:{where}: {what}")


def parse(path):
    """Return blocks as (kind, name, line, {key: [values]})."""
    blocks, key = [], None
    for n, raw in enumerate(path.read_text().splitlines(), 1):
        line = raw.rstrip()
        if not line or line.startswith("#"):
            continue
        head = re.fullmatch(r"\[(\w+) (.+)\]", line)
        if head:
            blocks.append((head[1], head[2], n, collections.defaultdict(list)))
            key = None
        elif line[0].isspace() and key:
            blocks[-1][3][key][-1] += " " + line.strip()
        elif re.match(r"\w+:", line) and blocks:
            key, value = line.split(":", 1)
            blocks[-1][3][key].append(value.strip())
        else:
            fail(n, f"cannot read {line!r}")
    return blocks


def index_library():
    """Map each theorem name to its places, and each file to its theorem count."""
    names, counts = collections.defaultdict(list), {}
    decl = re.compile(r"^(?:private |protected |noncomputable )*(?:theorem|lemma)\s+([^\s:({\[]+)")
    for path in sorted((ROOT / "Rati").rglob("*.lean")):
        rel = path.relative_to(ROOT / "Rati").with_suffix("").as_posix()
        if "/" not in rel:
            continue
        counts[rel] = 0
        for n, line in enumerate(path.read_text().splitlines(), 1):
            if m := decl.match(line):
                counts[rel] += 1
                names[m[1].rstrip(".")].append((rel, n))
    return names, counts


def expand(pattern):
    m = re.search(r"\{([^}]*)\}", pattern)
    if not m:
        return [pattern]
    return [pattern[:m.start()] + x + pattern[m.end():] for x in m[1].split(",")]


blocks = parse(HERE / "agent.map")
names, counts = index_library()
said, cited, reach = {}, set(), {}
for kind, name, line, d in blocks:
    if kind == "reach":
        if name not in REACH:
            fail(line, f"reach must be one of {', '.join(REACH)}, not {name}")
            continue
        for ref in " ".join(d["results"]).split():
            if ref in reach:
                fail(line, f"{ref} is on two [reach] lists")
            reach[ref] = REACH.index(name)


def result(text, line):
    """Resolve 'name = gloss'. A gloss given once is reused wherever it is missing."""
    ref, _, gloss = (s.strip() for s in text.partition(" = "))
    places = names.get(ref, [])
    if len(places) != 1 and "." in ref:
        file, name = ref.split(".", 1)
        places = [p for p in names.get(name, []) if p[0].split("/")[-1] == file] or places
    if len(places) != 1:
        where = ", ".join(p[0] for p in places) or "nowhere"
        fail(line, f"{ref} is found in {where}; need exactly one place")
        return None
    if gloss:
        said.setdefault(ref, gloss)
    if ref not in reach:
        fail(line, f"{ref} is on no [reach] list")
    cited.add(ref)
    return {"n": ref, "f": places[0][0], "l": places[0][1], "s": gloss, "r": reach.get(ref, 0)}


def one(d, key, line, allowed=None, default=None):
    value = d[key][0] if d[key] else default
    if value is None:
        fail(line, f"missing {key}")
    elif allowed and value not in allowed:
        fail(line, f"{key} must be one of {', '.join(allowed)}, not {value}")
    return value


def rows(d, line):
    return [r for r in (result(t, line) for t in d["result"]) if r]


out = {k: [] for k in ("parts", "flows", "meets", "branches", "topics", "grounds", "gaps")}
parts, options, covered = {}, {}, {}
for kind, name, line, d in blocks:
    if kind == "reach":
        continue
    if kind == "part":
        part = {"id": name, "title": one(d, "title", line), "about": one(d, "about", line),
                "kind": one(d, "kind", line, ["choice", "given"]), "options": [],
                "at": [int(x) for x in one(d, "at", line).split()]}
        parts[name] = part
        out["parts"].append(part)
    elif kind == "option":
        if name in options:
            fail(line, f"two options are called {name}")
        doc = one(d, "doc", line, default="")
        if doc and not (ROOT / "docs" / f"{doc}.md").exists():
            fail(line, f"no docs/{doc}.md")
        options[name] = part["id"]
        part["options"].append({
            "id": name, "title": one(d, "title", line), "about": one(d, "about", line), "doc": doc,
            "rests": one(d, "rests", line).split(), "takes": one(d, "takes", line),
            "results": rows(d, line), "open": d["open"], "unasked": d["unasked"], "line": line})
        if not d["unasked"]:
            fail(line, "missing unasked")
    elif kind == "ground":
        out["grounds"].append({"id": name, "title": one(d, "title", line), "short": one(d, "short", line), "about": one(d, "about", line),
                               "results": rows(d, line), "ask": d["ask"]})
    elif kind == "gap":
        out["gaps"].append({"of": name.split(" + "), "title": one(d, "title", line),
                            "about": one(d, "about", line), "ask": d["ask"], "line": line})
    elif kind == "flow":
        a, b = name.split(" > ")
        out["flows"].append({"a": a, "b": b, "label": one(d, "label", line), "dashed": bool(d["dashed"]), "line": line})
    elif kind == "meet":
        a, b = name.split(" + ")
        out["meets"].append({"a": a, "b": b, "about": one(d, "about", line), "results": rows(d, line),
                             "verdict": one(d, "verdict", line, VERDICTS), "line": line})
    elif kind == "branch":
        out["branches"].append({
            "id": name, "title": one(d, "title", line), "about": one(d, "about", line),
            "first": one(d, "first", line), "guess": one(d, "guess", line, default=""),
            "central": int(one(d, "central", line, ["1", "2", "3"])),
            "begun": BEGUN.index(one(d, "begun", line, BEGUN)),
            "parts": one(d, "parts", line).split(), "line": line})
    elif kind == "topic":
        files = []
        for pattern in (q for p in one(d, "files", line).split() for q in expand(p)):
            hits = fnmatch.filter(counts, pattern)
            if not hits:
                fail(line, f"no file matches {pattern}")
            files += hits
        for f in files:
            if f in covered:
                fail(line, f"{f} is already on the shelf {covered[f]}")
            covered[f] = name
        out["topics"].append({"title": name, "about": one(d, "about", line), "files": len(files),
                              "joined": one(d, "joined", line, ["yes", "partly", "no"]),
                              "theorems": sum(counts[f] for f in files), "results": rows(d, line)})
    else:
        fail(line, f"unknown kind {kind}")

seen = set()
for m in out["meets"]:
    line = m.pop("line")
    for x in (m["a"], m["b"]):
        if x not in options:
            fail(line, f"no option called {x}")
    pair = frozenset((m["a"], m["b"]))
    if pair in seen:
        fail(line, f"{m['a']} and {m['b']} meet twice")
    seen.add(pair)
    if m["verdict"] != "unknown" and not m["results"]:
        m["argued"] = True
for f in out["flows"] + out["branches"]:
    line = f.pop("line")
    for x in f.get("parts", [f.get("a"), f.get("b")]):
        if x not in parts:
            fail(line, f"no part called {x}")
for g in out["gaps"]:
    line = g.pop("line")
    if len(g["of"]) < 3:
        fail(line, "a gap needs at least three options; use a [meet] for two")
    for x in g["of"]:
        if x not in options:
            fail(line, f"no option called {x}")
grounds = {g["id"] for g in out["grounds"]}
for o in (o for p in out["parts"] for o in p["options"]):
    line = o.pop("line")
    for x in o["rests"]:
        if x not in grounds:
            fail(line, f"no ground called {x}")
for ref in sorted(set(reach) - cited):
    fail(0, f"{ref} is on a [reach] list and cited nowhere")
for f in sorted(set(counts) - set(covered)):
    fail(0, f"Rati/{f}.lean is on no shelf; add it to a [topic]")
for group in [o for p in out["parts"] for o in p["options"]] + out["meets"] + out["topics"] + out["grounds"]:
    for r in group["results"]:
        r["s"] = r["s"] or said.get(r["n"], "")
        if not r["s"]:
            fail(0, f"{r['n']} is cited and never explained")

if errors:
    sys.exit("\n".join(errors))

out["files"], out["theorems"] = len(counts), sum(counts.values())
out["reach"] = [sum(reach[x] == k for x in cited) for k in range(len(REACH))]
print(f"{len(parts)} parts, {len(options)} options, {len(seen)} meetings, {len(out['branches'])} branches, "
      f"{len(out['grounds'])} foundations, {len(out['gaps'])} gaps, {len(said)} results explained; {out['theorems']} theorems in {out['files']} files")
if "--check" not in sys.argv:
    git = lambda *a: subprocess.run(["git", "-C", ROOT, *a], capture_output=True, text=True).stdout.strip()
    # Pin links to the last commit that touched the Lean sources, so line numbers stay right.
    out["base"] = "https://github.com/MinusGix/Rati/blob/" + (git("log", "-1", "--format=%H", "--", "Rati") or "master")
    data = json.dumps(out, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")
    page = (HERE / "template.html").read_text().replace("/*DATA*/null", data)
    (HERE / "index.html").write_text(page)
    print(f"wrote {HERE / 'index.html'} ({len(page) // 1024} KB)")
