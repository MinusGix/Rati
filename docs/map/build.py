#!/usr/bin/env python3
"""Validate and build Rati's hierarchical research control plane. No external dependencies.

    python3 docs/map/build.py          validate & rebuild STATUS.md, pillars/*.md, index.html
    python3 docs/map/build.py --check  only validate agent.map and research.map

Outputs:
  1. docs/STATUS.md              Level-0 compact Executive Radar (~120 lines)
  2. docs/map/pillars/<id>.md    Level-1 focused per-pillar drill-down subgraphs
  3. docs/map/index.html         Interactive Aligned-Agent Chart (from agent.map)
"""
from __future__ import annotations

import collections
import fnmatch
import json
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
PILLARS_DIR = HERE / "pillars"

BEGUN = ["none", "barely", "partly"]
REACH = ["restates", "example", "model", "broad"]
SCOPE = ["toy", "finite", "general"]
COVERAGE = ["unexplored", "understudied", "thin", "solid"]
COV_BADGE = {
    "unexplored": "◌ unexplored",
    "understudied": "○ understudied",
    "thin": "◐ thin",
    "solid": "● solid",
}
VERDICTS = ["breaks", "depends", "holds", "unknown"]
PILLAR_STATUS = ["foundational", "active", "sprawling", "early", "planned"]
BRIDGE_STATUS = ["none", "stub", "partial", "proved"]
FRONTIER_STATUS = ["open", "active", "blocked", "parked"]
PRIORITIES = ["P0", "P1", "P2"]
PRUNE_STATUS = ["proposed", "in_progress", "done"]

DECL_RE = re.compile(
    r"^\s*(?:public\s+|private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma)\s+([^\s:({\[]+)"
)
IMP_RE = re.compile(r"^\s*(?:public\s+|meta\s+|private\s+)*import\s+([A-Za-z0-9_.]+)")
NS_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.]+)")
SORRY_RE = re.compile(r"\bsorry\b")


def parse_map(path: pathlib.Path, errors: list[str]):
    blocks, key, label = [], None, path.name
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
        elif re.match(r"[\w_]+:", line) and blocks:
            key, value = line.split(":", 1)
            blocks[-1][3][key].append(value.strip())
        else:
            errors.append(f"{label}:{n}: cannot read {line!r}")
    return blocks


def expand_braces(pattern: str) -> list[str]:
    m = re.search(r"\{([^}]*)\}", pattern)
    if not m:
        return [pattern]
    out = []
    for part in m[1].split(","):
        out.extend(expand_braces(pattern[: m.start()] + part + pattern[m.end() :]))
    return out


def scan_lean_repo():
    files = {}
    all_names = collections.defaultdict(list)
    rati_names = collections.defaultdict(list)
    rati_counts = {}

    roots = [
        (ROOT / "Rati", "Rati", True),
        (ROOT / "RatiSLT", "RatiSLT", False),
        (ROOT / "RatiSLTExamples", "RatiSLTExamples", False),
        (ROOT / "vendor/slt/SLT", "vendor/slt/SLT", False),
    ]
    for base_dir, prefix, is_rati in roots:
        if not base_dir.exists():
            continue
        for path in sorted(base_dir.rglob("*.lean")):
            rel_from_root = path.relative_to(ROOT).with_suffix("").as_posix()
            text_lines = path.read_text(errors="ignore").splitlines()
            thm_count = 0
            sorry_count = 0
            imports = []
            namespaces = set()
            for lineno, line in enumerate(text_lines, 1):
                stripped = line.lstrip()
                if not stripped.startswith("--") and SORRY_RE.search(stripped):
                    sorry_count += 1
                if m := IMP_RE.match(line):
                    imports.append(m[1])
                if m := NS_RE.match(line):
                    namespaces.add(m[1])
                if m := DECL_RE.match(line):
                    tname = m[1].rstrip(".")
                    thm_count += 1
                    all_names[tname].append((rel_from_root, lineno))
                    if is_rati:
                        short = path.relative_to(ROOT / "Rati").with_suffix("").as_posix()
                        if "/" in short:
                            rati_names[tname].append((short, lineno))
            files[rel_from_root] = {
                "path": path,
                "prefix": prefix,
                "lines": len(text_lines),
                "theorems": thm_count,
                "sorries": sorry_count,
                "imports": imports,
                "namespaces": namespaces,
            }
            if is_rati:
                short = path.relative_to(ROOT / "Rati").with_suffix("").as_posix()
                if "/" in short:
                    rati_counts[short] = thm_count

    return files, all_names, rati_names, rati_counts


def compute_reachable(root_module: str, files: dict) -> set[str]:
    seen, queue = set(), [root_module]
    while queue:
        mod = queue.pop()
        if mod in seen:
            continue
        seen.add(mod)
        key = mod.replace(".", "/")
        if key in files:
            imps = files[key]["imports"]
        else:
            p = ROOT / (key + ".lean")
            imps = [m[1] for l in p.read_text(errors="ignore").splitlines() if (m := IMP_RE.match(l))] if p.exists() else []
        for imp in imps:
            if imp.startswith(("Rati", "SLT")):
                queue.append(imp)
    return seen


def resolve_theorem(ref: str, name_index: dict) -> list[tuple[str, int]]:
    places = name_index.get(ref, [])
    if len(places) == 1:
        return places
    if "." in ref:
        qualifier, name = ref.rsplit(".", 1)
        cand = name_index.get(name, [])
        filtered = [p for p in cand if (p[0].endswith(qualifier) if "/" in qualifier else p[0].split("/")[-1] == qualifier)]
        if filtered:
            return filtered
    return places


def one_field(d, key, line, label, errors, allowed=None, default=None):
    value = d[key][0] if d[key] else default
    if value is None:
        errors.append(f"{label}:{line}: missing {key}")
    elif allowed and value not in allowed:
        errors.append(f"{label}:{line}: {key} must be one of {', '.join(allowed)}, not {value}")
    return value


def validate_and_build_agent_map(rati_names: dict, rati_counts: dict, write_outputs: bool) -> list[str]:
    errors = []
    blocks = parse_map(HERE / "agent.map", errors)
    said, cited, reach = {}, set(), {}

    for kind, name, line, d in blocks:
        if kind == "reach":
            if name not in REACH:
                errors.append(f"agent.map:{line}: reach must be one of {', '.join(REACH)}, not {name}")
                continue
            for ref in " ".join(d["results"]).split():
                if ref in reach:
                    errors.append(f"agent.map:{line}: {ref} is on two [reach] lists")
                reach[ref] = REACH.index(name)

    def parse_result(text, line):
        ref, _, gloss = (s.strip() for s in text.partition(" = "))
        places = resolve_theorem(ref, rati_names)
        if len(places) != 1:
            where = ", ".join(p[0] for p in places) or "nowhere"
            errors.append(f"agent.map:{line}: {ref} is found in {where}; need exactly one place")
            return None
        if gloss:
            said.setdefault(ref, gloss)
        if ref not in reach:
            errors.append(f"agent.map:{line}: {ref} is on no [reach] list")
        cited.add(ref)
        return {"n": ref, "f": places[0][0], "l": places[0][1], "s": gloss, "r": reach.get(ref, 0)}

    def rows(d, line):
        return [r for r in (parse_result(t, line) for t in d["result"]) if r]

    out = {k: [] for k in ("parts", "flows", "meets", "branches", "topics", "grounds", "gaps")}
    parts, options, covered = {}, {}, {}
    cur_part = None

    for kind, name, line, d in blocks:
        if kind == "reach":
            continue
        if kind == "part":
            cur_part = {
                "id": name,
                "title": one_field(d, "title", line, "agent.map", errors),
                "about": one_field(d, "about", line, "agent.map", errors),
                "kind": one_field(d, "kind", line, "agent.map", errors, ["choice", "given"]),
                "options": [],
                "at": [int(x) for x in one_field(d, "at", line, "agent.map", errors).split()],
            }
            parts[name] = cur_part
            out["parts"].append(cur_part)
        elif kind == "option":
            if name in options:
                errors.append(f"agent.map:{line}: two options are called {name}")
            doc = one_field(d, "doc", line, "agent.map", errors, default="")
            if doc and not (ROOT / "docs" / f"{doc}.md").exists():
                errors.append(f"agent.map:{line}: no docs/{doc}.md")
            options[name] = cur_part["id"]
            cur_part["options"].append({
                "id": name,
                "title": one_field(d, "title", line, "agent.map", errors),
                "about": one_field(d, "about", line, "agent.map", errors),
                "doc": doc,
                "rests": one_field(d, "rests", line, "agent.map", errors).split(),
                "takes": one_field(d, "takes", line, "agent.map", errors),
                "results": rows(d, line),
                "open": d["open"],
                "unasked": d["unasked"],
                "line": line,
            })
            if not d["unasked"]:
                errors.append(f"agent.map:{line}: missing unasked")
        elif kind == "ground":
            out["grounds"].append({
                "id": name,
                "title": one_field(d, "title", line, "agent.map", errors),
                "short": one_field(d, "short", line, "agent.map", errors),
                "about": one_field(d, "about", line, "agent.map", errors),
                "results": rows(d, line),
                "ask": d["ask"],
            })
        elif kind == "gap":
            out["gaps"].append({
                "of": name.split(" + "),
                "title": one_field(d, "title", line, "agent.map", errors),
                "about": one_field(d, "about", line, "agent.map", errors),
                "ask": d["ask"],
                "line": line,
            })
        elif kind == "flow":
            a, b = name.split(" > ")
            out["flows"].append({
                "a": a, "b": b,
                "label": one_field(d, "label", line, "agent.map", errors),
                "dashed": bool(d["dashed"]),
                "line": line,
            })
        elif kind == "meet":
            a, b = name.split(" + ")
            out["meets"].append({
                "a": a, "b": b,
                "about": one_field(d, "about", line, "agent.map", errors),
                "results": rows(d, line),
                "verdict": one_field(d, "verdict", line, "agent.map", errors, VERDICTS),
                "line": line,
            })
        elif kind == "branch":
            out["branches"].append({
                "id": name,
                "title": one_field(d, "title", line, "agent.map", errors),
                "about": one_field(d, "about", line, "agent.map", errors),
                "first": one_field(d, "first", line, "agent.map", errors),
                "guess": one_field(d, "guess", line, "agent.map", errors, default=""),
                "central": int(one_field(d, "central", line, "agent.map", errors, ["1", "2", "3"])),
                "begun": BEGUN.index(one_field(d, "begun", line, "agent.map", errors, BEGUN)),
                "parts": one_field(d, "parts", line, "agent.map", errors).split(),
                "line": line,
            })
        elif kind == "topic":
            matched = []
            raw_toks = one_field(d, "files", line, "agent.map", errors).split()
            inc_toks = [t for t in raw_toks if not t.startswith("!")]
            exc_toks = [t[1:] for t in raw_toks if t.startswith("!")]
            excluded = set()
            for pattern in (q for p in exc_toks for q in expand_braces(p)):
                excluded.update(fnmatch.filter(rati_counts, pattern))
            for pattern in (q for p in inc_toks for q in expand_braces(p)):
                hits = [h for h in fnmatch.filter(rati_counts, pattern) if h not in excluded]
                if not hits:
                    errors.append(f"agent.map:{line}: no file matches {pattern}")
                matched += hits
            for f in matched:
                if f in covered:
                    errors.append(f"agent.map:{line}: {f} is already on the shelf {covered[f]}")
                covered[f] = name
            out["topics"].append({
                "title": name,
                "about": one_field(d, "about", line, "agent.map", errors),
                "files": len(matched),
                "joined": one_field(d, "joined", line, "agent.map", errors, ["yes", "partly", "no"]),
                "theorems": sum(rati_counts[f] for f in matched),
                "results": rows(d, line),
            })
        else:
            errors.append(f"agent.map:{line}: unknown kind {kind}")

    seen = set()
    for m in out["meets"]:
        line = m.pop("line")
        for x in (m["a"], m["b"]):
            if x not in options:
                errors.append(f"agent.map:{line}: no option called {x}")
        pair = frozenset((m["a"], m["b"]))
        if pair in seen:
            errors.append(f"agent.map:{line}: {m['a']} and {m['b']} meet twice")
        seen.add(pair)
        if m["verdict"] != "unknown" and not m["results"]:
            m["argued"] = True
    for f in out["flows"] + out["branches"]:
        line = f.pop("line")
        for x in f.get("parts", [f.get("a"), f.get("b")]):
            if x not in parts:
                errors.append(f"agent.map:{line}: no part called {x}")
    for g in out["gaps"]:
        line = g.pop("line")
        if len(g["of"]) < 3:
            errors.append(f"agent.map:{line}: a gap needs at least three options; use a [meet] for two")
        for x in g["of"]:
            if x not in options:
                errors.append(f"agent.map:{line}: no option called {x}")
    grounds = {g["id"] for g in out["grounds"]}
    for o in (o for p in out["parts"] for o in p["options"]):
        line = o.pop("line")
        for x in o["rests"]:
            if x not in grounds:
                errors.append(f"agent.map:{line}: no ground called {x}")
    for ref in sorted(set(reach) - cited):
        errors.append(f"agent.map:0: {ref} is on a [reach] list and cited nowhere")
    for f in sorted(set(rati_counts) - set(covered)):
        errors.append(f"agent.map:0: Rati/{f}.lean is on no shelf; add it to a [topic]")
    for group in [o for p in out["parts"] for o in p["options"]] + out["meets"] + out["topics"] + out["grounds"]:
        for r in group["results"]:
            r["s"] = r["s"] or said.get(r["n"], "")
            if not r["s"]:
                errors.append(f"agent.map:0: {r['n']} is cited and never explained")

    if errors:
        return errors

    out["files"], out["theorems"] = len(rati_counts), sum(rati_counts.values())
    out["reach"] = [sum(reach[x] == k for x in cited) for k in range(len(REACH))]
    print(
        f"agent.map: {len(parts)} parts, {len(options)} options, {len(seen)} meetings, "
        f"{len(out['branches'])} branches, {len(out['grounds'])} grounds, {len(out['gaps'])} gaps, "
        f"{len(said)} results ({out['theorems']} theorems in {out['files']} Rati/* files)"
    )
    if write_outputs:
        git = lambda *a: subprocess.run(["git", "-C", ROOT, *a], capture_output=True, text=True).stdout.strip()
        out["base"] = "https://github.com/MinusGix/Rati/blob/" + (
            git("log", "-1", "--format=%H", "--", "Rati") or "master"
        )
        data = json.dumps(out, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")
        page = (HERE / "template.html").read_text().replace("/*DATA*/null", data)
        (HERE / "index.html").write_text(page)
        print(f"wrote {HERE / 'index.html'} ({len(page) // 1024} KB)")
    return []


def match_shelf_tokens(tokens: list[str], candidate_keys: list[str], files: dict) -> set[str]:
    matched = set()
    for tok in tokens:
        if tok.startswith("ns:"):
            ns_prefix = tok[3:]
            for k in candidate_keys:
                if any(ns == ns_prefix or ns.startswith(ns_prefix + ".") for ns in files[k]["namespaces"]):
                    matched.add(k)
        else:
            for pat in expand_braces(tok):
                for k in fnmatch.filter(candidate_keys, pat):
                    matched.add(k)
    return matched


def validate_and_build_research_map(files: dict, all_names: dict, write_outputs: bool) -> list[str]:
    errors, notes = [], []
    blocks = parse_map(HERE / "research.map", errors)

    managed_keys = sorted(
        k for k, v in files.items()
        if (v["prefix"] == "Rati" and k.count("/") >= 2)
        or v["prefix"] in ("RatiSLT", "RatiSLTExamples")
    )

    pillars = collections.OrderedDict()
    areas = []
    grounds = []
    bridges = []
    frontiers = []
    prunes = []
    claimed_by = {}

    for kind, name, line, d in blocks:
        if kind == "pillar":
            if name in pillars:
                errors.append(f"research.map:{line}: duplicate pillar {name}")
            status = one_field(d, "status", line, "research.map", errors, PILLAR_STATUS)
            priority = one_field(d, "priority", line, "research.map", errors, PRIORITIES)
            title = one_field(d, "title", line, "research.map", errors)
            about = one_field(d, "about", line, "research.map", errors)
            missing = one_field(d, "missing", line, "research.map", errors)

            core_tokens = " ".join(d["core"]).split()
            sprawl_tokens = " ".join(d["sprawl"]).split()
            sprawl_cap = int(d["sprawl_cap"][0]) if d["sprawl_cap"] else None

            def is_wildcard_only(toks):
                return bool(toks) and all(t.endswith("/*") for t in toks)

            raw_core = match_shelf_tokens(core_tokens, managed_keys, files)
            raw_sprawl = match_shelf_tokens(sprawl_tokens, managed_keys, files)
            if is_wildcard_only(core_tokens) and not is_wildcard_only(sprawl_tokens):
                sprawl_set = raw_sprawl
                core_set = raw_core - sprawl_set
            else:
                core_set = raw_core
                sprawl_set = raw_sprawl - core_set

            for k in sorted(core_set | sprawl_set):
                if k in claimed_by:
                    errors.append(
                        f"research.map:{line}: {k}.lean claimed by both pillar '{claimed_by[k]}' and '{name}'"
                    )
                else:
                    claimed_by[k] = name

            if sprawl_cap is not None:
                if len(sprawl_set) > sprawl_cap:
                    errors.append(
                        f"research.map:{line}: pillar '{name}' sprawl grew to {len(sprawl_set)} files "
                        f"(cap is {sprawl_cap}); do not add sprawl — generalize or prune instead"
                    )
                elif len(sprawl_set) < sprawl_cap:
                    notes.append(f"pillar '{name}' sprawl shrank from cap {sprawl_cap} to {len(sprawl_set)} — lower sprawl_cap!")

            claims = []
            for raw_claim in d["claim"]:
                parts_c = [p.strip() for p in raw_claim.split("|", 3)]
                if len(parts_c) != 4:
                    errors.append(f"research.map:{line}: malformed claim: {raw_claim!r}")
                    continue
                ref, rch, scp, gloss = parts_c
                if rch not in REACH:
                    errors.append(f"research.map:{line}: claim {ref} reach must be in {REACH}, not {rch!r}")
                if scp not in SCOPE:
                    errors.append(f"research.map:{line}: claim {ref} scope must be in {SCOPE}, not {scp!r}")
                places = resolve_theorem(ref, all_names)
                if len(places) != 1:
                    where = ", ".join(p[0] for p in places) or "nowhere"
                    errors.append(f"research.map:{line}: claim {ref} found in {where}; need exactly one place")
                    continue
                claims.append({
                    "ref": ref, "reach": rch, "scope": scp, "gloss": gloss,
                    "file": places[0][0] + ".lean", "line": places[0][1],
                })

            pillars[name] = {
                "id": name, "title": title, "status": status, "priority": priority,
                "about": about, "missing": missing,
                "core_files": sorted(core_set), "sprawl_files": sorted(sprawl_set),
                "sprawl_cap": sprawl_cap, "claims": claims, "areas": [],
            }
        elif kind == "area":
            if "/" not in name:
                errors.append(f"research.map:{line}: area must be '<pillar>/<id>', not {name!r}")
                continue
            pid, aid = name.split("/", 1)
            areas.append({
                "pillar": pid, "id": aid, "full_id": name, "line": line,
                "title": one_field(d, "title", line, "research.map", errors),
                "coverage": one_field(d, "coverage", line, "research.map", errors, COVERAGE),
                "priority": one_field(d, "priority", line, "research.map", errors, ["P1", "P2"]),
                "have": one_field(d, "have", line, "research.map", errors),
                "gap": one_field(d, "gap", line, "research.map", errors),
            })
        elif kind == "ground":
            grounds.append({
                "id": name,
                "title": one_field(d, "title", line, "research.map", errors),
                "about": one_field(d, "about", line, "research.map", errors),
            })
        elif kind == "bridge":
            if " + " not in name:
                errors.append(f"research.map:{line}: bridge name must be 'a + b', not {name!r}")
                continue
            a, b = [x.strip() for x in name.split(" + ", 1)]
            anchors = " ".join(d["anchors"]).split()
            for anc in anchors:
                if not (ROOT / anc).exists():
                    errors.append(f"research.map:{line}: bridge anchor {anc} does not exist")
            bridges.append({
                "a": a, "b": b, "line": line,
                "status": one_field(d, "status", line, "research.map", errors, BRIDGE_STATUS),
                "priority": one_field(d, "priority", line, "research.map", errors, ["P1", "P2"]),
                "anchors": anchors,
                "question": one_field(d, "question", line, "research.map", errors),
                "next": one_field(d, "next", line, "research.map", errors),
            })
        elif kind == "frontier":
            frontiers.append({
                "id": name, "line": line,
                "title": one_field(d, "title", line, "research.map", errors),
                "priority": one_field(d, "priority", line, "research.map", errors, PRIORITIES),
                "status": one_field(d, "status", line, "research.map", errors, FRONTIER_STATUS),
                "owner": one_field(d, "owner", line, "research.map", errors, default="unassigned"),
                "pillars": one_field(d, "pillars", line, "research.map", errors).split(),
                "question": one_field(d, "question", line, "research.map", errors),
                "done_when": one_field(d, "done_when", line, "research.map", errors),
                "anti_goals": one_field(d, "anti_goals", line, "research.map", errors),
            })
        elif kind == "prune":
            prunes.append({
                "id": name, "line": line,
                "title": one_field(d, "title", line, "research.map", errors),
                "pillar": one_field(d, "pillar", line, "research.map", errors),
                "files_approx": int(one_field(d, "files_approx", line, "research.map", errors)),
                "plan": one_field(d, "plan", line, "research.map", errors),
                "status": one_field(d, "status", line, "research.map", errors, PRUNE_STATUS),
            })
        else:
            errors.append(f"research.map:{line}: unknown block kind {kind}")

    valid_targets = set(pillars.keys()) | {"ml-models"}
    for ar in areas:
        if ar["pillar"] not in pillars:
            errors.append(f"research.map:{ar['line']}: area {ar['full_id']} references unknown pillar {ar['pillar']!r}")
        else:
            pillars[ar["pillar"]]["areas"].append(ar)
    for br in bridges:
        for side in (br["a"], br["b"]):
            if side not in valid_targets:
                errors.append(f"research.map:{br['line']}: bridge references unknown pillar {side!r}")
    for fr in frontiers:
        for pid in fr["pillars"]:
            if pid not in pillars:
                errors.append(f"research.map:{fr['line']}: frontier {fr['id']} references unknown pillar {pid!r}")
    for pr in prunes:
        if pr["pillar"] not in pillars:
            errors.append(f"research.map:{pr['line']}: prune {pr['id']} references unknown pillar {pr['pillar']!r}")

    for k in sorted(set(managed_keys) - set(claimed_by.keys())):
        errors.append(f"research.map:0: {k}.lean is on no pillar shelf; classify it under core or sprawl")

    if errors:
        return errors

    # Telemetry
    rati_reach = compute_reachable("Rati", files)
    rati_sub_keys = [k for k in managed_keys if k.startswith("Rati/")]
    rati_missing_from_root = sorted(k for k in rati_sub_keys if k.replace("/", ".") not in rati_reach)
    ratislt_keys = [k for k in managed_keys if k.startswith("RatiSLT/")]
    ratislt_direct_vendor = [k for k in ratislt_keys if any(imp.startswith("SLT") for imp in files[k]["imports"])]
    vendor_slt_keys = [k for k, v in files.items() if v["prefix"] == "vendor/slt/SLT"]

    total_core_files = sum(len(p["core_files"]) for p in pillars.values())
    total_sprawl_files = sum(len(p["sprawl_files"]) for p in pillars.values())
    total_core_lines = sum(files[k]["lines"] for p in pillars.values() for k in p["core_files"])
    total_sprawl_lines = sum(files[k]["lines"] for p in pillars.values() for k in p["sprawl_files"])
    total_sorries = sum(files[k]["sorries"] for k in managed_keys)
    all_claims = [c for p in pillars.values() for c in p["claims"]]

    doc_counts = collections.Counter()
    for p in sorted((ROOT / "docs").glob("*.md")):
        n = p.name
        if n == "STATUS.md":
            continue
        if n.startswith("SLT_"):
            doc_counts["SLT_*"] += 1
        elif n.startswith("PARITY_"):
            doc_counts["PARITY_*"] += 1
        elif n.startswith("CONDENSATION_"):
            doc_counts["CONDENSATION_*"] += 1
        elif n.startswith("LEARNING_"):
            doc_counts["LEARNING_*"] += 1
        elif n.startswith("LOGICAL_"):
            doc_counts["LOGICAL_*"] += 1
        else:
            doc_counts["Core/Thematic"] += 1

    print(
        f"research.map: {len(pillars)} pillars, {len(areas)} sub-areas "
        f"({total_core_files} core / {total_sprawl_files} sprawl files, {total_sorries} sorries, "
        f"{len(rati_missing_from_root)} unreached), {len(all_claims)} claims, {len(bridges)} bridges, {len(frontiers)} frontiers"
    )
    for note in notes:
        print(f"  NOTE: {note}")

    if write_outputs:
        status_md = render_level0_status(
            pillars, areas, grounds, bridges, frontiers, prunes, files,
            total_core_files, total_sprawl_files, total_core_lines, total_sprawl_lines,
            total_sorries, rati_missing_from_root, ratislt_keys, ratislt_direct_vendor,
            vendor_slt_keys, doc_counts, all_claims,
        )
        (ROOT / "docs" / "STATUS.md").write_text(status_md)

        PILLARS_DIR.mkdir(parents=True, exist_ok=True)
        # Clean stale pillar pages
        valid_pages = {f"{pid}.md" for pid in pillars}
        for existing in PILLARS_DIR.glob("*.md"):
            if existing.name not in valid_pages:
                existing.unlink()
        for pid, p in pillars.items():
            page_md = render_level1_pillar(p, pillars, bridges, frontiers, grounds, prunes, files)
            (PILLARS_DIR / f"{pid}.md").write_text(page_md)
        print(f"wrote {ROOT / 'docs' / 'STATUS.md'} ({len(status_md) // 1024} KB) + {len(pillars)} pillar subgraphs in docs/map/pillars/")
    return []


def render_level0_status(
    pillars, areas, grounds, bridges, frontiers, prunes, files,
    total_core_files, total_sprawl_files, total_core_lines, total_sprawl_lines,
    total_sorries, rati_missing_from_root, ratislt_keys, ratislt_direct_vendor,
    vendor_slt_keys, doc_counts, all_claims,
) -> str:
    total_files = total_core_files + total_sprawl_files
    total_lines = total_core_lines + total_sprawl_lines
    sprawl_pct = (100.0 * total_sprawl_files / total_files) if total_files else 0.0
    cov_counts = collections.Counter(a["coverage"] for a in areas)
    open_prunes = [pr for pr in prunes if pr["status"] != "done"]

    out = [
        "# Rati Research Radar (`docs/STATUS.md`)",
        "",
        "> **Level-0 Overview** (auto-generated from [research.map](map/research.map) via `python3 docs/map/build.py`).",
        "> Click any pillar below to drill into its **Level-1 subgraph** (`docs/map/pillars/<id>.md`), or open the [Interactive Aligned-Agent Chart](map/index.html) · [Multi-Agent Charter](../AGENTS.md).",
        "",
        "## 1. Health At A Glance",
        "",
        f"- **Lean:** **{total_core_files:,} core** ({total_core_lines:,} L) · **{total_sprawl_files:,} sprawl** ({sprawl_pct:.1f}%) · **`{total_sorries}` sorries** · **`{len(rati_missing_from_root)}`** unreached from `Rati.lean` · **`{len(ratislt_direct_vendor)}/{len(ratislt_keys)}`** direct `vendor/slt` importers (`vendor/slt`: {len(vendor_slt_keys)} files)",
        f"- **Coverage across {len(areas)} sub-areas:** `◌ unexplored`: **{cov_counts['unexplored']}** · `○ understudied`: **{cov_counts['understudied']}** · `◐ thin`: **{cov_counts['thin']}** · `● solid`: **{cov_counts['solid']}**",
        f"- **Docs (`docs/*.md`):** {doc_counts['Core/Thematic']} core · {doc_counts['LOGICAL_*']} `LOGICAL_*` · {doc_counts['CONDENSATION_*']} `CONDENSATION_*` · {doc_counts['SLT_*']} `SLT_*` · {doc_counts['PARITY_*']} `PARITY_*` · **Verified claims:** {len(all_claims)}",
        "",
        "## 2. Understudied & Blind-Spot Radar (Start Here)",
        "",
        "Sorted by largest knowledge gap (`unexplored` → `understudied` → `thin`, `P1` first):",
        "",
        "| Coverage | Pri | Sub-Area (Drill Down) | Biggest Gap |",
        "|---|---|---|---|",
    ]
    ranked = sorted(
        (a for a in areas if a["coverage"] != "solid"),
        key=lambda a: (COVERAGE.index(a["coverage"]), PRIORITIES.index(a["priority"]), a["full_id"]),
    )
    for a in ranked:
        short_gap = a["gap"].split(";")[0]
        if len(short_gap) > 130:
            short_gap = short_gap[:127].rstrip() + "..."
        out.append(
            f"| `{COV_BADGE[a['coverage']]}` | **{a['priority']}** | "
            f"[`{a['pillar']}`](map/pillars/{a['pillar']}.md) / **{a['title']}** | {short_gap} |"
        )

    out += [
        "",
        "## 3. Pillar Directory (Click for Subgraph)",
        "",
        "| Pillar | Pri | Core / Sprawl | Sub-Area Coverage | Primary Frontier Gap |",
        "|---|---|---:|---|---|",
    ]
    for pid, p in pillars.items():
        cf, sf = len(p["core_files"]), len(p["sprawl_files"])
        cap = f"/{p['sprawl_cap']}" if p["sprawl_cap"] is not None else ""
        ac = collections.Counter(a["coverage"] for a in p["areas"])
        heat = " · ".join(
            f"{COV_BADGE[k].split()[0]} {ac[k]}" for k in ("solid", "thin", "understudied", "unexplored") if ac[k]
        ) or "—"
        gap_short = p["missing"].split(";")[0]
        if len(gap_short) > 95:
            gap_short = gap_short[:92].rstrip() + "..."
        out.append(
            f"| [**{p['title']}**](map/pillars/{pid}.md) (`{pid}`) | **{p['priority']}** | "
            f"{cf} / {sf}{cap} | {heat} | {gap_short} |"
        )

    out += [
        "",
        "## 4. Cross-Pillar Bridges",
        "",
        "| Bridge | Pri | Status | Anchors | Next Generalizing Step |",
        "|---|---|---|---:|---|",
    ]
    for br in bridges:
        a_link = f"[`{br['a']}`](map/pillars/{br['a']}.md)" if br["a"] in pillars else f"`{br['a']}`"
        b_link = f"[`{br['b']}`](map/pillars/{br['b']}.md)" if br["b"] in pillars else f"`{br['b']}`"
        nxt = br["next"]
        if len(nxt) > 125:
            nxt = nxt[:122].rstrip() + "..."
        out.append(f"| {a_link} ↔ {b_link} | **{br['priority']}** | `{br['status']}` | {len(br['anchors'])} | {nxt} |")

    out += [
        "",
        "## 5. Active Frontiers",
        "",
        "| Pri | Frontier | Status | Pillars | Core Goal |",
        "|---|---|---|---|---|",
    ]
    for fr in frontiers:
        plinks = ", ".join(f"[`{pid}`](map/pillars/{pid}.md)" for pid in fr["pillars"])
        q = fr["question"]
        if len(q) > 120:
            q = q[:117].rstrip() + "..."
        out.append(f"| **{fr['priority']}** | `{fr['id']}` — {fr['title']} | `{fr['status']}` | {plinks} | {q} |")

    out += [
        "",
        "## 6. Shared Hidden Grounds & Remaining Pruning",
        "",
        "- **Hidden grounds:** " + " · ".join(f"**`{g['id']}`** ({g['title']})" for g in grounds),
    ]
    if open_prunes:
        out.append(
            "- **Open pruning targets:** "
            + " · ".join(f"`{pr['id']}` (~{pr['files_approx']} files in [`{pr['pillar']}`](map/pillars/{pr['pillar']}.md))" for pr in open_prunes)
        )
    else:
        out.append("- **Open pruning targets:** none")
    out.append("")
    return "\n".join(out)


def render_level1_pillar(p, pillars, bridges, frontiers, grounds, prunes, files) -> str:
    pid = p["id"]
    cf = len(p["core_files"])
    cl = sum(files[k]["lines"] for k in p["core_files"])
    cavg = int(round(cl / cf)) if cf else 0
    sf = len(p["sprawl_files"])
    cap_str = f" (cap {p['sprawl_cap']})" if p["sprawl_cap"] is not None else ""
    rel_bridges = [br for br in bridges if br["a"] == pid or br["b"] == pid]
    rel_frontiers = [fr for fr in frontiers if pid in fr["pillars"]]
    rel_prunes = [pr for pr in prunes if pr["pillar"] == pid]

    out = [
        f"# {p['title']} (`{pid}`)",
        "",
        f"> [← Back to Level-0 Radar (`docs/STATUS.md`)](../../STATUS.md) · [Edit `research.map`](../research.map) · [Agent Chart](../index.html)",
        ">",
        f"> **Priority:** `{p['priority']}` · **Status:** `{p['status']}` · **Core:** {cf} files ({cl:,} L, avg {cavg} L/file) · **Sprawl:** {sf} files{cap_str}",
        "",
        f"**Summary:** {p['about']}",
        "",
        f"**Main gaps:** {p['missing']}",
        "",
        "## 1. Subgraph Map (Sub-Areas & Outgoing Bridges)",
        "",
        "```mermaid",
        "flowchart LR",
        f'    P["{p["title"]}"]',
    ]
    for idx, a in enumerate(p["areas"]):
        nid = f"A{idx}"
        label = f"{COV_BADGE[a['coverage']]}: {a['title']}".replace('"', "'")
        out.append(f'    {nid}["{label}"]')
        out.append(f"    P --> {nid}")
    for idx, br in enumerate(rel_bridges):
        other = br["b"] if br["a"] == pid else br["a"]
        otitle = pillars[other]["title"] if other in pillars else other
        bid = f"B{idx}"
        out.append(f'    {bid}["{otitle} ({br["status"]})"]')
        arrow = "-->" if br["status"] in ("partial", "proved") else "-.->"
        out.append(f"    P {arrow} {bid}")
    out += [
        "```",
        "",
        "## 2. Sub-Area Coverage Breakdown",
        "",
        "| Sub-Area | Coverage | Pri | What We Have | What Is Missing / Understudied |",
        "|---|---|---|---|---|",
    ]
    for a in sorted(p["areas"], key=lambda x: (COVERAGE.index(x["coverage"]), PRIORITIES.index(x["priority"]))):
        out.append(
            f"| **{a['title']}** (`{a['id']}`) | `{COV_BADGE[a['coverage']]}` | **{a['priority']}** | {a['have']} | {a['gap']} |"
        )

    if rel_bridges:
        out += [
            "",
            "## 3. Cross-Pillar Bridges",
            "",
        ]
        for br in rel_bridges:
            other = br["b"] if br["a"] == pid else br["a"]
            olink = f"[`{other}`]({other}.md)" if other in pillars else f"`{other}`"
            anc = ", ".join(f"[{pathlib.Path(a).name}](../../../{a})" for a in br["anchors"]) if br["anchors"] else "*(none)*"
            out.append(f"- **↔ {olink}** (`{br['priority']}` · `{br['status']}`) — Anchors: {anc}")
            out.append(f"  - *Question:* {br['question']}")
            out.append(f"  - *Next:* {br['next']}")

    if p["claims"]:
        out += [
            "",
            "## 4. Verified Headline Theorems",
            "",
        ]
        for c in p["claims"]:
            out.append(
                f"- [`{c['ref']}`](../../../{c['file']}#L{c['line']}) "
                f"(`reach: {c['reach']}`, `scope: {c['scope']}`) — {c['gloss']}"
            )

    if rel_frontiers:
        out += [
            "",
            "## 5. Relevant Frontiers",
            "",
        ]
        for fr in rel_frontiers:
            out.append(f"- **`{fr['id']}`** (`{fr['priority']}` · `{fr['status']}` · owner: {fr['owner']}) — {fr['title']}")
            out.append(f"  - *Done when:* {fr['done_when']}")
            out.append(f"  - *Anti-goals:* {fr['anti_goals']}")

    if rel_prunes:
        out += [
            "",
            "## 6. Pruning History & Queue",
            "",
        ]
        for pr in rel_prunes:
            out.append(f"- **`{pr['id']}`** (`{pr['status']}`, ~{pr['files_approx']} files) — {pr['plan']}")

    out.append("")
    return "\n".join(out)


def main():
    write_outputs = "--check" not in sys.argv
    files, all_names, rati_names, rati_counts = scan_lean_repo()
    errors = []
    errors.extend(validate_and_build_agent_map(rati_names, rati_counts, write_outputs))
    errors.extend(validate_and_build_research_map(files, all_names, write_outputs))
    if errors:
        sys.exit("\n".join(errors))


if __name__ == "__main__":
    main()
