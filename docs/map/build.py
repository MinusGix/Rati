#!/usr/bin/env python3
"""Validate and build Rati's central research control plane. No external dependencies.

    python3 docs/map/build.py          validate, write docs/STATUS.md and docs/map/index.html
    python3 docs/map/build.py --check  only validate agent.map and research.map

Checks both:
  1. docs/map/agent.map    -> interactive Aligned Agent Chart (docs/map/index.html)
  2. docs/map/research.map -> whole-repo Research Control Plane (docs/STATUS.md)

Fails if any cited theorem, file, or document does not exist, if any Rati/ or RatiSLT/
file is unshelved or double-shelved, or if any pillar's sprawl exceeds its sprawl_cap.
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

BEGUN = ["none", "barely", "partly"]
REACH = ["restates", "example", "model", "broad"]
SCOPE = ["toy", "finite", "general"]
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
    """Parse [kind name] + key: value blocks (with indented continuations)."""
    blocks = []
    key = None
    label = path.name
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
    """Scan Rati/, RatiSLT/, RatiSLTExamples/, and vendor/slt/SLT/ once."""
    files = {}  # key (e.g. "Rati/Irrationality/Pull") -> metadata dict
    all_names = collections.defaultdict(list)  # thm_name -> [(key, line)]
    rati_names = collections.defaultdict(list)  # thm_name -> [(short_rel, line)]
    rati_counts = {}  # short_rel (without "Rati/") -> theorem count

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
                if not stripped.startswith("--"):
                    if SORRY_RE.search(stripped):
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
    """Compute transitive module reachability (public + regular imports)."""
    seen = set()
    queue = [root_module]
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
            imps = []
            if p.exists():
                for line in p.read_text(errors="ignore").splitlines():
                    if m := IMP_RE.match(line):
                        imps.append(m[1])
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
        if "/" in qualifier:
            filtered = [p for p in cand if p[0].endswith(qualifier)]
        else:
            filtered = [p for p in cand if p[0].split("/")[-1] == qualifier]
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
    map_path = HERE / "agent.map"
    blocks = parse_map(map_path, errors)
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
        f"{len(said)} results explained ({out['theorems']} theorems in {out['files']} Rati/* files)"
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
    errors = []
    notes = []
    map_path = HERE / "research.map"
    blocks = parse_map(map_path, errors)

    # Managed files: all subdirectory files under Rati/, plus all of RatiSLT/ and RatiSLTExamples/
    managed_keys = sorted(
        k for k, v in files.items()
        if (v["prefix"] == "Rati" and k.count("/") >= 2)
        or v["prefix"] in ("RatiSLT", "RatiSLTExamples")
    )

    pillars = collections.OrderedDict()
    grounds = []
    bridges = []
    frontiers = []
    prunes = []
    claimed_by = {}  # file_key -> pillar_id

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

            # Precedence rule within a pillar:
            # - If sprawl uses explicit narrower filters (ns:, Parity*, etc.) while core uses a
            #   broad wildcard (e.g. Rati/Condensation/*), sprawl claims those narrow matches first.
            # - If core lists explicit files while sprawl is the catch-all wildcard (e.g. RatiSLT/*,
            #   Rati/Learning/*, Rati/Physics/*), core claims its explicit files first.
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

            # Exclude files already claimed by an earlier pillar only? No: strictly forbid overlap!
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
                    notes.append(
                        f"pillar '{name}' sprawl shrank from cap {sprawl_cap} to {len(sprawl_set)} — lower sprawl_cap!"
                    )

            claims = []
            for raw_claim in d["claim"]:
                parts_c = [p.strip() for p in raw_claim.split("|", 3)]
                if len(parts_c) != 4:
                    errors.append(f"research.map:{line}: malformed claim (need 'ref | reach | scope | gloss'): {raw_claim!r}")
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
                "sprawl_cap": sprawl_cap, "claims": claims,
            }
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

    # Referential checks
    valid_targets = set(pillars.keys()) | {"ml-models"}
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

    unshelved = sorted(set(managed_keys) - set(claimed_by.keys()))
    for k in unshelved:
        errors.append(f"research.map:0: {k}.lean is on no pillar shelf; classify it under core or sprawl")

    if errors:
        return errors

    # Compute live repository telemetry
    rati_reach = compute_reachable("Rati", files)
    rati_sub_keys = [k for k in managed_keys if k.startswith("Rati/")]
    rati_missing_from_root = sorted(
        k for k in rati_sub_keys if k.replace("/", ".") not in rati_reach
    )

    ratislt_keys = [k for k in managed_keys if k.startswith("RatiSLT/")]
    ratislt_direct_vendor = [
        k for k in ratislt_keys if any(imp.startswith("SLT") for imp in files[k]["imports"])
    ]
    vendor_slt_keys = [k for k, v in files.items() if v["prefix"] == "vendor/slt/SLT"]

    total_core_files = sum(len(p["core_files"]) for p in pillars.values())
    total_sprawl_files = sum(len(p["sprawl_files"]) for p in pillars.values())
    total_core_lines = sum(files[k]["lines"] for p in pillars.values() for k in p["core_files"])
    total_sprawl_lines = sum(files[k]["lines"] for p in pillars.values() for k in p["sprawl_files"])
    total_sorries = sum(files[k]["sorries"] for k in managed_keys)
    all_claims = [c for p in pillars.values() for c in p["claims"]]

    # Docs inventory
    docs_dir = ROOT / "docs"
    doc_counts = collections.Counter()
    for p in sorted(docs_dir.glob("*.md")):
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
        f"research.map: {len(pillars)} pillars ({total_core_files} core / {total_sprawl_files} sprawl files, "
        f"{total_sorries} sorries), {len(all_claims)} graded claims, {len(bridges)} bridges, "
        f"{len(frontiers)} frontiers, {len(prunes)} pruning targets"
    )
    for note in notes:
        print(f"  NOTE: {note}")

    if write_outputs:
        md = render_status_md(
            pillars, grounds, bridges, frontiers, prunes, files,
            total_core_files, total_sprawl_files, total_core_lines, total_sprawl_lines,
            total_sorries, rati_missing_from_root, ratislt_keys, ratislt_direct_vendor,
            vendor_slt_keys, doc_counts, all_claims,
        )
        (ROOT / "docs" / "STATUS.md").write_text(md)
        print(f"wrote {ROOT / 'docs' / 'STATUS.md'} ({len(md) // 1024} KB)")
    return []


def render_status_md(
    pillars, grounds, bridges, frontiers, prunes, files,
    total_core_files, total_sprawl_files, total_core_lines, total_sprawl_lines,
    total_sorries, rati_missing_from_root, ratislt_keys, ratislt_direct_vendor,
    vendor_slt_keys, doc_counts, all_claims,
) -> str:
    total_files = total_core_files + total_sprawl_files
    total_lines = total_core_lines + total_sprawl_lines
    sprawl_pct = (100.0 * total_sprawl_files / total_files) if total_files else 0.0
    vendor_lines = sum(files[k]["lines"] for k in vendor_slt_keys)

    reach_counts = collections.Counter(c["reach"] for c in all_claims)
    scope_counts = collections.Counter(c["scope"] for c in all_claims)

    out = []
    out.append("# Rati Research Control Plane (`docs/STATUS.md`)")
    out.append("")
    out.append(
        "> **Auto-generated** from [research.map](map/research.map) and live Lean sources by "
        "`python3 docs/map/build.py`. Do not edit this file by hand — edit "
        "[docs/map/research.map](map/research.map) and re-run `python3 docs/map/build.py`."
    )
    out.append(">")
    out.append(
        "> **Companion tools:** [Interactive Aligned-Agent Chart](map/index.html) "
        "([agent.map](map/agent.map)) · [Multi-Agent Charter](../AGENTS.md)"
    )
    out.append("")

    # 1. Live Repo Health Snapshot
    out.append("## 1. Live Repository Snapshot")
    out.append("")
    out.append("| Metric | Value |")
    out.append("|---|---:|")
    out.append(f"| Managed Lean modules (`Rati/*`, `RatiSLT/*`, `RatiSLTExamples/*`) | **{total_files:,}** files ({total_lines:,} lines) |")
    out.append(f"| Core general-theory shelves | **{total_core_files:,}** files ({total_core_lines:,} lines) |")
    out.append(f"| Quarantined toy / micro-file sprawl shelves | **{total_sprawl_files:,}** files ({total_sprawl_lines:,} lines; **{sprawl_pct:.1f}%** of files) |")
    out.append(f"| `sorry` count across managed libraries | **{total_sorries}** |")
    out.append(f"| `Rati/*` modules not reachable from `Rati.lean` | **{len(rati_missing_from_root)}** |")
    out.append(f"| Direct `vendor/slt` (`SLT.*`) importers in `RatiSLT/` | **{len(ratislt_direct_vendor)} / {len(ratislt_keys)}** ({100.0*len(ratislt_direct_vendor)/max(1,len(ratislt_keys)):.2f}%) |")
    out.append(f"| Vendored Watanabe SLT (`vendor/slt/SLT/`) | **{len(vendor_slt_keys)}** files ({vendor_lines:,} lines) |")
    out.append(
        f"| Top-level `docs/*.md` files | Core/Thematic: **{doc_counts['Core/Thematic']}** · "
        f"`LOGICAL_*`: **{doc_counts['LOGICAL_*']}** · `SLT_*`: **{doc_counts['SLT_*']}** · "
        f"`PARITY_*`: **{doc_counts['PARITY_*']}** · `CONDENSATION_*`: **{doc_counts['CONDENSATION_*']}** · "
        f"`LEARNING_*`: **{doc_counts['LEARNING_*']}** |"
    )
    out.append(
        f"| Headline claims verified in `research.map` (**{len(all_claims)}**) | "
        f"Reach: `broad`={reach_counts['broad']}, `model`={reach_counts['model']}, `example`={reach_counts['example']}, `restates`={reach_counts['restates']} · "
        f"Scope: `general`={scope_counts['general']}, `finite`={scope_counts['finite']}, `toy`={scope_counts['toy']} |"
    )
    out.append("")

    # 2. Prioritized Frontier Board
    out.append("## 2. Prioritized Research Frontiers")
    out.append("")
    out.append("| Priority | Frontier | Status | Owner | Pillars | Generalization Bar (`done_when`) |")
    out.append("|---|---|---|---|---|---|")
    for fr in frontiers:
        out.append(
            f"| **{fr['priority']}** | [`{fr['id']}`](#frontier-{fr['id']}) — {fr['title']} | "
            f"`{fr['status']}` | {fr['owner']} | {', '.join(f'`{p}`' for p in fr['pillars'])} | {fr['done_when']} |"
        )
    out.append("")
    for fr in frontiers:
        out.append(f"### <a id=\"frontier-{fr['id']}\"></a>`{fr['id']}` ({fr['priority']} · `{fr['status']}`) — {fr['title']}")
        out.append(f"- **Question:** {fr['question']}")
        out.append(f"- **Done when:** {fr['done_when']}")
        out.append(f"- **Anti-goals:** {fr['anti_goals']}")
        out.append("")

    # 3. Pillar Health Matrix
    out.append("## 3. Pillar Health Matrix (Core vs. Sprawl)")
    out.append("")
    out.append("| Pillar | Priority | Status | Core Files (Lines, Avg) | Sprawl Files (Cap) | Verified Claims |")
    out.append("|---|---|---|---:|---:|---:|")
    for p in pillars.values():
        cf = len(p["core_files"])
        cl = sum(files[k]["lines"] for k in p["core_files"])
        cavg = int(round(cl / cf)) if cf else 0
        sf = len(p["sprawl_files"])
        cap_str = f" / cap {p['sprawl_cap']}" if p["sprawl_cap"] is not None else ""
        out.append(
            f"| [`{p['id']}`](#pillar-{p['id']}) — {p['title']} | **{p['priority']}** | `{p['status']}` | "
            f"{cf:,} ({cl:,} L, avg {cavg}) | {sf:,}{cap_str} | {len(p['claims'])} |"
        )
    out.append("")

    # 4. Cross-Pillar Bridge Matrix
    out.append("## 4. Cross-Pillar Bridges & Unifications")
    out.append("")
    out.append("| Bridge | Priority | Status | Existing Anchors | Core Question & Next Generalizing Step |")
    out.append("|---|---|---|---|---|")
    for br in bridges:
        anc = ", ".join(f"[{pathlib.Path(a).name}](../{a})" for a in br["anchors"]) if br["anchors"] else "*(none)*"
        out.append(
            f"| `{br['a']}` ↔ `{br['b']}` | **{br['priority']}** | `{br['status']}` | {anc} | "
            f"**Q:** {br['question']} **Next:** {br['next']} |"
        )
    out.append("")

    # 5. Hidden Grounds
    out.append("## 5. Fundamental Grounds (Shared Hidden Assumptions)")
    out.append("")
    for g in grounds:
        out.append(f"- **`{g['id']}` — {g['title']}** {g['about']}")
    out.append("")

    # 6. Physical Pruning Queue
    out.append("## 6. Physical Pruning & Refactoring Queue")
    out.append("")
    out.append("| Target | Pillar | ~Files | Status | Plan |")
    out.append("|---|---|---:|---|---|")
    for pr in prunes:
        out.append(f"| `{pr['id']}` — {pr['title']} | `{pr['pillar']}` | {pr['files_approx']:,} | `{pr['status']}` | {pr['plan']} |")
    out.append("")

    # 7. Detailed Pillar Knowledge & Gap Ledger
    out.append("## 7. Pillar Knowledge & Gap Ledger")
    out.append("")
    for p in pillars.values():
        cf = len(p["core_files"])
        sf = len(p["sprawl_files"])
        out.append(f"### <a id=\"pillar-{p['id']}\"></a>{p['title']} (`{p['id']}` · {p['priority']} · `{p['status']}`)")
        out.append(f"- **What we have ({cf:,} core files, {sf:,} sprawl):** {p['about']}")
        out.append(f"- **What is missing:** {p['missing']}")
        if p["claims"]:
            out.append("- **Verified headline theorems:**")
            for c in p["claims"]:
                out.append(
                    f"  - [`{c['ref']}`](../{c['file']}#L{c['line']}) "
                    f"(`reach: {c['reach']}`, `scope: {c['scope']}`) — {c['gloss']}"
                )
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
