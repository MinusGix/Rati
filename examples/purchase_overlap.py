"""Source-only audit for purchase_experiment.cases().

    python3 -B examples/purchase_overlap.py > report.json

No trials are run or trial logs or fitted models read. A source import
can expose prior mathematical facts. It does not imply that a tactic used
any particular fact, or that the policy saw the corresponding proof label.
"""
from collections import Counter, defaultdict
from functools import cache
import json
import re

if __package__:
    from . import bundle_search, mixed_demand, proof_probe, purchase_experiment as exp
    from . import residual_challenge, residual_confirmation, residual_sources, residual_wide
    from . import residual_wrappers, stop_challenge, support_triggers
else:
    import bundle_search, mixed_demand, proof_probe, purchase_experiment as exp
    import residual_challenge, residual_confirmation, residual_sources, residual_wide
    import residual_wrappers, stop_challenge, support_triggers

MATHLIB = exp.blocks.MATHLIB
PARTS = ("train", "val", "test")
HEADER = re.compile(r"(?:(public)\s+)?(?:meta\s+)?import\s+(?:(all)\s+)?([\w'.]+)")
START = re.compile(r"(module|prelude)\b")
COMMENT = re.compile(r"/-|-/")


@cache
def imports(family):
    """Scan the leading Lean module commands, including nested and line comments."""
    src = (MATHLIB / (family + ".lean")).read_text()
    i, module, result = 0, False, []
    while i < len(src):
        if src[i].isspace():
            i += 1
        elif src.startswith("--", i):
            i = src.find("\n", i)
            if i < 0:
                break
        elif src.startswith("/-", i):
            depth = 1
            for token in COMMENT.finditer(src, i+2):
                depth += 1 if token[0] == "/-" else -1
                if not depth:
                    i = token.end()
                    break
            if depth:
                raise ValueError(f"Unclosed comment in {family}")
        elif start := START.match(src, i):
            module |= start[1] == "module"
            i = start.end()
        elif m := HEADER.match(src, i):
            if m[3].startswith("Mathlib."):
                target = m[3][8:].replace(".", "/")
                result.append((target, bool(m[1]) or not module, bool(m[2])))
            i = m.end()
        else:
            if re.match(r"(?:(?:public|meta)\s+)*import\b", src[i:i+60]):
                raise ValueError(f"Unrecognized import in {family}")
            break
    return module, tuple(result)


@cache
def dependencies(family, private=True, raw=False):
    """Project Lean 4.36 Environment.importModulesCore's needsData/importAll flags.

    From a module, every direct import counts. Continue through re-exports,
    and follow a private edge when every previous edge was 'import all'.
    Raw reachability ignores visibility and is an upper bound.
    """
    module, links = imports(family)
    result = set()
    for dest, public, all_ in links:
        if private or public or raw:
            result.add(dest)
            result.update(dependencies(dest, private and all_, raw or not module))
    return frozenset(result)


def exposure(importers, providers):
    """Direction is importer → provider. Count both sides and individual module pairs."""
    edges = {}
    raw, direct = 0, []
    for family in sorted(importers):
        direct.extend([family, d] for d in sorted({d for d, _, _ in imports(family)[1]} & providers))
        raw += len(dependencies(family, raw=True) & providers)
        reach = dependencies(family) & providers
        if reach:
            edges[family] = sorted(reach)
    used = Counter(x for dests in edges.values() for x in dests)
    return dict(importers=len(importers), providers=len(providers),
                direct_pairs=len(direct), direct=direct, visible_pairs=sum(used.values()),
                raw_pairs=raw, exposed_importers=len(edges), visible_providers=len(used),
                provider_counts=dict(used), importer_counts={f: len(v) for f, v in edges.items()})


def prior():
    """Union of previously sampled natural declarations. Collapse repeats by location."""
    rows = {}

    def add(family, goals):
        for g in goals:
            key, h = (family, g["line"]), g["header"]
            if tokens(rows.setdefault(key, h)) != tokens(h):
                raise ValueError(f"Conflicting prior statement at {key}")

    a3 = stop_challenge.bench
    for i, (_, family, count, digest) in enumerate(a3.a2.SOURCES):
        add(family, a3.a2.sample(family, i, count, digest))
    for cfg in (*a3.manifest(), *stop_challenge.manifest(),
                *residual_wide.configs(), *residual_wrappers.configs()):
        add(cfg["family"], cfg["goals"])
    for module in (residual_sources, residual_challenge, residual_confirmation):
        for _, family, goals in module.entries():
            add(family, goals)
    blocks = exp.blocks.residual_blocks
    for _, family, plan in blocks.entries():
        add(family, plan["goals"])
    transfer = blocks.reuse_transfer
    for spec in transfer.BLOCKS:
        add(spec[0], transfer.plan(*spec)["goals"])
    add("Data/List/Rotate", transfer.src.manifest()["goals"])
    for cfg in (*bundle_search.configs(), *bundle_search.configs(True)):
        add(cfg["family"], cfg["plan"]["goals"])
    items = dict(mixed_demand.streams())["finset-meet"]
    add("Data/Finset/Lattice/Basic", [dict(line=n, header=h) for n, (_, h) in
                                    zip(mixed_demand.FIN, items, strict=True)])
    for panel in (support_triggers.panels, support_triggers.transfer_panels,
                  support_triggers.late_panels):
        for family, spec in panel():
            add(family, spec["goals"])
    lines = proof_probe.SOURCE.read_text().splitlines()
    for n in map(int, proof_probe.instrument()[0]):  # source formatter only
        m = proof_probe.HEADER.match(lines[n-1])
        add("Data/Finset/Card", [dict(line=n, header=m[1] + " : " + m[2])])
    return rows


def bounds():
    rows = {}
    for key, window in exp.transfer_streams.WINDOWS.items():
        _, numbers, items = exp.transfer_streams._block(key)
        for n, (_, h) in zip(numbers, items, strict=True):
            rows[window.family, n] = h
    return rows


@cache
def tokens(header):
    # Preserve word boundaries, numerals, projections, primes and punctuation.
    return tuple(re.findall(r"[\w']+|\S", header))


@cache
def renamed(header):
    """Heuristic only. Preserve constants except possible short section variables."""
    names = {}
    declared = {n for group in re.findall(r"[(\[{]([\w' ]+?)\s*:", header)
                for n in group.split() if n.isidentifier() and n != "_"}
    out = []
    for tok in tokens(header):
        if (tok in declared or re.fullmatch(r"[a-zα-ω][₀-₉']*", tok)) and out[-1:] != ["."]:
            tok = names.setdefault(tok, f"${len(names)}")
        out.append(tok)
    return tuple(out)


def label(key):
    return f"{key[0]}:{key[1]}"


def compare(left, right):
    """Compare anonymous source headers. Same text may have different section contexts."""
    def pairs(key):
        index = defaultdict(list)
        for k, h in left.items():
            index[key(h)].append(k)
        return {(label(j), label(k)) for k, h in right.items() for j in index[key(h)]}

    exact = pairs(tokens)
    near = pairs(renamed) - exact
    return dict(same_files=sorted({f for f, _ in left} & {f for f, _ in right}),
                same_locations=len(left.keys() & right.keys()),
                exact=sorted(exact), renamed_only=sorted(near))


def feature_overlap(previous, later):
    """Count later observations matching an earlier vector, regardless of decisions."""
    def vectors(c):
        offer, *requests = c["plan"]["goals"]
        for j, g in enumerate(requests, 1):
            yield tuple(exp.policy.observe(offer["header"], g["header"], index=j))

    width = exp.policy.LIMIT[1]
    first = {next(vectors(c)) for c in previous}
    offers = {v[:width] for v in first}
    any_index = {v for c in previous for v in vectors(c)}
    return dict(offers=sum(next(vectors(c))[:width] in offers for c in later),
                first=sum(next(vectors(c)) in first for c in later),
                requests=sum(v in any_index for c in later for v in vectors(c)))


def audit():
    cases = exp.cases()
    old, streams = prior(), bounds()
    data = {c["family"]: c for c in cases}

    def headers(files):
        return {(f, g["line"]): g["header"] for f in sorted(files) for g in data[f]["plan"]["goals"]}

    def size(files):
        return dict(files=len(files), groups=len({data[f]["group"] for f in files}),
                    requests=sum(len(data[f]["plan"]["goals"])-1 for f in files))

    files = {p: {f for f, c in data.items() if c["split"] == p} for p in PARTS}
    anchors = {f for f, c in data.items() if c["prior"]}
    files["dev"] = files["train"] | files["val"]
    files["prior"] = {f for f, _ in old}
    files["bounds"] = {f for f, _ in streams}
    if not (headers(anchors).items() <= old.items() and anchors <= files["train"]):
        raise ValueError("Prior anchors changed or misplaced")

    overlap, imports_by_split, features = {}, {}, {}
    for i, p in enumerate(PARTS):
        fresh = headers(files[p] - anchors)
        overlap["prior_fresh_" + p] = compare(old, fresh)
        overlap["bounds_" + p] = compare(streams, headers(files[p]))
        earlier = PARTS[:i] + (("dev",) if p == "test" else ())
        for q in earlier:
            pair = q + "_" + p
            same = {data[f]["group"] for f in files[q]} & {data[f]["group"] for f in files[p]}
            overlap[pair] = dict(compare(headers(files[q]), headers(files[p])), groups=sorted(same))
            features[pair] = feature_overlap([data[f] for f in files[q]],
                                             [data[f] for f in files[p]])
        for q in files:
            if q == p or (q == "dev" and p != "test") or (q == "prior" and p == "train"):
                continue
            imports_by_split[p + "_to_" + q] = exposure(files[p], files[q])
            if q not in PARTS:
                imports_by_split[q + "_to_" + p] = exposure(files[q], files[p])

    # An earlier action can mention a rule without targeting that rule itself.
    prior_rule_hits = []
    for f, _, _ in support_triggers.TRANSFER:
        if f in data:
            lines = (MATHLIB / (f + ".lean")).read_text().splitlines()
            rule, = (g for g in residual_sources.eligible(lines) if g["target"] == "mem_support_iff")
            if (f, rule["line"]) in headers([f]):
                prior_rule_hits.append(label((f, rule["line"])))

    test_exposure = {}
    for p in ("train", "val", "dev", "prior", "bounds"):
        inward = set(imports_by_split[p + "_to_test"]["provider_counts"])
        outward = set(imports_by_split["test_to_" + p]["importer_counts"])
        unseen = files["test"] - inward
        touched = {data[f]["group"] for f in inward}
        whole = {f for f in unseen if data[f]["group"] not in touched}
        test_exposure[p] = dict(imported_by=size(inward), imports=size(outward),
                                whole_groups_not_imported_by=size(whole),
                                neither=size(unseen - outward), not_imported_by=size(unseen),
                                not_imported_by_files=sorted(unseen))
    reachable = set(data).union(*(dependencies(f, raw=True) for f in data))
    graph = {f: imports(f) for f in sorted(reachable)}
    return dict(
        source=exp.environment(["purchase_overlap.py", "purchase_experiment.py"]),
        manifest_sha256=exp.digest(exp.manifest()),
        graph=dict(files=len(graph), edges=sum(len(v) for _, v in graph.values()),
                   sha256=exp.digest(graph)),
        samples={**{p: size(files[p]) for p in PARTS}, "anchors": size(anchors),
                 "prior": dict(files=len(files["prior"]), headers=len(old)),
                 "bounds": dict(files=len(files["bounds"]), headers=len(streams))},
        statements=overlap, earlier_support_rule_hits=prior_rule_hits, features=features,
        imports=imports_by_split, test_exposure=test_exposure,
        notes=[
            "prior covers natural named source goals and offers from listed earlier samplers, "
            "deduplicated by file and line. Generated controls and shuffles are excluded.",
            "Anchors are prior blocks by design. Earlier support transfer rule inputs are "
            "checked separately. Bounds are the concurrent transfer_streams requests.",
            "exact compares token sequences of anonymous headers. renamed_only additionally "
            "permits a bijection of typed binder names and likely short section variables. "
            "Section context and overloads can differ. Neither test certifies type equality.",
            "features counts identical later vectors seen earlier, including all indices "
            "for requests. Gate opportunities are unknown without outcomes.",
            "A_to_B counts A source modules importing B modules. visible includes direct imports "
            "and respects re-exports. raw also follows private edges. Graph hash covers "
            "Mathlib import headers reachable from the purchase sample.",
            "test_exposure counts test blocks, their distinct groups and requests by module "
            "reachability. Imports do not establish exposure to labels or use in a proof.",
        ])


if __name__ == "__main__":
    print(json.dumps(audit(), sort_keys=True, ensure_ascii=False, indent=2))
