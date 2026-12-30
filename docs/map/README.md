# Rati Research Control Plane & Agent Chart

This directory maintains Rati's two machine-checked maps, both validated and built by [build.py](build.py) (zero external dependencies):

1. **[research.map](research.map)** — Whole-repo **Research Control Plane** covering every pillar (`Rati/`, `RatiSLT/`, `RatiSLTExamples/`, `vendor/slt/`), grading sub-areas by **coverage** (`unexplored` / `understudied` / `thin` / `solid`), separating `core` from quarantined `sprawl` (enforced by ratcheting `sprawl_cap` limits), grading headline theorems by **reach** + **scope**, and tracking cross-pillar `[bridge]`s and `[frontier]`s.
   - Generates **Level-0 Radar:** [docs/STATUS.md](../STATUS.md) (~110 lines, highlighting understudied areas first).
   - Generates **Level-1 Subgraphs:** `docs/map/pillars/<pillar>.md` (focused per-pillar Mermaid subgraphs, coverage tables, outgoing bridges, and verified theorems).
2. **[agent.map](agent.map)** — Detailed **Aligned-Agent Architecture Chart** (17 parts, 77 options, 135 pairwise meetings, 8 three-way gaps, 6 grounds).
   - Generates [index.html](index.html) from [template.html](template.html).

```sh
python3 docs/map/build.py          # validate both maps and rebuild STATUS.md, pillars/*.md, and index.html
python3 docs/map/build.py --check  # validate only (CI-safe)
```

## Grading scales

- **Coverage (`[area]`):** `◌ unexplored` → `○ understudied` → `◐ thin` → `● solid`
- **Reach (`claim`):** `restates` (definitional) · `example` (worked cases) · `model` (one chosen rule/formula) · `broad` (arbitrary object meeting stated conditions)
- **Scope (`claim`):** `toy` (fixed small model) · `finite` (arbitrary finite spaces) · `general` (polymorphic / arbitrary ordered field / continuous / analytic)
