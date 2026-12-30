# Rati Research Control Plane & Agent Chart

This directory maintains Rati's two machine-checked maps, both validated and built by [build.py](build.py) (zero external dependencies):

1. **[research.map](research.map)** — Whole-repo **Research Control Plane** covering every pillar (`Rati/`, `RatiSLT/`, `RatiSLTExamples/`, `vendor/slt/`), separating `core` general theory from quarantined `sprawl` (enforced by ratcheting `sprawl_cap` limits), grading every headline theorem by **reach** (`restates` / `example` / `model` / `broad`) and **scope** (`toy` / `finite` / `general`), and tracking cross-pillar `[bridge]`s, prioritized `[frontier]`s, `[ground]`s, and `[prune]` targets.
   - Generates **[docs/STATUS.md](../STATUS.md)** — the primary human & agent entry point.
2. **[agent.map](agent.map)** — Detailed **Aligned-Agent Architecture Chart** covering 17 parts, 77 options, 135 pairwise meetings, 8 three-way gaps, and 6 grounds.
   - Generates **[index.html](index.html)** from [template.html](template.html).

```sh
python3 docs/map/build.py          # validate both maps and rebuild docs/STATUS.md + docs/map/index.html
python3 docs/map/build.py --check  # validate only (CI-safe)
```

The build fails if any cited theorem, file, or document does not exist, if any Lean file in `Rati/` or `RatiSLT/` is unshelved or double-shelved, or if any pillar's sprawl exceeds its `sprawl_cap`.

## Grading scales

### Reach (how general is the statement?)

| Grade | Meaning |
| --- | --- |
| `restates` | Follows almost at once from how things were defined. |
| `example` | One worked situation, or a few. |
| `model` | Every case of one chosen formula, rule, or mechanism. |
| `broad` | Anything meeting a stated condition (can still answer a narrow question). |

### Scope (what domain does it cover?)

| Grade | Meaning |
| --- | --- |
| `toy` | A single small fixed model (e.g., 2-bit noisy parity, 1D `tanh` coin, 2-state MDP). |
| `finite` | Arbitrary finite spaces / graphs / menus / populations. |
| `general` | Polymorphic / arbitrary ordered fields / continuous / analytic / arbitrary `Type`. |
