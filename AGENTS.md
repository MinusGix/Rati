# Multi-Agent Research Charter for `Rati`

`Rati` is a Lean 4 research repository for **embedded agency, human values, logical induction, singular learning theory, concept condensation, game theory/bargaining, pattern physics, and cybernetics** — prioritizing **general mathematical theory and cross-pillar unification** over narrow toy variations.

---

## 1. Start Every Session Here

1. Read [docs/STATUS.md](docs/STATUS.md) (Level-0 executive radar of coverage gaps, `unexplored`/`understudied` areas, bridges, and `P1`/`P2` frontiers).
2. Drill into the relevant Level-1 pillar subgraph in `docs/map/pillars/<pillar>.md` (and [docs/map/research.map](docs/map/research.map) / [docs/map/agent.map](docs/map/agent.map) for alignment interactions).
3. Pick an explicit `[frontier]`, `[bridge]`, or `unexplored`/`understudied`/`thin` `[area]` (or ask the user before opening a new one). Prefer `P1` fronts over `P2`/`parked` fronts.

---

## 2. Branch & Worktree Isolation

- **Never have two agents editing `master` simultaneously.**
- Create an isolated branch/worktree per task (e.g., `agent/<frontier-id>`).
- Keep commits scoped to one coherent theoretical milestone.

---

## 3. Generalization & Anti-Sprawl Rules (Strictly Enforced)

Past autonomous sprints produced thousands of ~100-line micro-files and micro-docs studying tiny fixed toys (2-bit noisy parity, 1D `tanh` logistic coins), which obscure the underlying theory and bias later agents. Follow these hard rules:

1. **Generalize first; use toys only as sharp witnesses.**
   - Target `scope: general` (polymorphic / arbitrary ordered field / continuous / analytic) or `scope: finite` (arbitrary finite spaces).
   - A concrete toy example (`scope: toy`) is allowed **only** to (a) witness a sharp counterexample / separation to a general theorem, or (b) stress-test a new general definition.
   - **Never** create open-ended sequences of micro-variations on a single toy (no more `Parity*` chains, no more 1D `DiscountProbe` / logistic-coin chains, no more Bernoulli-factory detours, no brute-force finite checkers).
2. **Cohesive modules, not 100-line micro-file sprawl.**
   - Group related definitions and theorems into cohesive modules (~300–1,000 lines each) inside clean subdirectories.
   - Avoid single-use pass-through files and deep linear import chains.
3. **No 1-doc-per-micro-lemma Markdown proliferation.**
   - Do not create dozens of narrow `docs/FOO_*.md` files. Update the pillar's synthesis note (or `docs/threads/`) and register headline theorems in `docs/map/research.map`.
4. **In `RatiSLT/`, do actual Singular Learning Theory.**
   - New `RatiSLT/` work must genuinely engage `vendor/slt/` (`SLT.FreeEnergy`, `SLT.VolumeScaling`, `SLT.BayesGibbs`, `SLT.Resolution`, `SLT.SingularIntegrals`) and aim to illuminate broader theory (phase transitions, Logical Induction, Condensation, human-value basins) rather than 1D finite-sample statistics.
5. **Every module must be reachable and verified.**
   - Zero `sorry`, zero custom `axiom`.
   - Wire every new `Rati/` module into `Rati.lean` (or its pillar umbrella) and every new `RatiSLT/` module into `RatiSLT.lean`.

---

## 4. Closing Every Milestone (Control Plane Check)

Before finishing a task or opening a PR/merge:

1. Register any new headline theorems in `docs/map/research.map` with honest **`reach`** (`restates` | `example` | `model` | `broad`) and **`scope`** (`toy` | `finite` | `general`) grades, update any `[bridge]` or `[frontier]` status, and update `docs/map/agent.map` if you changed alignment/agent parts.
2. Run:
   ```sh
   python3 docs/map/build.py
   ```
   This runs full verification (`--check`), enforces ratcheting `sprawl_cap` limits (sprawl can only shrink, never grow), regenerates `docs/STATUS.md`, and refreshes `docs/map/index.html`.
3. Run `lake build` on all affected targets (and `lake test` if examples changed).
