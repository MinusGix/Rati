# Rati: Research Vision & Formalization Targets

`Rati` is a Lean 4 + Mathlib (`v4.36.0`) exploration into formalizing **rationality**, **embedded agency**, and **learning**—with an emphasis on aggressive generalization, finding the *natural* mathematical language for each area, and testing frameworks against concrete scenarios so their hidden assumptions and failure modes become explicit.

---

## Guiding Philosophy

1. **Formalization as theory discovery, not just transcription.** Much of agent foundations and decision theory is written informally, with abstractions either under-specified or over-specialized (e.g., baking Logical Induction into first-order arithmetic + poly-time Turing machines + classical $\mathbb{R}$). Lean forces us to isolate the minimal algebraic, logical, and order-theoretic structures that actually drive theorems.
2. **Stress-test against concrete scenarios early.** Abstract definitions should earn their keep by making proofs about classic decision problems, bargaining setups, and pathological edge cases *eloquent*—and by surfacing where a framework actually breaks.
3. **Bootstrap pragmatically, then refactor the foundations.** Rather than guessing the ultimate non-classical probability theory in a vacuum, start by building Modal Agents and Logical Induction over a thin, lightly parameterized numeric/probabilistic base (e.g., `ℚ` + minimal limit/order structure), and let real friction points guide the move to observational/pointfree/imprecise probability.

---

## Core Threads & Targets

### 1. Classic UDT, Modal Agents & Embedded Boundaries

**Completed in `Rati/Modal/`:**
- `ProvabilityAlgebra` (`iGL` / `GL` over any `HeytingAlgebra`), relativized provability `□[k]`, consistency hierarchy `□₁` / `boxLevel`, `StandardModel`, and concrete nontrivial model `NatKripke` (via `Filter.hyperfilter ℕ`).
- Purely algebraic fixed-point theory (`FixedPoint.lean`): Bernardi uniqueness and explicit Sambin–De Jongh fixed points (`□(h ⊤)` and `g (□(g ⊤))`).
- Open-source game theory (`Agents.lean`): `FairBot` reduction, generalized `LevelFairBot` cooperation across arbitrary theory extensions, full `PrudentBot` / `TrollBot` / `MasochistBot` combat matrix, and a 6-agent canonical realizability witness.
- Finite-action partitions & Modal Decision Theory (`Partition.lean`, `Decision.lean`): 5-and-10 spurious proof paradox vs. guarded 5-and-10, Modal Newcomb & observation-conditioned Transparent Newcomb, Modal Parfit's Hitchhiker, and the finite-action Modal Folk Theorem (`NormalFormGame` + `IsTargetBot`).
- Graded / resource-bounded provability (`BoundedLob.lean`): `BoundedProvabilityAlgebra`, Critch-style bounded `FairBot` cooperation (`verif N ≤ M`), and a strictly-graded concrete instance on `NatKripke`.
  - **Key structural finding:** In any quotiented `HeytingAlgebra` (where provably equivalent propositions are equal), `a ≤ b` implies `a ⇨ b = ⊤`, collapsing syntactic proof length once semantic entailment holds. Capturing genuine *intensional* compute/proof-length barriers requires either unquotiented syntax or **Logical Induction**.

**Remaining Modal-Layer Directions:**
- Additional classic scenarios: **Troll Bridge**, **Counterfactual Mugging**, **Smoking Lesion**, and **multi-player** (`N`-agent) modal equilibria.
- **Full multi-variable Sambin–De Jongh fixed-point theorem** (arbitrary nested/simultaneous modalized systems).
- **Intensional / syntactic bounded-proof models** (unquotiented formula algebras tracking real proof-length costs for Critch's full Parametric Bounded Löb theorem).
- **Modal Bargaining:** connecting modal/Löbian agents directly to axiomatic bargaining and neutral points.
- **Cartesian Frames / Chu spaces ($A \times E \to W$):** replacing the hardcoded agent/environment split with morphisms over world histories $W$ so subagents, forking, and emergent boundaries become first-class.

---

### 2. Generalized Logical Induction & LI-UDT

**Completed in `Rati/LogicalInduction/`:**
- `Market.lean`: `ℝ`-free market/trader foundation over an arbitrary Archimedean ordered ring/field `R` (`ℚ`, dyadics, `ℝ`), arbitrary claims/gambles `Φ`, world valuation `eval : World → Φ → R` (unifying `{0, 1}` Boolean sentences with `[0, 1]`-valued LUVs/expectations/previsions), shrinking `WorldStream World` (`PC(D_n)` matching `def:exploitation` verbatim), continuous piecewise-linear threshold indicators (`ctsIndGt`, `ctsIndLt`, `ctsIndBetween`), `shiftTrader`, `scaledTrader`, and `exploitsStream_of_nonneg_and_inf_gain`.
- `Core.lean`: Continuous-ramp linear constraints over `WorldStream` (`eventually_linear_le_cts`, `eventually_linear_ge_cts`), static master linear constraints, boundedness, provability induction, disproof convergence, negation / implication / inclusion–exclusion / affine expectation coherence, plus the buy-low/sell-high oscillation trader (`osc_profit_invariant`, `no_oscillation`) and **Cauchy convergence of beliefs (`belief_cauchy`)** over any Archimedean ordered field (`ℚ`).
- `Timely.lean`: **§4.2 Timely Learning** (`timely_provability_induction`, `timely_disproof_induction`, outpacing arbitrary deduction rates `reveal n`) and **§4.3 Calibration & Unbiasedness** (`DivergentWeighting`, `recurring_unbiasedness_lt`/`gt`, `recurring_calibration_limit`).
- `NonDogmatism.lean`: **§4.6 Non-Dogmatism & Finite Perturbations** (`exploitsStream_of_eventually_eq`, `isLogicalInductorStream_of_eventually_eq` `thm:ifp`, `nonDogmatism_pos`/`lt_one` `thm:nd`, `uniform_nonDogmatism` `thm:obu`) and **§4.7 Conditionals** (`condPrice` `def:condp`, `liftPortfolio` + exact profit identity `portfolioProfit_lift_eq`, `closure_under_conditioning` `thm:scon`).
- `Introspection.lean`: **§4.2 Preemptive Learning** (`preemptive_learning_lower` `thm:tbo`), **§4.9–§4.10 Trust in Consistency & Halting** (`trust_in_finitistic_consistency` `thm:pac`/`thm:pazfc`, `disbelief_in_inconsistent_theories` `thm:incons`, `learning_halting_patterns` `thm:halts`, `learning_nonhalting_patterns` `thm:loops`/`thm:dontwait`), **§4.11 Paradox Resistance** (`paradox_resistance` `thm:lp`), and **§4.12 Self-Trust** (`no_expected_net_update_upper`/`lower` `thm:cee`/`thm:ceu`).
- `Construction.lean`: **§5 Algebraic Construction of `LIA`** — `fixedPoint_nonpos_profit` (`lem:fpl`), `marketMaker_not_exploits` (`lem:mm`), `IsBudgeted` + `budgeter_preserves_exploits` (`lem:budgeter`), `shiftTrader_exploits`, `tradingFirmTrader` + `tradingFirm_dominance` (`lem:tfdom`), and **`lia_is_logical_inductor` (`thm:lia`)**.

**Remaining Paper Pieces (`arXiv:1609.03543`, local reference in `docs/papers/`):**
- **Efficiency & Continuous Strategy Layer (`def:tf`, `def:ec`):**
  - Currently `Market.lean` abstracts the trader class as `𝒯 : Set (Trader Φ R)` (realized schedules), and several §4 witness traders still use discontinuous `if ... then 1 else 0` triggers or an explicit `reveal : ℕ → ℕ` parameter.
  - Target: formalize an abstract **causal continuous expressible-feature strategy algebra** (`Strategy Φ R := Market Φ R → Trader Φ R` closed under `+`, `*`, `min`, `max`, safe reciprocal, finite day-`n` DP) + an abstract **`EfficiencyClass`** capturing only the closure properties `EC` actually uses (countability, polynomial/algebraic closure, subsequence/deferral closure, Kraft/prefix weighting)—allowing poly-time TMs, $O(n^2)$ traders, bounded circuits, or online learners to plug in cleanly without raw TM encodings.
  - Upgrade §4 witness traders to continuous fractional-inventory versions that watch `W.atDay n` rather than knowing `reveal n` in advance, closing the loop cleanly between §4 and §5 (`MarketMaker`).
- **§4.2–4.4 (refinements):**
  - `Persistence of Knowledge` (`thm:perkno`): `sup_{m ≥ n} |P_m(φ_n) - p_n| → 0` once `P_∞(φ_n) → p_n` (corollary of `Preemptive Learning` + round-trip closing).
  - `Unbiasedness From Feedback` (`thm:wub`): convergence (not just limit point `0`) of weighted bias on sparse deferral schedules where truth values are revealed between guesses.
  - `Learning Statistical / Pseudorandom Patterns` (`§4.4`): if no `P`-generable good-feedback weighting detects bias away from `p`, then `P_n(φ_n) → p`.
- **§4.6 (Kraft/prior-weighted):**
  - `Parametric Traders` (`lem:param`), `Occam Bounds` (`thm:ob`: `P_∞(φ) ≥ C · 2^{-κ(φ)}` for an abstract Kraft/prefix complexity `κ`), and `Domination` / `Strict Domination` of an abstract semimeasure `M` (`thm:dus`, `thm:strict`).
- **§4.11–4.12 (refinements):**
  - Interval `Introspection` (`thm:ref`), `Expectations of Probabilities` / `Iterated Expectations` (`thm:epr`, `thm:er`), and weighted conditional `Self-Trust` (`thm:ccee`, `thm:st`: `E_n(X_n · w_n) ≈ E_n(E_{f(n)}(X_n) · w_n) ≳ p · E_n(w_n)`).
- **§5 (concrete oracles & learnable algorithms):**
  - Explicit finite-world `Budgeter` instantiation of `IsBudgeted` on finite support projections (`2^{|supp|}` worlds).
  - Connect `fixedPoint_nonpos_profit` to a fixed-point oracle (Brouwer / Sperner) *and* build a **constructive online / no-regret / Blackwell-approachability** market maker (`Rati/LogicalInduction/Online.lean`) so we have an actually executable/learnable inductor in Lean.

**Beyond the Paper (LI-UDT & Generalizations):**
- **LI-UDT (`Rati/LogicalInduction/Decision.lean`):** Formalize Logical Inductor UDT (counterfactual trading + `ε`-exploration), prove it solves **Newcomb** and avoids **5-and-10** spurious proofs (directly contrasting with `Rati/Modal/Decision.lean`), and formalize **Demski & Garrabrant's *Two Major Obstacles for Logical Inductor Decision Theory*** (exploration-exploitation / zero-probability counterfactuals and non-stationarity), plus *Open-Minded Updatelessness*, *Radical Probabilism*, and *Universal Inductors*.

**Relationship with Modal Agents:**
- Ideally, a unified theory of logical uncertainty should *subsume* modal/Löbian agents—**but we should not assume standard Logical Induction already does this well**.
- A concrete goal is to run Modal Agents and Logical Inductors side by side on the same problems and deliberately study where they agree, diverge, or break.

---

### 3. Reexamining Probability & Chance for Embeddedness

Standard Kolmogorov measure theory assumes an external, complete $\sigma$-algebra of "world states," unobservable classical real equality, and breaks down when conditioning on measure-zero counterfactuals (such as non-taken actions of a deterministic agent).

**Directions to Explore:**
- **Pointfree / Localic Probability & Domain Theory (Vickers, Jones–Plotkin):** Replace point-sets with **frames/locales** of observable (semi-decidable) events, and replace exact reals with **lower reals** or **interval/localic reals** via continuous valuations. Scott-continuity yields domain-theoretic fixed points naturally—ideal for self-referential agents.
- **Measures, Randomness, and Sublocales (Alex Simpson):** Treat null sets and randomness via **sublocales** (nuclei). Conditioning on structural/logical facts or restricting to a "randomness sublocale" works even where point-set measure-zero conditioning fails.
- **Imprecise Probability, Coherent Lower Previsions (Walley), Infra-Bayesianism (Kosoy), & Game-Theoretic Probability (Shafer–Vovk):**
  - Pointfree probability with a *single* valuation still assumes sharp probabilities—missing Knightian uncertainty, adversarial/non-realizable environments, and computational boundedness.
  - Defining uncertainty via superlinear expectation functionals / acceptable gambles / infra-distributions over an abstract ordered ring/semiring directly unifies **imprecise probability** with **Logical Induction's trader/no-arbitrage criterion**.
- **Lean / Mathlib Status:** Mathlib `v4.36.0` includes `Locale`, `FrameAdjunction`, `Sober`, and `Order/Sublocale.lean`, providing basic frame/sublocale primitives, but lacks localic reals, continuous valuations, and measure-theoretic sublocales. Existing personal work in `../LocaleLean/` can be selectively ported/modernized when needed.

---

### 4. Multi-Agent Bargaining & Neutral Points

**Targets:**
- Formalize Diffractor's bargaining theory sequence (*Unifying Bargaining Notions*, *Threat-Resistant Bargaining / ROSE Value*), comparing candidate **neutral points** and solution concepts:
  - **Nash Bargaining Solution**
  - **CoCo Value** (Cooperation / Competition decomposition for transferable utility)
  - **ROSE Value** and generalized threat-resistant bargaining
- Prove axiomatic characterizations (Pareto optimality, symmetry, affine invariance, threat-resistance, reductions between notions) and investigate whether a canonical "neutral point" emerges naturally.
- **Longer-term synthesis:** Connect axiomatic bargaining to **Modal Agents** and **Logical Inductors** negotiating over source codes / policies under logical uncertainty.

---

### 5. Singular Learning Theory (SLT)

**Targets & Formalization Strategy:**
- Full classical SLT relies on **Hironaka's resolution of singularities**, which is huge (though tackling targeted algebraic/blowup fragments in Lean is increasingly plausible over time).
- **Near-term / Structural SLT:** Formalize the **volume-scaling / zeta-function** formulation:
  - Define the RLCT $\lambda$ and multiplicity $m$ from small-loss volume scaling $V(\varepsilon) = \mu(\{w : K(w) < \varepsilon\}) \sim c\,\varepsilon^\lambda |\log \varepsilon|^{m-1}$ (or poles of $\zeta(z) = \int K(w)^z \varphi(w)\,dw$).
  - Prove free-energy / Bayesian generalization theorems directly from volume scaling, and compute exact RLCTs and phase transitions for concrete toy singular models (e.g., $K(x, y) = x^2 y^2$, rank-1 matrix factorization, simple ReLU/linear networks).
- **Searching for a More Natural Language:**
  - Asymptotics in $n \to \infty$ feel like forcing a structural/geometric phenomenon back into numeric land.
  - Explore non-asymptotic formulations:
    - **Multiplier ideals & jumping numbers** (order-theoretic / valuation-theoretic invariants of singularities where the RLCT is the smallest jumping number).
    - **Sublevel filtrations & tropicalization:** Treating $U_\varepsilon = \{K < \varepsilon\}$ as a decreasing filtration (germ / pro-object of open sublocales around the optimal set $W_0$), where Bayesian inference as $\beta \to \infty$ tropicalizes to optimization and SLT measures the leading geometric obstruction to naive tropicalization.
- **Longer-term synthesis:** Connect singular learning geometry (phase transitions, inductive bias, effective complexity) to bounded/logical induction and misspecified or embedded agents.

---

### 6. Anthropics & Detached "Physics-Blobs" *(Exploratory / Longer-Term)*

**Core Critique:**
- Standard anthropic frameworks (**SSA** vs. **SIA**) assume reality can already be cleanly sliced into discrete "observer-moments" or reference classes—an assumption that breaks down in physical reality just like sharp agent/environment boundaries do.

**Direction:**
- Take a **detached, third-person view** over simple **toy physics** (e.g., cellular automata, reversible circuits, or small dynamical worlds) where algorithms/computations appear as **physics-blobs**—instantiated, approximately copied, or replicated across space and time.
- Study how *particular cutouts*, conditioning rules, and logical dependencies behave from outside the agent: what makes a cutout "good" or self-consistent, and how logical correlation across replicated blobs interacts with decision theory, Cartesian frames, and sublocale conditioning.

---

## Proposed Bootstrapping Roadmap

1. **Phase 1 — Modal Agents & Classic UDT Core**
   - Abstract provability logic (GL) + Löbian agents + classic decision problems (Newcomb, Hitchhiker, Counterfactual Mugging, Twin PD).
   - Keep numeric/utility/probability types thin and clean so later generalizations don't require rewriting proofs.
2. **Phase 2 — Generalized Logical Induction & Concrete LI-UDT Tests**
   - Abstract deductive/observational stream + trader algebra over `ℚ` + market criterion.
   - Core LI theorems (coherence, provability induction, calibration) and concrete LI-UDT experiments—comparing directly against Modal Agents and surfacing failure modes / algorithmic bottlenecks.
3. **Phase 3 — Probability Refactor & Bargaining**
   - Use the exact pain points from Phases 1–2 to design the non-classical probability layer (pointfree/sublocales + lower/interval reals + coherent lower previsions / infra-Bayesianism, optionally porting pieces of `../LocaleLean/`).
   - Axiomatic bargaining formalization (Nash, CoCo, ROSE, neutral points) and bridges to modal/LI agents.
4. **Phase 4 — Natural SLT & Detached Anthropics**
   - Volume-scaling / sublevel-filtration / toy-model SLT formalization and exploration of non-asymptotic languages.
   - Toy-physics experiments for detached anthropics, replicated computation blobs, and Cartesian frames.

---

## Open Questions to Keep Revisiting

- What is the *smallest* algebraic structure on prices/valuations needed to prove Logical Induction's core theorems without invoking classical $\mathbb{R}$?
- Where exactly does standard Logical Induction fail to capture modal/Löbian reasoning (or vice versa) on concrete UDT scenarios?
- Can coherent lower previsions / infra-distributions be defined *directly* over locales/sublocales (combining Simpson-style randomness/conditioning with Knightian uncertainty)?
- Does Diffractor's notion of a neutral point / ROSE value extend cleanly when agents only have *imprecise* or *logical* uncertainty about each other's programs?
- What is the cleanest order-theoretic / geometric invariant that captures SLT's RLCT & phase transitions without starting from $n \to \infty$ asymptotics?
- In a toy physics world with replicated computation blobs, what formal criterion distinguishes a "natural" agent cutout from an arbitrary gerrymandered one?
