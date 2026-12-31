# Bounded Reflective Values, Partially Shared Ontologies & Non-Adversarial Asymmetric Agency

> **Research Thread & Formalization Roadmap** (`docs/threads/VALUES_REFLECTION_AND_BOUNDED_AGENCY.md`)
> Bridges `Rati/Values/` (`PreferenceFoundations`, `DynamicCommitment`, `OntologySplitting`, `QuantitativeSplitting`, `ConeROSE`, `DynamicConeBargaining`, `NConeROSE`, `AgentRelativeCones`, `MixedConeCoalitions`) into `Rati/LogicalInduction/` (`Imprecise`, `GapThreshold`, `PerformativeOmniprediction`), `Rati/Bridge/` (`Reflection`, `EpistemicCalibration`), and `Rati/Irrationality/`.

---

## Motivation & Core Thesis

Across the first ten modules of `Rati/Values/`, we built an `ℝ`-free theory of incomplete preferences, ontology cracks, threat-resistant `N`-player Cone-ROSE, agent-relative care networks, coalitional `α`-cores, endogenous timing, and mixed-strategy hedging hierarchies. That layer established the *static* geometry of value cones, but deliberately left two deeper embedded-agency questions open:

1. **Where does apparent incomparability actually come from?**
   In many real alignment settings, incomparability is not a metaphysical primitive — it is a symptom of **bounded computation, incomplete reflection, or an unrefined ontology**. Two options look incomparable because the agent has not yet extrapolated their long-run historical/causal consequences or has not yet carved the conceptual distinction separating them.
2. **How can agents of *different* intelligence / conceptual resolution cooperate non-adversarially?**
   Most game-theoretic models assume either symmetric omniscience or purely adversarial bargaining. Human-AI alignment sits in the harder middle: the AI has deeper computation (`t_AI ≫ t_H`) and finer conceptual distinctions (`Ω` vs. coarse `Z = φ(Ω)`), yet the goal is to characterize **constructive, auditable cooperation** — where the sharper agent helps the human refine concepts and extrapolate values without covert intra-fiber extraction, sycophantic value steering, or premature lock-in.

This thread lays out two tightly coupled research directions (**Track A**, formalized first in `Rati/Values/BoundedReflectiveValues.lean`, and **Track B**, next) plus their unification.

---

## Track A: Bounded Reflective Extrapolation & Logical-Inductor Incomplete Bargaining

### Core Formal Idea
Replace static exogenous value cones with **day-`t` Bid-Ask Logical Inductor envelopes** (`BidAskMarket` in `Rati/LogicalInduction/Imprecise.lean`) pricing outcome utilities or pairwise normative comparisons `[bid_t(φ), ask_t(φ)]`.

- `bid_t < 0 < ask_t` represents **bounded-compute / reflective incompleteness**, not refusal to compare.
- Keeping a genuine spread `[bid_t, ask_t]` avoids forcing premature sharp guesses (which invite early lock-in and manipulation) while staying unexploitable by bounded traders.

### Dragging Logical Induction Back to Finite Time (and Accelerated Axes)
Classical Logical Induction theorems are purely asymptotic (`∀ ε > 0, ∃ N, ∀ t ≥ N, ...`), which risks hiding all alignment-critical phenomena — real exploitation happens at *finite* time `t` while spreads are wide. To study finite-time behavior without collapsing into short-term trivialities, Track A uses **four complementary levers**:

1. **Explicit finite-time Walley envelopes:** Any Bid-Ask market enclosing the day-`t` plausible completion stream `W.atDay t` is unexploitable against `Set.univ` (`walley_envelope_isBidAskLI`) *from day `0` onward*, and bounds finite `m`-step sequential money-pump loss by `∑_{k < m} η_{t_k}` in terms of day-`t` envelope violations `η_t` (zero when exact).
2. **Exact finite-time spread-Lipschitz bargaining bounds:** At *every* finite day `t`, if a true game `G_true` (sharp or incomplete-cone) lies inside `[bid_t, ask_t]` with spread `≤ ε_t`:
   - For arbitrary `n` players, day-`t` cautious ROSE tracks `roseVal G_true` within `2^n * n * ε_t` (and midpoint ROSE tightens the constant to `2^n * n * (ε_t / 2)`).
   - **Exact tight `n = 2` unilateral bounded-compute cap:** Against an infinitely smart opponent (`ε_A = 0`), a bounded-compute cautious ROSE agent with spread `ε_B` has exact two-sided payoff distortion `- (1/2) ε_B ≤ rose2₂ G_true - rose2₂ G_bid ≤ (3/2) ε_B` (and Fast Alice's payoff shifts by at most `ε_B`), with **`3/2` achieved identically** on a 2×2 witness over any ordered field `R`. Contrast this with Cone-Nash / premature scalarization, where an obfuscated threat amplifies `k`-fold spread into unbounded/100% extraction.
3. **"Accelerated-axis" (partial-limit) convergence:** Rather than waiting for *every* normative question to settle as `t → ∞`, split claims into **settled axes** (deducible/core safety comparisons settling by day `t_0`) and **orthogonal open axes** (hard or unanswerable questions retaining a permanent spread `[L, U]`, as governed by `GapThreshold`). Using `bidAsk_maximin_selects_optimal` + `walley_envelope_isBidAskLI`, a Bid-Ask reflector strictly settles optimal actions along the accelerated axis while keeping an unexploitable non-collapsing spread along the open axis forever.
4. **Finite-horizon performative reflection & constructive equilibria (`ℚ`-exact):**
   When an AI extrapolates what a human *would* endorse, the AI's deployment/framing is **performative** — it shapes the human's reflective output `Y(p)`.
   - **Sycophantic Self-Confirmation Trap:** Exact `0`-error performative equilibrium (`Y(p*) = p*`) and `0` Goodhart retraining gap (`performative_stable_no_goodhart_spiral`) do *not* prevent arbitrary value drift! On any malleable reflection band where `Y(p) = p`, *every* point `p*` is a calibrated, zero-retraining-gap equilibrium with full unsteered regret `|p* - v_true|`.
   - **Anchored Contractive Extrapolation:** When reflection satisfies an unsteered influence cap `|Y(p) - v_true| ≤ λ |p - v_true|` (`λ < 1`), every `ε`-performative equilibrium (including the computable `ℚ`-exact bisection witness `perfFixedPointFor Y λ ε`) recovers `v_true` within `ε / (1 - λ)` and bounds true unsteered regret by `2 L ε / (1 - λ)` across every `[0, L]`-bounded downstream loss — composing additively with reader-posterior faithfulness (`IsPosteriorFaithful`) to bound combined performative + persuasive loss by `(a_hi - a_lo) η + 2 L ε / (1 - λ)`.
   - **Open-ended `Reflection.Bounds` co-evolution:** Without assuming any fixed scalar target `v_true`, a Bid-Ask market satisfying triangle coherence induces a `Reflection.Bounds` constraint system whose permitted responses are preserved under vocabulary translations `e : X → Y` up to cumulative spread drift `∑ ε_k`.

### Boundary Result: Strategic & Causal Breakdown of Value-Belief Rotation
Value-belief rotation (`PreferenceFoundations.credal_belief_eq_value_cone_cond`) is a clean gauge symmetry **only** for passive, single-agent, unconditional expected-utility rankings. In multi-agent embedded agency it is a diagnostic boundary, not a modeling engine, because it fails structurally in three distinct ways:
1. **Shared-world diagonal vs. product rotation:** A common credal belief `μ ∈ M` over world state `s` couples all players along the diagonal `(E_μ[u_0], E_μ[u_1])`; rotating beliefs independently into per-player utility cones creates physically impossible off-diagonal pairs `(μ_0, μ_1)`, strictly distorting `coneRoseLower` and `InUniversalAlphaCore`.
2. **Causal action-dependent threats:** When an agent's strategic action shifts the state transition probability `μ(a)`, changing beliefs alters causally reachable threat points whereas utility rotation cannot.
3. **Statewise / ex-post range normalization:** Reweighting states by `μ(s) / μ_0(s)` alters per-state utility ranges, breaking range-normalized bargaining (`ConeROSE` / `ConeNash`) on state-contingent commitments.

---

## Track B: Partially Shared & Asymmetric Ontologies and Non-Adversarial Multi-Intelligence Cooperation

### Core Questions & Why Static Cone-Narrowing Is Not Enough
Track B must avoid merely substituting `fiberBox` into existing cone-narrowing lemmas (`U' ⊆ U`). Its genuine theoretical depth lives in four structural phenomena that **do not exist** for unstructured product cones:

1. **Partially shared ontology graphs (`φ_shared` + private refinements `ψ_i`):**
   Real agents (e.g., human + AI, or two humans from different domains) neither share an identical ontology nor operate in disjoint worlds. They share a **communication / contract vocabulary `Z_shared`** (`φ_shared : Ω → Z_shared`) while each agent `i` possesses private refinements `ψ_i : Ω → Z_i` in areas they care deeply about or have thought harder about (`φ_shared` factors through `ψ_i` only on the shared core, or `Z_shared` is the meet `ψ_0 ∧ ψ_1` of their conceptual lattices).
   - *Key question:* When is the shared vocabulary `Z_shared` **decision-sufficient** for cooperative contracts, vs. when do private distinctions leak into the shared interface as unintended externalities or covert extraction?

2. **Asymmetric ontology lag & intra-fiber extraction (`Ω` vs. `Z = φ(Ω)`):**
   When Agent 1 (smarter / more careful) operates on fine states `Ω` while Agent 0 (human) perceives coarse `Z = φ(Ω)`, Agent 0's actions, observations, and verifiable commitments must be **`φ`-measurable**, whereas Agent 1 can act *inside* Agent 0's unresolved fibers.
   - **Adversarial regime (intra-fiber extraction):** Agent 1 can trade or optimize inside a fiber `φ⁻¹(z)` in ways invisible to Agent 0, inducing indifferent harm or Goodhart collapse on Agent 0's true fine utility `u_0`.
   - **Defensive cost (ontology-lag hedging tax):** Keeping `fiberBox` + cautious ROSE protects Agent 0 from worst-case intra-fiber exploitation, *but* can paralyze mutually beneficial fine-grained actions that Agent 0 cannot yet distinguish (`cautiousRoseVal < exPost`).

3. **Non-adversarial characterization of asymmetric-intelligence cooperation (Human + AI):**
   This is the constructive centerpiece of Track B: *what exact structural conditions allow a strictly smarter / finer-ontology agent (AI) to act inside the weaker agent's (human's) unresolved fibers **beneficially**, beating both naive delegation and cautious paralysis?*
   Candidate formal characterizations to prove:
   - **Intra-fiber alignment / Pareto-compatible delegation:** When the AI acts under an explicit `fiberBox` + `Reflection.Bounds` envelope (or `IsPosteriorFaithful` concept-teaching channel), characterize exactly when **delegated fine optimization strictly dominates coarse `φ`-measurable autonomy** for *every* completion `u ∈ U_H` (zero indifferent harm across unresolved fibers) vs. when any uncertified fine optimization creates an intra-fiber Goodhart gap proportional to fiber diameter `diam_φ(u_H)`.
   - **Auditable Concept-Splitting Certificates (teaching vs. steering):** Formalize a *concept-splitting certificate* proposed by the smarter agent — splitting one coarse category `z` into `(z_a, z_b)` — together with an audit condition (combining `EpistemicCalibration.IsPosteriorFaithful` + `Reflection.Bounds.Retains` + conservative provenance splitting from `QuantitativeSplitting`) guaranteeing that:
     1. the human's Dirichlet crack energy strictly drops (positive value of clarification),
     2. the split does *not* induce covert sycophantic drift (Track A anchoring), and
     3. no third-party / foreign-value coalition can exploit the split via selective gerrymandering.
   - **Non-adversarial cooperative equilibria without equal compute:** Generalize from zero-sum/bargaining threat points to **asymmetric-intelligence team / principal-agent games** where the helper's objective is partially aligned (e.g., overlaps `U_H` up to near-miss error `δ` or carries bounded foreign values), characterizing the exact phase boundary between *safe intelligence amplification* (making the helper smarter strictly helps the human) and *indifferent-harm / Goodhart inversion* (making the helper smarter hurts the human inside unresolved fibers).

4. **Shared-ontology Hirshleifer effects, coalitional gerrymandering & non-refining re-carvings:**
   - **Shared-ontology Hirshleifer loss:** Even under Cone-ROSE, splitting a *shared* concept simultaneously narrows multiple players' `fiberBox` cones and can destroy a veil-of-ignorance Cautious-IR surplus (inducing strategic coarsening incentives).
   - **`n ≥ 3` coalitional concept gerrymandering:** A foreign coalition `{1, 2}` selectively refining only distinctions relevant to its side-trade while keeping Player 0's values coarse.
   - **Non-refining category re-carving (`Z_1` and `Z_2` via common join `Z_1 ∨ Z_2`):** Extending `Reflection.Bounds` from monotone refinements to overlapping ontology shifts where old categories dissolve and re-merge.

---

## Unifying Synthesis: Endogenous Concept Refinement Driven by Bounded Reflection

Once Track A (`BoundedReflectiveValues.lean`) and Track B are both in place, they close a single embedded-agency loop:

- **Why split a concept?** A bounded reflector experiences *two* distinct sources of incomparability: **logical/deductive spread** (`ask_t - bid_t` inside a fixed vocabulary) and **ontological crack spread** (`fiberDiam_φ(u)` from missing distinctions).
- **Endogenous refinement trigger:** Spending compute to refine logical estimates inside a coarse ontology hits a hard floor at the intra-fiber crack diameter (`QuantitativeSplitting`'s Dirichlet crack energy); splitting a concept is strictly rational precisely when intra-fiber spread dominates residual logical spread, and a benign smarter helper bridges asymmetric ontology lag by issuing auditable, drift-bounded concept-splitting certificates.

---

## Implementation Plan

1. **Milestone 1 (Track A Core — merged to `master`, `Rati/Values/BoundedReflectiveValues.lean`):**
   - §1 Bid-Ask Logical-Inductor value cones, closed-form lottery lower-envelope preorder, Walley unexploitability (`Set.univ`), finite-time money-pump bounds, accelerated-axis separation (`bidAsk_maximin_selects_optimal`), and `Reflection.Bounds` bridge.
   - §2 Finite-time spread-Lipschitz Cone-ROSE (`2^n * n * ε` general, exact sharp `3/2` unilateral bounded-compute cap at `n = 2` with tight witness, midpoint halving, threat resistance, and `bidAsk_provability_straddle` convergence).
   - §3 Strategic & causal breakdown of Value-Belief Rotation (diagonal shared-world vs. product-cone separation + causal threat-point break + statewise range break).
   - §4 Performative value extrapolation (`ℚ`-exact): sycophantic self-confirmation trap (zero calibration & retraining error with full unsteered drift) vs. anchored contractive `perfFixedPointFor` recovery + `IsPosteriorFaithful` combined bound + multi-step `Reflection.Bounds.Retains` stability.
   - §5 Kernel-verified separations contrasting asymmetric-compute obfuscation under Cone-Nash vs. Bid-Ask Cone-ROSE and sycophantic vs. anchored performative bisection.
2. **Milestone 1B (Track A Generalization — merged to `master`, `Rati/Values/ReflectiveExtrapolation.lean`):**
   - §1 General ordered-field `DiffBounds X R` and polyhedral comparative Bid-Ask cones `bidAskDiffCone` (strictly resolving box-cone baseline ambiguity `[L, U]`), finite-time comparative cycle pump bounds, plus direct `GapThreshold` bridge (`normative_disagreement_threshold_dichotomy`).
   - §2 Heterogeneous-compute `N`-player ROSE sensitivity (`2^n * ∑ j, ε j`, eliminating the `n` factor against `(n - 1)` infinitely smart opponents), zero-downside cautious TU contracts (`bidAskCautious_deal_zero_downside_surprise`), and the exact `n = 2` cell-wise Midpoint (`1 * ε` distortion, up to `ε / 2` downside) vs. Cautious (`3/2 * ε` distortion, zero downside) tradeoff.
   - §3 Multi-claim / vector performative value extrapolation bridged to `AgentRelativeCones`: exact `↔` Leontief resolvent support theorem (`0 < resolventCoeff Λ hΛ i j ↔ CarePath Λ i j`), componentwise Leontief drift bounds (`multiClaim_leontief_drift_bound`), exact causal insulation from unlinked biased issues (`multiClaim_causal_insulation_zero_drift`), and the `rowSum Λ = 1` echo-chamber phase transition.
   - §4 Online multi-group non-Lipschitz performative `L1` unsteered value recovery (`online_defensive_l1_recovers_unsteered_values` via `performative_defensive_multicalibration_rat`, covering BOTH suggestible `0 ≤ α < 1` AND contrarian/anti-inductive `α < 0` reflection!), simultaneous omniprediction (`online_defensive_recovers_and_omnipredicts`), and concrete contrarian separation against greedy ERM.
3. **Milestone 1C (Track A Stochastic & Reflective-Oracle Completion — merged to `master`, `Rati/Values/StochasticReflectiveEquilibria.lean`):**
   - §1 Interval/cone distance geometry `distToInterval` (`1`-Lipschitz, `R`-general) + flagship stochastic `1 - δ` high-probability online binary-feedback `L1` cone recovery (`online_stoch_high_prob_cone_l1_recovery` via `performative_stoch_multical_high_prob_rat` & `performative_stoch_omniprediction_high_prob_rat`, zero union-bound blowup in `m` or `|ι|`), covering arbitrary unresolved value cones `[v_lo i, v_hi i]` for ALL non-sycophantic `α ≠ 1` from pure binary Bernoulli feedback `b_t ∈ Bool`.
   - §2 Nonlinear & cone-valued multi-claim Leontief drift (`multiClaim_cone_leontief_drift_bound` & `multiClaim_cone_causal_insulation`), constructive `ℚ`-exact vector `ε`-performative equilibrium existence via Sperner (`multiClaim_performative_eq_exists_rat` & `multiClaim_cone_exists_and_lands_near_cone_rat`), and `ℝ`-free global `Λ`-contractive uniqueness + geometric `lam^T` Picard iteration rates.
   - §3 Reflective-oracle equilibria with incomplete & agent-relative cones (`interdep_approx_nash_exists_rat`, `cautiousCone_approx_nash_exists_rat`, `oracleProg_multiAgent_reflective_eq_exists_rat`), plus the exact four-regime phase diagram uniting `AgentRelativeCones` & `ReflectiveOracle` on symmetric Prisoner's Dilemma (`reflective_fairbot_pd_four_regime_phase_diagram`).
4. **Milestone 1D (Track A Unification & Sharpening Pass — merged to `master`, in-place across `ReflectiveExtrapolation.lean` & `StochasticReflectiveEquilibria.lean`):**
   - **Bellman-Ford / Gallai-Roy Potential Theorem (`exists_potential_iff_no_neg_cycle` & `bidAskDiffCone_nonempty_iff_no_neg_cycle`):** drops BOTH `hdiag` and `htri` from comparative Bid-Ask cones over any finite nonempty `X` and ordered field `R` (exact `↔` nonemptiness iff no negative directed cycles), plus `DiffBounds.chain_retains_sum` & `reflectionBoundsToDiffBounds` uniting `Bridge.Reflection.Bounds` with `DiffBounds X R`.
   - **Master Leontief Subsolution & Lyapunov Drift Principle (`leontief_subsolution_le`, `multiClaim_lyapunov_leontief_drift_bound`, `multiClaim_lyapunov_causal_insulation`):** unifies sharp-target drift, interval-cone drift, contractive uniqueness, AND yields one-sided safety-floor preservation (`multiClaim_safety_floor_leontief_bound`) for free.
   - **All `α ≠ 1` Recovery + High-Probability *Unsteered* Omniprediction (`online_stoch_unsteered_omniprediction_high_prob_rat`):** extends binary-feedback cone `L1` recovery from `α < 1` to ALL `α ≠ 1` (including hyper-confirming `α > 1`!), and closes the gap from *performative* regret to finite-time **UNSTEERED** decision regret against any time-varying `v_true t ∈ [v_lo, v_hi]` across all `[0, L]`-bounded losses. All online recovery theorems anchor a subgroup only at the rounds it takes part in, so subgroups may have different values. `online_stoch_questions_recover_own_values` is the resulting statement for one adaptively chosen question a round.
   - **Heterogeneous `NPlayerConeGame` ROSE & Simultaneous Sharpness (`bidAsk_heterogeneous_coneRose_lipschitz`, `twoPlayer_unilateral_cautious_and_midpoint_simultaneous_sharp`):** lifts `2^n * ∑ j, ε j` to incomplete-cone games and proves `(3/2) * ε` (Cautious) and `1 * ε` (Midpoint) are simultaneously exact on one 2×2 game.
   - **Joint Value-and-Empathy Cone Equilibria & Empathy-Cone Boundary (`interdep_jointCone_cautious_approx_nash_exists_rat`, `reflective_fairbot_pd_empathy_cone_boundary`):** extends constructive `ε`-Nash existence to simultaneous uncertainty over `(V κ, W κ)`, and proves unanimous FairBot `(C, C) > (D, D)` across ANY contractive cone `[w_lo, w_hi] ⊆ (-1, 1)` vs. raw-play incomparability across `1/3` and full incomparability across resonance `w = 1`.
5. **Milestone 2 (Track B Core — merged to `master`, `Rati/Values/AsymmetricSharedOntologies.lean`):**
   - **§1 Partially Shared Ontology Lattices, Cautious Contract Sufficiency & Non-Refining Re-Carvings (`ℝ`-free):** `PartiallySharedOntology` (`φ_S` shared + private `ψ_i` + conceptual join `joinMap ψ`), exact cone & cautious-value lattice sandwich (`partiallyShared_cone_sandwich`), exact `↔` strict cone narrowing criterion (`fiberBox_eq_of_refines_iff`), exact `1 * Δ` cautious shared-contract regret bound (`cautious_shared_contract_regret_le_diam`, half of `ontology_mismatch_regret_le`'s `2 * Δ`!), zero-leakage sufficiency (`shared_language_sufficient_iff_zero_diam`), and Bellman-Ford non-refining ontology re-carving via the common join `Z₁ × Z₂` (`nonRefining_recarving_compatible_iff_no_neg_cycle`, `nonRefining_join_shrinks_both_cones`).
   - **§2 Asymmetric Ontology Lag, Intra-Fiber Extraction & Safe Intelligence Amplification (`ℝ`-free):** exact intra-fiber extraction cap & 100% indifferent-harm realization (`intraFiber_extraction_exact_cap`), flagship **Safe Intelligence Amplification Threshold** (`safe_intelligence_amplification_threshold`: `2 * δ < fiberOptGain ψ φ u_H` strictly beats coarse human cautious autonomy and scales monotonically under finer AI ontologies), certified cone delegation measured against the outcome the human already has (`coarse_check_certifies_iff`: checking only the coarse concept certifies loss `≤ η` iff every completion has crack diameter `≤ η`), and sharp `Fin 4` phase-boundary separation (`capability_amplification_vs_goodhart_inversion_separation`: `F < 2 * G` amplifies `0 → +G`, `2 * G < F` causes Goodhart capability inversion `0 → -G`!).
   - **§3 Auditable Concept-Splitting Certificates & Endogenous Splitting Trigger (`R` / `ℚ` / `ℝ`):** `ConceptSplitCertificate` uniting ontological refinement, a two-way commitment check (`Retains`: old judgments stay permitted; `Binds`: old commitments stay binding on weighted averages), and provenance weight conservation (`conceptSplitCertificate_guarantees`), `ℚ`-exact steering bound showing that values elicited after a certified split still honour the original commitments (`certified_split_anti_steering_bound`), and the **Unifying Synthesis** (`endogenous_split_trigger_vs_logical_compute` bridging `QuantitativeSplitting` & Track A: infinite in-ontology deductive compute hits the hard Dirichlet crack floor `energy (μ.flow z) u / 2`, while splitting `z → z'` beats infinite additional compute iff conditional expectations change on some state).
   - **§4 Multi-Agent Strategic Dark Side (`ℝ`-free):** Shared-Ontology Hirshleifer destruction of cooperative surplus (`shared_ontology_hirshleifer_destroys_surplus`, dual to `concept_split_unlocks_bargaining_surplus`), and `n = 3` **Coalitional Concept Gerrymandering** (`threePlayer_coalitional_concept_gerrymandering`: coalition `{1, 2}` selectively refining only its own side-trade fiber jumps `cautiousAlphaMaximin` `0 → 5`, blocks `(2, 2, 2)`, squeezes Player `0` down to `≤ 1 < 2` in every cautious `α`-core payoff, drops Player `0`'s `cautiousRoseVal` `2 → 4/3`, and ejects `cautiousRoseVal` itself out of the cautious `α`-core while Player `0`'s ontology and utility remain 100% untouched!).
6. **Milestone 2B (Track B Generalization & Sharpening Pass — in place in `Rati/Values/AsymmetricSharedOntologies.lean`):**
   - **Exact factor-2 cautious vs. proxy regret separation (`cautious_vs_proxy_regret_exact_factor_two_separation`):** proves on `Fin 4` (for arbitrary `Δ > 0`) that honest conditional-expectation proxies `r_c ∈ [fiberMin, fiberMax]` hit exact regret `2 * Δ`, while cautious maximin uniquely selects the safer fiber and hits exact `1 * Δ`.
   - **Quantitative non-refining re-carving certificates (`NonRefiningRecarveCert`, `nonRefining_recarveCert_guarantees`):** extends commitment-retaining certificates from strict refinements to dissolving/re-merging ontology shifts `(Z₁, Z₂)` via `Z₁ × Z₂`, proving old-to-new transfer within `δ_merge + ε₁` at every world and new-to-old transfer, averaged over old concepts, within `ε_b`. Overlap is checked only at realized pairs, and `NonRefiningRecarveCert.of_overlap` audits it from `C₁` and `C₂` alone.
   - **Stochastic, approximate-AI, and unresolved-cone safe intelligence amplification (`stochastic_safe_intelligence_amplification`, `cone_safe_intelligence_amplification`, `safe_amplification_two_delta_sharp`):** generalizes the `2 * δ` amplification boundary to arbitrary stochastic/quantilized policy sets `P_H ⊆ P_A ⊆ ProbDist Ω R` with `η`-approximate AI optimization (`2 * δ + η < p_star.expect u_H - p_H.expect u_H`), to unresolved finite cones `U_H, U_A` within Hausdorff distance `δ` (unanimously beating coarse cautious cone autonomy across EVERY completion `κ_H`), and proves the `2 * δ` constant is exact (attained at tie and approached strictly to `2 * δ - ε`).
   - **Multi-step certified concept-split chains & online binary-feedback anti-steering (`conceptSplitCertificate_chain`, `certified_split_online_stoch_anti_steering`):** proves `T`-round `ConceptSplitCertificate` composition has additive tolerance `∑_{k < T} ε k` in both directions of the commitment check and exact cumulative weight conservation; and composes Track B's certificate with Track A's online recovery: with probability `1 - δ`, average forecasts learned from yes/no answers on the new concepts honour the original commitments within `ε_ret + (R_stoch / N + δ_s) / κ + 2 / (m + 1)`, where `N` is the least question weight any new concept received.
   - **General `n`-player coalitional refinement bounds & constitutional anti-gerrymandering (`general_nPlayer_coalitional_refinement_bounds`, `nonPredatory_refinement_preserves_bystander_core`):** lifts `n = 3` gerrymandering to arbitrary `n`-player games with coalition `S` and fiber-shift vector `Δ`: exact `alphaMaximin` jump cap `∑_{j ∈ T} Δ j`, frozen bystander outside options (`Disjoint T S`), exact bystander core-squeeze `∑_{i ∈ Sᶜ} pay i ≤ alphaMaximin Gr univ - alphaMaximin Gr S`, and heterogeneous `roseVal` distortion cap `2^n * ∑_{j ∈ S} Δ j`; plus proves every *non-predatory* refinement upgrades every pre-refinement `α`-core allocation to `pay + bonus ∈ InAlphaCore Gr` with zero bystander expropriation!

7. **Rarely asked questions (`Rati/Values/RareQuestions.lean`):** the online recovery theorems gave every question an allowance growing like the square root of the whole run, which says nothing about a rarely asked one.
   - **One question a round:** the existing forecaster was already fine and only its analysis was lossy. A question's calibration error is bounded by its own count (`one_question_miss_le`), so each question is learned at its own rate (`questions_recover_at_own_rate`).
   - **Overlapping groups:** here the algorithm is at fault. The accumulated error of a large group steers the forecast at the few rounds a small one gets. In simulation, a sub-concept asked 40 times ended with calibration error 0.65, 1.68 and 1.73 times `√40` after 400, 4,000 and 40,000 rounds. Dividing each group's error by its count first gave 0.32, 0.26 and 0.29. `ownForecast` does this, and `groups_recover_at_own_rate` proves the bound. That the existing forecaster fails is simulated, not proved.
   - **After a certified split:** the old concept is learned at the rate of all questions about its parts, whatever the number of parts. Only the new distinctions pay for being rare (`certified_split_learns_at_own_rates`).
   - **Limit:** no method can beat a constant times `1 / √n` from `n` yes/no answers (`no_estimate_beats_own_count`). A split into `k` equally asked parts therefore needs about `k` times as many questions to learn every part as well as the whole.
   - **Failure probability (`Rati/Values/SharpNoise.lean`):** it now costs a logarithm. Squared noise divided by a group's own random count has bounded exponential moments (`exp_surprise_sq_le_one`), so a failure probability `2 ^ (-ℓ)` costs `2 * ℓ` (`questions_recover_in_bits`, `groups_recover_in_bits`, `certified_split_learns_in_bits`). With one question a round the run length also drops out.
   - **Open:** the allowance has a spare factor `√k` for the parts of a `k`-way split. The split theorem gives the parts priority `1 / k`, which the proof needs and practice does not: in simulations with 1,500 rounds, equal priorities learned the parts about 1.5 times more accurately and the old concept equally well.
8. **No forecast grid (`Rati/Values/RunningAverage.lean`):** calibrating on a grid of `m + 2` points costs a rare question an error of `2 / (m + 1)` per asking and a factor `m + 2` inside the square root. If responses are anchored, as every recovery theorem assumes, the running average of a question's own answers does better without any grid.
   - **Optimal rate:** expected squared error at most `gain ^ 2 / (4 * (T + 2 * gain - 1))` after `T` answers (`repeated_question_error_le`), against the lower bound `no_estimate_beats_own_count`. It covers intervals of values, shocks (`shock_widens`), and an unknown influence of forecasts on answers, given only `1 - α ≥ 1 / gain`.
   - **High probability:** the same exponential argument gives every question's final and past errors at once (`rare_questions_without_grid`), with failure probability `2 ^ (-ℓ)` at a cost of `2 * ℓ` and no run length.
   - **How much sooner it helps:** askings needed to guarantee an average error of 0.2 per asking with `gain = 1`, using the best `m` for the grid:

     | Failure probability | Grid, second moments | Grid, `SharpNoise` | Running average |
     |---|---:|---:|---:|
     | `2 ^ (-4)` | 187,886 | 34,020 | 754 |
     | `2 ^ (-7)` | 1,673,765 | 44,718 | 1,213 |
     | `2 ^ (-20)` | 2.2 × 10¹⁰ | 90,661 | 3,181 |
   - **Couplings `α > 1` do not occur without shocks** (`coupling_range`): a chance stays between 0 and 1, so it cannot overreact to every forecast. The parts of earlier results about hyper-confirming `α > 1` are therefore empty in that case.
   - **What the grid is still for:** answers that drift without an anchor (`running_average_lags`), and groups that overlap.
9. **Values that change (`Rati/Values/DriftingValues.lean`):** a learner's values may drift while they are being taught, also because of the teaching. Averaging all answers then falls behind. Moving a fixed fraction towards each answer keeps up.
   - **Guarantee:** squared errors add up to a noise term proportional to the step, a toll for each move, and constants (`tracking_error_le`). A move may depend on earlier answers and forecasts, so change caused by the asking is covered.
   - **Speed limit:** a value can be followed to within about `ε` if it moves at most `ε ^ 3 / (8 * gain ^ 2)` between consecutive askings (`speed_limit`), and no method allows more than a constant times `ε ^ 3` (`no_method_follows_faster`). Halving the error allows an eighth of the speed.
   - **Consequence for splitting (arithmetic from the bounds, not formalized):** if a concept's values move at a fixed speed per round, splitting it into `k` equally asked parts makes each part move `k` times as far between its askings. The best possible error for each part then grows like `k ^ (1 / 3)` and does not shrink with more rounds. For values that stay put, a finer split only takes longer.
   - **Simulation:** root mean square errors for a value that wanders between 0.2 and 0.8, with step `2.5 * v ^ (2 / 3)`:

     | Drift per asking `v` | Running average | Grid, `m = 8` | Fixed step |
     |---|---:|---:|---:|
     | 0.01 | 0.174 | 0.174 | 0.133 |
     | 0.001 | 0.172 | 0.121 | 0.068 |
     | 0.0003 | 0.190 | 0.060 | 0.040 |

   - **Open:** choosing the step without knowing the speed of change, the error at one chosen moment rather than on average, and better constants. In simulations the guaranteed squared error was about 9 to 40 times the actual one.

---

## Teaching & Learning Concepts in a Good Manner: Interactive Certified Concept-Splitting Dialogues

Across Milestones 1–2B we built the static and online primitives for bounded reflection, partially shared ontologies, safe delegation, and auditable concept-splitting certificates. Together, they point directly to a deeper, unifying alignment problem that rarely gets formalized directly: **what does it mean for a smarter agent to *teach* concepts in a Good manner — and for a bounded agent to *learn* concepts in a Good manner?**

### Why Concept Teaching Is Strictly Harder Than Information Transmission

Classical models of helpful communication (Bayesian persuasion, CIRL, cooperative IRL, debate with fixed state features) assume both Teacher and Learner already share a fixed state space `Ω` and merely update probabilities over it. In real human-AI interaction — and in human mentorship, science, and moral progress — the central bottleneck is **ontological**:

- The Teacher has finer distinctions (`ψ_T : Ω → Z_T`) or better cross-cutting conceptual abstractions (`Z_2`) than the Learner (`φ_L : Ω → Z_L`).
- Simply telling the Learner "do action `a`" or "trust my scalar score `u_A`" forces blind deference and creates intra-fiber Goodhart / indifferent-harm risks (`intraFiber_extraction_exact_cap`, `capability_amplification_vs_goodhart_inversion_separation`).
- Conversely, dumping the Teacher's entire raw state space `Ω` onto the Learner is impossible under bounded cognitive bandwidth and risks destroying valuable coarse abstractions or Hirshleifer veil-of-ignorance commitments.

A **Good concept-teaching interaction** sits in the middle: the Teacher incrementally introduces *new distinctions* (`z → (z_a, z_b)`) — or proposes *non-refining conceptual re-carvings* (`Z_1 ⇝ Z_2`) when folk categories dissolve — so that the Learner's own reflective values become clearer, better grounded, and more actionable **without** the Teacher covertly steering what the Learner cares about.

### Five Failure Modes of Bad Concept Teaching & Bad Concept Learning

Our formal results in `Rati/Values/` already pin down five distinct pathologies that naive concept teaching falls into:

1. **Persuasive Partitioning & Framing Steering (Kamenica–Gentzkow Bias):**
   Choosing *which* distinctions to highlight and how to phrase them specifically to shift the Learner's posterior toward actions the Teacher prefers, rather than reducing the Learner's genuine decision-relevant cracks. Even factually true distinctions can mislead if the signaling channel violates `IsPosteriorFaithful`.
2. **Sycophantic / Performative Value Drift:**
   Because the Learner does not yet have fully settled preferences on a newly carved sub-concept, the Teacher's framing is *performative*: it influences the Learner's endorsement `Y(p)`. On any malleable band where `Y(p) = p`, naive calibration or approval-maximizing dialogue reaches `0`-error performative equilibrium (`performative_calibration_permits_arbitrary_value_drift`) while pulling the Learner arbitrarily far from their unsteered reflection!
3. **Concept-Cloning & Weight-Share Hijack:**
   Splitting one favored value category into `k` fine sub-categories without provenance conservation inflates its share of aggregate attention, budget, or voting weight at the expense of unsplit bystander values (`budget_share_clone_collapse`).
4. **Premature Scalarization & Destructive Category Dissolution:**
   Pressuring the Learner to pick sharp point values on newly split sub-concepts before reflecting destroys honest cone incomparability (`premature_scalarization_vs_cone_split`), while carelessly dissolving an old concept can create cyclic contradictions across surviving commitments (`nonRefining_recarving_compatible_iff_no_neg_cycle`).
5. **Hirshleifer Destruction & Coalitional Concept Gerrymandering:**
   In multi-party settings, teaching a shared distinction at the wrong time can shatter a veil-of-ignorance insurance surplus (`shared_ontology_hirshleifer_destroys_surplus`), and selectively teaching private refinements only to a favored coalition `S` can squeeze unrefined bystanders `Sᶜ` out of the `α`-core and distort `roseVal` even when bystanders' own ontologies never changed (`general_nPlayer_coalitional_refinement_bounds`, `threePlayer_coalitional_concept_gerrymandering`).

### Six Auditable Pillars of *Good* Concept Teaching (Teacher Discipline)

Combining Track A and Track B yields a crisp, formal specification of **Good concept teaching**:

1. **Crack-Driven, Posterior-Faithful Proposals (Not Persuasion-Driven):**
   The Teacher communicates through an `ε_ep`-posterior-faithful channel (`IsPosteriorFaithful π_W G ε_ep`, capping persuasion welfare loss by `(a_hi - a_lo) * ε_ep`) and prioritizes splitting fibers that yield genuine **Dirichlet crack-energy reduction** `2 E[(E[u|z'] - E[u|z])^2]` (`endogenous_split_trigger_vs_logical_compute`) rather than maximizing Teacher-favorable action shifts.
2. **Certified Commitment Retention & Provenance Conservation Across Rounds:**
   Every refinement step ships with a `ConceptSplitCertificate`, so `T` sequential teaching rounds compose with **additive** commitment drift `∑_{k < T} ε k` and exact zero bystander weight-share distortion (`conceptSplitCertificate_chain`). The certificate checks both directions: old judgments stay permitted, and old commitments stay binding on weighted averages. The first check alone would pass a Teacher who quietly erases every commitment (`conceptSplitCertificate_rejects_loosening`). When a Learner's vocabulary capacity is tight or an old folk category genuinely dissolves, the Teacher instead supplies a `NonRefiningRecarveCert` verifying Bellman-Ford cycle-free compatibility on `Z₁ × Z₂` and bounding old-to-new transfer by `δ_merge + ε₁` and new-to-old transfer by `ε_b` (`nonRefining_recarveCert_guarantees`).
3. **Anti-Sycophantic Online Elicitation Under Noisy Endorsements:**
   When querying the Learner on newly carved sub-concepts via noisy binary feedback `b_t ∈ Bool`, the Teacher uses defensive/multicalibrated elicitation (`certified_split_online_stoch_anti_steering`) rather than greedy approval chasing — guaranteeing with probability `1 - δ` that what is learned still honours the Learner's original commitments, for couplings bounded away from the sycophantic `α = 1`. Each sub-concept needs an anchor only at the rounds that ask about it. Unsteered decision regret is `online_stoch_unsteered_omniprediction_high_prob_rat`.
4. **Safe Interim Delegation Inside Still-Unresolved Fibers:**
   Because teaching takes multiple rounds and the Learner cannot absorb `Ω` all at once, the Teacher must act safely *during* intermediate partial-understanding stages. Good teaching pairs incremental splits with **certified interim delegation** — maintaining either a certified loss budget `η` relative to where the Learner already stands, across the unresolved cone (`IsCertifiedConeDelegation`; budgets add over successive delegations, and keeping the coarse concept suffices only when its crack diameter is at most `η`) or operating strictly inside the safe amplification window `2 * δ + η < optGain` (`stochastic_safe_intelligence_amplification`, `cone_safe_intelligence_amplification`), so that capability strictly helps the Learner rather than triggering Goodhart inversion.
5. **Non-Predatory Multi-Party Fairness & Hirshleifer Consent:**
   When teaching concepts that enter multi-agent contracts or shared governance, the Teacher checks **non-predatory refinement** (`nonPredatory_refinement_preserves_bystander_core`): guaranteeing that the unlocked grand-coalition surplus (`∑ bonus = Δ_univ`, `Δ_T ≤ ∑_{i ∈ T} bonus i`) upgrades every pre-split `α`-core allocation with zero bystander expropriation — and flagging Hirshleifer-destructive shared splits for advance risk-sharing/consent before revealing them.
6. **"Teaching the Lens, Not the Answer" (Preserving Cone Humility):**
   A Good Teacher hands the Learner a *refined conceptual partition plus honest fiber-box bounds* (`fiberBox`), never forcing premature scalar answers on newly opened sub-fibers. Newly exposed moral/empirical questions stay explicitly represented as open intervals/cones (`bidAsk_accelerated_axis_settles_with_open_orthogonal`) until the Learner's own reflective compute or independent evidence settles them.

### Four Disciplines of *Good* Concept Learning (Bounded Learner Protocol)

Good concept learning is the symmetric dual — the protocol a bounded Learner (human or weaker AI) follows to absorb new distinctions from a smarter Teacher without losing agency:

1. **Endogenous Compute-vs-Splitting Allocation:**
   Invest internal reflective compute (`ask_t - bid_t`) inside the current ontology while logical uncertainty dominates fiber diameter; request or accept a concept split *precisely* when deductive refinement approaches the hard Dirichlet crack floor `energy (μ.flow z) u / 2` (`endogenous_split_trigger_vs_logical_compute`).
2. **Cautious Fiber-Box Adoption (Factor-2 Regret Advantage & Zero Downside Surprise):**
   Rather than adopting an unverified point proxy on a coarse or newly split category, act cautiously over `fiberBox` (`cautious_vs_proxy_regret_exact_factor_two_separation`), cutting worst-case regret in half from `2 * Δ` to `1 * Δ` and guaranteeing zero downside surprise on cooperative contracts (`bidAskCautious_deal_zero_downside_surprise`).
3. **Audit-First Acceptance & Cycle-Free Re-Carving:**
   Verify `ConceptSplitCertificate` (old judgments still permitted, old commitments still binding, bystander weights conserved) on refinements, and Bellman-Ford `HasNoNegCycle` + `NonRefiningRecarveCert` on category dissolutions before retiring old concepts, preventing silent normative drift and concept-cloning hijacks.
4. **Maintaining an Anti-Sycophantic Anchor & Multi-Teacher Triangulation:**
   Ground newly split sub-concepts against independent evidence, historical `Reflection.Bounds`, or multiple partially aligned Teachers (staying strictly off the sycophancy singularity `α = 1` and preserving Leontief causal insulation on untouched core values via `multiClaim_lyapunov_causal_insulation`).

### Formalization Roadmap (Milestone 3 — `Rati/Values/InteractiveConceptTeaching.lean`)

When we open Milestone 3, the natural cohesive targets are:

1. **Multi-Round Certified Teaching Dialogues (`TeachingDialogue`):** Formalize an alternating `T`-round protocol where each round combines a Teacher-proposed `ConceptSplitCertificate` (or `NonRefiningRecarveCert`), Learner certificate audit, and online binary endorsement elicitation (`certified_split_online_stoch_anti_steering`), proving simultaneous monotone Dirichlet crack-energy descent `E_0 ≥ E_1 ≥ ... ≥ E_T`, cumulative commitment retention `∑_{k < T} ε k`, and high-probability unsteered regret control.
2. **Cognitive-Bandwidth-Constrained Active Splitting & Forced Re-Carving (`|Z_t| ≤ K`):** Model a Learner with a finite vocabulary capacity `K`: teaching a high-value distinction once `|Z_t| = K` *forces* coarsening/merging a low-crack pair (`NonRefiningRecarveCert`), formalizing optimal crack-reducing re-carving under bounded working memory (directly linking `QuantitativeSplitting` to MDL/SLT compression!).
3. **Benign vs. Stealthy-Steering Teacher Auditability:** Characterize sharp statistical/logical conditions under which a bounded Learner can distinguish a benign near-miss Teacher (`δ`-aligned, `IsPosteriorFaithful`) from a covertly steering or gerrymandering Teacher using cross-fiber consistency checks and `DiffBounds` cycle detection.
4. **Multi-Teacher Concept Triangulation (Partially Shared Teacher-Learner Graphs):** Given `k` imperfect Teachers with distinct private ontologies `ψ_1, ..., ψ_k` and distinct alignment biases `δ_1, ..., δ_k`, characterize when joining their certified refinements (`joinMap`) and taking conservative cone intersections strictly beats trusting any single Teacher alone (and when correlated Teacher blindspots defeat triangulation).
5. **Constitutional Multi-Party Concept Governance:** Extend `nonPredatory_refinement_preserves_bystander_core` to sequential multi-agent teaching dialogues where split proposals require verifiable non-predatory surplus certification (or ex-ante Hirshleifer side-payment insurance) before entering the shared contract language `φ_S`.
