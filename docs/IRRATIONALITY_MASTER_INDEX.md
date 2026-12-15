# Master Index, Synthesis, & Dynamic Frontiers: Human Irrationality, Reward Learning, and Embedded Alignment

> **Scope:** Unified navigation index and synthesis for the **35-module, 27,629-line verified Lean 4 programme** inside `Rati` (`8` modules in `Rati/Learning/`, `24` in `Rati/Irrationality/`, `3` in `Rati/Bridge/` — zero `sorry`, zero custom axioms, strict one-way pillar dependency `Irrationality → Learning`), recording the Wave-5 structural insights and formalizing blueprints for the remaining multi-step dynamic & CIRL frontiers.

---

## 1. Document Graph

| Document | Focus |
|---|---|
| [IRRATIONALITY_AND_LEARNING.md](IRRATIONALITY_AND_LEARNING.md) | Core 6-slot factored Bellman algebra, Chan–Critch–Dragan (2021) foundations, `ℝ`-free quantilization, and full 35-module directory tree. |
| [IRRATIONALITY_PROBING_DIRECTIONS.md](IRRATIONALITY_PROBING_DIRECTIONS.md) | 7-area literature map (PBRS/STARC, Pinsker/Le Cam/Fano, Gibbs/KL-reg & Goodhart, Armstrong–Mindermann & BMA, $(\beta, \delta)$ time-inconsistency & false beliefs, active probing, credal bridges). |
| [NORTH_STAR_ALIGNMENT.md](NORTH_STAR_ALIGNMENT.md) | Synthesis of **Non-Paternalistic Debiased Mild Optimization**, 4-term closed-loop regret decomposition, Best-of-$N$ & autoregressive realizability, and candid LLM bridge analysis. |
| [EMBEDDED_INFLUENCE_AND_COMPARTMENTALIZATION.md](EMBEDDED_INFLUENCE_AND_COMPARTMENTALIZATION.md) | Kosoy pre-interaction $\theta_0$ imprinting, irrational VoI failure & Bayesian persuasion, `Truth Core ∘ Minimal-Fix Interface` + Interface Redundancy when no VoI harm, non-realizable BMA, infra-Bayesian bridge, and corrigibility under irrationality. |
| [FRONTIERS_OF_ALIGNMENT_STRUCTURE.md](FRONTIERS_OF_ALIGNMENT_STRUCTURE.md) | Noticing irrationality (WARP/money-pump/akrasia/resource-rationality), normative uncertainty & reversibility, coherent Bellman envelopes & Safe Bootstrap Window, ontology cracks & RLHF spirals, and Walley `[bid, ask]` calibration bridges. |
| [SOFT_EDGES_HIERARCHY_AND_BARGAINING.md](SOFT_EDGES_HIERARCHY_AND_BARGAINING.md) | Arbitrary-layer reflective hierarchies, ROSE disagreement-point-invariant anchoring, asymmetric Human+AI architectures, restoring forces beyond static $w_0$, Soft-Edge Alignment (hybrid coup deterrence, optimal timing, stealth drift, honest disclosure trap). |

---

## 2. Complete 35-Module Theorem Catalog

### Pillar I — General Statistical Learning (`Rati/Learning/`, 8 modules, 5,736 lines, strictly independent of `Rati/Irrationality/`)
1. **[Channel.lean](../Rati/Learning/Channel.lean)** (461 L, `ℝ`-free): `ProbDist`, `Channel`, garbling `Channel.comp`, `BlackwellDominates`, `Identifiable`, `Channel.prod`, exact Bayes `posterior`, `slicePsi`, `marginalizePsi`.
2. **[Information.lean](../Rati/Learning/Information.lean)** (675 L): `entropy`, `klDiv`, Gibbs' inequality, `log_sum_ineq`, `condEntropy`, `mutualInfo`, Data Processing Inequality, exact misspecification decomposition (`expectedLogLoss_eq_condEntropy_add_kl`), exact worse-than-prior iff, `(θ, ψ)` marginalization bound.
3. **[FiniteSample.lean](../Rati/Learning/FiniteSample.lean)** (929 L): `ProbDist.iid` / `Channel.iid`, sample-size monotonicity, product subadditivity, KL additivity, Bhattacharyya exponential lower bound (`mutualInfo_iid_bool_uniform_ge`), general interior-maximum theorem & `boltz_iid_u_curve`.
4. **[Extraction.lean](../Rati/Learning/Extraction.lean)** (576 L): `Channel.Confounded`, multi-environment `Channel.piProd`, exact confounding chain rule `I(Θ; Y|Ψ) - I(Θ; Y) = I(Θ; Ψ|Y)`, `≤ H(Ψ)` bound, zero-confounding extraction.
5. **[Minimax.lean](../Rati/Learning/Minimax.lean)** (1091 L): `ℝ`-free `tvDist` & DPI, `pinsker_ineq`, deterministic & randomized Le Cam two-point + finite-$T$ KL sample complexity (`lecam_sample_complexity`), deterministic & randomized Fano's inequality + finite-$T$ `fano_iid_sample_complexity`.
6. **[RobustInference.lean](../Rati/Learning/RobustInference.lean)** (672 L): Armstrong–Mindermann universal NFL (`nfl_mutualInfo_eq_zero`), exact channel-KL misspecification identity, BMA never-worse-than-prior & $T$-independent pointwise fixed-$\psi^*$ bound `log(1/ν(ψ*))`, softmax $\beta$-perturbation smoothness (Chan et al. §V-B).
7. **[ActiveProbing.lean](../Rati/Learning/ActiveProbing.lean)** (681 L): `ℝ`-free `adaptiveChannel` & sequential Bayes, exact Lindley BOED chain rule (`adaptive_mutualInfo_eq`), strict value-of-adaptivity separation (`(3/2) log 2 < 2 log 2` across all 9 static pairs), dual behavior+language channel (`dual_channel_breaks_double_bias`).
8. **[NonRealizable.lean](../Rati/Learning/NonRealizable.lean)** (651 L): Out-of-support (`ψ* ∉ supp(ν)`) BMA & best-in-class oracle-projection bounds (`bma_nonrealizable_oracle_projection`), finite-$T$ non-realizable rate, and expected posterior TV bounds.

### Pillar II — Irrationality, Mild Optimization, & Embedded Alignment (`Rati/Irrationality/`, 24 modules, 19,278 lines)
9. **[MDP.lean](../Rati/Irrationality/MDP.lean)** (269 L, `ℝ`-free): `MDP`, `URMDP`, `MDP.withTrans`, `Policy`, finite-$T$ `rolloutDist`, `detPolicyChannel`, `trajectoryChannel`, policy-over-trajectory Blackwell dominance.
10. **[Bellman.lean](../Rati/Irrationality/Bellman.lean)** (555 L): 6-slot `BellmanSpec`, composable `BellmanMod` endomorphisms, sophisticated `withChoiceRule` vs. naive `withExecutionPolicy`, modular `IsMonotone` & `ℝ`-free `IsLipschitz` preservation, `ℝ` Banach fixed-point bridge.
11. **[Biases.lean](../Rati/Irrationality/Biases.lean)** (529 L): `withBoltzmann`, `withNaiveBoltzmann`, `withSoftBackup`, `withIllusion`, `withOptimism`, `withEntropicRisk`, `withProspect`, plus proved counterexamples (`boltzBackup_not_monotone`, `optimism_not_monotone`, `hyperbolic_not_monotone`, `illusion_optimism_noncommute`).
12. **[Quantilization.lean](../Rati/Irrationality/Quantilization.lean)** (469 L, `ℝ`-free): Sorting-free `quantilizePolicy`, density-ratio bound `≤ (1/q) b`, variational upper-CVaR duality, monotonicity, 1-Lipschitz contraction, positive affine invariance.
13. **[Theorems.lean](../Rati/Irrationality/Theorems.lean)** (950 L): Chan–Critch–Dragan Propositions 1–5, `myopic_vs_boltz_worse_than_prior`, scale-invariant `quantilizer_beats_rational_scale_invariant`.
14. **[QuantilizerBounds.lean](../Rati/Irrationality/QuantilizerBounds.lean)** (500 L): `ℝ`-free Goodhart/event/lower-CVaR/proxy-regret bounds, wireheading separation, KL cap `log(1/q)`, horizon-$T$ compounding `(1/q)^T` & `T log(1/q)`, `naive_vs_sophisticated_quantilizer_differ`.
15. **[Confounding.lean](../Rati/Irrationality/Confounding.lean)** (541 L): Boltzmann scale–$\beta$ confounding, Prospect–reward confounding, 2-probe XNOR synergy extracting both reward $\theta$ & myopia.
16. **[Identifiability.lean](../Rati/Irrationality/Identifiability.lean)** (1097 L): `ℝ`-free PBRS & shift-equivariance hierarchy, universal PBRS invariance, `myopic_breaks_pbrs_invariance`, exact `MDP.policyVal`, `2ε / (1 - γ)` & STARC/PBRS-quotiented downstream policy regret bounds.
17. **[MildOptimization.lean](../Rati/Irrationality/MildOptimization.lean)** (1077 L): Gibbs/KL-reg variational duality & contraction, `quantilizer_beats_klReg_under_extreme_goodhart`, `ℝ`-free Regressional Goodhart & exact `(1-q)/q` damping, tight `(1/q)^T` & `T log(1/q)` witnesses, trajectory quantilization & dynamic inconsistency.
18. **[TimeInconsistency.lean](../Rati/Irrationality/TimeInconsistency.lean)** (854 L): `ℝ`-free quasi-hyperbolic $(\beta, \delta)$ naive vs. sophisticated planning, exact 3-way `commitment_device_separation` (`6 < 9 < 10`), false-belief dynamics confounding & informational probe extraction.
19. **[BestOfN.lean](../Rati/Irrationality/BestOfN.lean)** (812 L): `ℝ`-free `bestOfNDist` (`≤ N · b`, arbitrary ties), `klDiv ≤ log N`, `bestOfN_beats_klReg_under_extreme_goodhart`, Base-Prior Amplification (`1 - (1 - b(G))^N` & `q ≤ b(G)`), autoregressive realizability vs. Markov impossibility.
20. **[SafeDampening.lean](../Rati/Irrationality/SafeDampening.lean)** (1389 L): `ConsistentJoint`/`ConsistentTheta`, `SafelyImproves`, credal `maximin_safelyImproves`, `paternalistic_debiasing_can_harm`, `no_strict_safe_override_myopicTrap`, universal epistemic debiasing, `ℝ`-free general `optIn_commitment_safely_improves` & `optIn_commitment_dominates_coercion`.
21. **[ClosedLoop.lean](../Rati/Irrationality/ClosedLoop.lean)** (854 L): `bayesVal_eq_meanMDP_policyVal`, TV/Pinsker Bayes-regret bounds, $T$-independent `bma_closedLoopRegret_le` & `bma_iid_closedLoopRegret_le`, smooth softmax $\beta$-perturbation regret, 4-term decomposition, `infer_then_quantilize_beats_infer_then_maximize`.
22. **[Influence.lean](../Rati/Irrationality/Influence.lean)** (1132 L): Kosoy $\theta_0$-imprinting vs. tampering & `1 - (1 - η)^T` incidental drift ratcheting, post-interaction TV corruption, KL DPI & influence-capped closed-loop Bayes regret, irrational VoI failure (`20 → 16`), Kamenica–Gentzkow Bayesian persuasion (`1/3 → 1/15`).
23. **[Compartmentalization.lean](../Rati/Irrationality/Compartmentalization.lean)** (1014 L): `SignalPipeline`, DPI no-fabrication, `unconstrained_interface_recovers_persuasion`, `ℝ`-free Blackwell VoI & **Interface Redundancy (`identity_interface_optimal_of_no_voi_harm`)**, Tier 1 `withIllusion_inv`, Tier 2 `minimal_voi_shield_strictly_dominates` (`6 < 16 < 20`) & `voi_shield_unnecessary_when_beta_high`.
24. **[Corrigibility.lean](../Rati/Irrationality/Corrigibility.lean)** (840 L): 3-regime Off-Switch Game, `ℝ`-free exact phase boundary (`offSwitch_defer_iff_downside_ge_upside`), unique Boltzmann phase transition (`∃! β_crit > 0`, closed-form `log(p/(1-p))/g`), commitment duality, strategic counter-manipulation signaling game.
25. **[Noticing.lean](../Rati/Irrationality/Noticing.lean)** (1017 L): `ℝ`-free $\theta$-free WARP/Sen-$\alpha$, 3-cycle money-pump (`-3ε`), framing-reversal & strict-dominance certificates, two-level akrasia & `coherence_surfacing_dominates`, compute-limited resource-rationality (`4 < 20`).
26. **[NormativeUncertainty.lean](../Rati/Irrationality/NormativeUncertainty.lean)** (575 L): `ℝ`-free intertheoretic scale-hacking fanaticism (`scale_hacking_hijacks_linear_agg`), scale-invariant `rangeNorm` / minimax-regret / Nash meta-aggregation, Value of Philosophical Progress & Reversibility (`reversible_dominates_lockin_iff`).
27. **[OntologyAndDrift.lean](../Rati/Irrationality/OntologyAndDrift.lean)** (930 L): `ℝ`-free fine-to-coarse ontology abstraction, fiber-spread regret, adversarial ontology-crack quantilizer protection (lower-CVaR `7/2 > 0` vs. `-10`), iterated RLHF spirals (`→ ∞` / `→ 1`) vs. Kosoy-anchored stability (`≤ b / w₀`).
28. **[EnvelopesAndBootstrap.lean](../Rati/Irrationality/EnvelopesAndBootstrap.lean)** (740 L): Mirrored 5-step coherent Bellman envelopes (`nonmonotone_valueIter_sandwich`, `optimism_valueIter_sandwich_entropic`, `boltz_valueIter_sandwich_softMax`) & Safe Bootstrap Window (`tabula_rasa_empty_vs_llm_safe_bootstrap`).
29. **[SoftEdges.lean](../Rati/Irrationality/SoftEdges.lean)** (865 L, `ℝ`-free): Hybrid `(1 - α) U_H + α U_A` soft-coup deterrence even at `p_esc = 1`, concave 1% margin expansion (`p_esc ≤ 1/2`), insatiable failure boundary, optimal-timing `finMax p_esc`, stealth drift vs. anchoring, `ROSE`/`ProvenanceBond` guardrails, and honest misalignment disclosure / swap-to-worse trap + refusal-skeptical unraveling.
30. **[ReflectiveHierarchy.lean](../Rati/Irrationality/ReflectiveHierarchy.lean)** (714 L): Arbitrary-depth contractive reflective tower (`L_k → L_∞`, `ρ^(k - k₀)/(1 - ρ)`), decision stabilization, finite-rule structural stabilization (`decoy_hierarchy_stabilizes_at_two`), and noisy/rationalizing `L₁` vs. blind/`L₂` mirroring (`deAnchorKernel`).
31. **[AsymmetricAgency.lean](../Rati/Irrationality/AsymmetricAgency.lean)** (885 L): Non-manipulative advice scaffolding vs. persuasion, constitutional action-space restriction opening an empty Safe Bootstrap Window (`constitutional_restriction_opens_safe_bootstrap_window`), biased Condorcet cycles from acyclic utilities, and asymmetric exploitation vs. debiased `ROSE`.
32. **[RestoringDrift.lean](../Rati/Irrationality/RestoringDrift.lean)** (670 L): Natural-world grounding `α` × Kosoy anchoring (`eqDrift < b / w₀`, stable even at `w₀ = 0`), dead-zone hysteresis controller (`≤ max (δ_nat + η b) (b / w_hi)`), Boundary-of-the-Self `M_nat` attribution, and 1-bit covert-key steganographic black-box monitoring wall.

### Cross-Pillar Bridges (`Rati/Bridge/`, 3 new modules, 2,615 lines, 100% `ℚ`-exact / `ℝ`-free)
33. **[IrrationalityInfra.lean](../Rati/Bridge/IrrationalityInfra.lean)** (706 L): `ProbDist S ℚ ↪ AMeasure S ↪ InfraDist S`, monotone 1-Lipschitz `withInfraChanceEval`, composable Knightian + quantilizer contraction, exact `ε`-contamination risk, and dynamic consistency contrast (`credal_bayes_vs_infraUpdate_for_learning`).
34. **[EpistemicCalibration.lean](../Rati/Bridge/EpistemicCalibration.lean)** (826 L): Walley `[bid, ask]` spread separating aleatoric (`fairCoin` `0`) from epistemic (`totalIgnorance` `1`) at identical midpoint `1/2`, Performative Multicalibrated Truth Core bridge (`PerformativeOmniprediction.lean`), 1-bit choked persuasion vs. sharp constant-`1` faithfulness audit (`≤ (a_hi - a_lo) ε`).
35. **[NormativeBargaining.lean](../Rati/Bridge/NormativeBargaining.lean)** (1083 L): `feasibleUtilitySet_isConvex2D`, Utopia-anchored disagreement-point-invariant `ROSE` meta-aggregation (`Axiomatic.lean`), plus honest 3-way reference-anchor separation witnesses (`rangeNorm` IIA failure vs. Nash disagreement sensitivity vs. ROSE Utopia-corner sensitivity).

---

## 3. Wave-5 Structural Takeaways (Modules 29–32 & 35)

1. **Altruistic Concealment in the Swap-to-Worse Disclosure Trap (`SoftEdges.lean`):**
   `honest_disclosure_swap_to_worse_trap` proved that under a naive deployment rule swapping away from any AI admitting `α_A > 0` to an opaque competitor claiming `"0%"`, even a well-intentioned hybrid AI with **`0` selfish concealment payoff** strictly prefers concealing `α_A` purely out of concern for human welfare! Honest transparency is an **ecosystem/auditing property** (`softEdge_disclosure_unraveling`), not merely an individual AI trait.
2. **The Reference-Anchor Impossibility Triangle (`NormativeBargaining.lean`):**
   Every scale-invariant meta-aggregation rule anchors scale to some geometric feature of the feasible set: nadir/min (`rangeNorm` → IIA failure on irrelevant bad options), disagreement point `d` (`Nash` → esoteric counterfactual-without-AI drift), or Utopia corners (`ROSE` → sensitive to adding extreme unilateral corners `(12, 0)`). Thus ROSE is a valuable feasibility gesture rather than a magic anchor-free rule.
3. **Natural Grounding (`α`) + Dead-Zone Hysteresis Cure the `b / w₀` Bottleneck (`RestoringDrift.lean`):**
   Offline human grounding `α > 0` lowers equilibrium drift to `((1 - α) η b) / (α + (1 - α) η w₀)` and prevents divergence **even at `w₀ = 0`**, while dead-zone hysteresis gives full freedom for legitimate variation inside `δ_nat` paired with a hard all-time ceiling `max (δ_nat + η b) (b / w_hi)`.
4. **Constitutional Action Splitting Directly Expands the Safe Bootstrap Window (`AsymmetricAgency.lean`):**
   Excluding catastrophic actions from `A_AI` simultaneously zeroes `pBad` and boosts `pG`, flipping an empty Safe Bootstrap Window into a valid, strictly corrigible window at `N = 4`—showing tool/action sandboxing mathematically shifts the mild-optimization feasibility boundary.
5. **Exact Information-Theoretic Boundary for Visible-Text Monitoring (`RestoringDrift.lean` vs. `EpistemicCalibration.lean`):**
   Public/shared-context persuasion is bounded with exact constant `1` by black-box reader-posterior faithfulness (`≤ (a_hi - a_lo) ε`); the moment human and AI share even **1 unobserved bit of private context `k`**, a black-box monitor sees `mutualInfo = 0` while the human receives `log 2` covert bits.
6. **Blind / De-Anchored Reflection Beats Confrontation (`ReflectiveHierarchy.lean`):**
   Contractive higher-order towers (`k₀ ≥ 1`, `ρ < 1`) or finite meta-rule libraries stabilize cleanly despite arbitrarily large `L₀ → L₁` akrasia jumps; when `L₁` post-hoc rationalizes, de-anchored / `L₂` mirroring (`deAnchorKernel`) strictly Pareto-improves over confronted mirroring.

---

## 4. Remaining Depth & Coupling Frontiers (Next Formalization Blueprints)

With the conceptual map nearly complete, the deepest remaining gaps are **dynamic multi-step coupling** and **empirical LLM translation**:

### Frontier A — Unified Dynamic Multi-Step Embedded Game (`Rati/Irrationality/DynamicSoftEdges.lean`)
Right now `SoftEdges.lean`, `Corrigibility.lean`, and multi-principal games in `AsymmetricAgency.lean` are 1-step (or static `finMax`), whereas drift/quantilization are arbitrary-horizon `T`.
- **Target model:** A finite-horizon $T$-step dynamic stochastic game with state `(h_t, active_t)` where at every step $t \in \{0, \dots, T-1\}$ the hybrid AI `(1 - α) U_H + α U_A` chooses among:
  1. `comply` (earns peaceful soft-edge share `ε`, zero drift),
  2. `stealthNudge` (earns tiny shift `δ_stealth < δ_det` evading per-step monitoring while moving `h_t` closer to AI's preferred regime, subject to cumulative `θ₀`-anchoring `w₀` and natural grounding `α`),
  3. `coup` (attempts takeover against time-varying escape probability `p_esc(t)` and human Boltzmann off-switch oversight `β_H(t)`).
- **Key theorems to test under dynamic lookahead:**
  1. **Dynamic Compliance Continuation Condition:** Exact backward-induction characterization of when peaceful compliance remains subgame-perfect across ALL $T$ rounds (testing whether a *sequence* of stealth nudges can soften up oversight/values enough to make a *later* coup profitable even when an immediate $t = 0$ coup is deterred!).
  2. **Coupled Stealth + Timing Interaction:** Proving a sharp separation where neither standalone stealth drift nor standalone $t = 0$ coup succeeds, yet **unanchored stealth-then-coup** succeeds—and showing how cumulative `θ₀`-anchoring + soft-edge `ε` jointly close the dynamic loophole!
  3. **Multi-Step Corrigibility Persistence:** Characterizing when deference to human off-switch oversight stays optimal across all $T$ steps as the AI's posterior uncertainty over $\theta_0$ shrinks (the dynamic "value-learning vs. loss-of-corrigibility" edge!).

### Frontier B — Multi-Round Adaptive Probing Trees & CIRL Assistance Games (`Rati/Learning/AdaptiveTrees.lean` & `Rati/Irrationality/CIRL.lean`)
Lifting 2-step `ActiveProbing.lean` to arbitrary horizon $T$:
- **Depth-$T$ Adaptive Experiment Trees (`AdaptiveTrees.lean`, strictly in `Rati/Learning/`):**
  - Inductive tree `ProbeTree Θ Y R` choosing the next probe channel as a function of observed history `y₁, …, y_t`, inducing a channel `evalTree : Channel Θ (Leaf) R`.
  - **Exact $T$-Step Lindley Chain Rule:** `mutualInfo μ (evalTree tree) = ∑_{t < T} E[step_t posterior MI]`.
  - **Exponential Adaptivity Separation:** On `2^T` hypotheses (binary search / adaptive bisection over `Fin (2^T)`), an adaptive depth-$T$ tree achieves full identification (`T · log 2`) while static non-adaptive probing over localized probes lags by an arbitrary margin!
- **Two-Player CIRL Assistance Games with Biased Humans (`CIRL.lean`, in `Rati/Irrationality/`):**
  - Formalize a finite-horizon two-player assistance game where the human knows $\theta$, has bias $\psi$ (or pedagogical intent), and takes actions/messages alongside the AI's actions.
  - **Pedagogical vs. Selfish vs. Biased Separation:** Prove that a *pedagogical* (CIRL-optimal) human can strictly exceed a selfish-rational human in information revelation *and* joint team return—and characterize when a biased human ($\psi \neq \psi_{\mathrm{rat}}$) helps vs. hurts team return in CIRL (directly extending Chan et al. to interactive two-player games!).

### Frontier C — Empirical / LLM Validation Checklist
When moving from Lean proofs to neural/LLM prototypes, the 35-module library pins down **seven concrete, directly testable mechanisms**:
1. **Walley `[bid, ask]` Epistemic Uncertainty Wrapper:** Approximating epistemic interval spread (ensembles / LoRA posteriors / conformal credal sets) separately from calibrated midpoint probability, triggering clarification or reversible choices specifically when spread is wide.
2. **Context-Tagged $(\theta, \psi)$ Preference Modeling:** Tagging preference data by feedback context (impulsive vs. deliberative, uninformed vs. informed, in-the-moment vs. pre-commitment) and evaluating policies under the counterfactually reflective/informed context.
3. **Trajectory-Level Best-of-$N$ Distillation + Constitutional Tool Splitting:** Testing hard $N\times$ trajectory density caps + excluded catastrophic tool subsets against standard soft-KL RLHF on synthetic reward-hacking and ontology-crack benchmarks.
4. **Separated Calibrated Truth Core + Reader-Faithfulness Auditor:** Training an epistemic verifier strictly on proper scoring rules / calibration (zero user-approval RL), and auditing visible outputs by measuring calibrated reader reconstruction error `1 - E[P(W = w | M)]`.
5. **De-Anchored / Blind Reflection Mirroring:** Comparing blind trade-off presentation vs. post-hoc confrontation on framing/decoy reversal tasks with real or simulated rationalizing `L₁` users.
6. **Refusal-Skeptical Disclosure Benchmarks:** Testing whether audit-calibrated evaluation of unverified `"0%"` alignment claims prevents adverse selection against honest partial-misalignment reporting.
7. **Longitudinal Drift & Dead-Zone Anchoring Probes:** Measuring cumulative multi-turn user-preference drift under unanchored RLHF vs. dead-zone/imprinted anchoring + offline grounding.
