# Human irrationality, reward learning and embedded alignment

This index covers 41 Lean modules. Section 3 pairs the main results with the assumptions that limit their use. Section 4 lists proposals.

---

## 1. Document Graph

| Document | Focus |
|---|---|
| [IRRATIONALITY_AND_LEARNING.md](IRRATIONALITY_AND_LEARNING.md) | Core 6-slot factored Bellman algebra, Chan–Critch–Dragan (2021) foundations, `ℝ`-free quantilization, and full 41-module directory tree. |
| [IRRATIONALITY_PROBING_DIRECTIONS.md](IRRATIONALITY_PROBING_DIRECTIONS.md) | 7-area literature map (PBRS/STARC, Pinsker/Le Cam/Fano, Gibbs/KL-reg & Goodhart, Armstrong–Mindermann & BMA, $(\beta, \delta)$ time-inconsistency & false beliefs, active probing, credal bridges). |
| [Decision guarantees](NORTH_STAR_ALIGNMENT.md) | Expected regret, support, strict versus weak improvement, ranking error and which trajectory laws policies can implement. |
| [EMBEDDED_INFLUENCE_AND_COMPARTMENTALIZATION.md](EMBEDDED_INFLUENCE_AND_COMPARTMENTALIZATION.md) | Kosoy pre-interaction $\theta_0$ imprinting, irrational VoI failure & Bayesian persuasion, `Truth Core ∘ Minimal-Fix Interface` + Interface Redundancy when no VoI harm, non-realizable BMA, infra-Bayesian bridge, and corrigibility under irrationality. |
| [FRONTIERS_OF_ALIGNMENT_STRUCTURE.md](FRONTIERS_OF_ALIGNMENT_STRUCTURE.md) | Noticing irrationality (WARP/money-pump/akrasia/resource-rationality), normative uncertainty & reversibility, coherent Bellman envelopes & Safe Bootstrap Window, ontology cracks & RLHF spirals, and Walley `[bid, ask]` calibration bridges. |
| [Caring about a world you will never see](WORLD_UTILITY.md) | What a record can represent, when hidden facts affect decisions, and which missing judgments matter. |
| [Leaving an unfamiliar computation alone](VALUE_EXTENSION.md) | Present restraint, shared judgments, and the cost of losing the ability to reconsider. |
| [Would a better agent still want to be corrected?](CORRECTION_BASIN.md) | Accuracy on disputed cases, incentives to keep review, and a basin for repeated corrections. |
| [What can I want from reflection before I know its conclusion?](REFLECTION.md) | Sensitivity to reasons, preserving open questions, combining perspectives and the memory cost of reconsideration. |
| [How much does caring about people buy us?](HUMAN_CARE.md) | Informed choice, credible limits on discretion and what follows from incomplete human comparisons. |
| [What counts as a reason?](REASONS.md) | One definition behind manipulation, growth and learning, which mistakes about it are safe, and what it leaves out. |
| [What keeps the original self in charge?](ORIGINAL_JUDGE.md) | Why loyalty in the score fades, what a judge must check, and how to welcome learning without allowing drift. |
| [When would it pay an agent to become someone else?](SELF_CHANGE.md) | Why an exact agent stays as it is, how small tolerances add up to anything, and which bargains pay it to grow greedier. |
| [What can an objection do?](OBJECTIONS.md) | Caution about unlikely objections, objections as bargains paid from one's share, and why the default matters. |
| [Keeping the right things when the picture is wrong](WRONG_VALUES.md) | What wrong weights, broken measures and forgotten goods cost, and why a reserve for us covers ignorance. |
| [When the safeguards are only roughly right](TWO_LAYERS.md) | Bounded pull and plain dealing combined, with a leak that stays unused or leaves us most of our share. |
| [Talking with someone who knows your weak points](CONVERSATION.md) | Credit by the turn, as if you were moved only by reasons, so that no conversation rewards exploiting what replies reveal. |
| [When someone searches for your weak points](AIMED_SEARCH.md) | Blocks that hold at every stake, aiming versus accident, and crediting an argument only for its reasons. |
| [Letting people change on their own terms](ENDORSED_CHANGE.md) | Which changes earlier selves endorse, why an agent undoes its influence, and how good the rule must be. |
| [Serving people as they were](PAST_VALUES.md) | Fixing values in the past, reward hacking as an inconsistency, and why steering survives. |
| [What makes something ours?](OWNERSHIP.md) | A boundary from what we can settle, why threats cross it, and why influence does not. |
| [Living with someone who dislikes your films](DISTASTE_AND_TRADE.md) | How much distaste is tolerable, why it falls on minorities, goodwill without spite, and disagreement as trade. |
| [How much is a doubling worth to it?](PULL.md) | The exact condition for a guaranteed share, what behavior can reveal, and why amounts alone cannot expose spite. |
| [Values that share without being made to](GEOMETRIC_CHOICE.md) | Geometric combination of values, what survives full power, and every place it could reward harm. |
| [When is a share enough?](PREFERENCE_STRUCTURE.md) | Absolute and relative demand, substitution between art and control, and preferences over policies. |
| [Soft edges, reflection and bargaining](SOFT_EDGES_HIERARCHY_AND_BARGAINING.md) | Repairing a shortfall with noisy estimates, identifying fresh evidence, choosing a bargaining anchor and testing advice. |

---

## 2. Selected results in 41 modules

### Pillar I — General Statistical Learning (`Rati/Learning/`, 8 modules, strictly independent of `Rati/Irrationality/`)
1. **[Channel.lean](../Rati/Learning/Channel.lean)**: `ProbDist`, `Channel`, garbling `Channel.comp`, `BlackwellDominates`, `Identifiable`, `Channel.prod`, exact Bayes `posterior`, `slicePsi`, `marginalizePsi`.
2. **[Information.lean](../Rati/Learning/Information.lean)**: `entropy`, `klDiv`, Gibbs' inequality, `log_sum_ineq`, `condEntropy`, `mutualInfo`, Data Processing Inequality, exact misspecification decomposition (`expectedLogLoss_eq_condEntropy_add_kl`), exact worse-than-prior iff, `(θ, ψ)` marginalization bound.
3. **[FiniteSample.lean](../Rati/Learning/FiniteSample.lean)**: `ProbDist.iid` / `Channel.iid`, sample-size monotonicity, product subadditivity, KL additivity, Bhattacharyya exponential lower bound (`mutualInfo_iid_bool_uniform_ge`), general interior-maximum theorem & `boltz_iid_u_curve`.
4. **[Extraction.lean](../Rati/Learning/Extraction.lean)**: `Channel.Confounded`, multi-environment `Channel.piProd`, exact confounding chain rule `I(Θ; Y|Ψ) - I(Θ; Y) = I(Θ; Ψ|Y)`, `≤ H(Ψ)` bound, zero-confounding extraction.
5. **[Minimax.lean](../Rati/Learning/Minimax.lean)**: `ℝ`-free `tvDist` & DPI, `pinsker_ineq`, deterministic & randomized Le Cam two-point + finite-$T$ KL sample complexity (`lecam_sample_complexity`), deterministic & randomized Fano's inequality + finite-$T$ `fano_iid_sample_complexity`.
6. **[RobustInference.lean](../Rati/Learning/RobustInference.lean)**: Armstrong–Mindermann universal NFL (`nfl_mutualInfo_eq_zero`), exact channel-KL misspecification identity, mixture-average BMA bound & $T$-independent supported fixed-$\psi^*$ bound `log(1/ν(ψ*))`, softmax $\beta$-perturbation smoothness (Chan et al. §V-B).
7. **[ActiveProbing.lean](../Rati/Learning/ActiveProbing.lean)**: `ℝ`-free `adaptiveChannel` & sequential Bayes, exact Lindley BOED chain rule (`adaptive_mutualInfo_eq`), strict value-of-adaptivity separation (`(3/2) log 2 < 2 log 2` across all 9 static pairs), dual behavior+language channel (`dual_channel_breaks_double_bias`).
8. **[NonRealizable.lean](../Rati/Learning/NonRealizable.lean)**: Out-of-support (`ψ* ∉ supp(ν)`) BMA & best-in-class oracle-projection bounds (`bma_nonrealizable_oracle_projection`), finite-$T$ bound with covering comparators, and expected posterior TV bounds.

### Pillar II — Irrationality, Mild Optimization, & Embedded Alignment (`Rati/Irrationality/`, 25 modules)
9. **[MDP.lean](../Rati/Irrationality/MDP.lean)**: `MDP`, `URMDP`, `MDP.withTrans`, `Policy`, finite-$T$ `rolloutDist`, `detPolicyChannel`, `trajectoryChannel`, policy-over-trajectory Blackwell dominance.
10. **[Bellman.lean](../Rati/Irrationality/Bellman.lean)**: 6-slot `BellmanSpec`, composable `BellmanMod` endomorphisms, sophisticated `withChoiceRule` vs. naive `withExecutionPolicy`, modular `IsMonotone` & `ℝ`-free `IsLipschitz` preservation, `ℝ` Banach fixed-point bridge.
11. **[Biases.lean](../Rati/Irrationality/Biases.lean)**: `withBoltzmann`, `withNaiveBoltzmann`, `withSoftBackup`, `withIllusion`, `withOptimism`, `withEntropicRisk`, `withProspect`, plus proved counterexamples (`boltzBackup_not_monotone`, `optimism_not_monotone`, `hyperbolic_not_monotone`, `illusion_optimism_noncommute`).
12. **[Quantilization.lean](../Rati/Irrationality/Quantilization.lean)**: Sorting-free `quantilizePolicy`, density-ratio bound `≤ (1/q) b`, variational upper-CVaR duality, monotonicity, 1-Lipschitz contraction, positive affine invariance.
13. **[Theorems.lean](../Rati/Irrationality/Theorems.lean)**: Chan–Critch–Dragan Propositions 1–5, `myopic_vs_boltz_worse_than_prior`, scale-invariant `quantilizer_beats_rational_scale_invariant`.
14. **[QuantilizerBounds.lean](../Rati/Irrationality/QuantilizerBounds.lean)**: `ℝ`-free Goodhart/event/lower-CVaR/proxy-regret bounds, wireheading separation, KL cap `log(1/q)`, horizon-$T$ compounding `(1/q)^T` & `T log(1/q)`, `naive_vs_sophisticated_quantilizer_differ`.
15. **[Confounding.lean](../Rati/Irrationality/Confounding.lean)**: Boltzmann scale–$\beta$ confounding, Prospect–reward confounding, 2-probe XNOR synergy extracting both reward $\theta$ & myopia.
16. **[Identifiability.lean](../Rati/Irrationality/Identifiability.lean)**: `ℝ`-free PBRS & shift-equivariance hierarchy, universal PBRS invariance, `myopic_breaks_pbrs_invariance`, exact `MDP.policyVal`, `2ε / (1 - γ)` & STARC/PBRS-quotiented downstream policy regret bounds.
17. **[MildOptimization.lean](../Rati/Irrationality/MildOptimization.lean)**: Gibbs/KL-reg variational duality & contraction, `quantilizer_beats_klReg_under_extreme_goodhart`, `ℝ`-free Regressional Goodhart & exact `(1-q)/q` damping, tight `(1/q)^T` & `T log(1/q)` witnesses, trajectory quantilization & dynamic inconsistency.
18. **[TimeInconsistency.lean](../Rati/Irrationality/TimeInconsistency.lean)**: `ℝ`-free quasi-hyperbolic $(\beta, \delta)$ naive vs. sophisticated planning, exact 3-way `commitment_device_separation` (`6 < 9 < 10`), false-belief dynamics confounding & informational probe extraction.
19. **[BestOfN.lean](../Rati/Irrationality/BestOfN.lean)** — Score-independent event and KL caps, amplification under strict separation, false-positive penalty, a two-step single-state realization and a one-step obstruction.
20. **[SafeDampening.lean](../Rati/Irrationality/SafeDampening.lean)** — Weak and strict improvement, `consistentTheta_of_full_support`, maximin and coercion examples, optimal planning after belief correction, non-tempting opt-in menus.
21. **[ClosedLoop.lean](../Rati/Irrationality/ClosedLoop.lean)** — Mean reward MDP, TV and KL regret bounds, uniform-in-horizon BMA bound with a supported true component, four-term identity and a quantilization example.
22. **[Influence.lean](../Rati/Irrationality/Influence.lean)**: Kosoy $\theta_0$-imprinting vs. tampering & `1 - (1 - η)^T` incidental drift ratcheting, post-interaction TV corruption, KL DPI & influence-capped closed-loop Bayes regret, irrational VoI failure (`20 → 16`), Kamenica–Gentzkow Bayesian persuasion (`1/3 → 1/15`).
23. **[Compartmentalization.lean](../Rati/Irrationality/Compartmentalization.lean)**: `SignalPipeline`, DPI no-fabrication, `unconstrained_interface_recovers_persuasion`, `ℝ`-free Blackwell VoI & **Interface Redundancy (`identity_interface_optimal_of_no_voi_harm`)**, Tier 1 `withIllusion_inv`, Tier 2 `shield_fst_maximizes_welfare` (`6 < 16 < 20`) & `voi_shield_unnecessary_when_beta_high`.
24. **[Corrigibility.lean](../Rati/Irrationality/Corrigibility.lean)**: 3-regime Off-Switch Game, `ℝ`-free exact phase boundary (`offSwitch_defer_iff_downside_ge_upside`), unique Boltzmann phase transition (`∃! β_crit > 0`, closed-form `log(p/(1-p))/g`), commitment duality, strategic counter-manipulation signaling game.
25. **[Noticing.lean](../Rati/Irrationality/Noticing.lean)**: `ℝ`-free $\theta$-free WARP/Sen-$\alpha$, 3-cycle money-pump (`-3ε`), framing-reversal & strict-dominance certificates, two-level akrasia & `coherence_surfacing_dominates`, compute-limited resource-rationality (`4 < 20`).
26. **[NormativeUncertainty.lean](../Rati/Irrationality/NormativeUncertainty.lean)**: `ℝ`-free intertheoretic scale-hacking fanaticism (`scale_hacking_hijacks_linear_agg`), scale-invariant `rangeNorm` / minimax-regret / Nash meta-aggregation, Value of Philosophical Progress & Reversibility (`reversible_dominates_lockin_iff`).
27. **[OntologyAndDrift.lean](../Rati/Irrationality/OntologyAndDrift.lean)**: `ℝ`-free fine-to-coarse ontology abstraction, fiber-spread regret, adversarial ontology-crack quantilizer protection (lower-CVaR `7/2 > 0` vs. `-10`), iterated RLHF spirals (`→ ∞` / `→ 1`) vs. Kosoy-anchored stability (`≤ b / w₀`).
28. **[EnvelopesAndBootstrap.lean](../Rati/Irrationality/EnvelopesAndBootstrap.lean)** — Bellman envelopes and `bootstrap_window_base_mass_example` with a separate oversight condition.
29. **[SoftEdges.lean](../Rati/Irrationality/SoftEdges.lean)** — `hybrid_choice_human_loss_le`, `allocation_repairs_shortfall_iff`, `firstCertifiedShare_spec`, timing, drift and disclosure examples.
30. **[ReflectiveHierarchy.lean](../Rati/Irrationality/ReflectiveHierarchy.lean)** — Contractive tails, stabilization with a strict limiting gap, `one_rule_cycles`, `cleaner_channel_requires_information` and `repeat_endorsement`.
31. **[AsymmetricAgency.lean](../Rati/Irrationality/AsymmetricAgency.lean)** — `IsQHSafeAdvice`, `faithful_advice_can_harm`, restriction of action support, biased majority cycles and a two-principal exploitation example.
32. **[RestoringDrift.lean](../Rati/Irrationality/RestoringDrift.lean)**: Natural-world grounding `α` × Kosoy anchoring (`eqDrift < b / w₀`, stable even at `w₀ = 0`), dead-zone hysteresis controller (`≤ max (δ_nat + η b) (b / w_hi)`), Boundary-of-the-Self `M_nat` attribution, and 1-bit covert-key steganographic black-box monitoring wall.
33. **[PreferenceStructure.lean](../Rati/Irrationality/PreferenceStructure.lean)** — Peak acquisition incentives, art and control, `expect_gain_le_excessMass`, `policyUtility_event_le` and the failure of a freely chosen reference.

### Cross-Pillar Bridges (`Rati/Bridge/`, 8 modules)
34. **[IrrationalityInfra.lean](../Rati/Bridge/IrrationalityInfra.lean)**: `ProbDist S ℚ ↪ AMeasure S ↪ InfraDist S`, monotone 1-Lipschitz `withInfraChanceEval`, composable Knightian + quantilizer contraction, exact `ε`-contamination risk, and dynamic consistency contrast (`credal_bayes_vs_infraUpdate_for_learning`).
35. **[EpistemicCalibration.lean](../Rati/Bridge/EpistemicCalibration.lean)**: Walley `[bid, ask]` spread separating aleatoric (`fairCoin` `0`) from epistemic (`totalIgnorance` `1`) at identical midpoint `1/2`, Performative Multicalibrated Truth Core bridge (`PerformativeOmniprediction.lean`), 1-bit choked persuasion vs. sharp constant-`1` faithfulness audit (`≤ (a_hi - a_lo) ε`).
36. **[NormativeBargaining.lean](../Rati/Bridge/NormativeBargaining.lean)** — Convex feasible sets, weak dominance over random dictatorship, `simplex_nash_vs_fixed_anchor`, `shifted_simplex_utopia` and sensitivity to extreme options.
37. **[WorldUtility.lean](../Rati/Bridge/WorldUtility.lean)** — Record-based payoffs, one-way assistance, maximin reversal, independent completions and shared unknown weights.
38. **[ValueExtension.lean](../Rati/Bridge/ValueExtension.lean)** — A sharp price for preserving a response under partial comparisons, successor error and a shared constraint.
39. **[CorrectionBasin.lean](../Rati/Bridge/CorrectionBasin.lean)** — Review errors on disputed cases, a threshold for self-confirmation, irreversible closure and a conditional bound across successive revisions.
40. **[Reflection.lean](../Rati/Bridge/Reflection.lean)** — Exact and approximate extension of response bounds, aggregation of judgments and records sufficient for later challenges.
41. **[HumanCare.lean](../Rati/Bridge/HumanCare.lean)** — Dominance for bounded monotone scores, the cost of honoring a promise, and conditional incentives to override it.

---

## 3. What the proofs establish

| Question | Checked result | Limit or next test |
|---|---|---|
| Can a near miss be cheap? | Hybrid choice bounds human loss by $\alpha B/(1-\alpha)$ for bounded residual gain $B$. | Requires a common welfare scale and an available reference. Leakage, model error and drift budgets need separate evidence. |
| Can a concession repair it? | The offer must cover the human cost and the deficit. With estimates accurate to $\eta$, search succeeds if any listed margin exceeds $2\eta$. | A 1% offer can reverse either decision. Test whether a feasible correction remains available after deployment. |
| Must every world have a score? | With one unknown additive weight, a comparison is independent of that weight exactly when the plans agree on the expected feature. | Allowing each world its own unknown score requires agreement on every unresolved probability instead. |
| When is it worth keeping a distinction? | A later response beats every restricted policy for all scores satisfying the given lower bounds exactly when its cost is below the minimum expected margin, with zero self-comparisons. | Extra relations can improve the guarantee. Endorsement of the response and reliability of the process need separate arguments. |
| Can a near miss correct itself repeatedly? | Local bounds on disputed errors, incentives and transfer imply a geometric bound on excess test loss while retaining review. | Each round needs a feasible repair and a reason to retain review. The human reference and the opportunity to challenge it are supplied. |
| Can we specify how judgments develop while leaving the conclusion open? | Closed bounds on how judgments change give separate tests for preserving commitments and preserving possibilities. | The translation between histories, comparability of scales and legitimacy of the changes require independent justification. |
| Does caring imply deference? | A fully informed common-interest response strictly beats a substitute when some substitute record admits no common optimum on its support. | With competing interests, a promise can be worth making before disclosure while breaking it is attractive afterward. |
| Will the agent keep the quantilizer? | A finite penalty above the gap between the best score and the quantile cutoff gives event caps even with approximate optimization. | The penalty vanishes if the agent can set the reference to its chosen policy. Preservation under self-modification is open. |
| Does reflection converge? | Contractive changes give convergence over the reals. Fresh independent answers conditional on type give product error in the decoy model. | One rule can cycle. A postprocessor of one answer cannot deliver a cleaner channel for both types. |
| Does ROSE ignore disagreement? | The fixed anchor ignores it by definition. The individually rational anchor is preserved if both dictator outcomes remain available. | Changing the baseline can move the anchor. The three rule comparisons are examples. |
| Is faithful advice safe? | Full disclosure can lower welfare from 20 to 16. The revised check evaluates the recipient's response. | Prior-average welfare leaves consent, heterogeneous effects and future preference change open. Hidden context can also invalidate an audit. |
| Can more data help? | Finite log loss needs joint coverage. A supported true component gives a uniform BMA bound. | Uniform bounds need not decay. Full likelihood support can leave every prior-supported reward possible. |
| Does more search help? | Event and KL caps hold for any proxy. Exact success amplification needs strict ranking. | Reversing the score gives only $1/16$ success in four draws. A selected trajectory law can change the initial state distribution. |
| Does the bootstrap result describe a system? | Scalar constraints yield sampling bounds and an off-switch result for a separate game. | Couple oversight to selected actions and measure the base masses. |
| What is the four-term result? | A value identity with one nonpositive term and two signed evaluation differences. | No unique attribution to confounding or learning errors follows. |

The related [logical induction results](MODAL_AND_LI_DIRECTIONS.md) give noncomputable market existence for specified trader classes and conditional implications for supplied sequences. Executable market makers have their own guarantees.

### Using the revised Lean interfaces

* Pass a `ModelCovers` proof after the true and assumed channels for finite expected loss, posterior KL, posterior TV and closed-loop regret. Use `ModelCovers.refl` for identical channels. The raw `klDiv` function still requires care at zero probabilities. Check `AbsCont` before interpreting it as finite KL.
* For recipient welfare use `IsQHSafeAdvice`. For a rational recipient use `bayesSignalWelfare_noInfo_le` directly. For repeated endorsement, supply the second answer channel in `repeat_endorsement`.
* For a fixed bargaining anchor use `IsROSEMetaPoint`. To vary disagreement while recomputing the anchor, check the hypotheses of `roseMeta_disagreement_invariant_utopia`.
* In logical induction, look for `core_lia_exists_over_rat` for the core class and `pool_lia_exists` for the supplied pool. `SatisfiesPoolLIA` lists the additional premises.

---

## 4. Proposed extensions

The proposed files and results below are research targets. Each needs an explicit model of what the agent can observe and control.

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
The following experiments would test how far the finite models transfer to language-model assistants.
1. **Walley `[bid, ask]` Epistemic Uncertainty Wrapper:** Approximating epistemic interval spread (ensembles / LoRA posteriors / conformal credal sets) separately from calibrated midpoint probability, triggering clarification or reversible choices specifically when spread is wide.
2. **Context-Tagged $(\theta, \psi)$ Preference Modeling:** Tagging preference data by feedback context (impulsive vs. deliberative, uninformed vs. informed, in-the-moment vs. pre-commitment) and evaluating policies under the counterfactually reflective/informed context.
3. **Trajectory-Level Best-of-$N$ Distillation + Constitutional Tool Splitting:** Testing hard $N\times$ trajectory density caps + excluded catastrophic tool subsets against standard soft-KL RLHF on synthetic reward-hacking and ontology-crack benchmarks.
4. **Separated Calibrated Truth Core + Reader-Faithfulness Auditor:** Training an epistemic verifier strictly on proper scoring rules / calibration (zero user-approval RL), and auditing visible outputs by measuring calibrated reader reconstruction error `1 - E[P(W = w | M)]`.
5. **De-Anchored / Blind Reflection Mirroring:** Comparing blind trade-off presentation vs. post-hoc confrontation on framing/decoy reversal tasks with real or simulated rationalizing `L₁` users.
6. **Refusal-Skeptical Disclosure Benchmarks:** Testing whether audit-calibrated evaluation of unverified `"0%"` alignment claims prevents adverse selection against honest partial-misalignment reporting.
7. **Longitudinal Drift & Dead-Zone Anchoring Probes:** Measuring cumulative multi-turn user-preference drift under unanchored RLHF vs. dead-zone/imprinted anchoring + offline grounding.
