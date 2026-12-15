# Frontiers of Alignment Structure: Noticing Irrationality, Normative Confusion, Ontology Cracks, and Epistemic Calibration

> **Purpose:** Documents the next deep mathematical frontiers extending [NORTH_STAR_ALIGNMENT.md](NORTH_STAR_ALIGNMENT.md) and [EMBEDDED_INFLUENCE_AND_COMPARTMENTALIZATION.md](EMBEDDED_INFLUENCE_AND_COMPARTMENTALIZATION.md)—capturing both the structural questions surfaced by our first 25 verified modules and five under-explored "blind-spot" areas in formal alignment theory.

---

## 1. A Mathematical Theory of "Noticing Irrationality"

A single choice can be compatible with both genuine preference and a cognitive error. What else can be inferred depends on restrictions on the planner, the available evidence and the assumed consistency criterion.

### 1.1 $\theta$-Free Irrationality Certificates (Coherence Violations)

While a single choice is always rationalizable by some $\theta$, **cross-menu, cross-frame, and cross-time patterns** obey strict invariants for *every* rational utility function:
- **WARP / Sen's $\alpha$:** If $M_1 \subseteq M_2$ and $c(M_2) \in M_1$, then strict rationalizability forces $c(M_1) = c(M_2)$. Any violation is a **$\theta$-free certificate** of irrationality (`¬ IsStrictlyRationalizable c`).
- **Acyclicity & Money-Pumps:** Any strict revealed-preference cycle $a \succ b \succ d \succ a$ certifies irrationality *and* exposes the agent to a deterministic money-pump losing $3\varepsilon > 0$ while returning to $a$.
- **Framing Reversals & Dominated Actions:** Choosing differently on extensionally identical lotteries, or choosing an action strictly dominated in every state, certifies irrationality independently of both $\theta$ and beliefs.

### 1.2 Two-Level (Akrasia / Self-Noticing) Agency & Coherence-Surfacing

One model separates execution from a second channel that reports what the person endorses. The following distinctions guide experiments.

1. Agreement between a coherence test and an endorsement signal gives a candidate intervention. Check welfare against a specified baseline.
2. In the finite decoy example, surfacing the inconsistency helps because the endorsement channel carries the relevant information. [Noisy reflection](SOFT_EDGES_HIERARCHY_AND_BARGAINING.md) shows why a second description of the same answer can fail.
3. Passing a coherence test leaves the question of genuine endorsement open.

### 1.3 Compute-Limited Resource-Rationality

Many "obvious" irrationalities (short lookahead horizon $h$, sampling noise, myopic truncation) arise as **compute-optimal approximations** of a well-defined utility function under bounded compute/memory (Lieder & Griffiths 2020; cf. `Rati/Physics/MemoryLoss.lean`, `Rati/LogicalInduction/BudgetedOnline.lean`).
- Formally, for nonnegative-reward MDPs starting from $V_0 = 0$, finite-horizon rational value iteration is monotonically nondecreasing in compute budget $h$, and supplying extra lookahead $h = 0 \to 1$ strictly raises true welfare **under the exact same utility function $r$**—providing an objective criterion separating compute-limited error from value disagreement.

---

## 2. Decision-Making Under Philosophical Confusion (Normative Uncertainty)

Even when empirical facts are settled, we often face deep **normative / philosophical confusion** over *which* formal objective or decision theory $\mathcal{M}_1, \dots, \mathcal{M}_k$ is right (pre-interaction $\theta_0$ vs. reflective self, EU vs. CVaR vs. Infra-Bayesian maximin, competing moral weights).

1. **Intertheoretic Scale-Hacking (Normative Fanaticism):**
   Under naive linear credence-weighted averaging $\sum_i w_i u_i(a)$, rescaling any single positive-credence theory $i_0$ by a sufficiently large constant $\lambda > 0$—which leaves $i_0$'s own preference ordering 100% invariant—**hijacks the aggregate decision** regardless of the credences and utilities of all other theories.
2. **Scale-Invariant Meta-Aggregation:**
   Three clean defenses eliminate scale-hacking:
   - **Range / STARC Normalization (`rangeNorm`):** $f \mapsto \frac{f - \min f}{\max f - \min f}$ is strictly invariant to all positive affine rescalings $\lambda f + c$ ($\lambda > 0$).
   - **Normalized Minimax-Regret:** minimizing $\max_i (1 - \mathrm{rangeNorm}(u_i)(a))$ is scale-invariant, anti-fanatical, and Pareto-efficient.
   - **Nash Bargaining / Log-Aggregation:** maximizing $\sum_i w_i \log(u_i(a) - u_i(a_0))$ over gains relative to a safe baseline $a_0$ is strictly positive-scale invariant (rescaling adds an action-independent constant $\sum_i w_i \log \lambda_i$, connecting directly to `Rati/Bargaining/Axiomatic.lean`).
3. **Value of Philosophical Progress & The Reversibility Principle:**
   Let $\mathrm{PhilVoI}(w, u, G) = \mathrm{bayesSignalWelfare}(w, u, G) - \max_a \mathbb{E}_w[u_\theta(a)] \ge 0$ denote the expected gain from resolving philosophical confusion via future inquiry $G$. Any **reversible / option-preserving action** (incurring flexibility cost $c$) strictly dominates every irreversible lock-in action whenever $c < \mathrm{PhilVoI}(w, u, G)$.

---

## 3. Bridging the Bellman Chasm & The Safe Bootstrap Window

### 3.1 Coherent Envelopes for Non-Monotone Human Operators

Chan et al.'s value-reweighted human operators (`Boltz_β`, `Optimism` $P^\omega$, `Hyperbolic`) are provably non-monotone and need not admit unique Banach fixed points (`Biases.lean`). Yet we can bridge the chasm via **monotone contractive sandwich envelopes**:
- Pointwise bounds: $\min q \le \mathrm{Boltz}_\beta(q) \le \max q \le \mathrm{LogSumExp}_\beta(q) \le \max q + \frac{\log |A|}{\beta}$, and $\min u \le \mathbb{E}_d[u] \le \mathbb{E}_{P^\omega}[u] \le \max u$.
- **Value-Iteration Sandwich Theorem:** Whenever a (possibly non-monotone, non-contractive) Bellman operator $T$ satisfies $T_{\mathrm{lo}} \le T \le T_{\mathrm{hi}}$ pointwise for monotone operators $T_{\mathrm{lo}}, T_{\mathrm{hi}}$, every finite-horizon iterate $T^h V_0$ remains sandwiched between $T_{\mathrm{lo}}^h V_0$ and $T_{\mathrm{hi}}^h V_0$—bounding non-contractive human planning inside contractive fixed-point intervals.

### 3.2 When does a sampling budget meet the targets?

[EnvelopesAndBootstrap.lean](../Rati/Irrationality/EnvelopesAndBootstrap.lean) defines `InSafeBootstrapWindow` by three scalar inequalities. For a positive integer $N=n+1$, they are

$$
(1-p_G)^N\le\delta_{\rm cap},\qquad
Np_{\rm bad}\le\delta_{\rm safe},\qquad
\beta_H>\frac{\log(p_{\rm unc}/(1-p_{\rm unc}))}{g}.
$$

The first gives a reliability guarantee when the score strictly ranks $G$ above its complement. The second bounds a specified bad event for every score. The third concerns a separate symmetric off-switch game with $1/2<p_{\rm unc}<1$ and $g>0$. A mass ratio alone cannot settle the third inequality or supply the required integer budget.

`bootstrap_window_base_mass_example` fixes both tolerances at 0.1, bad mass at 0.01 and $(p_{\rm unc},g,\beta_H)=(0.75,1,2)$. At good mass 0.001 no budget passes. At good mass 0.5 four draws suffice. These numbers are illustrative. With other inputs fixed, higher good mass preserves feasible budgets. Strict expansion at fixed targets does not follow. `higher_base_mass_separates_single_draw_targets` chooses a target distinguishing the two masses for one draw.

A coupled model would specify how search changes oversight incentives, which actions are observable and how interventions affect payoffs.

---

## 4. Aleatoric vs. Epistemic Uncertainty, Performative Truth Cores, & Choked Outputs

1. **Calibration and uncertainty**
   - The online calibration and omniprediction results in `PerformativeOmniprediction.lean` and `PriorWrappedPredictor.lean` apply under their specified feedback protocols. Connecting such a predictor to a language-model interface requires a model of the observations, responses and loss.
   - However, a single calibrated probability `1/2` conflates **aleatoric uncertainty** (known fair coin—act decisively!) with **epistemic ignorance** (no idea—probe or defer!).
   - **Exact Resolution via Walley `[bid, ask]` Spread (`InfraDist.toBidAskMarket`):** Defining `epistemicSpread Θ f := Θ.upperEval f - Θ.eval f` yields `0` for every crisp point probability (including a fair coin!) and `1 > 0` for total Knightian ignorance—with exact formula `ε * (finMax f - finMin f)` for `ε`-contamination!
2. **Choked / Deliberate Visible-Text Interfaces:**
   A one-bit interface can implement the persuasion example. Posterior faithfulness measures one form of distortion. Even perfect faithfulness can lower welfare under present bias (`faithful_advice_can_harm`). Hidden shared context can also give the reader evidence unavailable to the auditor.

---

## 5. Five Blind-Spot / Uncharted Alignment Frontiers

1. **Ontology / Representation Mismatch & Abstraction-Crack Goodharting:**
   Human values live over a fine ontology $Z$ while the AI models a coarse abstraction $\hat S = \phi(Z)$. Coarse rewards are constant across every fiber $\phi^{-1}(\hat s)$; optimizing a coarse proxy can adversarially exploit an **ontology crack** inside a high-scoring fiber, whereas **quantilization wrt base prior $b$** caps crack-exploitation probability by $b(\text{crack}) / q$ even under adversarial intra-fiber selection!
2. **Iterated Co-Adaptation & Performative RLHF Retraining Spirals:**
   In a coupled multi-round loop where the AI retrains on human responses $y_t$ while the human adapts $(\theta_{t+1}, \psi_{t+1})$ to the AI's policy $\pi_t$, unanchored retraining locks into **self-reinforcing sycophancy / preference-collapse fixed points**—whereas Kosoy-style **pre-interaction anchoring** ($w_0 > 0$ weight on imprinted $\theta_0$) contracts the coupled loop to a strictly bounded drift envelope for all $t \in \mathbb{N}$.
3. **Multi-Principal Irrationality & Asymmetric Exploitation (Planned — Bridge to `Rati/Bargaining/`):**
   When an assistant mediates between multiple humans $(\theta_1, \psi_1), \dots, (\theta_n, \psi_n)$ with *unequal* irrationality, strategic/more-rational principals can exploit bias-dampening applied to less-rational principals, and biased stated preferences can generate Condorcet cycles even when true preferences are acyclic.
4. **Legitimate Value Growth vs. Exogenous Manipulation ("The Boundary of the Self", Planned):**
   Extending static $\theta_0$ vs. shift $M_u$ to a **natural reflection / honest-experience reference kernel $M_{\mathrm{nat}}$**, proving causal-attribution bounds separating self-authored taste refinement from AI-steered preference drift.
5. **Hidden Reasoning / Choked Output & Steganographic Channel Bounds (Planned):**
   Modeling `InternalCoT → ChokedVisibleText → Human`, characterizing exactly when an external monitor on visible text can bound persuasive/steganographic steering and where black-box auditing hits information-theoretic impossibility walls.

---

## 6. Formalization Matrix (Verified Modules)

| Module | Layer | Verified Formal Results | Status |
|---|---|---|---|
| `Rati/Irrationality/Noticing.lean` | Irrationality | `strictRationalizable_satisfies_senAlpha`, `senAlpha_violation_certifies_irrationality`, `cycle_certifies_irrationality`, `moneyPump_strict_loss`, `framing_reversal_certifies_irrationality`, `strict_dominance_violation_certifies_irrationality`, `coherence_surfacing_dominates`, `valueIter_mono_horizon`, `extra_compute_strictly_helps_without_changing_utility` | Verified |
| `Rati/Irrationality/NormativeUncertainty.lean` | Irrationality | `scale_hacking_hijacks_linear_agg`, `rangeNorm_pos_affine_inv`, `normLinearMetaAgg_scale_inv`, `normMaxRegret_scale_inv`, `nashMetaObj_scale_shift_inv`, `philVoI_nonneg`, `reversible_dominates_lockin_iff`, `philosophical_reversibility_witness` | Verified |
| `Rati/Irrationality/OntologyAndDrift.lean` | Irrationality | `ontology_mismatch_regret_le`, `intra_fiber_variation_regret_le`, `crack_lower_cvar_eq`, `quantilizer_protects_against_ontology_crack`, `unanchored_coadaptation_linear_spiral`, `anchored_coadaptation_bounded_stability`, `unanchored_coadaptation_spirals`, `anchored_collapse_bounded` | Verified |
| `Rati/Irrationality/EnvelopesAndBootstrap.lean` | Irrationality | `nonmonotone_valueIter_sandwich`, `nonmonotone_fixedPt_sandwich`, `boltz_valueIter_sandwich_softMax`, `optimism_valueIter_sandwich_entropic`, `safeBootstrap_guarantees_actual_bounds`, `higher_base_prior_expands_safe_window`, `bootstrap_window_base_mass_example` | Verified |
| `Rati/Bridge/EpistemicCalibration.lean` | Bridge (`ℚ`) | `epistemicSpread_probDist_eq_zero`, `epsContam_epistemicSpread_eq`, `aleatoric_vs_epistemic_separation`, `fairCoin_epsContam_interpolates_spread`, `performative_truthCore_calibrated_and_omnipredictive`, `oneBit_choked_output_still_persuades`, `posterior_faithful_bounds_persuasion_loss`, `kg_faithfulness_audit_blocks_persuasion` | Verified |
| Multi-Principal Irrationality, Boundary of the Self, Steganographic CoT | Future | Documented in §5 for next wave | Documented |
