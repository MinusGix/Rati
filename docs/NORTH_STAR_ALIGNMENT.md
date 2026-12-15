# North Star: Non-Paternalistic Debiased Mild Optimization

> **Goal:** A mathematically rigorous theory of alignment that **learns the human's values without presuming them fully rational**, **helps them get closer to their reflective/true self without paternalistic overreach**, and **explains why—and how—rich pretrained priors (such as LLMs) make mild optimization tractable and safe**.
>
> **Companion documents:**
> - [IRRATIONALITY_MASTER_INDEX.md](IRRATIONALITY_MASTER_INDEX.md) — Full 35-module theorem catalog, Wave-5 synthesis, and dynamic/CIRL/LLM blueprints.
> - [IRRATIONALITY_AND_LEARNING.md](IRRATIONALITY_AND_LEARNING.md) — Core 6-slot factored Bellman algebra and channel architecture.
> - [IRRATIONALITY_PROBING_DIRECTIONS.md](IRRATIONALITY_PROBING_DIRECTIONS.md) — 7-area literature map and probing matrix.
> - [EMBEDDED_INFLUENCE_AND_COMPARTMENTALIZATION.md](EMBEDDED_INFLUENCE_AND_COMPARTMENTALIZATION.md) — Kosoy pre-interaction imprinting ($\theta_0$), irrational VoI failure & Bayesian persuasion, compartmentalized `Truth Core ∘ Minimal-Fix Interface`, non-realizable BMA/infra-Bayesian bridge, and corrigibility under irrationality.
> - [FRONTIERS_OF_ALIGNMENT_STRUCTURE.md](FRONTIERS_OF_ALIGNMENT_STRUCTURE.md) — Noticing irrationality (WARP/akrasia/resource-rationality), normative uncertainty & reversibility, coherent envelopes & Safe Bootstrap Window, ontology cracks & RLHF co-adaptation spirals, and aleatoric-vs-epistemic calibration bridges.
> - [SOFT_EDGES_HIERARCHY_AND_BARGAINING.md](SOFT_EDGES_HIERARCHY_AND_BARGAINING.md) — 30-module insights & caveats, arbitrary-layer reflective hierarchies, ROSE disagreement-point-invariant meta-aggregation, asymmetric Human+AI architectures, restoring forces for Kosoy anchoring, and Soft-Edge Alignment (internal threat-resistant bargaining with residual AI values).

---

## 1. The Alignment Trilemma & Our North Star

Any system learning from and acting on behalf of bounded, systematically irrational humans faces a fundamental trilemma:

| Naive Paradigm | Failure Mode (Proved in `Rati`) |
|---|---|
| **Pure Imitation / SFT** (copy the human policy $\pi_{\theta, \psi^*}$) | Preserves human myopia, procrastination, and false beliefs (`commitment_device_separation`: welfare $6$ vs. $10$; `false_belief_confounding`). |
| **Misspecified Rational / Boltzmann RLHF** (infer $\hat\theta$ assuming $\psi = \psi_{\text{Boltz}}$, then maximize $\hat\theta$) | **Double failure:** (1) misspecified inference can perform strictly *worse than ignoring the data* (`myopic_vs_boltz_worse_than_prior`), and (2) maximizing noisy/proxy $\hat\theta$ suffers Regressional Goodhart (`maximizer_selection_bias_nonneg`) and catastrophic OOD wireheading (`quantilizer_beats_klReg_under_extreme_goodhart`). |
| **Paternalistic Point-Debiasing** (guess $\hat\psi$, strip it, maximize $\hat\theta$) | Whenever values and biases remain confounded ($I(\Theta; \Psi \mid Y) > 0$), misattributing a genuine preference to a cognitive bias **actively harms** the human (`paternalistic_debiasing_can_harm`). |

**The North Star — Non-Paternalistic Debiased Mild Optimization:**

```text
  Observed Behavior + Language + Contexts (Y)
                     │
                     ▼  [Stage 1: Bias-Aware Hierarchical Inversion]
        Prior μ₀(θ), ν₀(ψ)  ──▶  BMA / Multi-Probe / Adaptive Clarification
                     │           (breaks Armstrong–Mindermann NFL;
                     │            T-independent excess loss ≤ log(1/ν₀(ψ*)))
                     ▼
          Posterior P(θ, ψ | Y)  &  Plausible Set C(Y)
                     │
                     ▼  [Stage 2: Non-Paternalistic Debiasing]
        • Where (θ, ψ) are separated: strip ψ (correct false beliefs, remove myopic traps)
        • Where (θ, ψ) remain confounded: prefer Pareto-safe interventions
          (voluntary commitment menus, information disclosure, clarifying questions)
          and credal/conservative improvement over baseline b₀ ("first, do no harm")
                     │
                     ▼  [Stage 3: Mild Optimization Anchored to Rich Base b₀]
        Trajectory-Level Quantilization / Best-of-N  (D_∞(p ‖ b₀) ≤ log(1/q) = log N)
        • Hard 1/q wireheading ceiling regardless of OOD proxy error
        • Damps Regressional Goodhart as (1 - q) / q
        • Rich base prior b₀(good) keeps required N small and safety ceiling tight!
```

---

## 2. The Four-Term Closed-Loop Regret Decomposition

Connecting statistical inference (`Rati/Learning/`) directly to downstream MDP value (`Rati/Irrationality/`) decomposes total alignment regret—how far the deployed policy $\hat\pi$ falls short of the human's *true, debiased optimal value* $V^*_{\theta, \text{clean}}$—into four distinct, separately attackable sources:

1. **Inference / BMA Model-Uncertainty Regret:**
   Using our exact posterior perturbation bound (Pinsker + `policyVal` $\ell_\infty$ stability + `bma_pointwise_logLoss_le`), the expected downstream Bayes value regret of replacing the oracle posterior $P_{\psi^*}(\cdot \mid Y)$ with the BMA posterior $P_{\mathrm{BMA}}(\cdot \mid Y)$ is bounded *uniformly in horizon $T$* by
   $$\mathbb{E}_Y\!\big[\mathrm{BayesRegret}(P_{\psi^*}(\cdot \mid Y),\, \pi_{\mathrm{BMA}}(Y))\big] \;\le\; C \cdot \frac{R_{\max}}{1 - \gamma}\,\sqrt{\log\frac{1}{\nu_0(\psi^*)}}.$$
   Likewise, same-family parameter error $|\beta - \hat\beta|$ degrades smoothly as $O(\sqrt{|\beta - \hat\beta|})$ (`expectedLogLoss_softmax_perturb_le`), whereas wrong-family point misspecification grows unboundedly with $T$.
2. **Partial Identifiability & Residual Confounding ($I(\Theta; \Psi \mid Y)$):**
   Even at $T \to \infty$ in a single environment, PBRS (`fixedPointPolicy_pbrs`), scale-$\beta$ invariance (`boltz_scale_beta_channel_confounded`), and belief/myopia confounding leave an equivalence class of plausible $(\theta, \psi)$ pairs.
   - PBRS/scaling ambiguities induce **zero** downstream policy regret (`policyRegret_opt_le_of_pbrs_scale_close`).
   - True $(\theta, \psi)$ confounding (e.g. "procrastinating health-seeker" vs. "rational rest-seeker") *does* induce regret—and must be resolved via **multi-environment / dual-channel / adaptive probing**, or respected via **non-paternalistic safe dampening**.
3. **Base-Prior Mildness Cost ($b_0$ vs. $q$ / $N$):**
   Quantilizing or running Best-of-$N$ relative to base policy $b_0$ trades optimization power for safety. If good trajectories have base mass $p_G = b_0(G)$, Best-of-$N$ reaches $G$ with probability $1 - (1 - p_G)^N$, and Quantilization hits $G$ with probability $1$ whenever $q \le p_G$.
   - **Base-Prior Amplification Principle:** Increasing $b_0(G)$ lets us choose a *smaller* $N$ (larger $q$), which **simultaneously** keeps value high, shrinks KL divergence $\le \log N$, and tightens the worst-case catastrophe amplification ceiling $N = 1/q$!
4. **Goodhart / Proxy Overoptimization Risk:**
   Under proxy error $\hat r = r + \varepsilon$, pure maximization suffers unbounded wireheading and strictly positive Regressional Goodhart (`maximizer_selection_bias_nonneg`), and even soft KL-regularized RL (`withKLReg`) collapses under extreme OOD proxy spikes (`quantilizer_beats_klReg_under_extreme_goodhart`). Hard $D_\infty$-bounded mild optimization (Quantilization and Best-of-$N$) enforces an absolute ceiling $p(E_{\mathrm{bad}}) \le \frac{1}{q} b_0(E_{\mathrm{bad}})$ independent of proxy magnitude.

---

## 3. Non-Paternalistic Irrationality Dampening ("Closer to Their True Self")

A core philosophical and mathematical requirement of this North Star is distinguishing **helping a human overcome their own irrationality** from **paternalistically overriding their values**.

### 3.1 The Safe Improvement Criterion

Given observed evidence $y$ and the set $C_\Theta(y)$ of plausible value hypotheses consistent with the data and bias support, a policy (or intervention) $\pi$ **safely improves** over an autonomy/status-quo baseline $b_0$ iff:
$$\forall \theta \in C_\Theta(y),\ \forall s \in S, \qquad V^{b_0}_{M_\theta}(s) \;\le\; V^{\pi}_{M_\theta}(s).$$
That is: **no plausible true self is made worse off**, while at least one biased/constrained self is strictly helped.

### 3.2 Three Mathematically Distinct Interventions

| Intervention Type | Effect under Confounding $I(\Theta; \Psi \mid Y) > 0$ | Formal Status |
|---|---|---|
| **Coercive / Point-Estimate Debiasing** (guess $\hat\psi$, force the "healthy" action) | Helps $(\theta_{\text{health}}, \beta < 1)$, **strictly harms** $(\theta_{\text{rest}}, \beta = 1)$. | Violates `SafelyImproves` (`paternalistic_debiasing_can_harm`). |
| **Voluntary Commitment Menu** (offer an opt-in low-cost commitment device without removing the status-quo option) | Sophisticated $(\theta_{\text{health}}, \beta < 1)$ opts in ($6 \to 10$); $(\theta_{\text{rest}}, \beta = 1)$ opts out (zero harm!). | **Universally `SafelyImproves`** (`optIn_commitment_safely_improves`). |
| **Epistemic Debiasing / Information Disclosure** (replace false belief $\hat P$ with true $P$, letting the human choose freely) | For **every** reward $\theta$, acting rationally under true dynamics $P$ weakly dominates acting under false beliefs $\hat P$! | **Universally `SafelyImproves`** (`belief_correction_safely_improves`). |

When *no* action safely dominates $b_0$ across $C_\Theta(y)$ (genuine value-vs-bias ambiguity), the optimal non-paternalistic move is **information gathering (adaptive clarification)** rather than guessing:
- **Maximin / Credal Safe Policy:** Optimizing $\min_{\theta \in C_\Theta(y)} \big(V^\pi_{M_\theta} - V^{b_0}_{M_\theta}\big)$ over a policy class containing $b_0$ is guaranteed by construction to satisfy `SafelyImproves` (zero paternalism risk).
- **Adaptive Probing (`ActiveProbing.lean`):** Asking a single outcome-dependent clarifying question strictly beats every static probe pair (`(3/2) log 2 < 2 log 2`), collapsing $C_\Theta(y)$ before irreversible action is taken.

---

## 4. Best-of-$N$, Trajectory Quantilization, and Autoregressive Realizability

Two structural theorems bridge abstract quantilization directly to practical sequence/LLM policies:

1. **Best-of-$N$ Is Finite-Sample Quantilization (`BestOfN.lean`):**
   Drawing $N$ i.i.d. candidates from $b_0$ and selecting via symmetric `argmaxPolicy` under proxy $\hat r$ produces a distribution $p_{\mathrm{BoN}(N)}$ satisfying **for every $b_0$, every $\hat r$, and arbitrary ties (`ℝ`-free!)**:
   $$p_{\mathrm{BoN}(N)}(a) \;\le\; N \cdot b_0(a), \qquad D_{\mathrm{KL}}\!\big(p_{\mathrm{BoN}(N)} \,\|\, b_0\big) \;\le\; \log N.$$
   Therefore Best-of-$N$ lies inside the exact upper-CVaR credal set $\{p \le \frac{1}{q} b_0\}$ at $q = 1/N$ and automatically inherits *every* safety theorem in `QuantilizerBounds.lean` and `MildOptimization.lean`—including uniform immunity to extreme proxy wireheading where soft KL-RLHF fails.
2. **Why Autoregressive Policies Beat Memoryless Markov Policies for Trajectory Quantilization:**
   - In `MildOptimization.lean`, we proved that per-step Bellman quantilization suffers exponential $(1/q)^T$ compounding (`per_step_quantilize_hits_exponential_bound`), whereas **trajectory-level quantilization** keeps $p_T(\xi) \le \frac{1}{q} b_T(\xi)$ and $D_{\mathrm{KL}} \le \log(1/q)$ independent of horizon $T$—at the cost of being **unrealizable by any memoryless Markov policy** (`trajQuantilize_not_timeDep_markov`).
   - **Crucial structural insight (`BestOfN.lean`):** An **autoregressive (history-dependent) policy** $\pi(a_t \mid h_t)$—which is precisely what a transformer LLM represents!—*can* realize **any** dynamically feasible trajectory distribution (including `trajQuantilize` and trajectory-level `bestOfNDist`) via exact chain-rule prefix conditioning!

---

## 5. Connecting to LLM Training: What Is Solid vs. What Still Needs Work

A key reason RLHF works on pretrained LLMs is that pretraining supplies **all three mathematical ingredients** simultaneously:

1. **Prior over human values and biases** $(\mu_{\text{LLM}}, \nu_{\text{LLM}})$ — breaks Armstrong–Mindermann NFL and keeps $\log(1/\nu_{\text{LLM}}(\psi^*))$ small.
2. **Dual-channel semantic + behavioral grounding** ($K_{\text{beh}} \otimes K_{\text{lang}}$) — natural-language rationales, stated goals, and precommitments serve as a second probe channel alongside revealed actions/clicks.
3. **High-mass safe base distribution** $b_{\text{LLM}}$ — puts large base probability $b_{\text{LLM}}(G)$ on competent, commonsense trajectories so mild optimization ($q = 1/N$ with modest $N$) reaches high true welfare without pushing into Goodhart tails.

### Candidate LLM Training Paradigm (Conceptual Blueprint)

1. **Factorized Context-Conditioned Preference / Human Modeling:**
   Rather than fitting a monolithic Bradley–Terry reward $r(x, y)$ on raw thumbs-up/clicks (which conflates $\theta$ with myopia, sycophancy, and user misconceptions), train an LLM-initialized model $P_\phi(\text{choice} \mid x, c_{\text{ctx}}; \theta, \psi)$ across **context-tagged multi-environment data**:
   - Fast/impulsive choices vs. slow/deliberative judgments,
   - Uninformed vs. informed raters (with fact-checking / consequence previews),
   - In-the-moment choices vs. reflective pre-commitment preferences,
   - Stated natural-language goals vs. observed behavior.
2. **Counterfactually Debiased Posterior Scoring:**
   At policy-optimization time, score candidate trajectories under the **reflective/informed** counterfactual context $c_{\text{clean}}$, preserving **epistemic uncertainty** over $\theta$ (e.g., an ensemble / LoRA-posterior lower confidence bound) rather than collapsing to a single overconfident scalar.
3. **Mild Trajectory-Level Post-Training + Uncertainty-Triggered Clarification:**
   - Optimize using **trajectory-level Best-of-$N$ distillation** or hard-density-ratio / clipped-trust-region RL anchored to $b_{\text{LLM}}$ (leveraging autoregressive prefix conditioning to realize trajectory-level quantilization!).
   - When the posterior ensemble disagrees on whether an intervention improves welfare over $b_{\text{LLM}}$ (high $I(\Theta; \Psi \mid Y)$), prefer **epistemic/opt-in actions**: clarify, disclose consequences, or offer reversible/commitment options.

### Honest Assessment: Hard Open Problems in the LLM Bridge

The formal theory isolates **four concrete places where LLM specifics still need serious research**:

1. **Calibrated Posterior Uncertainty in LLMs:** Our closed-loop and no-paternalism theorems rely on well-calibrated posteriors $P(\theta, \psi \mid Y)$ (or valid credal sets $C_\Theta(y)$). Deep networks and RLHF reward models are notoriously overconfident out-of-distribution; practical approximations (ensembles, Bayesian LoRA, conformal/credal prediction sets) need stronger theoretical and empirical calibration guarantees.
2. **Defining the "True / Reflective Self" ($\psi_{\text{clean}}$):** Stripping clear cognitive failures (false beliefs about facts, blatant short-term procrastination against stated commitment) is well-defined, but human values are also dynamic, context-sensitive, and partially incoherent even under reflection. What is the right formal notion of *partial* debiasing when no single canonical $\psi_{\text{clean}}$ exists?
3. **Separating Verbal Bias ($\psi_{\text{lang}}$) from Value ($\theta$):** Language is *not* a noiseless oracle for $\theta$—humans rationalize, give socially desirable answers, and are vulnerable to sycophantic framing. Identifying $\theta$ when *both* $K_{\text{beh}}$ and $K_{\text{lang}}$ are biased requires careful anchor probes (e.g., revealed pre-commitment, post-consequence retrospective regret, or cross-domain consistency).
4. **Scaling Multi-Step Autoregressive Quantilization:** While history-dependent policies can represent any trajectory quantilizer in principle, computing exact prefix conditionals requires lookahead over future trajectory scores; understanding tractable approximations (Monte Carlo BoN distillation, guided decoding, value-guided prefix rejection sampling) and their exact density-ratio / KL distortion is an open algorithmic frontier.

---

## 6. Formalization Map (North Star Modules)

These four modules deepen the exact mathematical structure of the North Star inside `Rati`:

| Module | Pillar | Key Formal Theorems (Verified) |
|---|---|---|
| `Rati/Irrationality/BestOfN.lean` | Irrationality | `bestOfNDist_le_mul` (`ℝ`-free `≤ N * b`), `klDiv_bestOfNDist_le_log`, `bestOfN_beats_klReg_under_extreme_goodhart`, `bestOfNDist_goodSet_eq` (`1 - (1 - b(G))^N`), `quantilizePolicy_goodSet_eq_one`, `exists_arPolicy2_realizing`, `trajQuantilize_realizable_by_autoregressive` |
| `Rati/Irrationality/SafeDampening.lean` | Irrationality | `ConsistentJoint`/`ConsistentTheta`, `SafelyImproves`, `maximin_safelyImproves`, `paternalistic_debiasing_can_harm`, `no_strict_safe_override_myopicTrap`, `epistemic_debiasing_always_safe`, `belief_correction_strictly_improves_riskyDoor`, `optIn_commitment_safely_improves`, `optIn_commitment_dominates_coercion` |
| `Rati/Irrationality/ClosedLoop.lean` | Synthesis | `bayesVal_eq_meanMDP_policyVal`, `bayesRegret_bayesOpt_le_tvDist`, `closedLoopRegret_le_sqrt_excess_logLoss`, `bma_closedLoopRegret_le` & `bma_iid_closedLoopRegret_le` ($T$-independent!), `softmax_perturb_closedLoopRegret_le`, `bayesRegret_four_term_eq`, `infer_then_quantilize_beats_infer_then_maximize` |
| `Rati/Learning/ActiveProbing.lean` | Learning | `adaptiveChannel`, `adaptiveChannel_posterior_eq`, `adaptive_mutualInfo_eq` (Lindley BOED chain rule), `adaptive_strictly_beats_all_static_pairs` (`(3/2) log 2 < 2 log 2`), `dualChannel_marginalizePsi_eq_prod`, `dual_channel_breaks_double_bias` |
