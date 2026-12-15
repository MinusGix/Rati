# Literature Map & Probing Directions for Irrationality, Reward Learning, and Mild Optimization

> **Purpose:** Companion reference to [IRRATIONALITY_AND_LEARNING.md](IRRATIONALITY_AND_LEARNING.md) cataloging the broader reward-inference, bounded-rationality, mild-optimization, and alignment literature—mapping each theoretical area to concrete mathematical probes, counterexamples, and Lean formalization targets inside `Rati`.

---

## 1. Taxonomy of Probing Questions

Every result in this programme falls along three orthogonal axes:

1. **What is the learner's metric?**
   - *Information-theoretic*: $I(\Theta; Y)$, posterior entropy $H(\Theta \mid Y)$, posterior log-loss $\mathrm{LogLoss}(\hat K \parallel K)$.
   - *Estimation-theoretic*: minimum classification error $P(\hat\theta(Y) \neq \Theta)$, minimax risk, finite-$T$ sample complexity.
   - *Decision-theoretic*: downstream MDP policy regret $V^*_M(s) - V^{\hat\pi}_M(s)$ under the true reward $R_\theta$.
2. **What is the learner's knowledge of the bias model $\psi$?**
   - *Oracle / well-specified*: $\hat\psi = \psi^*$ known exactly.
   - *Perturbed / same-family*: $\hat\psi \approx \psi^*$ within the same parametric family.
   - *Misspecified point model*: $\hat\psi$ from the wrong bias family (e.g., Boltzmann assumed for a myopic demonstrator).
   - *Hierarchical / BMA*: prior $\nu \in \Delta(\Psi)$ over candidate biases.
   - *Credal / Infra-Bayesian*: convex set $\mathcal{K}$ of candidate models (Knightian uncertainty).
3. **What is the observation & intervention protocol?**
   - *Policy-level* ($T \to \infty$, full state visitation) vs. *finite-horizon rollouts* ($T < \infty$).
   - *Single passive environment* vs. *static multi-environment probes* (`Channel.piProd`) vs. *adaptive sequential probing* vs. *interactive / cooperative demonstrators (CIRL)*.

---

## 2. Seven High-Value Literature Areas & Probing Targets

### Area 1 — Partial Identifiability, Reward Shaping (PBRS), & Canonical Reward Metrics
- **Key literature:** Ng, Harada, & Russell (1999, *Policy Invariance Under Reward Transformations*); Ng & Russell (2000); Cao, Cohen, & Szpruch (2021); Gleave et al. (2021, *EPIC*); Skalse, Farrugia-Roberts, et al. (NeurIPS 2022 / ICML 2023 *Invariance in Policy Optimisation and Partial Identifiability in Reward Learning*; ICLR 2024 *STARC*).
- **Core mathematics:**
  - **Potential-Based Reward Shaping (PBRS):** $r_\Phi(s, a, s') = r(s, a, s') + \gamma \Phi(s') - \Phi(s)$ shifts fixed-point values by $V^*_\Phi(s) = V^*(s) - \Phi(s)$ and $Q^*_\Phi(s, a) = Q^*(s, a) - \Phi(s)$ for *every* shift-equivariant Bellman backup (`rational`, `Boltzmann`, `Soft-Q`, `Quantilizer`) whose discount matches $\gamma$.
  - **Equivalence-class hierarchy:**
    $$\text{Boltzmann / Soft-Q} \;\subsetneq\; \text{Quantilizer} \;\subsetneq\; \text{Optimal (Rational)}$$
    (rationality is invariant to PBRS, positive scaling, *and* arbitrary suboptimal-action perturbations; quantilization narrows the ambiguity to PBRS + positive scaling + within-band rank preservation; Boltzmann/Soft-Q eliminates positive scaling and suboptimal perturbations, retaining only PBRS + state-only shifts).
  - **Irrationality breaks PBRS invariance:** A myopic demonstrator with $\gamma' \neq \gamma$ does *not* cancel $\gamma \Phi(s') - \Phi(s)$, separating rewards that are strictly indistinguishable under rational, Boltzmann, or quantilized behavior at discount $\gamma$.
  - **Policy-regret bridge (STARC / $\ell_\infty$-quotient):** If $\hat r$ lies within $\varepsilon$ of *any* positive rescaling + PBRS $\lambda(r + \gamma\Phi(s') - \Phi(s))$, then $\hat\pi \in \arg\max V^\pi(\hat r)$ suffers true-reward regret at most $\frac{2\varepsilon}{\lambda(1-\gamma)}$.
- **Formalization target:** `Rati/Irrationality/Identifiability.lean` (Cluster #1).
- **Open probes:**
  - Full necessary-and-sufficient characterization of policy equivalence classes for finite communicating MDPs under each `BellmanMod`.
  - Exact EPIC / STARC canonicalization operator $c(r)$ over finite MDPs (`ℚ`-exact for $\ell_1$/$\ell_\infty$, `ℝ` for $\ell_2$).
  - Dynamics-transfer identifiability (Amin–Jiang–Singh 2017 / Skalse et al. 2023): characterizing which transition-matrix perturbations $P \mapsto P'$ uniquely identify $r$ up to a global constant.

---

### Area 2 — Minimax Sample Complexity: Pinsker, Le Cam, & Fano Lower Bounds
- **Key literature:** Cover & Thomas (*Elements of Information Theory*); Tsybakov (*Introduction to Nonparametric Estimation*); Blackwell (1953) / Le Cam (1986).
- **Core mathematics:**
  - **Total Variation (`tvDist`)** (`ℝ`-free): $\mathrm{TV}(P, Q) = \frac{1}{2}\sum_x |P(x) - Q(x)|$, bounding all event probability differences and bounded-expectation differences.
  - **Pinsker's Inequality:** $2\,\mathrm{TV}(P, Q)^2 \le D_{\mathrm{KL}}(P \| Q)$.
  - **Le Cam's Two-Point & Finite-$T$ Lower Bound:** For any estimator $\hat\theta : Y^T \to \mathrm{Bool}$,
    $$\text{avgError}(\hat\theta) \;\ge\; \frac{1}{2}\!\left(1 - \mathrm{TV}(K_0^{\otimes T}, K_1^{\otimes T})\right) \;\ge\; \frac{1}{2}\!\left(1 - \sqrt{\frac{T}{2}\, D_{\mathrm{KL}}(K_0 \| K_1)}\right),$$
    yielding explicit sample-complexity lower bounds $T = \Omega(1 / D_{\mathrm{KL}}(K_0 \| K_1))$.
  - **Fano's Inequality:** For arbitrary finite $|\Theta| \ge 2$ and any estimator $\hat\theta(Y)$,
    $$H(\Theta \mid Y) \le h_2(p_e) + p_e \log(|\Theta| - 1) \implies p_e \ge \frac{H(\Theta) - I(\Theta; Y) - \log 2}{\log(|\Theta| - 1)}.$$
- **Formalization target:** `Rati/Learning/Minimax.lean` (Cluster #1).
- **Open probes:**
  - Assouad's lemma for hypercube-indexed feature rewards $\theta \in \{\pm 1\}^d$.
  - Tight finite-$T$ minimax sample complexity for Boltzmann vs. Quantilizer vs. Myopic reward inference as a function of reward gap $\Delta$, horizon $T$, and irrationality intensity $(\beta, q, \gamma')$.

---

### Area 3 — Unified Mild Optimization: Gibbs / KL-Regularized Duality, Quantilization, & Goodhart Regimes
- **Key literature:** Ziebart (2008, *MaxEnt IRL*); Taylor (2016, *Quantilizers: A Safer Alternative to Maximizers*); Levine (2018, *RL as Probabilistic Inference*); Carey (2018); Manheim & Garrabrant (2018, *Categorizing Variants of Goodhart's Law*); Skalse et al. (2022, *Reward Hacking*); Gao, Schulman, & Hilton (2023, *Scaling Laws for Reward Model Overoptimization*).
- **Core mathematics:**
  - **Unified Divergence-Regularized Planning:**
    - *Quantilization* = hard Rényi-$\infty$ (max-divergence) cap: $\max\{\mathbb{E}_p[q] \mid D_\infty(p \| b) \le \log(1/q)\} = \mathrm{CVaR}_q^b(q)$.
    - *KL-Regularized / Soft-Q / RLHF* = soft Rényi-1 (KL) penalty:
      $$\max_{p \in \Delta(A)} \left\{\mathbb{E}_p[q] - \frac{1}{\beta} D_{\mathrm{KL}}(p \| b)\right\} = \frac{1}{\beta} \log \mathbb{E}_{b}[e^{\beta q}], \quad p^*(a) \propto b(a)\, e^{\beta q(a)}.$$
      Both yield monotone, 1-Lipschitz, strictly contractive Bellman operators!
  - **KL-Regularized vs. Quantilizer under Extreme Goodhart:** For any fixed $\beta > 0$ and rare catastrophic wireheading action $a_{\mathrm{bad}}$ ($0 < b(a_{\mathrm{bad}}) < q$), an arbitrarily large proxy reward $M$ drives the KL-regularized policy's probability on $a_{\mathrm{bad}}$ arbitrarily close to $1$, whereas quantilization maintains the hard ceiling $p(a_{\mathrm{bad}}) \le b(a_{\mathrm{bad}})/q$ uniformly in $M$.
  - **Regressional Goodhart (Winner's Curse):** Under zero-mean proxy noise $\hat r(\omega, a) = r(a) + \varepsilon(\omega, a)$ ($\mathbb{E}[\varepsilon(\cdot, a)] = 0$), maximizing $\hat r$ produces strictly positive selection bias $\mathbb{E}[\hat r(a^*) - r(a^*)] > 0$, while quantilizing damps selection bias monotonically as $q$ increases.
  - **Action-Level vs. Trajectory-Level Quantilization Dichotomy:**
    - Per-step Bellman quantilization's $(1/q)^T$ bound (`QuantilizerBounds.lean`) is **tight**: there exist $T$-step MDPs where per-step quantilization amplifies a rare trajectory event by the exact factor $(1/q)^T$.
    - Trajectory-level quantilization maintains $p_T(\xi) \le \frac{1}{q} b_T(\xi)$ and $D_{\mathrm{KL}} \le \log(1/q)$ independent of $T$, **at the cost of dynamic (Markov) inconsistency**.
- **Formalization target:** `Rati/Irrationality/MildOptimization.lean` (Cluster #2).
- **Open probes:**
  - General $f$-divergence / Rényi-$\alpha$ interpolation between KL ($\alpha = 1$) and Quantilization ($\alpha = \infty$).
  - Closed-loop *Infer-Then-Quantilize* regret theorem: combining finite-$T$ posterior estimation error (`Minimax.lean`) with Goodhart bounds (`QuantilizerBounds.lean`, `MildOptimization.lean`) to identify the exact sample-size regime where quantilizing $\hat R$ strictly outperforms maximizing $\hat R$.
  - Causal and Adversarial Goodhart formalizations (e.g., proxy-reward gaming under distribution shift $P \mapsto P'$).

---

### Area 4 — Universal No-Free-Lunch, Bayesian Model Averaging (BMA), & Misspecification Robustness
- **Key literature:** Armstrong & Mindermann (NeurIPS 2018, *Occam's Razor is Insufficient to Infer the Preferences of Irrational Agents*); Shah et al. (2019, *On the Feasibility of Learning, Rather than Assuming, Human Biases*); Chan, Critch, & Dragan (2021, §V-B); Skalse & Abate (2023, *Misspecification in IRL*).
- **Core mathematics:**
  - **Armstrong–Mindermann Universal No-Free-Lunch:** Without restricting the planner/bias family $\Psi$ (or intervening across environments), *any* candidate reward $\theta$ can explain *any* observed policy/distribution via an unconstrained bias $\psi$; under a uniform-explanation prior over biases, posterior equals prior identically and $I(\Theta; Y) = 0$.
  - **BMA Robustness (Fixed True $\psi^*$ & Average Case):** Putting a hierarchical prior $\nu$ over candidate biases $\Psi$ gives two guarantees that no misspecified point model enjoys:
    1. *Average-case*: BMA is **never worse than the prior** ($H(\Theta \mid Y_{\mathrm{BMA}}) \le H(\Theta)$) and incurs at most $I(\Theta; \Psi \mid Y) \le H(\Psi)$ excess loss over knowing $\Psi$.
    2. *Pointwise fixed true $\psi^*$*: For *any* fixed $\psi^*$ with $\nu(\psi^*) > 0$, BMA's expected log-loss exceeds the oracle knowing $\psi^*$ by **at most $\log(1/\nu(\psi^*))$**—independent of horizon $T$ and independent of how misspecified other biases in $\Psi$ are:
       $$\mathrm{LogLoss}(K_{\mathrm{BMA}} \parallel K_{\psi^*}) \le H(\Theta \mid Y_{\psi^*}) + \log\frac{1}{\nu(\psi^*)} - D_{\mathrm{KL}}\!\left(P_{\psi^*}(Y) \,\|\, P_{\mathrm{BMA}}(Y)\right).$$
  - **Perturbation Robustness (Chan et al. §V-B):** For any misspecified $\hat K$,
    $$\mathrm{LogLoss}(\hat K \parallel K) \le H(\Theta \mid Y_K) + \sum_\theta \mu(\theta)\, D_{\mathrm{KL}}(K(\theta) \,\|\, \hat K(\theta)),$$
    which for Boltzmann $\beta$-perturbation gives a smooth linear penalty $\le 2 M |\beta - \hat\beta|$—explaining why modeling the *right bias family* with an approximate parameter avoids the catastrophic blow-up of assuming the wrong family.
- **Formalization target:** `Rati/Learning/RobustInference.lean` (Cluster #3a).
- **Open probes:**
  - Extending Chan et al. §V-B smoothness bounds to misspecified myopia ($\hat\gamma \neq \gamma'$), optimism ($\hat\omega \neq \omega$), and quantilizer parameter ($\hat q \neq q$, where support mismatch can cause infinite KL unless smoothed!).
  - Comparing BMA with **tempered / safe-Bayesian posteriors** ($\eta$-generalized Bayes) under misspecification where the true $\psi^* \notin \mathrm{supp}(\nu)$.

---

### Area 5 — Genuine Time-Inconsistency (Quasi-Hyperbolic $(\beta, \delta)$) & False Beliefs
- **Key literature:** Laibson (1997); O'Donoghue & Rabin (1999); Evans, Stuhlmüller, & Goodman (AAAI 2016, *Learning the Preferences of Ignorant, Inconsistent Agents*); Reddy, Dragan, & Levine (2018, *Where Do You Think You're Going?: Inferring Beliefs about Dynamics from Behavior*).
- **Core mathematics:**
  - **Quasi-Hyperbolic $(\beta, \delta)$ Planning:** Decoupling present valuation $Q_{\mathrm{now}}(V_{\mathrm{fut}}, s, a) = \mathbb{E}[r + \beta \delta V_{\mathrm{fut}}(s')]$ from continuation value $V_{\mathrm{fut}}$ cleanly separates three behavioral regimes:
    1. *Rational* ($\beta = 1$): never pays to restrict future action sets.
    2. *Naive* ($\beta < 1$, uses $V_{\mathrm{fut}} = V^*_\delta$): refuses to pay for commitment, then procrastinates/succumbs to temptation at the future decision node.
    3. *Sophisticated* ($\beta < 1$, backward induction / Markov-perfect equilibrium anticipating future $(\beta, \delta)$ selves): **strictly prefers paying for a commitment device** that removes tempting future actions.
  - **False-Belief Dynamics ($\hat P \neq P$):** Reusing `URMDP.withTrans`, an agent planning rationally under subjective transition model $\hat P$ while executing in true dynamics $P$ exhibits exact **belief–reward confounding** (avoiding an action because it is disliked vs. falsely believed dangerous), broken cleanly by an **informational probe** that tests beliefs without changing rewards.
- **Formalization target:** `Rati/Irrationality/TimeInconsistency.lean` (Cluster #3b).
- **Open probes:**
  - Inferring $(\theta, \beta, \delta)$ jointly from commitment-device choices (commitment directly reveals both sophistication and $\beta < 1$!).
  - Partial-observability / POMDP false beliefs where the human updates beliefs via Bayes' rule from private observations (connecting to `Rati/Learning/Channel.lean`).
  - General non-stationary operator sequences `(T₀, T₁, …)` and receding-horizon MPC inside `Bellman.lean`.

---

### Area 6 — Interactive / Adaptive Experimental Design & Cooperative IRL (CIRL)
- **Key literature:** Hadfield-Menell et al. (NeurIPS 2016, *Cooperative Inverse Reinforcement Learning*); Fisac et al. (2017, *Pragmatic-Pedagogic Value Alignment*); Milli & Dragan (2020); Lindley (1956, *Bayesian Optimal Experimental Design*).
- **Core mathematics (future probing target):**
  - **Adaptive Sequential Probing:** Generalizing static `Channel.piProd` to adaptive policy trees where probe $M_{t+1}$ is chosen as a function of observed history $(y_1, \dots, y_t)$ to maximize conditional expected information gain $I(\Theta; Y_{t+1} \mid Y_{1:t}) = \mathbb{E}[D_{\mathrm{KL}}(P(\Theta \mid Y_{1:t+1}) \| P(\Theta \mid Y_{1:t}))]$.
  - **Value of Adaptivity Separation:** Characterizing when adaptive multi-environment probing strictly reduces the number of probes needed to identify $(\theta, \psi)$ compared to any fixed non-adaptive probe set.
  - **Pedagogical / CIRL Demonstrators:** A demonstrator who solves a two-player assistance game (optimizing the *robot's* downstream expected return under posterior belief rather than selfish MDP return) can strictly exceed selfish-rational information revelation—connecting directly to why irrationality helps in Chan et al. (both break selfish-rational action degeneracy, by very different mechanisms!).

---

### Area 7 — Credal / Infra-Bayesian Reward Inference & `Rati` Cross-Pillar Bridges
- **Key literature:** Walley (*Statistical Reasoning with Imprecise Probabilities*); Kosoy / Diffractor (*Infra-Bayesianism*); `Rati/LogicalInduction/InfraStochastic.lean`; `Rati/Physics/RelativeIdentification.lean`.
- **Core mathematics (future probing target):**
  - **Credal / Infra-Bayesian Bellman Slot:** Instantiating `BellmanSpec.withChanceEval` with lower expectation $\underline{\mathbb{E}}_{\mathcal{K}}[u] = \inf_{\mu \in \mathcal{K}} \mathbb{E}_\mu[u]$ (or infra-expectation over `a-measures`), yielding a monotone, 1-Lipschitz, `ℚ`-exact risk-averse Bellman operator directly unifying `Rati/Irrationality` and `Rati/LogicalInduction`.
  - **Credal Reward Inference under Model Ambiguity:** Rather than committing to a sharp prior $\nu \in \Delta(\Psi)$ over human bias models, maintain a credal set $\mathcal{K} \subseteq \Delta(\Psi)$ of bias models, update via generalized Bayes' rule, and act via **maximin / credal quantilization** to bound worst-case downstream regret even when the true bias distribution is unknown.
  - **Probe Equivalence Bridge (`Rati/Physics`):** Relating `Channel.piProd` / Blackwell dominance to `Rati/Physics/Experiment.lean` and `RelativeIdentification.lean`.

---

## 3. Active Formalization Matrix

| Cluster | Module | Primary Results | Status |
|---|---|---|---|
| **#1** | `Rati/Learning/Minimax.lean` | `tvDist`, `pinsker_ineq`, `lecam_two_point(_rand)`, `lecam_iid_kl_lower(_rand)`, `lecam_sample_complexity`, `fano_ineq(_rand)`, `fano_iid_sample_complexity` | Verified |
| **#1** | `Rati/Irrationality/Identifiability.lean` | `fixedPointPolicy_pbrs`, `myopic_breaks_pbrs_invariance`, `MDP.policyVal`, `MDP.policyRegret_opt_le`, `MDP.policyRegret_opt_le_of_pbrs_scale_close` | Verified |
| **#2** | `Rati/Irrationality/MildOptimization.lean` | `klReg_variational_identity`, `withKLReg_isLipschitz`, `quantilizer_beats_klReg_under_extreme_goodhart`, `maximizer_selection_bias_nonneg`, `quantilizer_damps_regressional_goodhart`, `per_step_quantilize_hits_exponential_bound`, `trajQuantilize_not_timeDep_markov` | Verified |
| **#3a** | `Rati/Learning/RobustInference.lean` | `armstrong_mindermann_universal_realization`, `nfl_mutualInfo_eq_zero`, `bma_never_worse_than_prior`, `bma_pointwise_logLoss_le`, `bma_iid_pointwise_logLoss_le`, `expectedLogLoss_sub_condEntropy_eq_channelKL_sub_marginalKL`, `expectedLogLoss_softmax_perturb_le` | Verified |
| **#3b** | `Rati/Irrationality/TimeInconsistency.lean` | `qh_eq_rational_at_one`, `commitment_device_separation`, `false_belief_confounding_and_info_probe` | Verified |
| **#4** | `Rati/Learning/ActiveProbing.lean` | `adaptiveChannel`, `adaptive_mutualInfo_eq`, `adaptive_strictly_beats_all_static_pairs`, `dualChannel_marginalizePsi_eq_prod`, `dual_channel_breaks_double_bias` | Verified |
| **North Star** | `Rati/Irrationality/BestOfN.lean` | `bestOfNDist_le_mul`, `klDiv_bestOfNDist_le_log`, `bestOfN_beats_klReg_under_extreme_goodhart`, `bestOfNDist_goodSet_eq`, `quantilizePolicy_goodSet_eq_one`, `trajQuantilize_realizable_by_autoregressive` | Verified |
| **North Star** | `Rati/Irrationality/SafeDampening.lean` | `maximin_safelyImproves`, `paternalistic_debiasing_can_harm`, `no_strict_safe_override_myopicTrap`, `epistemic_debiasing_always_safe`, `optIn_commitment_safely_improves`, `optIn_commitment_dominates_coercion` | Verified |
| **North Star** | `Rati/Irrationality/ClosedLoop.lean` | `bayesVal_eq_meanMDP_policyVal`, `closedLoopRegret_le_sqrt_excess_logLoss`, `bma_closedLoopRegret_le`, `bma_iid_closedLoopRegret_le`, `softmax_perturb_closedLoopRegret_le`, `infer_then_quantilize_beats_infer_then_maximize` | Verified |
| **#5** | `Rati/Learning/CredalInference.lean` (planned) | Credal/infra-Bayesian `chanceEval`, generalized Bayes over bias sets $\mathcal{K}$, bridge to `Rati/LogicalInduction` | Documented |
