# Human Irrationality, Factored Bellman Algebras, and General Reward Learning

> **Purpose**: This document lays out the formal architecture and research programme for studying **irrationality as composable Bellman modifications**, **general statistical learning / reward inference under well-specified and misspecified models**, **joint parameter extraction & identifiability**, and **extensions such as quantilization and credal/infra-Bayesian inference** inside `Rati`.
>
> See the [41-module index](IRRATIONALITY_MASTER_INDEX.md) for results, assumptions and proposed extensions.
>
> **Primary reference**: Lawrence Chan, Andrew Critch, Anca Dragan (2021), *Human irrationality: both bad and good for reward inference* ([human_irrationality_2111.06956.pdf](papers/human_irrationality_2111.06956.pdf), arXiv:2111.06956).
>
> **Companion literature & probing roadmap**: [IRRATIONALITY_PROBING_DIRECTIONS.md](IRRATIONALITY_PROBING_DIRECTIONS.md) — covers partial identifiability (PBRS/STARC), minimax lower bounds (Pinsker/Le Cam/Fano), unified mild optimization (Gibbs duality, Goodhart taxonomy, trajectory quantilization), universal no-free-lunch & BMA, quasi-hyperbolic $(\beta, \delta)$ time-inconsistency & false beliefs, active probing/CIRL, and credal/infra-Bayesian bridges.
>
> **North Star synthesis**: [NORTH_STAR_ALIGNMENT.md](NORTH_STAR_ALIGNMENT.md) — unifying non-paternalistic irrationality dampening, Best-of-$N$/quantilization, closed-loop regret bounds, adaptive clarification, and the role of pretrained LLM priors.
>
> **Embedded influence & compartmentalization**: [EMBEDDED_INFLUENCE_AND_COMPARTMENTALIZATION.md](EMBEDDED_INFLUENCE_AND_COMPARTMENTALIZATION.md) — Kosoy pre-interaction imprinting ($\theta_0$), irrational VoI failure & Bayesian persuasion, `Truth Core ∘ Minimal-Fix Interface`, non-realizable BMA/infra-Bayesian bridge, and corrigibility under irrationality.
>
> **Frontiers of alignment structure**: [FRONTIERS_OF_ALIGNMENT_STRUCTURE.md](FRONTIERS_OF_ALIGNMENT_STRUCTURE.md) — noticing irrationality (WARP/akrasia/resource-rationality), normative uncertainty & reversibility, Bellman envelopes & Safe Bootstrap Window, ontology cracks & RLHF spirals, and aleatoric-vs-epistemic calibration bridges.
>
> [Soft edges, reflection and bargaining](SOFT_EDGES_HIERARCHY_AND_BARGAINING.md) covers costly offers, noisy estimates, independent evidence, advice and the choice of ROSE anchor.
>
> **Related pillars in `Rati`**:
> - `Rati/Math/FinExtrema.lean` — `ℝ`-free finite extrema & Lipschitz difference bounds.
> - `Rati/LogicalInduction/` (`InfraStochastic.lean`, `BanditDefensiveLI.lean`) — Knightian / infra-Bayesian Bellman operators over `ℚ`.
> - `Rati/Physics/` (`Experiment.lean`, `RelativeIdentification.lean`, `CalibrationRisk.lean`) — identification, probes, calibration, and intervention protocols.
> - **New Pillars**:
>   - `Rati/Learning/` — planner-agnostic statistical channels, Bayesian inference, entropy/mutual information, exact misspecification decomposition, identifiability/parameter extraction, and Blackwell dominance.
>   - `Rati/Irrationality/` — finite (UR)MDPs, 6-slot factored Bellman algebra, composable irrationality modifiers, contraction/monotonicity classification, `ℝ`-free quantilization, and formalizations/extensions of Chan–Critch–Dragan.

---

## 1. Core Thesis & Architectural Principle

Chan, Critch, and Dragan (2021) operationalize cognitive biases as systematic perturbations of the Bellman optimality update:
$$V_{i+1}(s) = \max_{a \in A} \sum_{s' \in S} P_{s,a}(s') \Big( r_\theta(s, a, s') + \gamma V_i(s') \Big)$$
and establish two striking phenomena:

1. **Good for inference (well-specified):** When the learner correctly models the human's irrationality, an irrational human can communicate strictly (and arbitrarily) *more* information about their reward parameter $\theta$ than a perfectly rational human ($I(\Theta; d_{\mathrm{irr}}(\Theta)) > I(\Theta; d_{\mathrm{rat}}(\Theta))$).
2. **Bad for inference (misspecified):** Incorrectly modeling a systematically irrational human as (Boltzmann-)rational can cause inference performance to collapse—performing strictly *worse than ignoring the data and sticking to the prior*.

### Why *not* a monolithic single equation with zeroed parameters?

A naive formalization tries to merge all biases into one parameterized Bellman formula where rational behavior corresponds to zeroing out parameters. That design breaks down both mathematically and in Lean:

1. **The rational baseline is not a parameter value of several biases.**
   - *Prospect bias* $f_c(r) = \mathrm{sign}(r) \cdot c_\pm \log(1 + |r|)$ never recovers $f(r) = r$ for any $c$.
   - *Extremal bias* $\max(r, (1-\alpha)r + \alpha v)$ never recovers $r + \gamma v$ for any $\alpha \in [0, 1]$.
   - *Hyperbolic discounting* $(r + v)/(1 + kv)$ at $k = 0$ yields $\gamma = 1$ (not $\gamma^* < 1$), has a pole at $1 + kv = 0$, and loses monotonicity in $v$ whenever $kr > 1$.
   - *Boltzmann* requires $\beta \to \infty$ to recover $\max$, and *Illusion of Control* $P^n$ requires support-restricted normalization as $n \to 0$.
2. **Composition order matters.** Applying Illusion of Control then Optimism $(P^n)^\omega$ differs from Optimism then Illusion of Control $(P^\omega)^n$. A monolithic equation silently hardcodes one order.
3. **It conceals the contraction/monotonicity boundary.** Existence and uniqueness of Bellman fixed points depend on clean algebraic properties (monotonicity, $L$-Lipschitz contractivity). In fact, Chan et al.'s biases split cleanly into provably contractive operators vs. provably non-monotone operators—a distinction a monolithic formula obscures.
4. **Poor extensibility.** Adding quantilization, satisficing, KL-regularized (LogSumExp) backups, entropic risk, naive vs. sophisticated planning, or credal/infra-Bayesian risk would force modifying the single core equation and re-proving all lemmas.

---

## 2. Pillar I: Factored Bellman Algebra (`Rati/Irrationality/`)

### 2.1 The 6-Slot Factorization

Every Bellman planner factors cleanly into **four inner backup slots** plus **two outer planning/execution slots**:

```text
r_θ(s, a, s')  ──[1. rewardMap : R → R]───────────────▶  r̃
V_i(s')        ──[2. combine : R → R → R]─────────────▶  u(s')
P_{s,a}        ──[3. chanceEval : ProbDist S R → (S → R) → R] ──▶  Q(s, a)
Q(s, ·)        ──[4. backupAgg : (A → R) → R]─────────▶  V_{i+1}(s)

T              ──[5. solver / horizon]────────────────▶  V*, Q*
Q*(s, ·)       ──[6. policyHead : (A → R) → ProbDist A R] ──▶  π(s)
```

Formally, `BellmanSpec S A R` bundles `(rewardMap, combine, chanceEval, backupAgg, policyHead)`, defining:
- $Q_V(s, a) = \mathrm{chanceEval}\big(P_{s,a},\ s' \mapsto \mathrm{combine}(\mathrm{rewardMap}(r(s, a, s')),\ V(s'))\big)$
- $(T V)(s) = \mathrm{backupAgg}(a \mapsto Q_V(s, a))$
- Finite-horizon value iteration $V_h = T^h V_0$ and extracted policy $\pi_h(s) = \mathrm{policyHead}(a \mapsto Q_{V_h}(s, a))$ (or from fixed point $T V^* = V^*$ when contractive).

### 2.2 Irrationalities as Composable Endomorphisms (`BellmanSpec → BellmanSpec`)

Every bias is a transformer `BellmanMod S A R := BellmanSpec S A R → BellmanSpec S A R` that composes via ordinary function composition `∘`:

| Bias / Extension | Slot(s) modified | Formula / Semantics | Scalar field |
|---|---|---|---|
| **Rational** (`rationalSpec`) | baseline | `id`, `r + γ v`, $\mathbb{E}_P[u]$, $\max_a$, uniform on $\arg\max$ | any ordered field `R` (`ℚ`, `ℝ`) |
| **Prospect / Reward Shaping** (`withReward f`, `withProspect c`) | `rewardMap` | composes `f ∘ spec.rewardMap` | `R` (`ℝ` for $\log(1+|r|)$) |
| **Myopic Discount** (`withMyopicDiscount γ'`, `withDiscountScale ρ`) | `combine` | $r + \gamma' v$, or composably $\Phi(r, \rho v)$ | `R` |
| **Extremal Bias** (`withExtremal α`) | `combine` | $\max(r, (1-\alpha)r + \alpha v)$ | `R` |
| **Hyperbolic Discounting** (`withHyperbolic k`) | `combine` | $(r + v)/(1 + kv)$ | `R` |
| **Illusion of Control** (`withIllusion n`) | `chanceEval` via `withBeliefWarp` | $P^{(n)}(s') \propto P(s')^n$ on $\mathrm{supp}(P)$ | `R` (`ℕ` power) / `ℝ` (real $n$) |
| **Optimism / Pessimism** (`withOptimism ω`) | `chanceEval` via `withBeliefWarp` | $P^{\omega}(s') \propto P(s') e^{\omega u(s')}$ | `ℝ` |
| **Entropic Risk** (`withEntropicRisk ω`) | `chanceEval` | $\frac{1}{\omega} \log \mathbb{E}_P[e^{\omega u}]$ | `ℝ` |
| **Infra / Credal Risk** (`withChanceEval`) | `chanceEval` | $\inf_{\mu \in \mathcal{K}} \mathbb{E}_\mu[u]$ (or Hurwicz blend) | `R` |
| **Sophisticated Boltzmann** (`withBoltzmann β`) | `backupAgg` + `policyHead` via `withChoiceRule` | $\sigma_\beta(q)_a \propto e^{\beta q_a}$, $V = \mathbb{E}_{\sigma_\beta}[q] = \mathrm{Boltz}_\beta(q)$ | `ℝ` |
| **Naive / Trembling-Hand Boltzmann** (`withNaiveBoltzmann β`) | `policyHead` only via `withExecutionPolicy` | plans with $\max$, executes $\sigma_\beta(Q^*)$ | `ℝ` |
| **Soft / MaxEnt / LogSumExp** (`withSoftBackup β`) | `backupAgg` + `policyHead` | $\frac{1}{\beta}\log \sum_a e^{\beta q_a}$ (or KL-regularized wrt $q_0$) | `ℝ` |
| **Quantilization** (`withQuantilizer q₀ q`, naive & sophisticated) | `backupAgg` + `policyHead` | top-$q$ quantile wrt $q_0$; sophisticated backup = upper-tail $\mathrm{CVaR}_q^{q_0}$ | **any ordered field `R` (`ℚ`-exact!)** |
| **$\varepsilon$-Greedy / Satisficing** (`withEpsilonGreedy`) | `backupAgg` + `policyHead` | $(1-\varepsilon)\,\mathrm{argmax} + \varepsilon\,q_0$ | `R` |
| **Myopic Value Iteration** (`withHorizon h`) | `solver` | $V_h = T^h V_0$ (composes with *every* `BellmanSpec`, even non-contractive!) | `R` |

### 2.3 Sophisticated vs. Naive Choice-Rule Coupling

Decoupling `backupAgg` from `policyHead` while providing the canonical combinator
```lean
def withChoiceRule (σ : (A → R) → ProbDist A R) (spec : BellmanSpec S A R) : BellmanSpec S A R :=
  { spec with
    backupAgg := fun q => (σ q).expect q
    policyHead := σ }
```
immediately unifies:
- **Sophisticated planning** (anticipates its own future irrational choice rule inside the Bellman backup): recovers *both* Chan et al.'s `Boltz_β` and Bellman-consistent Quantilization (`CVaR_q`) from one line.
- **Naive / trembling-hand execution** (`withExecutionPolicy σ`): plans with the underlying `backupAgg` (e.g., $\max$) and applies $\sigma$ only at action selection.
- **Regularized / off-policy backups**: e.g. Soft-Q / LogSumExp where `backupAgg` includes an explicit entropy bonus not equal to $\mathbb{E}_{\sigma}[q]$.

### 2.4 Contractivity & Monotonicity Classification

Proving fixed-point existence modularly splits cleanly into per-slot properties:
- `CombineMono`, `ChanceMono`, `AggMono` $\implies$ `bellmanOp` is monotone (Tarski fixed points + monotone value iteration).
- `CombineLipschitz L`, `ChanceNonExpansive`, `AggNonExpansive` $\implies$ `bellmanOp` is $L$-Lipschitz in $\ell_\infty$ (`ℝ`-free!), and for $R = \mathbb{R}$ with $0 \le L < 1$, Mathlib's `ContractingWith` yields a unique Banach fixed point $V^*$ and geometric convergence $\|T^h V_0 - V^*\|_\infty \le \frac{L^h}{1-L}\|T V_0 - V_0\|_\infty$.

| Operator / Modification | Monotone? | Non-expansive / Contractive? | Notes |
|---|---|---|---|
| Rational (`max`, $\mathbb{E}_P$, $r + \gamma v$) | Yes | Contractive ($\gamma < 1$) | Baseline |
| Prospect (`withReward f`) | Yes (preserves) | Preserves $L$ | Equivalent to solving MDP with $f \circ r$ |
| Illusion of Control (`withIllusion n`) | Yes | Preserves $L$ | State-independent warp $P \mapsto P^{(n)}$ |
| Myopic Discount ($\gamma' \in [0, 1)$) | Yes | Contractive ($\gamma'$) | Tighter contraction |
| Extremal ($\alpha \in [0, 1)$) | Yes | Contractive ($\alpha$) | At $\alpha = 1$: monotone & non-expansive, NOT strict contraction |
| Soft / LogSumExp ($\beta > 0$) | Yes | Non-expansive (1-Lipschitz) | Monotone fix for `Boltz_β` (Asadi & Littman 2017) |
| Entropic Risk ($\omega \neq 0$) | Yes | Non-expansive (1-Lipschitz) | Monotone fix for Chan et al.'s `Optimism` |
| **Quantilizer** (`CVaR_q^{q_0}`) | **Yes** | **Non-expansive (1-Lipschitz)** | Dual to credal set $\{p \le \frac{1}{q} q_0\}$; **strictly contractive** whenever $L < 1$ |
| $\varepsilon$-Greedy | Yes | Non-expansive (1-Lipschitz) | $(1-\varepsilon)\max q + \varepsilon \mathbb{E}_{q_0}[q]$: convex combination of two monotone 1-Lipschitz functionals |
| Chan et al.'s `Boltz_β` ($\beta > 0$) | **NO** (counterexample proved!) | **NO** (fails non-expansiveness) | Raising a suboptimal $Q(a)$ pulls the weighted mean *down* |
| Chan et al.'s `Optimism` ($P^\omega$, $\omega > 0$) | **NO** (counterexample proved!) | **NO** | Same mechanism as `Boltz_β` over next states |
| Hyperbolic $(r+v)/(1+kv)$ | **NO** when $kr > 1$ (and pole at $1+kv = 0$) | Requires positivity & $kr \le 1$ | Well-behaved only on restricted domains or finite horizon $h$ |

> **Formalization payoff:** Notice how Lean immediately surfaces the structural chasm between Chan et al.'s value-reweighted expectations (`Boltz_β`, `Optimism` $P^\omega$, which are non-monotone) and their coherent / variational cousins (`LogSumExp`, `EntropicRisk`, `Quantilizer`/`CVaR`, which are monotone 1-Lipschitz contractions).

---

## 3. Pillar II: General Learning & Statistical Channels (`Rati/Learning/`)

Everything about reward inference, misspecification, parameter extraction, and comparison of planners belongs in a **Bellman-independent statistical channel layer**.

### 3.1 Channels, Garbling, and Observation Regimes

A **channel** (Blackwell experiment) is a Markov kernel $K : \Theta \to \Delta(Y)$ (`Channel Θ Y R`), polymorphic over ordered fields `R`:
- **Composition / Garbling:** $G \circ K$ (`Channel.comp`), defining **Blackwell dominance** ($K_1 \succeq_{\mathrm{B}} K_2 \iff \exists G,\ G \circ K_1 = K_2$).
- **Product / Multi-Environment / Repeated Channels:** $K_1 \otimes K_2 : \Theta \to \Delta(Y_1 \times Y_2)$ and $T$-fold i.i.d. repetitions.
- **Exact Bayes Update:** Given prior $\mu \in \Delta(\Theta)$ and channel $K$, joint distribution $P_K(\theta, y) = \mu(\theta) K(y|\theta)$, marginal $P_K(y)$, and exact posterior $P_K(\theta \mid y)$.

Crucially, connecting an URMDP planner $d : \Theta \to \Pi$ to `Rati/Learning/` exposes **two distinct observation regimes** that Chan et al. implicitly mix between theory and experiments:

1. **Policy-level channel (`policyChannel`)**: The learner observes the exact policy $\pi = d(\theta)$ (infinite-data limit $T \to \infty$ with full state visitation).
   - In the injective one-state example, observing the policy reveals the hypothesis. Mutual information equals prior entropy, which equals $\log|\Theta|$ for a uniform prior.
2. **Finite-horizon trajectory channel (`trajectoryChannel T init`)**: The learner observes a sampled rollout $\xi = ((s_0, a_0), \dots, (s_{T-1}, a_{T-1})) \in (S \times A)^T$ generated by `(init, P, d(θ))`.
   - By the Data Processing Inequality, $I(\Theta; \Xi_T) \le I(\Theta; d(\Theta))$.
   - A finite rollout may carry little evidence at either extreme of inverse temperature. Near zero the action probabilities flatten. At high inverse temperature hypotheses sharing a greedy action can become difficult to distinguish. An interior optimum depends on the example.

### 3.2 Exact Misspecification Decomposition

`ModelCovers` requires the assumed channel $\hat K$ to assign positive likelihood to each $(\theta,y)$ with positive true joint probability. The finite `expectedLogLoss` and `expectedPosteriorKL` APIs require this proof. Under that hypothesis the identity is
$$\mathrm{LogLoss}(\hat{K} \parallel K) \;:=\; \mathbb{E}_{(\theta, y) \sim P_K}\big[-\log P_{\hat{K}}(\theta \mid y)\big] \;=\; H(\Theta \mid Y_K) \;+\; \mathbb{E}_{y \sim P_K}\!\Big[D_{\mathrm{KL}}\!\big(P_K(\cdot \mid y) \,\|\, P_{\hat{K}}(\cdot \mid y)\big)\Big].$$

Immediate corollaries:
1. **Bayes Optimality:** $\mathrm{LogLoss}(\hat{K} \parallel K) \ge H(\Theta \mid Y_K) = H(\Theta) - I_K(\Theta; Y)$, with equality iff posteriors agree almost surely.
2. **Exact "Worse Than Sticking to the Prior" Criterion:**
   $$\mathrm{LogLoss}(\hat{K} \parallel K) > H(\Theta) \iff \mathbb{E}_{y \sim P_K}\!\Big[D_{\mathrm{KL}}\!\big(P_K(\cdot \mid y) \,\|\, P_{\hat{K}}(\cdot \mid y)\big)\Big] > I_K(\Theta; Y).$$
   `myopic_vs_boltz_worse_than_prior` gives a covered example above prior entropy. Neither this example nor an upper bound growing with horizon establishes divergence for every wrong model.

### 3.3 Parameter Extraction, Confounding, and Multi-Environment Probing

Suppose the demonstrator is indexed jointly by $(\theta, \psi) \in \Theta \times \Psi$, where $\theta$ is the reward parameter and $\psi$ is the **irrationality type/parameter** (e.g. $\beta, \gamma, h, \omega, q$):

- **Joint channel** $K : \Theta \times \Psi \to \Delta(Y)$ and **marginalized channel** (unknown $\psi$): $K_\Theta(\theta)(y) = \sum_\psi \nu(\psi) K(\theta, \psi)(y)$ (when $\Theta \perp \Psi$).
- **Confounding / Explaining-Away Gap:** Under $\Theta \perp \Psi$, the chain rule gives
  $$I(\Theta; Y \mid \Psi) - I(\Theta; Y) = I(\Theta; \Psi \mid Y) \ge 0.$$
  Not knowing $\psi$ costs *at most* $H(\Psi)$ bits of information about $\theta$, and costs *exactly* the conditional mutual information $I(\Theta; \Psi \mid Y)$ induced by explaining away.
- **No-Free-Lunch / Non-Identifiability Classes** (Armstrong–Mindermann):
  - *Scale confounding*: $(\theta, \beta) \mapsto (\lambda \theta, \beta / \lambda)$ leaves $d_{\mathrm{Boltz}}$ invariant whenever $r_{\lambda \theta} = \lambda r_\theta$. Knowing $\beta$ unlocks $\|\theta\|$ (Chan et al. Fig. 10 & Prop. 2); unknown $\beta$ collapses scale identifiability.
  - *Reward-shaping confounding*: Prospect bias $f_c \circ r_\theta$ is indistinguishable from unconstrained reward spaces without structural constraints (e.g. linear features or bounded ranges).
- **Breaking Confounding via Multi-Environment / Transfer Probing** (generalizing Chan et al. Prop. 5):
  Observing the same demonstrator $(\theta, \psi)$ across a family of environments $\{M_i\}$ (varying transition probabilities, horizon, or available actions) forms a product channel $K^{\otimes m}(\theta, \psi) = \bigotimes_i K_{M_i}(\theta, \psi)$, enabling extraction of *both* $\psi$ (e.g. separating myopia from reward via horizon/dynamics perturbations) and $\theta$.

---

### 3.4 Noisy coordinate samples

[Coordinate](../Rati/Learning/Coordinate.lean) considers a uniform vector of unknown binary choices. Each independent observation supplies a random index and the output of a channel applied to that bit. One [product bound](LEARNING_COORDINATES.md) controls the probability of getting every choice right, expected weighted errors and the chance of almost exact recovery. It allows randomized decisions, nonuniform sampling and zero-probability channel outputs. [Learning two noisy parity partitions](PARITY_SAMPLING.md) gives an application with matching lower and upper bounds in order.

## 4. Deep Dive: Quantilization (`Rati/Irrationality/Quantilization.lean`)

Taylor's **quantilizer** with base distribution $q_0 \in \Delta(A)$ and quantile $q \in (0, 1]$ selects uniformly (weighted by $q_0$) from the top-$q$ quantile of actions ordered by $Q(s, a)$.

### 4.1 Exact Threshold Formulation (Completely `ℝ`-Free!)

For any $Q : A \to R$ over an ordered field `R`, base distribution $q_0 \in \Delta(A)$ (with $q_0(a) > 0$ or handled on $\mathrm{supp}(q_0)$), and $q \in (0, 1]$:
- Define the upper-tail mass $U(t) = \sum_{a : Q(a) \ge t} q_0(a)$ and strict-tail mass $S(t) = \sum_{a : Q(a) > t} q_0(a)$.
- Because $A$ is finite, the quantile threshold $v^* = \max \{ Q(a) \mid a \in \mathrm{supp}(q_0),\ U(Q(a)) \ge q \}$ always exists and satisfies $S(v^*) < q \le U(v^*)$.
- Define the exact quantilized distribution $\sigma_{q_0, q}(Q)$:
  $$\sigma_{q_0, q}(Q)(a) = \begin{cases} \dfrac{q_0(a)}{q} & \text{if } Q(a) > v^*, \\[8pt] \dfrac{q - S(v^*)}{q \cdot (U(v^*) - S(v^*))} \cdot q_0(a) & \text{if } Q(a) = v^*, \\[8pt] 0 & \text{if } Q(a) < v^*. \end{cases}$$

### 4.2 Why This Characterization Is So Strong

1. **Zero sorting, zero arbitrary tie-breaking, exact over `ℚ`.**
2. **Exact Density-Ratio Bound (Taylor's safety bound):**
   $$0 \le \sigma_{q_0, q}(Q)(a) \le \frac{1}{q}\, q_0(a) \quad \forall a \in A.$$
3. **Variational Upper-CVaR Duality:**
   $$\mathbb{E}_{a \sim \sigma_{q_0, q}(Q)}[Q(a)] = \max \left\{ \mathbb{E}_p[Q] \;\middle|\; p \in \Delta(A),\ \forall a,\ p(a) \le \frac{1}{q} q_0(a) \right\}.$$
4. **Immediate Algebraic Consequences:**
   - Monotone in $Q$, 1-Lipschitz in $\ell_\infty$, shift-equivariant, positively homogeneous.
   - **Sophisticated Bellman Quantilization** (`withQuantilizer q₀ q`) is **automatically a strict $\gamma$-contraction**—unlike `Boltz_β`!
   - **Scale-invariant yet order-revealing for reward inference:** Because $\sigma_{q_0, q}(\lambda Q + c) = \sigma_{q_0, q}(Q)$ for $\lambda > 0$, quantilization does *not* rely on brittle scale leakage (like Boltzmann's $\beta \|\theta\|$), yet still strictly beats rationality on reward inference by revealing the **top-$k$ rank set** (up to $\log \binom{|A|}{k}$ bits per state instead of $\log |A|$).
   - **Downstream Goodhart / Misspecification Safety:** Under a misspecified inferred reward $\hat{r}$, quantilizing over $\hat{r}$ bounds both $D_{\mathrm{KL}}(\sigma \| q_0) \le \log(1/q)$ and worst-case Goodhart drop relative to $q_0$.

---

## 5. Module Map & Research Roadmap

### Directory Layout (Implemented & Verified)

```text
Rati/
├── Learning.lean                    # Umbrella import for Pillar II
├── Learning/
│   ├── Channel.lean                 # ℝ-free ProbDist, Channel, garbling, Blackwell dominance,
│   │                                # product channels, exact Bayes posterior, identifiability
│   ├── Information.lean             # ℝ entropy, KL, Gibbs inequality, condEntropy, mutualInfo,
│   │                                # Data Processing Inequality, exact misspecification
│   │                                # decomposition, worse-than-prior iff, confounding bound
│   ├── FiniteSample.lean            # ProbDist.iid / Channel.iid, monotonicity in T, product
│   │                                # subadditivity, KL additivity, pairwise KL bound,
│   │                                # Bhattacharyya finite-T exponential lower bound, general
│   │                                # U-curve interior-optimum theorem & boltz_iid_u_curve
│   ├── Extraction.lean              # Multi-environment Channel.piProd, joint (Θ, Ψ) chain rules,
│   │                                # exact confounding identity I(Θ; Y|Ψ) - I(Θ; Y) = I(Θ; Ψ|Y),
│   │                                # H(Ψ) upper bound, and zero-confounding extraction theorem
│   ├── Minimax.lean                 # ℝ-free tvDist & DPI, Pinsker's inequality, deterministic &
│   │                                # randomized Le Cam two-point + finite-T KL sample complexity,
│   │                                # deterministic & randomized Fano's inequality + finite-T bound
│   ├── RobustInference.lean         # Armstrong-Mindermann universal NFL, exact channel-KL
│   │                                # misspecification identity, mixture-average BMA bound &
│   │                                # fixed-ψ* log(1/ν(ψ*)) bound (T-independent), softmax β-smoothness
│   ├── ActiveProbing.lean           # ℝ-free adaptiveChannel & sequential Bayes, Lindley BOED chain
│   │                                # rule, value-of-adaptivity separation ((3/2) log 2 < 2 log 2),
│   │                                # and dual behavior+language channel synergy
│   └── NonRealizable.lean           # Out-of-support (ψ* ∉ supp(ν)) BMA & oracle-projection bounds,
│                                    # finite-T non-realizable rate, and expected posterior TV bounds
├── Irrationality.lean               # Umbrella import for Pillar I
├── Irrationality/
│   ├── MDP.lean                     # ℝ-free MDP, URMDP, Policy, finite-T rollout trajectoryChannel
│   ├── Bellman.lean                 # 6-slot BellmanSpec, composable modifiers, monotone &
│   │                                # Lipschitz/contraction theory, ℝ Banach fixed point
│   ├── Biases.lean                  # Boltzmann, LogSumExp, Illusion, Optimism, EntropicRisk,
│   │                                # Prospect + proven non-monotonicity / non-commutativity witnesses
│   ├── Quantilization.lean          # ℝ-free exact quantilizer, density-ratio bound, CVaR duality,
│   │                                # monotonicity, 1-Lipschitz, contraction, affine invariance
│   ├── Theorems.lean                # Chan-Critch-Dragan Propositions 1-5, worse-than-prior
│   │                                # witness, and scale-invariant quantilizer separation
│   ├── QuantilizerBounds.lean       # ℝ-free Goodhart/event/lower-CVaR/proxy-regret bounds,
│   │                                # wireheading separation, KL cap log(1/q), T-step compounding
│   │                                # (1/q)^T & T log(1/q), naive vs. sophisticated separation
│   ├── Confounding.lean             # Boltzmann scale–β confounding, Prospect–reward confounding,
│   │                                # and 2-probe XNOR synergy extracting both reward θ & myopia
│   ├── Identifiability.lean         # ℝ-free PBRS & shift-equivariance, universal PBRS invariance,
│   │                                # myopic PBRS-breaking, exact policyVal, 2ε/(1-γ) & STARC/PBRS-
│   │                                # quotiented downstream policy regret bounds
│   ├── MildOptimization.lean        # Gibbs/KL-reg variational duality & Bellman contraction,
│   │                                # quantilizer vs. KL-reg extreme Goodhart separation, ℝ-free
│   │                                # Regressional Goodhart & damping, tight (1/q)^T & T log(1/q)
│   │                                # witnesses, trajectory quantilization & dynamic inconsistency
│   ├── TimeInconsistency.lean       # ℝ-free quasi-hyperbolic (β, δ) naive vs. sophisticated planning,
│   │                                # commitment-device welfare separation (6 < 9 < 10), false-belief
│   │                                # dynamics confounding & informational probe extraction
│   ├── BestOfN.lean                 # Event and KL caps, strict ranking and false positives,
│   │                                # two-step single-state autoregressive policies,
│   │                                # one-step counterexample with an uncontrolled initial state
│   ├── SafeDampening.lean           # ConsistentTheta, full support, weak and strict improvement,
│   │                                # paternalism overreach & impossibility of coercive safe override,
│   │                                # optimal replanning and conditional opt-in safety
│   ├── ClosedLoop.lean              # Grand synthesis: bayesVal = meanMDP.policyVal, TV/Pinsker Bayes
│   │                                # regret, T-independent BMA & smooth softmax closed-loop regret,
│   │                                # 4-term decomposition, and infer-then-quantilize separation
│   ├── Influence.lean               # Kosoy θ₀-imprinting vs. tampering & incidental drift ratcheting,
│   │                                # influence-capped Bayes regret, irrational VoI failure, and
│   │                                # Kamenica-Gentzkow Bayesian persuasion separation
│   ├── Compartmentalization.lean    # TruthCore ∘ Interface, DPI no-fabrication, Interface Redundancy
│   │                                # (no VoI harm ⇒ Φ = id optimal), Tier 1 lossless illusion inverse,
│   │                                # Tier 2 welfare-optimal VoI shield & interface dissolution
│   ├── Corrigibility.lean           # 3-regime Off-Switch Game, unique Boltzmann phase transition
│   │                                # (∃! β_crit > 0), and strategic counter-manipulation game
│   ├── Noticing.lean                # θ-free WARP/money-pump/framing/dominance certificates, two-level
│   │                                # akrasia & Coherence-Surfacing dominance, resource-rational compute
│   ├── NormativeUncertainty.lean    # Intertheoretic scale-hacking fanaticism, scale-invariant range-norm/
│   │                                # minimax-regret/Nash aggregation, Value of Philosophical Progress
│   ├── OntologyAndDrift.lean        # Fine-to-coarse ontology abstraction, adversarial ontology-crack
│   │                                # quantilizer protection, iterated RLHF spirals vs. Kosoy anchoring
│   ├── EnvelopesAndBootstrap.lean   # Monotone contractive Bellman envelopes for Boltz/Optimism, and
│   │                                # sample budgets plus a separate off-switch condition
│   ├── SoftEdges.lean               # Costly offers, bounded-error search, timing,
│   │                                # drift, conditional regret and disclosure games
│   ├── PreferenceStructure.lean     # Resource scaling, control incentives and a finite penalty
│   │                                # for exceeding quantilizer probability caps
│   ├── GeometricChoice.lean         # Proportional shares at full power, floors that prevent
│   │                                # rewards for harm, and the failures without them
│   ├── Pull.lean                    # The exact condition for a guaranteed share, tests that
│   │                                # identify it, and judging values by their own holdings
│   ├── Distaste.lean                # Tolerable and intolerable distaste, goodwill without spite
│   ├── InternalMarket.lean          # Weights as money, growing resources, paid trade
│   ├── Ownership.lean               # What we can settle, respectful moves, private values
│   ├── PastValues.lean              # Past values as facts, honest evidence, steering
│   ├── EndorsedChange.lean          # Rules for changing values, self-correction, drift, search
│   ├── AimedSearch.lean             # All-stakes safeguards, blind and clean arguments
│   ├── Reasons.lean                 # What counts as a reason, safe mistakes, joining views
│   ├── Conversation.lean            # Per-turn credit by forecast, probing, harm
│   ├── TwoLayers.lean               # Bounded pull with leaky forecasts, safe stakes, what we keep
│   ├── WrongValues.lean             # Wrong weights and measures, credence, a reserve for us
│   ├── Objections.lean              # Unlikely objections, their price, defaults and vetoes
│   ├── ReflectiveHierarchy.lean     # Contraction, strict limiting gaps, cycles and
│   │                                # information required for cleaner endorsements
│   ├── AsymmetricAgency.lean        # Recipient welfare and faithfulness, restricted action
│   │                                # sets, biased Condorcet cycles and ROSE
│   └── RestoringDrift.lean          # Natural-world grounding α × Kosoy anchoring, dead-zone hysteresis
│                                    # drift cap, Boundary-of-the-Self M_nat attribution, covert-key stego wall
└── Bridge/
    ├── IrrationalityInfra.lean      # ℚ-exact BellmanSpec ↔ Kosoy InfraDist bridge, Knightian +
    │                                # quantilizer contraction, ε-contamination risk, dynamic consistency
    ├── EpistemicCalibration.lean    # ℚ-exact Walley [bid, ask] aleatoric-vs-epistemic separation,
    │                                # Performative Multicalibrated Truth Core bridge, faithfulness audit
    ├── WorldUtility.lean            # Observation records, hidden effects and partial utility
    ├── ValueExtension.lean          # Responding to later judgments under partial comparisons
    ├── CorrectionBasin.lean         # Review incentives and bounds across repeated revisions
    ├── Reflection.lean              # How judgments respond to reasons and later challenges
    ├── HumanCare.lean               # Human welfare, authority and commitment after disclosure
    └── NormativeBargaining.lean     # ℝ-free NormativeUncertainty ↔ ROSE Bargaining bridge + 3-way
                                     # reference-anchor separation (rangeNorm vs. Nash vs. ROSE)
```

### Next Research Directions

See [NORTH_STAR_ALIGNMENT.md](NORTH_STAR_ALIGNMENT.md), [EMBEDDED_INFLUENCE_AND_COMPARTMENTALIZATION.md](EMBEDDED_INFLUENCE_AND_COMPARTMENTALIZATION.md), [FRONTIERS_OF_ALIGNMENT_STRUCTURE.md](FRONTIERS_OF_ALIGNMENT_STRUCTURE.md), [SOFT_EDGES_HIERARCHY_AND_BARGAINING.md](SOFT_EDGES_HIERARCHY_AND_BARGAINING.md), and [IRRATIONALITY_PROBING_DIRECTIONS.md](IRRATIONALITY_PROBING_DIRECTIONS.md) for the complete synthesis and remaining frontiers (multi-round adaptive CIRL trees, longitudinal empirical LLM prototypes, and optional executable `ℚ` examples).
