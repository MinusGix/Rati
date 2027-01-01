# Singular Learning Theory in `Rati`

`Rati` vendors a complete, comparator-verified Lean 4.36 formalization of Watanabe [Wat09] in [vendor/slt/](../vendor/slt/README.md) (with [vendor/hironaka/](../vendor/hironaka/README.md) for analytic resolution of singularities) and builds cross-pillar bridges in `RatiSLT/` and `RatiSLTExamples/`.

> **Historical note:** Earlier 1D binary logistic-coin (`DiscountProbe`) finite-sample decision-theory sprawl and 156 narrow `SLT_*.md` micro-notes were pruned so `RatiSLT/` stays focused on genuine Singular Learning Theory and its bridges to agency and logical induction. Every historical file remains preserved at git tag `archive/pre-prune-2026-12-29`.

For a local model with empirical reference loss $\widehat L_{i,n}$, learning coefficient $\lambda_i$ and multiplicity $m_i$, compare

$$
F_{i,n}(\beta) = n\beta\widehat L_{i,n} + \lambda_i\log n - (m_i-1)\log\log n + R_{i,n}(\beta).
$$

At fixed positive inverse temperature the remainder is tight. The posterior assigns weight proportional to $e^{-F_{i,n}}$ times any external prior multiplier. Lower loss wins first. With equal expected losses, differences between reference predictions can dominate both logarithmic terms. The results below specify when the exponents decide the competition and what remains random.

| Question | Where to start |
| --- | --- |
| Which local hypotheses discharge the full empirical theorem? | [Foundation](#1-vendored-watanabe-wat09-foundation-vendorsltslt), [local evidence](#4-local-evidence-and-posterior-selection), [normal crossings](#7-unconditional-singular-witnesses) |
| Which phase wins, and when? | [Incompatible references](#5-when-equal-expected-losses-lead-to-random-selection), [exact thresholds](#6-exact-thresholds-sample-sizes-and-inverse-temperatures), [full limiting law](#24-what-decides-a-complete-tie-at-positive-temperature), [first and permanent crossings](#67-first-and-permanent-sample-size-crossings) |
| Does concentration last along one data stream? | [Joint excursions](#70-which-reference-deviations-recur-on-one-path), [robustness at ties](#71-which-tied-mixtures-are-attainable), [reversals at equality](#72-can-concentration-in-probability-coexist-with-recurrent-reversals), [group cutoff](#79-the-exact-group-cutoff-including-every-tie), [matched comparisons](#80-matching-every-comparison-with-the-outsider-still-leaves-the-endpoint-open) |
| What can different readers or decision makers learn? | [Shared observables](#8-slt-and-the-emergence-of-a-shared-observable), [posterior risk](#9-which-basins-determine-posterior-risk), [value and bias](#10-which-aspects-of-a-value-are-learned), [recovery times](#68-first-and-permanent-recovery-by-several-readers) |
| When are posterior discounts exploitable? | [Market test](#13-from-empirical-posterior-risk-to-a-market-test), [sublevel ideals](#16-which-observables-admit-a-finite-budget), [dated disclosure](#17-trading-across-disclosure-dates) |
| How can the parameters and fluctuations be measured? | [WBIC and estimation](#14-learning-the-phase-diagram-from-tempered-data), [Gaussian correction](#25-which-singularities-have-a-gaussian-wbic-correction), [quadratic correction](#36-what-remains-at-order-one-in-wbic), [almost-sure bounds](#69-what-one-infinite-data-stream-guarantees) |
| What changes with temperature? | [Recurrent phases](#15-which-phases-return-on-a-single-stream), [critical cooling](#19-what-happens-at-the-square-root-scale), [fixed priors](#30-the-whole-temperature-diagram-for-fixed-models-and-priors), [repeated switches](#34-which-crossings-can-the-same-local-singularities-produce) |
| How many reports reveal a switch? | [Hidden samples](#40-detecting-selection-when-the-winning-side-is-random), [rare symbols](#43-what-survives-when-a-new-symbol-first-appears), [high-order decisions](#50-how-far-does-a-posterior-decision-move-under-annealing), [ordered alternatives](#52-which-alternatives-become-distinguishable-first), [recovery through reversals](#81-how-many-reports-preserve-a-label-through-reversals) |
| Which logarithmic scales can support switches? | [Leading-pole polynomial](#53-beyond-the-leading-logarithm), [bound on scales](#61-a-finite-bound-on-transition-scales), [sharp constructions](#63-every-finite-list-of-positive-rational-scales-is-possible), [probabilities](#64-how-likely-are-the-switches), [counts](#66-can-two-nearby-ties-survive) |
| What happens with infinitely many rivals or sequential prediction? | [Countable mixtures](#82-countably-many-rivals-on-a-single-stream), [Bayes error](#85-cumulative-wat09-bayes-error-on-a-single-stream), [switching gains](#87-how-much-does-switching-basins-save-in-prediction) |
| How often does the posterior change its mind? | [Revision cost](#88-from-posterior-motion-to-the-crossings-of-empirical-leaders), [budget passage](#91-how-long-until-a-posterior-spends-its-revision-budget), [duration tails](#96-how-heavy-are-the-duration-tails) |
| What survives inside each basin? | [Analytic costs](#97-a-common-resolution-for-analytic-costs-and-the-jumping-loci-of-observables), [local support](#99-from-local-types-to-the-support-of-the-empirical-posterior), [random parameter laws](#105-where-does-the-empirical-posterior-go-inside-a-singular-basin) |
| Can observations identify the limiting posterior? | [Coexistence](#104-the-groups-of-labels-that-can-coexist), [cooling](#107-what-if-the-cooling-schedule-never-settles-into-a-single-regime), [calibration](#108-can-a-single-posterior-draw-identify-the-law-of-the-weights), [entropy](#109-what-if-the-noise-scale-is-unknown) |

See also the [literature and open questions](#mathematical-context-and-open-questions) and [build commands](#build-and-audit).

## What is proved

### 1. Vendored Watanabe [Wat09] foundation (`vendor/slt/SLT/`)
All 43 theorems in [comparator.json](../vendor/slt/comparator.json), verified with zero `sorry` and standard axioms only:
- **Resolution of singularities** (`SLT.Resolution`): global Atiyah/Hironaka resolution (`exists_sltResolution`), finite chart families, and identification of $(\lambda, m)$.
- **Empirical processes & standard form** (`SLT.StandardForm`, `SLT.EmpiricalProcess`): tightness and weak convergence in $C(W, \mathbb{R})$ to a centered Gaussian process.
- **Singular integrals & zeta function** (`SLT.SingularIntegrals`, `SLT.SingularIntegrals.Zeta`, `SLT.Analysis.Mellin`): meromorphic continuation of $\zeta(z)$ with largest pole $-\lambda$ of order $m$ and all four Theorem 7.1 characterizations.
- **Watanabe Free Energy** (`SLT.FreeEnergy`): `free_energy_formula` and `free_energy_formula_expectation` ($F_n = n \beta L_n(w_0) + \lambda \log n - (m - 1)\log\log n + R_n$).
- **Bayes & Gibbs Equations of State** (`SLT.BayesGibbs`): `equations_of_state`, `bayes_gibbs_convergence`, `gibbs_errors_learning_coefficient`, `bayes_gibbs_learning_coefficients`.
- **Volume-scaling calculus** (`SLT.VolumeScaling.*`, 53 modules): `HasLLCExponentsOn`, `Laplace.Asymptotic`, `Comparison`, `DiffeoInvariance`, `BlowUpSubstitution`, `SosIdeal`, `EntryIdeal`, `LFoldProduct`, `SpectatorFactor`.

### 2. Core `RatiSLT/` bridges to `vendor/slt/`
- [Finite.lean](../RatiSLT/Finite.lean): excess loss equals $D_{\mathrm{KL}}(q \Vert p_w) - D_{\mathrm{KL}}(q \Vert p_{w_0})$ under support coverage (including misspecified models).
- [Batching.lean](../RatiSLT/Batching.lean): fixed positive i.i.d. batch sizes scale excess loss by $T$ and preserve both sublevel-volume exponents $(\lambda, m)$.
- [Blackwell.lean](../RatiSLT/Blackwell.lean): Blackwell garbling can only lower the RLCT $\lambda$ or, at equality, increase the multiplicity $m$; sufficient statistics and Blackwell equivalence preserve $(\lambda, m)$.
- [Decision.lean](../RatiSLT/Decision.lean) & [Uniform.lean](../RatiSLT/Uniform.lean): cost-weighted Laplace ratio rates $\Theta(s^{\lambda - \lambda'}(\log s)^{m' - m})$ and uniform non-asymptotic bounds.
- [Analytic.lean](../RatiSLT/Analytic.lean): applies `SLT.free_energy_formula` twice so extensive terms cancel, yielding two-sided in-probability posterior cost rates `temperedCost_rate`. (Kept outside `RatiSLT.lean` so routine bridge builds stay independent of full Hironaka resolution.)
- [ProductCoin.lean](../RatiSLTExamples/ProductCoin.lean) & [ProbeRates.lean](../RatiSLTExamples/ProbeRates.lean): singular product coin $K(w) = (\prod_{i=0}^d w_i)^2$ with $(\lambda, m) = (1/2, d+1)$, and normal-crossing cost-rate separation. If the same product has to find a truth that $k$ features decide together, `chain_exponents` gives $(1/2, 1)$ for every $k$, while gradient descent waits for a time that grows exponentially with $k$ ([Descent](../Rati/Market/Descent.lean)).

### 3. SLT $\leftrightarrow$ Logical Induction & Concept Reuse (`RatiSLT/Induction*`)
See [LOGICAL_SLT.md](LOGICAL_SLT.md) for the full guide:
- [InductionEvidence.lean](../RatiSLT/InductionEvidence.lean), [InductionPosterior.lean](../RatiSLT/InductionPosterior.lean), [InductionOptimum.lean](../RatiSLT/InductionOptimum.lean): links Watanabe partition-function ratios $Z(0)/Z(n) = \Theta(n^\lambda (\log n)^{1-m})$ directly to optimal market capital and one-share logical-induction profit $\lambda\log n - (m-1)\log\log n + O(1)$.
- [InductionThreshold.lean](../RatiSLT/InductionThreshold.lean): exact phase boundary $r(\lambda_g - \lambda) < 1$ (or equality with $m_g - m \ge -1$) for unbounded settled gains.
- [InductionQuery.lean](../RatiSLT/InductionQuery.lean), [InductionConcept.lean](../RatiSLT/InductionConcept.lean), [InductionReuse.lean](../RatiSLT/InductionReuse.lean), [InductionRegion.lean](../RatiSLT/InductionRegion.lean): equates optimal acceptance-sampling query budgets with market capital and derives exact amortization criteria (`speedup_iff`, `rejection_iff`) for concept-restricted search.
- [InductionProduct.lean](../RatiSLTExamples/InductionProduct.lean), [InductionCopies.lean](../RatiSLTExamples/InductionCopies.lean), [InductionAudit.lean](../RatiSLTExamples/InductionAudit.lean): singular product-coin instantiation and axiom audit.

### 4. Local evidence and posterior selection

[Phase/Basin.lean](../RatiSLT/Phase/Basin.lean) packages a region $W_i$, model, reference, prior density, explicit local exponents and proofs of the vendored hypotheses as `Phase.Basin q`. Different basins may have different dimensions and share the same observations. In a single parameter space, `restricted_posterior` proves that the weights below are the actual posterior masses of disjoint regions conditional on their union. In model selection, the densities can include prior model weights.

**Overlapping regions.** [Phase/Risk](../RatiSLT/Phase/Risk.lean) also treats the partition of unity in [Chen et al., §4](https://arxiv.org/abs/2310.06301). Suppose $\sum_i 1_{W_i}\rho_i=1$ almost everywhere on $W$. Use $V_i=\int_{W_i}\rho_i\varphi>0$ and normalized local densities $\varphi_i=\rho_i\varphi/V_i$. Given local SLT hypotheses, `Localization.posterior_formula` gives the exact global free energy $-\log\sum_i V_i e^{-F_{ni}}$ and component probabilities proportional to $V_i e^{-F_{ni}}$. Each probability averages the membership $1_{W_i}\rho_i$ over the posterior. Raw region masses can double-count overlap. The construction takes the partition as input.

For a fixed inverse temperature $\beta>0$, `Basin.formula` in [Analytic.lean](../RatiSLT/Analytic.lean) gives

$$
F_{ni}=n\beta\widehat L_{ni}+\lambda_i\log n-(m_i-1)\log\log n+R_{ni},
\qquad
\pi_{ni}=\frac{\exp(-F_{ni})}{\sum_j\exp(-F_{nj})}.
$$

Here $\widehat L_{ni}$ is the **empirical** loss at the basin's reference $w_{0i}$. Each $R_{ni}$ converges in distribution. No joint convergence or independence of the residuals is assumed. [Competition](../RatiSLT/Phase/Competition.lean) and [Probability](../RatiSLT/Phase/Probability.lean) isolate what follows from tightness. The filter `inProbability` expresses high-probability events on sample size and data, using outer probability. Its convergence to constants agrees with `TendstoInMeasure`.

For a finite family, let $L_i$ be expected reference loss and $\ell_i(x)=\log p_i(x\mid w_{0i})$. Assume integrable references. `Basin.selection_iff` gives an exact test for $\pi_{ni}\to 1$ in probability, assuming square-integrable contrasts with $i$ at loss ties. **Every** other $j$ must satisfy one of the following.

1. $L_i<L_j$.
2. $L_i=L_j$, $\ell_i=\ell_j$ almost surely, and either $\lambda_i<\lambda_j$ or $\lambda_i=\lambda_j$ with $m_i>m_j$.

When all equal-loss references agree almost surely, `Basin.phaseLaw` needs only integrability. Multiple optimal basins with the same profile retain mass with arbitrarily high confidence at a sufficiently small cutoff. Tight log odds alone do not specify their limiting split. With square-integrable contrasts on ties, `Basin.phaseLaw_iff` also proves the converse for the full pairwise ordering.

`Basin.uniform_posterior` replaces every $F_{ni}$ by its empirical score without $R_{ni}$. With arbitrarily high probability, a single multiplicative constant bounds the ratio of expectations in both directions for **all** nonnegative observables, additive energy shifts and $\beta$ in a compact subinterval of $(0,\infty)$. `Basin.empirical_selection_iff` consequently covers data-dependent choices of temperature and reweighting. The uniform step uses concavity in $\beta$ and secant bounds from four fixed temperatures.

### 5. When equal expected losses lead to random selection

[Fluctuations](../RatiSLT/Phase/Fluctuations.lean) and [Joint](../RatiSLT/Phase/Joint.lean) use a common data stream. For anchor $a$ and square-integrable contrasts $\ell_i-\ell_a$, `Basin.joint` applies the vendored empirical-process theorem to a linear interpolation of those contrasts. Jointly over $i$,

$$
\frac{\log(\pi_{ni}/\pi_{na})-n\beta(L_a-L_i)}{\beta\sqrt n}
\ \Rightarrow\ Z_i,\qquad
\operatorname{Cov}(Z_i,Z_j)=
\operatorname{Cov}_q(\ell_i-\ell_a,\ell_j-\ell_a).
$$

The vector is centered Gaussian and may have singular covariance. There are several consequences.

- With distinct references tying in loss, `Basin.odds_half` gives limiting probability $1/2$ of beating **any** deterministic log-odds threshold $o(\sqrt n)$. Expected log odds still obey the loss, RLCT and multiplicity ordering. The original `Basin.mean_log_odds_iff` uses the vendored fourth-moment theorem. Section 33 derives the result at second moments with moving priors and temperatures.
- If $a$ minimizes loss, `Joint.total_limit` gives the limit of $(n\beta\widehat L_{na}-F_n^{\rm total})/(\beta\sqrt n)$ as the maximum of $Z_i$ over the minimizers. `Joint.group_limit` gives a **difference of maxima** for log odds of any two groups containing minimizers, even overlapping groups. If a partition into two groups does not split any optimal reference and both contain minimizers, `Joint.confidence_limit` gives the same limiting exceedance probability for every posterior confidence threshold in $(0,1)$.
- [Visibility](../RatiSLT/Phase/Visibility.lean) eliminates the Gaussian law from the support test. Among tied distinct references, `Joint.chance_pos_iff` says a reference can win with positive probability exactly when its log likelihood is a vertex of their convex hull modulo almost-sure equality. The proof separates the support of a possibly degenerate Gaussian from the open positive orthant.
- `Basin.vanishes_iff` and `visible_iff` identify **all** survivors. They must minimize loss, have a vertex reference, and minimize $\lambda$ then maximize $m$ within that reference. Survival means that the probability of receiving at least some fixed positive mass stays bounded away from zero. Every other basin's mass converges to zero in probability.

### 6. Exact thresholds, sample sizes and inverse temperatures

**Loss threshold.** In [Transition](../RatiSLT/Phase/Transition.lean), `OffsetLaw` is an exact shift $F_{ni}(\delta)=F_{ni}(0)+n\beta\delta_i$ on a common high-probability event. `OffsetLaw.threshold` compares all nonnegative offsets on this event. The odds of $j$ over $i$ exceed $e^r$ exactly when

$$
\delta_i-\delta_j > \frac{F_{nj}(0)-F_{ni}(0)+r}{n\beta}.
$$

Equality gives the requested odds. With a common extensive random term, `Expansion.criticalLoss_tight` gives an $O_p(1/(n\beta))$ error after replacing the two baseline energies by their profile scores. This keeps the multiplicity correction.

**One fixed model at two sample sizes.** Suppose $i$ initially wins the profile ordering strictly and $j$ ties it in baseline loss. Charge all basins except $j$ a small fixed extra loss $c>0$. Write $t=1/(\beta c)$, $a=\lambda_j-\lambda_i$ and $b=m_i-m_j$. `OffsetLaw.sample_size_bracket` gives

$$
H(t)=a\log t+(a+b)\log\log t+a\log a,\qquad
n_\pm=\left\lfloor t(H(t)\pm C)\right\rfloor .
$$

For any $\eta,\varepsilon>0$ some constant $C$ works for all sufficiently small $c$. With probability at least $1-\varepsilon$ on the **same stream**, $\pi_{n_-,i}>1-\eta$ and $\pi_{n_+,j}>1-\eta$. The case $a=0,b>0$ uses $0\log 0=0$. For a common reference and a tuned starting date, §67 locates the first and permanent crossings without assuming monotonicity.

**Inverse temperature.** [Temperature](../RatiSLT/Phase/Temperature.lean) studies the actual log odds minus a target $r$ in the form $\beta d_n-t_n+R_n(\beta)-S_n(\beta)$. If $d_n\to+\infty$ and $t_n/d_n\to c_*>0$ in probability, `TemperatureGap.root_spec` gives a unique sample crossing with high probability on each fixed positive compact interval containing $c_*$ in its interior. The gap is strictly increasing there. The selected root satisfies

$$
d_n\widehat\beta_n-t_n+R_n(c_*)-S_n(c_*)\to 0
\quad\text{in probability}.
$$

`Signal.Family` realizes this regime by charging every non-target $s\log n/n$ additional loss per observation. This is a **sequence** of models shared across temperatures. A fixed positive loss gap would dominate the logarithmic penalties for every fixed $\beta>0$. Here the limiting threshold is $(\lambda_{\rm target}-\lambda_{\rm base})/s$. At equality the larger multiplicity wins. `Family.root_correction` gives the $\log\log n$ correction. At the equal-odds root plus $y/(s\log n)$, `Family.logistic` proves that the **full** target posterior, including other competitors, converges in probability to $(1+e^{-y})^{-1}$.

### 7. Unconditional singular witnesses

[Signal](../RatiSLT/Phase/Signal.lean) turns a nonzero analytic signal $u$ bounded by one on the parameter region, with a reference zero, into a statistical model. The data always have the first flag set and an independent fair sign. At parameter $w$, the model sets the flag with probability $e^{-c}$ and assigns the two signs probabilities $(1\pm u(w)/2)/2$. For $c\ge 0$ this is a normalized probability law. It realizes the truth for $c=0$ and is misspecified for $c>0$. The reference loss is $\log 2+c$ on every positive sample size, and the excess loss is

$$
K(w)=-\tfrac12\log(1-u(w)^2/4).
$$

The quadratic comparison to $u^2$ supplies relatively finite variance and transfers sublevel exponents. `Geometry.standing` verifies the analytic $L^s$ hypotheses for every $s\ge 2$. The prior and zero-set proofs include the germ conditions and positive mass on every positive sublevel. The sign-dependent variant `conditional` gives distinct optimal references at the same expected loss.

[NormalCrossing](../RatiSLTExamples/NormalCrossing.lean) takes $v(w)=\prod_{i=1}^{d+2}w_i$ on $[-1,1]^{d+2}$, $u=v^{k+1}$ and prior density $v^{2r}$, for any natural $d,k,r$. Densities are unnormalized local weights. The minimizers form a union of coordinate hyperplanes and the observed log-likelihood derivative vanishes at the origin. `Shape.stochastic` proves the free energy is not almost surely constant for **every** $n\ge 2$ and $\beta>0$. The vendored product and power volume laws give

$$
\lambda=\frac{r+1/2}{k+1},\qquad m=d+2 .
$$

[PhaseTransition](../RatiSLTExamples/PhaseTransition.lean) specializes the analytic results to these shapes and the concrete infinite i.i.d. sample. No asymptotic assumption is left to discharge.

| Lean result | What it establishes |
| --- | --- |
| `Shape.free_energy_formula` | The full distributional remainder theorem for these explicit exponents. |
| `Shape.moment_rate` | The tempered posterior expectation of $v^{2t}$ has two-sided rate $n^{-t/(k+1)}$ in probability. |
| `Shape.waic_limit` | At $\beta=1$ the expected reference-centered total training error plus expected functional variance converges to $\lambda$. `Basin.waic_calibration` gives the first-order expected generalization identity for general basins at every fixed $\beta>0$ under the sixth-moment hypotheses. |
| `sample_size_bracket` | A squared product with RLCT $1/4$ yields to a better fitting product with RLCT $1/2$. Any positive common loss offset makes both models misspecified and leaves both decisions unchanged. |
| `logistic_transition`, `target_iff`, `coexistence` | With a $\log n/n$ baseline charge, the crossing approaches $1/4$ with width $1/\log n$. At equality, the component with more factors wins. Equal factor counts leave both alive. |
| `mean_vs_sample`, `midpoint_vanishes` | Opposite sign offsets give fair pairwise odds comparisons despite diverging mean log odds. A third cubic signal has the smallest RLCT ($1/6$) and wins each comparison in expectation, yet its midpoint reference makes its posterior mass vanish. |

### 8. SLT and the emergence of a shared observable

[Phase/Condensation](../RatiSLT/Phase/Condensation.lean) uses [Condensation.LearnablePart](../Rati/Condensation/LearnablePart.lean) directly. Given a world, a reader draws one basin from the empirical posterior and sees a finite, possibly noisy report from that basin. The channel averages over the training sample. Different readers can have different report spaces.

`report_separation_iff` proves that the report laws of two worlds separate in total variation exactly when their sets of possible reports from surviving basins are disjoint. Connect two worlds whenever **some** reader can get the same report in both. `learnablePart_eq_components` identifies the common observable with the connected components, even for infinite world spaces. `Basin.learnablePart_vertices` computes this graph from the local models and sensors. For finite worlds `posterior_stabilizes` gives eventual equality with the finite-time overlap partition at every sufficiently small fixed positive tolerance.

In `Family.common_part`, readers share an attained baseline label. Every target failing at least one reader's switch test is pooled with that baseline. All remaining labels retain their own fibers. In `NormalCrossing.learnablePart_jump`, a nonempty family of readers observes a Boolean label. Below $1/4$ the common partition is trivial. Above $1/4$ it consists of the label fibers. At $1/4$ the fibers are recovered exactly when **every** reader has higher target multiplicity, for a nonconstant label. This is an asymptotic statement about posterior observations with a specified loss schedule.

**Finite sample size with a fixed model.** `LossFamily.partition_window` also computes `CommonRecovery.partAt` for any fixed overlap tolerance in $(0,1)$. At sufficiently large $n$ and outside bounded log-odds windows it is exactly the common part of the predicted labels. `LossFamily.sample_size_jump` uses one positive loss gap for the whole experiment. For every sufficiently large early horizon and every sufficiently small gap (chosen after that horizon), the common partition is initially trivial and ultimately equals the common part of the readers' targets. This result allows arbitrary worlds and different reader temperatures.

`NormalCrossing.partition_bracket` makes both horizons explicit for a common inverse temperature and Boolean target. Reader $r$ compares a squared product in dimension $d_r+2$ against a product in dimension $e_r+2$. The non-target pays a fixed offset $c$. Use the same $n_\pm$ as in Section 6 with

$$
a=\tfrac14,\qquad b=\max_{r\in S}(d_r-e_r).
$$

For every sufficiently small fixed positive $c$, at $n_-$ the overlap partition is trivial and at $n_+$ it consists of the label fibers. The maximum appears because one reader still favoring its baseline connects every pair of worlds. Each reader must cross before the shared label emerges.

### 9. Which basins determine posterior risk?

A basin with small posterior probability can account for most of the expected cost. [Analytic/Risk](../RatiSLT/Analytic/Risk.lean) compares two competitions on the **same sample**. For nonnegative local costs $g_i$ and fixed positive prior multipliers $V_i$, the pooled posterior cost is

$$
R_n=\frac{\sum_i V_i Z_{ni}(g_i\varphi_i)}
          {\sum_i V_i Z_{ni}(\varphi_i)}
=\sum_i \pi_{ni}\,\mathbb E[g_i\mid i,X_{1:n}].
$$

A `Basin.Tilt` certifies the local prior, zero-set and volume conditions for $g_i\varphi_i$. Use the visibility test from Section 5 twice. Match an original survivor $i$ to a cost-weighted survivor $j$ when their reference log likelihoods agree almost surely. Distinct references at equal loss have a gap larger in absolute value than any prescribed $o(\sqrt n)$ margin with probability tending to one. Within a reference, cost weighting changes only the logarithmic penalties and a tight remainder. Consequently the two leading basins have matching references with high probability.

For integrable references and square-integrable contrasts against one anchor, each match predicts the order

$$
n^{\lambda_i-\lambda'_j}(\log n)^{m'_j-m_i}.
$$

- `pooledCost_rate_iff` tests a prescribed power and log power. `exists_pooledCost_rate_iff` proves that **any** deterministic two-sided order in probability requires all matches to agree on both powers. Agreement suffices.
- `pooledCost_zero_iff` only requires every match to predict decay. The cost-weighted RLCT must increase, or stay fixed while multiplicity drops.
- `Localization.temperedCost_rate_iff` gives the rate test on a single space using local hypotheses alone. `Signal.Model.risk_powerLog` handles loss offsets on the critical scale from Section 6. It allows the leading cost-weighted basin to differ from the leading posterior basin.

### 10. Which aspects of a value are learned?

[ValueBias](../RatiSLTExamples/ValueBias.lean) and [ValueLearning](../RatiSLTExamples/ValueLearning.lean) use a cube of dimension $d+2$. The signal and prior density are

$$
u(w)=\prod_i w_i^{k_i+1},\qquad
\varphi(w)=\prod_i w_i^{2r_i}.
$$

All powers can vary by coordinate. Designate $\theta=w_i$ as a preference and write the remaining product as a bias $\psi$, giving the observed signal $\theta^{k_i+1}\psi$. For this likelihood the true value is modeled by a signed coordinate, with the monetary or psychological interpretation left open.

**Identification.** `Monomial.fiberBox_full_iff` computes the [human-value uncertainty set](../Rati/Values/OntologySplitting.lean) for the observation of the **entire predictive law**. It contains every pointwise valuation in $[-1,1]$ exactly when a coordinate sign symmetry reverses $\theta$ while preserving the signal. For example, with equal powers, simultaneously reversing a value and a bias coordinate works. The proof also moves the entire signal magnitude into a nuisance coordinate, reaching both endpoints in every predictive fiber.

**Decisions.** Whenever this symmetry holds, any randomized prediction of the sign has posterior error $1/2$ on every sample. Squared loss instead has the unique Bayes action zero and minimum posterior risk $\mathbb E[\theta^2\mid X_{1:n}]$. These are conditional Bayesian statements. They do not imply that the latent parameter of an arbitrary data-generating person is zero.

**Rates.** The vendored monomial read-off gives $\lambda=\min_i (r_i+1/2)/(k_i+1)$ with multiplicity the number of minimizers. Call their set $C$. A cost $\prod_i w_i^{2t_i}$ replaces $r$ by $r+t$. Its posterior mean tends to zero in probability exactly when some $i\in C$ has $t_i>0$. If the cost touches only a proper subset of $C$, it removes one factor of $\log n$ for each touched critical coordinate. Thus the second moment of a value coordinate has three possible regimes.

| Position of the coordinate | Two-sided order in probability |
|---|---|
| Outside $C$ | $1$ |
| In $C$ with other minimizers | $1/\log n$ |
| Unique minimizer | $n^{-a}(\log n)^b$ for explicit $a>0,b$ |

**Two sharp separations.** `Conflict.no_common_rate` uses two distinct equal-loss references and the same squared value cost. One prior has all coordinates critical and the other has only the value coordinate critical. Risk vanishes, but no deterministic two-sided rate works.

In `Harm.rare_harm_iff`, one basin always incurs unit harm. The other incurs squared value error. Both have prior orders zero on the value and one elsewhere. Their signals are the squared product and the product respectively. The former pays an additional loss $\log n/n$ on top of a common offset $a\ge 0$ (both are misspecified for $a>0$). Under equal component multipliers the former's posterior mass vanishes while its share of total harm tends to one **iff** $1/4<\beta<5/4$. With any fixed positive multipliers the risk orders are

| Inverse temperature | Risk |
|---|---|
| $0<\beta\le 1/4$ | $\Theta_p(1)$ |
| $1/4<\beta<5/4$ | $\Theta_p(n^{1/4-\beta})$ |
| $\beta\ge 5/4$ | $\Theta_p(n^{-1}(\log n)^{d+1})$ |

The second threshold belongs to the cost-weighted competition. At equality all $d+2$ coordinates of the second basin become critical under its cost tilt.

### 11. Can one posterior pass through several decisions?

[Stages](../RatiSLT/Phase/Stages.lean) keeps the loss offsets $c_i+u_i/t$ fixed across observations of the same data stream. Increase $t$ to make the gaps between equal-$c$ basins smaller. At a sample size with $n/t=a\log n+b\log\log n+O(1)$ the two effective penalty coefficients are

$$
\lambda_i+\beta a u_i,\qquad m_i-1-\beta b u_i .
$$

The first is minimized, the second maximized. The extensive coefficient includes $\beta c_i$. The integer horizon in §6 implements this relation with an arbitrary fixed displacement $x$ in the bounded term. Only a common empirical reference term up to tight remainders and the exact offset law are needed. The local resolution theorem is always used with fixed $\beta>0$.

**A simultaneous test.** `SampleSize.stages_iff` characterizes when the posterior mean absolute errors of a finite family of observables vanish together, measured at their respective horizons. At each stage all surviving basins must agree on the requested value. The data at distinct horizons can overlap. With an arbitrary action space, nonnegative losses $L_i(d)$ and vanishing nonnegative within-basin residuals, `ProfileBounds.risk_zero_iff` gives the corresponding criterion for the infimum expected loss. For each $\delta>0$ a single action must incur less than $\delta$ loss on every surviving basin. If this fails the optimal risk stays above a positive floor with arbitrarily high confidence.

**Designing the crossings.** Suppose all extensive terms agree and the learning coefficients are distinct. Choose $H>\max_i\lambda_i$ and $u_i=(H-\lambda_i)^2$. At $a_i=1/(2\beta(H-\lambda_i))$ every rival $j$ pays an extra $(\lambda_j-\lambda_i)^2/(2(H-\lambda_i))$ in log coefficient. For adjacent $\lambda_i<\lambda_j$ the transition lies strictly between these visits, at

$$
a_{ij}=\frac{1}{\beta(2H-\lambda_i-\lambda_j)},\qquad
b_{ij}=\frac{m_i-m_j}{\beta(u_i-u_j)} .
$$

At $a=a_{ij}$, values of $b$ below, equal to and above $b_{ij}$ select $i$, both, and $j$ respectively. The pairwise formula alone need not describe an actual transition for nonadjacent basins. `SampleSize.crossing_gap` shows that every intermediate coefficient beats both at their pairwise tie.

**An unconditional realization.** `Series.trajectory` in [ValueLearning](../RatiSLTExamples/ValueLearning.lean) takes any list $z_0,\ldots,z_M$, any $d\ge 0$ and arbitrary fixed positive prior masses. Basin $j$ on the same $(d+2)$-cube uses the product raised to $M+1-j$, flat density, $H=1$, and common $c\ge0$. All are misspecified for every $t>0$. In each basin the latent scalar is $z_j+w_i$. Symmetry gives the exact squared-loss Bayes action $\hat z=\sum_j\pi_j z_j$ on every prefix, with excess loss $(x-\hat z)^2$ for action $x$.

For any tolerances and confidence, every sufficiently large $t$ gives **one fixed model** whose actions successively approximate the list at strictly increasing sample sizes, with one failure probability for the whole list. For example $1,1/2,-1$ can encode agreement, partial agreement and opposition relative to a specified benchmark. The construction prescribes the basin values. It makes no inference about intentional deception.

`Series.spikes` gives an interleaved sequence on that same stream. At the visits the optimal risk is arbitrarily small. Between every adjacent *unequal* pair it is at least a positive confidence-dependent constant independent of the visit tolerance. Equal values need no spike. These are finite observations of a close-gap family. There is no claim of infinitely many switches for a single model, or of monotonicity between visits.

### 12. What is a split worth for decisions?

Suppose a finer reading $y$ determines an old reading $z$. [DecisionSplitting](../Rati/Values/DecisionSplitting.lean) uses a full-support law $\mu$ on a finite world, a finite action set of size $k>0$ and a payoff table $u(e,a)$. Write $V(z)$ for the expected payoff of the best rule using $z$. For finite alphabets this is exactly the repository's `Channel.bayesValue` for the deterministic observation.

- **Usefulness.** The gain $V(y)-V(z)$ is the expected conditional regret of any optimal old policy. It is positive exactly when some old cell admits no action optimal in all its new subcells. Conditioning may change every payoff estimate without changing the best decision.
- **Incomplete preferences.** One coarse policy matches the refined optimum under every allowed completion exactly when the conditional maximizers across all its subcells and all completions intersect in each old cell. Separate optimal policies for the completions need not supply one such policy.
- **Size of the gain.** For any state-dependent baseline $v$ and $u_a(e)=u(e,a)$, let $\mathcal E_z$ be the resampling energy in [QuantitativeSplitting](../Rati/Values/QuantitativeSplitting.lean). Then

$$
2\big(V(y)-V(z)\big)^2\le
(1-1/k)\sum_a\big[\mathcal E_z(u_a-v)-\mathcal E_y(u_a-v)\big].
$$

Uniformly hiding then revealing the correct action attains equality for every $k$. Conversely, a single menu containing the old and new conditional means of a scalar value realizes **half** its energy drop as the gain for squared-error prediction.

[Phase/Decisions](../RatiSLT/Phase/Decisions.lean) connects this theory to actual stochastic reports from §8.

1. A noisy posterior reader can attain vanishing regret for every state and admissible utility exactly when each possible report has a common optimal action for all its sources. One deterministic policy then suffices, with regret bounded by payoff range times the probability of reporting outside the limiting support. Otherwise at most $k$ state-utility pairs force a uniform positive regret floor on every sufficiently late randomized policy. The offending pair can depend on the policy.
2. A jointly learnable robust choice needs a common action on each connected component of report overlaps. Each reader may learn a correct answer to its own question while no pair of readers can learn the same correct answer. In `NormalCrossing.robust_choice_iff`, either a global action already works, or the label must pass the threshold of §8 and each label fiber must admit a common action across states and utility completions.
3. For a fixed-gap family, the actual posterior report goes from nearly blind value to nearly the target's value. The approximation is simultaneous over full-support priors and all payoff tables in $[0,1]$ for the given action space. In `NormalCrossing.decision_bracket` the minimum over readers of their **individual** Bayes values tracks both partitions at the explicit horizons of §8. These policies can differ. The gain can be bounded away from zero iff no action is optimal conditional on every realized label. Even inside the ambiguous window, `LossFamily.question_energy` bounds the change between any two such values by the energy inequality above, since every reader's channel is a garbling of the question.

### 13. From empirical posterior risk to a market test

Use a posterior mass or the pooled risk $R_n$ from Section 9 as a discount $d_n$. The next claim costs $1-d_n$ and settles true on the next date. Both outcomes remain live when the order is placed. The iid observations used for pricing are distinct from these claims. The [market convention](LOGICAL_SLT.md#empirical-prices-on-a-single-stream) specifies which traders and quotes the test covers.

**Why marginal bounds can give a pathwise conclusion.** For $r_n\ge0$ with divergent sum, [Settlement](../RatiSLT/Phase/Settlement.lean) proves

$$
\Pr^*(Y_n<r_n)\le\delta\ \text{eventually}
\quad\Longrightarrow\quad
\Pr^*\!\left(\sum_n |Y_n|<\infty\right)\le\delta .
$$

On paths of probability $p$ with total budget $B$, the proposed lower bounds on a finite block must satisfy $(p-\delta)\sum r_n\le Bp$. The proof covers bad events by measurable hulls. It needs neither independent dates nor measurable statistics. Letting the confidence approach one proves almost sure divergence from a nonsummable lower order in probability.

One visible pair from Section 9 can supply its predicted lower order with probability bounded away from zero. [Exchangeability](../RatiSLT/Phase/Exchangeability.lean) proves an outer-probability Hewitt–Savage law by approximating a hull by a cylinder and swapping it with an independent copy. A finite permutation preserves every sufficiently late empirical integral. Thus a summability probability strictly below one drops to zero. [Basin.pooledCost_settled](../RatiSLT/Analytic/Risk.lean) applies to any iid realization with the same integrability and contrast conditions as in Section 9. It suffices that **one** matched pair passes

$$
\Delta=\lambda'_j-\lambda_i<1
\quad\text{or}\quad
\Delta=1\ \text{and}\ m'_j-m_i\ge -1 .
$$

**Why the converse takes more.** For any summable baseline $r_n\in[0,1]$, `Stream.failure_of_upper_rate` constructs symmetric, prefix-measurable discounts of order $\Theta_p(r_n)$ converging to zero on every path. Nevertheless one share per date earns unbounded settled profit almost surely. A uniform observation below $1/(n\log n)$ anywhere in the prefix raises the discount to at least $1/n$. Each date has small exceptional probability. Infinitely many observations trigger a whole block of harmonic discounts by the second Borel–Cantelli lemma.

For finite observation alphabets let $N_n(x)$ count occurrences of $x$, and take $V$ bounding the second moment of each local log density ratio by $V$ times its excess loss. Relative finite variance supplies a finite choice. [Pathwise](../RatiSLT/Phase/Pathwise.lean) bounds the remainder in Section 4 by $C_i+a D_n$ eventually almost surely, where

$$
D_n=\max_x\frac{4(N_n(x)-nq_x)^2}{n},
\qquad a=\frac{\beta V}{8}\sum_{x:q_x>0}\frac1{q_x}.
$$

[Concentration](../RatiSLT/Phase/Concentration.lean) gives $D_n=o(\log n)$ almost surely and uniformly bounded moments of $\exp(uD_n)$ for $0\le u<1/2$. Strict power gaps absorb the first bound. At a summable unit gap the second preserves the full log correction. `Basin.pooledCost_boundary` proves the iff when every minimum-loss reference is a vertex. Only when no pair passes and a matched pair has unit gap do we require $2a<1/2$. This is a sufficient tail condition. Fixed positive prior weights are arbitrary.

**Three different crossings.** [EmpiricalMarket](../RatiSLTExamples/EmpiricalMarket.lean) works in dimension $d+2$. In `Conflict.mixed_market` two misspecified references give vanishing risk without a common order. Their predicted rates are $n^{-2}$ and $1/(n(\log n)^{d+1})$. The second alone forces unbounded profit for every $\beta>0$ at $d=0$. For $d>0$ the theorem rules it out for $\beta<1/16$.

In `DisclosurePhases` the harmful basin has $\lambda=1/2$, $m=1$, cost one and additional loss $\gamma\log n/n$. The competing basin has $\lambda=r+3/2$, $m=d+2$ and cost equal to the product raised to power $2(t+2)$, for arbitrary natural $r,t$. Both may be misspecified. Put $z=\beta\gamma$. For $\gamma>16(r+2)$, the following tests hold for every fixed $\beta>0$.

| Event | Exact region |
| --- | --- |
| The lower-loss basin takes all posterior mass in probability | $z\ge r+1$ |
| One share per day earns unbounded settled profit almost surely | $z<r+2$ or $z=r+2$ and $d=0$ |
| The lower-loss basin supplies asymptotically all posterior risk in probability | $z\ge r+t+3$ |

Between the two concentration thresholds, including the first, risk has order $n^{r+1-z}(\log n)^{-(d+1)}$ in probability. `Model.riskShare_iff` tests the actual fraction of risk using the cost-weighted posterior. `DisclosurePhases.criterion` proves the restricted logical-inductor criterion exactly on the complement of the middle row, with valid prices at every date.

### 14. Learning the phase diagram from tempered data

**A bound at every date.** [Concentration](../RatiSLT/Phase/Concentration.lean) and [Pathwise](../RatiSLT/Phase/Pathwise.lean) give a shared confidence event for finite observation alphabets. Let $k$ be the alphabet size, $H_q=\sum_{x:q_x>0}1/q_x$ and $j=\lfloor\log_2 n\rfloor$. With outer failure probability at most $\delta\in(0,1]$, simultaneously over every basin, date and $\beta>0$ with $s=n\beta\ge 2$,

$$
\left|F_n(\beta)-s\widehat L_n-\lambda\log s+(m-1)\log\log s\right|
\le C_B + 2\beta V H_q\log\!\frac{4k(j+1)(j+2)}{\delta}.
$$

Here $\widehat L_n$ is the empirical loss at the basin reference. $V$ is any constant with $\mathbb E_q[f_w^2]\le V K(w)$ for the log density ratio $f_w$. The deterministic Laplace bound supplies $C_B$ by existence. If all the right sides are bounded by $b$, then `Basin.anytime_posterior` compares **every** nonnegative posterior expectation with its profile approximation in both directions by a factor $\exp(2b)$. The family, query, shifts and date can depend on the observations. This bound spends the failure probability on the counts of symbols, independently of the number of basins searched.

**A sharp expansion as inverse temperature vanishes.** [Tempering](../RatiSLT/Analytic/Tempering.lean) uses the two resolved empirical processes, on the charts and on their complement, to control $n(K_n-K)^2\le D_n K$ almost everywhere under the prior, with $D_n$ tight. This uses the full Watanabe hypotheses on each basin, with arbitrary observation space. For any possibly data-dependent $\beta\to0$ and $s=n\beta\to\infty$ in probability, the random kernel can be squeezed between population kernels with relative scale $1\pm o_p(1)$ and a vanishing additive error in the exponent. The leading population Laplace constant $A_B>0$ survives,

$$
F_n(\beta)=s\widehat L_n+\lambda\log s-(m-1)\log\log s-\log A_B+o_p(1).
$$

`Basin.tempered_posterior` gives multiplicative accuracy tending to one for arbitrary shifts and nonnegative queries on a fixed finite family. At $\beta\log n\to a>0$ the penalty becomes
$\lambda\log n-(\lambda+m-1)\log\log n+\lambda\log a-\log A_B$ up to $o_p(1)$. If the shifted center of $j$ minus that of $i$ (including the empirical loss and both logarithmic terms) tends to $z$, `logCenter_odds` gives limiting odds $p_i/p_j\to e^z(A_i/A_j)a^{\lambda_j-\lambda_i}$. Keeping the empirical loss is essential at incompatible references.

**WBIC.** [WBIC](../RatiSLT/Analytic/WBIC.lean) connects the derivative of log evidence to the vendored `gibbsTrainingError`. Write $W_n(\beta)$ for the posterior expectation of the total negative log likelihood, evaluated without knowing the reference. At a valid sample the solution in $(0,1)$ of $W_n(\beta_*)=F_n(1)+\log\int_W\varphi$ exists. It is unique exactly when the total loss varies modulo prior-null sets. The correction allows unnormalized basin priors. This gives Theorem 3 of [Watanabe (2013)](https://www.jmlr.org/papers/v14/watanabe13a.html) with that qualification.

Ratios of partition functions at $\beta$ and $a\beta$ converge to $a^{-\lambda}$. Taking secants on both sides bounds the derivative and yields $\beta n G_t\to\lambda$ and $\beta n G_g\to\lambda$ for Gibbs training and generalization excesses throughout the vanishing-temperature regime above. In particular,

- `wbic_iff` proves $(W_n(\beta)-n\widehat L_n)/\log n\to\lambda/a$ **iff** $\beta\log n\to a$ for each $a>0$.
- `optimal_consistent` gives uniqueness with probability tending to one and $\beta_*\log n\to1$. `optimal_scale` allows error $o_p(\log n)$ in the defining equation.
- For distinct positive $a_1,a_2$ and $\beta_i=a_i/\log n$, `estimator_consistent` proves Corollary 3, equation (22),
  $$\frac{W_n(\beta_1)-W_n(\beta_2)}{1/\beta_1-1/\beta_2}\longrightarrow\lambda.$$
  `Tempering.two_temperatures` allows more general schedules whose ratio has a finite limit different from one.

These limits hold in probability. On arbitrary observation spaces `wbic_strong` gives simultaneous almost-sure conclusions for all positive constants by [§69](#69-what-one-infinite-data-stream-guarantees). [Section 25](#25-which-singularities-have-a-gaussian-wbic-correction) gives the Gaussian correction and the reciprocal optimal temperature through multiplicity.

**Three free energies suffice to recover the tie breakers.** Choose $t=n^\alpha$, $0<\alpha<1/3$, and evaluate $F_j=F_n(t^j/n)$ for $j=1,2,3$ on the same data. The differences $G_j=F_j-F_{j+1}/t$ cancel the unknown empirical reference exactly. Put $H=G_2-2G_1$. Then

$$
H=(m-1)(\log\log t-\log 2)+\log A_B+o_p(1).
$$

Round $1+H/\log\log t$ to estimate $m$. Use that integer in the last display to estimate $\log A_B$, and set $\widehat\lambda=(G_2-G_1+(\widehat m-1)\log2)/\log t$. `recovery_consistent` proves exact multiplicity recovery with probability tending to one, $(\widehat\lambda-\lambda)\log t\to0$ and $\widehat A\to A_B$. `recovery_strong` gives almost-sure recovery simultaneously over admissible powers on arbitrary observation spaces.

For a new effective sample size $u\to\infty$ with $u\le t^3$, form the estimated penalty $\widehat P(u)$ including $-\log\widehat A$. Predict the energy by
$\widehat P(u)+(u/t^3)(F_3-\widehat P(t^3))$.
`predict_posterior` proves multiplicative accuracy tending to one for the resulting competition even when $u$ is chosen from the data. This uses exact evidence evaluations. Errors from numerical integration or a posterior sampler would require additional bounds.

### 15. Which phases return on a single stream?

The probability of seeing a basin on a specified date can tend to zero even when the basin wins for arbitrarily long intervals on almost every data stream. [Passage](../RatiSLT/Phase/Passage.lean), [Recurrence](../RatiSLT/Phase/Recurrence.lean) and [Analytic/Recurrence](../RatiSLT/Analytic/Recurrence.lean) distinguish these two questions.

Take a finite family with finite observation alphabet. The family can contain higher-loss basins with arbitrary references. On the minimum-loss set assume that the reference log likelihoods satisfy

$$
\ell_j(x)-\ell_i(x)=(a_j-a_i) f(x)\quad q\text{-a.e.},
\qquad \mathbb E_q f=0,\qquad \operatorname{Var}_q f>0.
$$

This is `Basin.OnLine`. It holds automatically for two distinct optimal references. Write $S_n=\sum_{k<n}f(X_k)$, and include any fixed energy shifts $v_i$, such as minus log prior weights. An increase in $\beta_n S_n$ favors larger slopes $a_i$. To find recurrent supports, choose a pair of real numbers $(z,u)$ and compare the following columns in order, retaining all ties.

| Schedule | Minimize | Then minimize | Finally maximize | Dates covered |
|---|---|---|---|---|
| Fixed $\beta>0$ | $L_i$ | $\lambda_i-a_i z$ | $m_i-1+a_i u$ | Subsequences where $D_n$ from Section 13 stays bounded |
| $\beta_n=c/\log n$, $c>0$ | $L_i$ | $\lambda_i-a_i z$ | $\lambda_i+m_i-1+a_i u$ | All subsequences |

A set occurs as the positive support of a subsequential posterior limit **iff** it is the entire surviving set for some $(z,u)$. In particular a strict winner for one pair is recurrent as a point mass. The fixed-temperature result (`OnLine.repeated`, `Line.Repeated.supports`, `wins_iff`) holds on a common probability-one event for every fixed temperature and every shift. A recurrent strict winner can be held near probability one for any prescribed finite duration. `itinerary` realizes every infinite word of such winners on disjoint intervals with individually specified durations and tolerances. Start times are chosen on the realized path. This makes no stopping-time or waiting-time claim.

The proof uses two independent blocks. With probability bounded away from zero the walk is below $-\sqrt n$ at $n$ and above $\sqrt{2n}$ at $2n$. A maximal inequality keeps all the symbol counts under control throughout the block. Invariance under finite permutations and the zero-one argument of Section 13 give infinitely many such blocks. Bounded steps then bring the walk within bounded distance of any slowly moving threshold of size $o(\sqrt n)$. For the converse, two surviving slopes pin the walk to the bounded neighborhood of a crossing. With just one surviving slope the lower and upper crossing constraints leave a common interval of admissible tilts.

**Exact mixing weights.** At inverse-log temperature, a bounded overshoot of $S_n$ becomes a vanishing overshoot in energy units. Put $h_i=\lambda_i\log c-\log A_i+v_i$, where $A_i$ is the Laplace amplitude in Section 14. For a probability vector $p$ supported exactly as in the table, `OnLine.invLog_clusters` requires one more condition. A *single* real $r$ must satisfy

$$
\log(p_i/p_j)=h_j-h_i-(a_j-a_i)r
\quad\text{for every } p_i,p_j>0.
$$

The condition is necessary and sufficient. For sufficiency choose dates at which $\beta_n S_n-z\log n-u\log\log n\to r$. Such dates exist almost surely for all the requested displacements. Even the same starting dates shifted by any fixed number of observations have the same limiting posterior. `Line.ClusterLaw.itinerary` allows arbitrary words of the resulting mixtures. If every basin can win strictly somewhere, `Line.mixture_iff_adjacent` reduces the entire set to the closed edges between consecutive slopes. Every split on an edge occurs. The amplitudes and prior weights determine the displacement needed to see it.

**Temperature sensitivity.** Suppose $\beta_n\log n\to c>0$ and set $d_n=(\beta_n\log n-c)\log n$. On one almost-sure event, even choices made from the data satisfy the following results.

* Convergence of $d_n$ preserves the whole mixture law (`Cooling.tracks` and `OnLine.clusters`). Bounded $d_n$ preserves all the supports (`OnLine.stable_supports`).
* Suppose two optimal references have distinct slopes and $\lambda_j>\lambda_i$. Let $W_n=(a_j-a_i)S_n$ and $H_n=(\lambda_j-\lambda_i)\log n-(\lambda_j+m_j-\lambda_i-m_i)\log\log n$. Change $c/\log n$ by a relative factor $1-\eta_n$ when $(c/\log n)W_n<H_n$, and $1+\eta_n$ otherwise. If $\eta_n\to0$ and $\eta_n\log n\to\infty$, this still has the same first-order scale. Yet $|H_n-\beta_n W_n|\ge\eta_n H_n\to\infty$. The remaining terms in the log odds are bounded. The absolute posterior log odds therefore diverge, while the sign reverses in both directions on consecutive dates infinitely often (`OnLine.reversals`). The construction uses only the current prefix for fixed deterministic $\eta$. All schedule conclusions concern sufficiently late dates where the temperatures are positive.
* For two basins alone, `Basin.binary` gives a direct contrast. Every split recurs under the ordinary schedule. The modified posterior eventually assigns arbitrarily high confidence to one basin each day and still makes near-complete overnight reversals. This is a Bayesian posterior recomputed from the full prefix at each temperature.

**A singular counterexample to inferring safety from a summable rate.** [EmpiricalMarket](../RatiSLTExamples/EmpiricalMarket.lean) reuses the three misspecified normal crossings from `midpoint_vanishes`. In slope order $-1/2,0,1/2$ their learning coefficients are $1/4,1/6,1/2$. The middle is invisible in probability at every fixed positive temperature. All three nevertheless recur as strict winners almost surely. At inverse-log temperatures `Excursion.curve` gives precisely the two edges through the middle. On the end phases alone `Excursion.adaptive` instantiates the reversals with $\eta_n=\log\log n/\log n$.

Charge unit cost throughout the middle. For integer $k>1$, take the $4k$-th power of the coordinate product at the left end and the $2k$-th power at the right. Each end's tilted learning coefficient increases by $k$ with unchanged multiplicity. Every visible pair predicts the same summable rate $n^{-k}$. `Excursion.hidden_market` proves that the posterior cost indeed has this two-sided order in probability and vanishes in probability. Yet it returns arbitrarily close to one for arbitrarily long blocks almost surely. The fixed one-share order earns unbounded settled profit, and the short-limited disclosure criterion fails. This is why the vertex hypothesis in Section 13 matters for actual empirical evidence.

### 16. Which observables admit a finite budget?

Given a prior $\mu$ finite on $S$ and nonnegative measurable loss $K$, write $V_\mu(x)=\mu(S\cap\{K\le x\})$. [Sublevel](../RatiSLT/Sublevel.lean) charges the first $N$ inspections of the nested sublevels by

$$
B_\mu(s,t;N)=\sum_{0\le k<N} e^{sk} k^{-t} V_\mu(e^{-k}).
$$

The $k=0$ weight is one for $t=0$ and zero otherwise. `Bounded` means a single finite budget works for every $N$. There are two ways to read these bills.

* **At finite resolution.** Clip $K$ to $[e^{-N},1]$ and let $T_N$ be the integral of its inverse $s$-th power. For $s\ge0$, `finite_bounds` gives $T_N\le\mu(S)+(e^s-1)B_\mu(s,0;N)\le e^s T_N$. This holds even if the optimum has positive prior mass. For $s>0$ the budget is finite iff $K>0$ almost everywhere on $S$ and $K^{-s}$ is integrable there.
* **At a singularity.** Under `HasLLCExponentsOn` with parameters $(\lambda,m)$, `threshold` identifies the entire finite-budget region as $s<\lambda$ or $s=\lambda$ and $t>m$. In particular a logarithmic test at the boundary separates multiplicities.

On a compact region use the prior $f^2\mu$ for a continuous real observable $f$. Those $f$ with bounded bills form a Lean `Ideal` $J_K(s,t)$ in the ring of continuous functions. The ideals decrease as $s$ increases and increase with $t$ at fixed $s$. At $s>0,t=0$ membership is integrability of $f^2K^{-s}$ on $S$ with the additional requirement that $f$ vanish almost everywhere on the zero set. This handles Lean's convention for negative powers of zero. For continuous $K$ and positive $\lambda$, the test on $f=K^k$ shifts the first threshold to $\lambda+2k$ and retains the same sharp logarithmic endpoint. Thus `Region.jump` witnesses strict inclusions. These are weighted ideals of global continuous observables. Coherence of analytic multiplier ideal sheaves and a classification of every jump remain open.

**Strict information loss.** With the absolute continuity assumptions in [Blackwell](../RatiSLT/Blackwell.lean), garbling lowers the KL loss from $F$ to $G$. This increases every finite bill and gives $J_G\subseteq J_F$ at every pair of exponents. Blackwell equivalence gives equality. Under both volume laws, there is a test where $J_F$ is the whole ring and $J_G$ is proper iff $\lambda_G<\lambda_F$ or $\lambda_G=\lambda_F$ and $m_F<m_G$. The strict power drop alone is equivalent to two separating positive inverse moments, with the larger finite for $F$ and the smaller failing for $G$.

There is also an operational distinction. At date $n$ take the discount $V_F(n^{-r})/V_G(n^{-r})$, using zero for a zero denominator. It measures retention of the finer fit among the coarser fits and belongs to $[0,1]$. `blackwell_refinement` proves that some $r>0$ makes the disclosure market pass its logical-inductor test iff the learning coefficient strictly drops. A pure multiplicity change is equivalent to vanishing discounts at $r=1$ but unbounded settled profit from one share per day for **every** $r>0$.

**One volume law suffices.** Let $Z_{\nu,K}(x)=\int_S e^{-xK}\,d\nu$. [SublevelMarket](../RatiSLT/SublevelMarket.lean) proves for all $a,b,r>0$

$$
\sum_{n\ge1}\frac{Z_{\nu,K}(a n^r)}{Z_{\mu,L}(b n^r)}<\infty
\iff
\sup_N B_{\nu,K}(\lambda+1/r,m-1;N)<\infty.
$$

Only the denominator has a volume law $(\lambda,m)$. The numerator can use a different space, prior and loss. To see why the test is exact, split a Gibbs integral at $K=e^{-k}$. Outside that set the kernel at scale $ae^{k+d+1}$ is at most $e^{-a(e-1)e^d}$ times the preceding kernel. A fixed large $d$ lets the previous term absorb the tail in the weighted series. Group dates by $e^k\le n^r<e^{k+1}$ to obtain the extra $1/r$. In particular the result applies to the Gibbs posterior mean of every integrable nonnegative cost. It recovers the earlier two-exponent criterion when the cost tilt also has a volume law.

**Actual empirical evidence.** [Observable](../RatiSLT/Phase/Observable.lean) applies this test to `temperedCost` on a finite observation alphabet. For a fixed cost and every schedule eventually in $[a,b]\subset(0,\infty)$, use $r=1$. Divergence of the budget implies almost sure exploitation. For the converse `adaptive_boundary` requires $\operatorname{sensitivity}(q,b,V)<1/2$ with the second-moment bound from Section 13. This is sufficient. Necessity of that numerical bound is unknown.

For $n\beta_n$ between positive constant multiples of $n^r$ with $0<r<1$, a single probability-one event works for **all** such calendars and all observables. [PooledMarket](../RatiSLT/Phase/PooledMarket.lean) treats mixtures with arbitrary positive prior masses. Choose any champion $j$ by minimizing loss, minimizing $\lambda$ and maximizing $m$ in order. For $r<1/2$ no agreement of references is needed. For $1/2\le r<1$, this event assumes equal reference log likelihoods almost everywhere across minimum-loss basins. Section 17 removes the agreement hypothesis at equality on a full event for each fixed observable. The exact criterion for squared costs is

$$
\text{the pooled disclosure market passes}
\quad\Longleftrightarrow\quad
\forall i\text{ with }L_i=L_j,\quad
f_i\in J_{K_i}(\lambda_j+1/r,m_j-1).
$$

`pooled_boundary` allows arbitrary measurable nonnegative costs of finite prior mass by testing their weighted bills directly. A higher-loss basin is exempt. Even a vanishing-mass minimum-loss basin must pass the test at the **champion's** exponents. For example a unit cost there pays indefinitely at $r(\lambda_i-\lambda_j)=1$ precisely when $m_i-m_j\ge-1$. The trading statements use the disclosure and trader class in Section 13. Only costs in $[0,1]$ automatically give probability-valued quotes. If the schedule uses future data the conclusion is a pathwise comparison, with no claim that such prices are available in real time.

### 17. Trading across disclosure dates

The [dated disclosure market](../RatiSLT/Disclosure/Portfolios.lean) uses the repository's `Imprecise.IsBidAskLogicalInductor`. A trade at date $n$ is a finitely supported portfolio over an arbitrary type of claims. A claim $i$ pays one after date $\tau_i$. Up to and including that date every combination of open outcomes is plausible. Funding and profit are tested against **all** plausible worlds at the time of marking. No complexity bound is imposed here.

For arbitrary bid and ask tables, [`Dated.all_iff`](../RatiSLT/Disclosure/Windows.lean) classifies absence of exploitation by any sequence of portfolios. All three requirements are eventual, uniform over claims.

1. A closed claim has bid at most one and ask at least one.
2. One nonnegative summable sequence $e$ covers **every** outstanding offer. For $n\le\tau_i$,
   $$1-\operatorname{ask}_{ni}\ \le\ \sum_{k=n}^{\tau_i}e_k.$$
3. Every outstanding bid is at most $1-c$ for some common $c>0$.

The cover accounts for the time that trading capital stays committed. For necessity, consider finite buying plans starting with one unit of funding. If guaranteed final gains are unbounded from every start, concatenate plans. Otherwise increments in the supremum of guaranteed gains give the charges $e_k$. For sufficiency, subtract the outstanding charges on net holdings from a capital bound with a reserve for short sales. The resulting growth factors have summable excess over one. When closed prices are fair, testing pure buyers and pure sellers separately therefore suffices even for combined strategies. The bid gap matters because a sparse sequence of short sales can incur summably small losses on the all-true path and make arbitrarily large marked gains on live assignments.

#### Pricing at issue

In [`Dated.book`](../RatiSLT/Disclosure/Schedule.lean) the new claim $n$ has ask $1-D_n$. Other asks are one. Open bids are capped by the ask and by $1-R_n$. Assume $\tau_n\ge n$ and the reserve $R_n$ is eventually bounded below by a positive constant. With no limit on delay, some monotone review calendar satisfying $\tau_{\tau_n}=\tau_n$ works iff a nonnegative $D_n$ tends to zero. This is a pathwise existence theorem. The constructed calendar can depend on the whole path. In the other direction, even one subsequence bounded away from zero defeats **every** delay for buy-only portfolios.

For greater precision, keep the empirical setting of Section 16 and require $\tau_{\tau_n}=\tau_n$ and $(\tau_n)^r=O(n^r)$. Suppose that in each geometric block $e^k\le n^r<e^{k+1}$ the count of review dates $\tau_n=n$ has order $e^{x k}k^{-y}$. The complete set of attainable orders is
$$
 (x>0\ \lor\ (x=0\ \land\ y\le0))\quad\land\quad
 (x<1/r\ \lor\ (x=1/r\ \land\ y\ge0)).
$$
`Design.realize` uses the last dates in each block. Daily settlement gives $(1/r,0)$ and a single review per nonempty block gives $(0,0)$.

Let $j$ be a champion at minimum loss, with smallest $\lambda$ and then largest $m$. Under the compatibility conditions in Section 16, `Schedule.pooled_iff` requires the cost-weighted bill of **each** minimum-loss basin to be bounded at
$$
 (s,t)=(\lambda_j+x,\ m_j-1+y).
$$
For continuous squared costs this is the corresponding local ideal. [InfraLI](../Rati/LogicalInduction/InfraLI.lean) preserves the guarantee for every wider market. The proof uses the necessary series on review dates and bounds earlier issues at their settlement dates by rescaling the numerator temperature by a constant. Neither smooth prices nor a monotone time schedule are assumed.

For $D_n$ equal to the empirical posterior probability of any union of basins, `Schedule.report_iff` reduces the test to every included loss tie $i$ satisfying
$$
 \lambda_i-\lambda_j>x\quad\lor\quad
 (\lambda_i-\lambda_j=x\ \land\ 1+m_i-m_j<y).
$$
In [`Excursion.review_boundaries`](../RatiSLTExamples/EmpiricalMarket.lean) at $0<r\le 1/2$, the three conflicting singular basins of Section 15 have champion $\lambda_j=1/6$. The end phases have gaps $1/12$ and $1/3$. At equality the logarithmic tests are respectively $y>1$ and $y>1+e-d$, where the dimensions are $d+2$ and $e+2$. At fixed positive temperature **no** delay protects any of the three individual books. `Dated.recurrent` proves the general obstruction for any weak optimum of a collinear competition in any adjusted window.

#### Why the square-root endpoint is included

At $n\beta_n\asymp\sqrt n$, the empirical contrast of distinct tied references is tight at a fixed date. Its successive values need not stay bounded. [`Basin.review_ae`](../RatiSLT/Disclosure/Critical.lean) proves the **same exact bill criterion through $r=1/2$**, including the strict logarithmic endpoint, without reference agreement. Fix the finite family and the integrable nonnegative costs. One event works for every positive prior multiplier, temperature calendar, review order, settlement map and reserve. For event probabilities `report_review_ae` also permits arbitrary unions chosen after seeing the data. `daily_ae` gives the four original trading equivalences.

The mechanism is a comparison with random factors $\exp(\pm\epsilon D_n)$, valid for **every** $\epsilon>0$ with a different deterministic or path-dependent prefactor. Here $D_n$ is the squared standardized count error in Section 14. Over the block ending at $N$, use the largest squared partial sum up to $N$ divided by $4N$. The [maximal inequality](../RatiSLT/Phase/Concentration.lean) gives this quantity a uniform exponential tail. It controls $D_n$ at both issue and review with one constant depending on the allowed stretch. Take $\epsilon$ small enough that the amplified upper bill has finite expectation whenever the deterministic bill is finite. Conversely a nonsummable bill still diverges almost surely after the random suppression, by the lower test of Section 13. Rational cuts in the two ordered exponents, together with any attained endpoints, make these conclusions simultaneous. This argument tolerates irregular cost-weighted sublevel volumes.

#### Above the square-root scale

For $1/2<r<1$ the loss term again wins off ties. **There can be several different relevant penalty scales at the minimum loss.** Group components by equality of their reference log likelihoods $q$-almost everywhere. Within each group the champion has the smallest $\lambda$, then largest $m$. Across groups use vertices of the convex hull of these log likelihoods modulo almost-sure equality. On a line these are exactly the two extreme slopes, including every component at a repeated extreme.

[Dominance](../RatiSLT/Phase/Dominance.lean) characterizes vertices by a property of the empirical walk. On any prescribed sequence of late intervals $[s_k,t_k]$ with bounded $t_k/s_k$, a vertex beats every distinct tied reference by at least $\sqrt n$ in cumulative log likelihood throughout infinitely many intervals, almost surely. The joint Gaussian gives a large enough simultaneous lead at the start, even at singular covariance. A maximal inequality protects it until the end. Conversely even one such lead on supported data precludes a convex representation by the other references.

[VertexMarket](../RatiSLT/Analytic/VertexMarket.lean) gives two consequences.

- `vertex_itinerary` realizes every infinite sequence of visible phases. Given arbitrary positive integer factors $b_k$, it finds disjoint intervals $[n_k,b_kn_k]$. Throughout each interval the posterior approaches the distribution of the chosen phase, uniformly in the date as $k\to\infty$. This distribution is supported on the winning reference's champions, with masses proportional to $v_i A_i$ for prior multiplier $v_i$ and leading Laplace amplitude $A_i$. The same dates work for all positive multipliers and adaptive power calendars above the boundary. The convergence rate can depend on those choices.
- `vertex_review_ae` gives an exact market criterion when all minimum-loss references are vertices. Keep the positive reserve condition. Test the cost in component $i$ at $(\lambda_j+x,m_j-1+y)$ with $j$ a champion of **its own** reference. A strictly higher-loss component is exempt. For a fixed family, costs and power, this holds simultaneously over priors, schedules, exposure orders and reserves. Only the denominators need volume laws.

For the converse, take the blocks won by one vertex. Every deterministic divergent nonnegative series still diverges on these blocks almost surely, by finite-permutation invariance and a uniform positive lower probability. The simultaneous cut argument handles all bill exponents. The reference-specific test remains necessary even when there are interior references. Passing at their own scales is sufficient for interior contributions. Necessity there remains open in general.

`Excursion.review_transition` places both regimes on the same stream. For each endpoint in the three-basin experiment the Section 17 thresholds above hold precisely up to and including $r=1/2$. For $1/2<r<1$ **no** settlement policy protects even a buy-only book priced by either endpoint's share. In general, at a vertex, a safe delay with positive reserve exists exactly when a rival has lower loss or better pole data at the same reference.

### 18. Which limiting odds can temperature changes produce?

[Power](../RatiSLT/Analytic/Power.lean) treats $s_n=n\beta_n\sim c n^r(\log n)^d$ with $r,c>0$. For the pathwise analytic estimate require $\beta_n\log n$ to have a finite limit. The free-energy expansion with prior shift $v_i$ is

$$
 s_n\widehat L_{n,i}+r\lambda_i\log n
 -(m_i-1-d\lambda_i)\log\log n + u_i+o(1),\qquad
 u_i=\lambda_i\log c-(m_i-1)\log r-\log A_i+v_i.
$$

Here $\widehat L_{n,i}$ is the empirical reference loss. Assume the optimal reference log likelihoods lie on a line as in Section 15, $\beta_n\sqrt n/\log n\to\infty$ and $(\beta_{n+1}/\beta_n-1)\log n\to0$. These conditions include $\beta_n=c n^{r-1}$ for $1/2<r<1$. Then `OnLine.smooth_clusters` gives the exact posterior cluster set. Use the mixture formula of Section 15 with the displayed coefficients. The change of window coordinates $(z,w)\mapsto(rz,w+dz)$ preserves the optimal faces. Every limit can be approached over arbitrarily long consecutive runs. If all phases are exposed, only adjacent edges occur and every point of them occurs.

This also classifies interior references for unrestricted disclosure latency. With a positive reserve, a delay making the share safe exists exactly when the phase **cannot even tie** for the best profile in any window. In the three-basin experiment every phase defeats every delay for all these powers. This includes the middle reference even though its probability of winning at a specified large date vanishes.

#### Exact adjustment radius

Take two distinct slopes at minimum loss. Order them by the first differing penalty so the leading gap $F_j-F_i$ before reference fluctuations has positive coefficient $L$. Let $T_n$ be its scale.

| Comparison | $T_n$ | $L$ |
| --- | --- | --- |
| $\lambda_i<\lambda_j$ | $\log n$ | $r(\lambda_j-\lambda_i)$ |
| $\lambda_i=\lambda_j$, $m_i>m_j$ | $\log\log n$ | $m_i-m_j$ |

Change the temperature to $\beta_n(1+\alpha_n/T_n)$ with $|\alpha_n|\le\delta$. As elsewhere, only the late positive temperatures matter. Subtract $u_j-u_i$ from the log posterior odds in favor of $i$. On one event of probability one, `OnLine.attainable_iff` classifies the possible sets $S$ of **finite subsequential limits** of these centered log odds. A set is attainable exactly when it is closed and

$$\forall x\in\mathbb R,\quad \exists y\in S,\quad |x-y|\le L\delta.$$

At a finite limit of either the original or adjusted odds on the log scale, the change is $-L\alpha_n+o(1)$. The original odds visit every finite log level by the [walk crossing theorem](../RatiSLT/Phase/Passage.lean). For the converse take $X_n$ equal to the unshifted profile gap minus the observed contrast term. Set $\alpha_n=(X_n-\operatorname{nearest}_S X_n)/L$. This rule uses only the sample prefix for a given baseline schedule and works for all prior shifts. The nearest point need not be unique. `OnLine.rigidity` shows that smaller adjustments preserve every finite limit, including at equal pole data where the profile gap is identically zero. None of these statements requires a measurable selection from arbitrary sets of trajectories.

### 19. What happens at the square-root scale?

Fix a finite observation alphabet with true law $q$. Allow arbitrary finite families of singular basins, possibly of different dimensions. The data need only be iid. Write $\ell_i$ for the log likelihood at the reference in basin $i$, $A_i>0$ for its [Wat09, Theorem 7.1(1)] Laplace amplitude, $v_i$ for an additive free energy shift and $s_n=n\beta_n$ for effective sample size. In [Critical.lean](../RatiSLT/Analytic/Critical.lean), `PowerPath.expand` gives

$$
F_{i,n}+v_i
 =s_n L_i+\lambda_i\log s_n-(m_i-1)\log\log s_n
   -(\log A_i-v_i)-\langle \beta_n\sqrt n\,Z_n,\ell_i\rangle+o(1).
$$

Here $Z_{n,x}=2(N_n(x)-nq_x)/\sqrt n$ and $\langle z,f\rangle=\sum_x z_x f(x)/2$. The factor of two matches the concentration bound. The expansion holds on one event for every basin and every power calendar $s_n\asymp n^r$, $0<r<1$, including data-dependent calendars. Each choice has its own vanishing error.

Let $C$ minimize $(L_i,\lambda_i,-m_i)$ lexicographically. Define $G_v(z)$ by normalizing the weights

$$
w_i(z)={\bf1}_{i\in C}\, A_i\,\exp(\langle z,\ell_i\rangle-v_i).
$$

| Effective size | Pathwise conclusion |
| --- | --- |
| $s_n\asymp n^r$, $0<r<1/2$ | `subcritical` gives convergence to $G_v(0)$, even at distinct reference distributions. |
| $s_n\asymp\sqrt n$ | `tracks_critical` gives a vanishing difference from $G_v(\beta_n\sqrt n\,Z_n)$. Arbitrary bounded adaptation is allowed, with the multiplier bounded away from zero. |
| $s_n/\sqrt n\to c>0$ | `critical_clusters` identifies all limit mixtures. `critical_recurrent` gives arbitrarily late intervals $[n,n+\lfloor\delta n\rfloor]$ inside any neighborhood of any such mixture, with $\delta>0$ depending on the neighborhood. |

[Sampling.lean](../RatiSLT/Phase/Sampling.lean) obtains the joint Gaussian limit $Z$ from the vendored empirical process. Its support is $H=\{z:\sum_x z_x=0,\ z_x=0\text{ if }q_x=0\}$. The upper bound $Z_n=O(\sqrt{\log\log n})$ preserves the multiplicity tie-break at the critical endpoint. To prove long visits, first enter a small ball with positive limiting probability. A maximal inequality on independent future observations keeps the normalized counts inside a larger ball over the required interval. The exchangeability zero-one law and a countable basis give simultaneous recurrence.

For a continuous rule $a$ bounded above and away from zero, if $\beta_n\sqrt n-a(Z_n)\to0$ **in probability**, `controlled_weak` gives weak convergence of the whole empirical posterior to $G_v(a(Z)Z)$. This permits estimation on the training sample. Its support is $\overline{G_v(H)}$, independent of $a$, because $z\mapsto a(z)z$ covers each ray. When the error vanishes **along the path**, `support_recurrent` equates this support with both the cluster set and the set of mixtures recurring on long intervals. Convergence in probability of the feedback error alone does not give this pathwise conclusion.

[GibbsFamily.lean](../RatiSLT/Phase/GibbsFamily.lean) removes the closure operation. Select any $y,z\in H$. Keep the maximizers of $\langle y,\ell_i\rangle$ in $C$ and renormalize $w_i(z)$ on those labels. These are exactly the attainable limits. `Gibbs.closure_iff` proves this for arbitrary affine log weights on finite labels. It lifts limiting log odds on positive entries by a linear right inverse and subtracts that lift to find a direction exposing exactly the positive entries. Compare [Rauh, Kahle and Ay, Theorem 4 and Proposition 8](https://arxiv.org/abs/0906.5462) on discrete exponential families.

#### Stable observables under arbitrary bounded feedback

Group the champions by equality of $\ell_i$ almost everywhere under $q$. For any real payoff $g$, `stable_iff` gives the following equivalence for **every** calendar $s_n\asymp\sqrt n$.

$$
\sum_i P_{i,n}g_i\longrightarrow L
\quad\Longleftrightarrow\quad
\forall\text{ classes }J,\quad
\frac{\sum_{i\in J} A_i e^{-v_i}g_i}{\sum_{i\in J} A_i e^{-v_i}}=L .
$$

A single class violating the equality forces repeated intervals of positive relative length outside a fixed neighborhood of $L$ (`departures_iff`). Even interior references matter. A controller avoiding long departures would have to attain $L$ at some bounded positive rescaling of each recurrent input. On a ray separating all distinct references this gives zeros of an exponential polynomial arbitrarily far out. The largest remaining exponent forces its coefficient to vanish. Thus every class must have the same conditional mean.

The complete vector converges exactly when all champions have the same reference. Through the critical power, a posterior share admits a safe delayed disclosure schedule with positive reserve exactly when its basin is outside $C$ (`sqrt_delay_iff`). In [EmpiricalMarket.lean](../RatiSLTExamples/EmpiricalMarket.lean), `critical_conflict` gives two oppositely misspecified signal models with identical pole data. Every nonconstant basin report loses stability at the endpoint. For the different three-basin experiment, `middle_limit` gives almost sure concentration on the hidden middle basin through power $1/2$. Above that power `power_curve` gives both adjacent edges for smooth power cooling.

### 20. Readers of a public training stream

[Phase/Synchrony.lean](../RatiSLT/Phase/Synchrony.lean) and [Analytic/Readers.lean](../RatiSLT/Analytic/Readers.lean) fix one public iid stream. The hidden state selects a fitted family and a readout. At date $n$ each reader gets a fresh panel of conditionally independent noisy posterior draws. A decoder can depend on the public stream, the reader and the date. No reports from earlier dates need to be retained. Panel sizes may vary between one and any fixed finite bound.

Two states have persistent overlap for a reader iff there are sources $i,j$ capable of the same report for which $p_{x,n}(i)p_{y,n}(j)$ fails to tend to zero. This follows from the finite affinity inequalities and tensorization. The product is itself a Gibbs law with additive energies. This gives the following graph on an arbitrary state space, on one event of probability one.

- For $nβ$ comparable to $n^r$ with $0<r≤1/2$, connect the two states if the report can come from a champion in each state. Standardized counts return near zero along the same sequence for every reader. This works even for different adaptive clocks and arbitrary reference geometry.
- For a smooth large clock as in §18 and minimum-loss references on a common line per reader, connect them if the two sources can both be optimal at **one and the same** window $(z,u)$. Within each state the tilted comparison minimizes loss, then $λ_i-a_i z$, then maximizes $m_i-1+a_i u$. Here $a_i$ is the slope of the log reference density. All nondegenerate centered directions enjoy the required recurrence simultaneously.

Take connected components across the readers. This is exactly `CommonRecovery.learnablePart`. The zero window gives every edge in the first graph. For finite labels on finite states, cooling creates a learnable label precisely if it separates some edge in the second graph and none in the first. The partition itself changes only when an extra edge joins two different components (`Readers.unchanged_iff`).

In `Excursion.erasure_transition` a bit is erased by one endpoint of the three-basin family of §15. Above the transition each endpoint can dominate. If the two bits use opposite endpoints for erasure, the exposed middle prevents simultaneous erasures of positive limiting probability, so the bit is learnable. If they use the same endpoint, repeated erasure precludes learning. Through the square-root scale the bit is recoverable in both encodings.

### 21. Repeated posterior reports with the training sample hidden

[Phase/Panels.lean](../RatiSLT/Phase/Panels.lean) draws the sample once. The report law for state $x$ is

$$
\int \big[(1-G_n(\omega))\nu+G_n(\omega)Q_x\big]^{\otimes N_n}\,dP(\omega).
$$

The reader sees this panel only. Conditional on the sample, each report uses a fresh posterior draw. The gate probability $G_n$ is the posterior mean of the chance of reporting from the signal law $Q_x$ instead of the background $\nu$. Integrating separately inside each factor would remove the dependence caused by the shared sample.

Suppose $G_n/s_n\to c>0$ in probability and $s_n\to0$ deterministically. No uniform integrability of these ratios is needed. For distinct signal laws, `Tracks.separates_iff` classifies separation in total variation.

| Where two signal laws differ | Necessary and sufficient for separation |
| --- | --- |
| On some letter $y$ with $\nu(y)=0$ | $N_ns_n\to\infty$ |
| Only on letters with $\nu(y)>0$ | $N_ns_n^2\to\infty$ |

There is no separation for identical laws. These tests include shared nonzero signal probabilities on background zeros. The proof bounds the conditional Hellinger affinity under a common training draw for necessity. For sufficiency the decoder uses one centered frequency. Its conditional variance has the smaller order on a background zero. Each reader may have its own gate, panel size and output alphabet. If one reader fails the first test, only constant labels are shared. If all pass only the first, the common learnable part is precisely the common part of the restrictions $Q_x|_{\{\nu=0\}}$. If all pass the second, it is the common part of the full signal laws.

[Analytic/Panels.lean](../RatiSLT/Analytic/Panels.lean) derives the scale from the empirical evidence. Let $i,j$ lead the denominator and numerator among components of positive weight. Put $t_n\sim nβ_n\to\infty$ with $β_n\to0$, allowing adaptive temperature with these limits in probability. For the relevant pairs, require

$$
nβ_n(\widehat L_{n,j}-\widehat L_{n,i})-t_n(L_j-L_i)\to0
\quad\text{in probability}.
$$

It holds for equal references at all such schedules. The iid CLT also gives it when $β_n\sqrt n\to0$ and the log contrast has a second moment, with either equal losses or $nβ_n-t_n\to0$. Strictly higher-loss alternatives within a sum need only a law of large numbers. With $A$ from §14 and $\Delta$ denoting numerator minus denominator,

$$
s_n=e^{-t_n\Delta L}t_n^{-\Delta\lambda}(\log t_n)^{\Delta m},
\qquad
\frac{Z_{\rm num}/Z_{\rm den}}{s_n}\ \longrightarrow\
\frac{\sum_{k\sim j}u_k A_k}{\sum_{\ell\sim i}v_\ell A_\ell}
\quad\text{in probability}.
$$

Here $\sim$ means agreement in all three profile coefficients within that sum. `Anchor.ratio` allows arbitrary finite families and nonnegative weights. `gate_tilt` and `gate_component` identify the query with a bounded tilted cost or an actual posterior share. `Tilt.cost_limit` gives the leading constant for the single-basin tempered posterior mean. When the denominator has the better profile, the table applies. In particular, for $\log N_n=a t_n+b\log t_n+d\log\log t_n+O(1)$ compare $(a,b,d)$ lexicographically against $(\Delta L,\Delta\lambda,-\Delta m)$ or twice that vector. Strict excess is required.

In `Excursion.hidden_panel` the right endpoint in §15 competes with the middle. At subcritical effective size its rate is $t^{-1/3}(\log t)^{e-d}$. The two widths must grow faster than $t^{1/3}(\log t)^{d-e}$ and $t^{2/3}(\log t)^{2(d-e)}$ respectively.

### 22. Selection and observation under reference noise

For any deterministic inverse temperatures $b_n$ bounded above with $t_n=n b_n\to\infty$, write

$$
S_j(t)=t L_j + \lambda_j\log t-(m_j-1)\log\log t,\qquad
s_{ji,n}=
\begin{cases}
1 & \operatorname{Var}_q(\ell_j-\ell_i)=0,\\
1+b_n\sqrt n & \text{otherwise}.
\end{cases}
$$

Here $\ell_i$ is the reference log likelihood and each contrast with $i$ has finite variance. A constant contrast may have nonzero mean. Each reference must be integrable. Define the margin

$$
M_{ji,n}(d)=\frac{d_n+S_j(t_n)-S_i(t_n)}{s_{ji,n}}.
$$

[Analytic/Margins.lean](../RatiSLT/Analytic/Margins.lean) gives a single bound on the error after retaining the empirical reference fit. For each local model, almost surely at every $n>0$ and every $\beta>0$ with $t=n\beta\ge T$,

$$
|F_{j,n}(\beta)-t\widehat L_{j,n}-S_j(t)+tL_j|\le C+\beta D_n/2,
\qquad D_n=O_p(1).
$$

The proof takes a fixed slope slack of $1/2$ in the normalized evidence sandwich and keeps the random additive slack separately. The tight expansion therefore extends to data-dependent $O_p(1)$ temperatures with $t\to\infty$ in probability. The next two equivalences use deterministic temperatures, including oscillating schedules.

- **Selection.** With energy offsets $v_{j,n}$, posterior mass on $i$ tends to one in probability iff $M_{ji,n}(v_j-v_i)\to+\infty$ for every $j\ne i$ (`schedule_selection`). Arbitrary extra tight adjustments are allowed in `select_iff`. The offsets can encode time-dependent priors or deterministic misspecification penalties.
- **Observation.** Let $G_n$ be the actual pooled posterior share of $i$ with fixed positive prior weights. For $N_n\to\infty$ reports, testing $(1-G_n)\nu+G_np$ against $\nu$, using one hidden sample for the panel as in §21, succeeds iff $p\ne\nu$ and $M_{ji,n}((\log N)/k)\to+\infty$ for every $j$ (`detect_iff`). Here $k=1$ for a novel letter and $k=2$ otherwise.

[Phase/Margins.lean](../RatiSLT/Phase/Margins.lean) uses a nondegenerate scalar CLT only for the contrasts of positive variance. Every fixed Gaussian upper tail has positive probability. A bounded advantage in units of reference noise therefore cannot give reliable selection. In [Phase/Detection.lean](../RatiSLT/Phase/Detection.lean), `background_iff` needs no concentration or convergence assumption on $G_n$. Divergence of $N_nG_n^k$ in probability is necessary by conditional affinity and sufficient by a deterministic lower quantile test. More general pairs with a separating linear statistic through the background have the same criterion under the stated second moment conditions (`direction_iff`).

If $i$ minimizes population loss and at least one tied competitor has a different reference, both observation thresholds coincide when $b_n\sqrt n\gg\log t_n$. For either kind of nontrivial signal the exact requirement becomes $\log N_n/(b_n\sqrt n)\to+\infty$. This applies to every component of the triple in §15 (`Excursion.hidden_above_log`). For fixed positive temperature even $\exp(C\sqrt n)$ reports for a fixed $C>0$ are insufficient. The distinction from the polynomial widths in §21 comes entirely from the training likelihood fluctuations.

### 23. Why a pool can win when none of its members wins

[Analytic/Pooling.lean](../RatiSLT/Analytic/Pooling.lean) compares arbitrary finite pools $D,E$ of local models on the same observations. Write $Z_D,Z_E$ for the sums of their empirical evidences, including positive prior weights. Fix one opponent $i\in D$. For $j\in E$ let

$$
f_j=\ell_j-\ell_i-\mathbb E_q(\ell_j-\ell_i),\qquad
a_{nj}=d_n+S_i(t_n)-S_j(t_n),\qquad
s_{nj}=b_n\sqrt n\,\mathbf 1_{\{f_j\ne 0\text{ in }L^2(q)\}}.
$$

Use the integrability and clock hypotheses of §22 for these cross-pool contrasts. Call $z\in\mathbb R^E$ feasible when every linear relation $\sum_j w_j f_j=0$ almost surely implies $\sum_j w_j z_j=0$. There is no independence assumption between the local log likelihoods.

**Exact comparison.** The ratio $e^{d_n}Z_E/Z_D$ tends to infinity in probability iff, for every $i\in D$, every feasible $z$, and every $\delta>0$,

$$
\max_{j\in E}\{a_{nj}+s_{nj}(z_j+\delta)\}\longrightarrow+\infty.
$$

This is `pool_comparison`. With time-varying weights $u_{nj}$ in $E$ and $v_{ni}$ in $D$, add $\log u_{nj}-\log v_{ni}$ to $a_{nj}$ (`moving_comparison`). The weights need only be eventually positive. At $d=0$ the theorem tests concentration on one side of a disjoint union. Swapping the two pools tests the opposite phase. When $E$ is a subfamily of $D$ with inherited weights, $Z_E/Z_D$ equals the posterior probability of that event. Using $d_n=(\log N_n)/k$ gives the exact hidden-panel test against background (`pool_detection`).

[Phase/Pooling.lean](../RatiSLT/Phase/Pooling.lean) proves the support test for any joint weak limit with atomless active marginals. Normalize a moving inequality $a+sy<M$ to $v+(1-|v|)y<0$ with $v\in[-1,1]$. Zero slopes use the two endpoints. Subsequential limits of these normalized coefficients exist even for oscillating priors. The boundary ties have probability zero. The positive slack $\delta$ allows singular supports on which opposite coordinates meet at a tie. The vendored empirical process and `Gaussian.support_iff` turn feasible directions into precisely the Gaussian support.

**Tied losses above the logarithmic crossover.** Suppose every $j\in E$ ties $i$ in population loss, $d_n\ge0$ eventually, and $b_n\sqrt n\gg\log t_n$. The test for this opponent reduces to three alternatives (`AboveLog.cover_cases`). At least one must hold.

1. A convex combination of the nonzero centered contrasts vanishes almost surely. Equivalently the opponent's reference log likelihood lies in the convex hull of the other, distinct references modulo almost sure equality.
2. A fixed matching reference has $a_{nj}\to+\infty$.
3. $d_n/(b_n\sqrt n)\to+\infty$.

The first alternative follows from convex separation. In its absence there is a feasible direction strictly adverse to every noisy component. Scaling this direction makes the single-component margin test necessary. In the normal-crossing triple, the two endpoints cancel about the middle. Thus **every diverging panel size** detects a nontrivial signal gated by their union. Each individual component still requires the larger width in §22 (`Excursion.endpoint_pool`).

### 24. What decides a complete tie at positive temperature?

A separate weak limit for each local remainder leaves a real ambiguity. For instance two copies of the same basin always split in their prior ratio. Giving the copies independent random remainders could predict a fluctuating split. [Field](../RatiSLT/Analytic/Field.lean) resolves this by putting all the resolved cubes and all reference statistics on one disjoint union. The empirical process CLT on that union fixes every mixed covariance from the common observation law. The individual stochastic integral estimates hold for any continuous version of the corresponding chart process.

Write $G$ for the resulting centered Gaussian field. For each basin $i$ choose its resolved likelihood quotients $a_i$ and let $\mathcal I_i$ be the vendored positive limiting chart integral. With a reference basin $o$ set
$$
Z_i=G(\log p_i^*-\log p_o^*),\qquad
R_i=-\log \mathcal I_i(\beta,-G(a_i)).
$$
The first coordinate is the limit of the centered log likelihood ratio sum divided by $\sqrt n$. The second is the limit after subtracting $n\beta_n\widehat L_{ni}+\lambda_i\log n-(m_i-1)\log\log n$ from the actual free energy. The joint theorem `coupled` allows a distinct adaptive inverse temperature in each basin, converging in probability to its own positive constant. It also allows arbitrary square-integrable scalar statistics.

[Selection](../RatiSLT/Analytic/Selection.lean) uses a common $\beta_n\to\beta>0$ in probability, integrable log references and square-integrable contrasts against one anchor. Each basin needs the ordinary analytic assumptions. There is no restriction to a finite observation alphabet. For fixed prior masses $e^{-v_i}$, `full_limit` and `fixed_posterior` give the following weak law.

1. Keep the smallest population losses.
2. Among those keep the largest $Z_i$. A tie here between distinct optimal log references has probability zero.
3. On the remaining face minimize $\lambda_i$, then maximize $m_i$. Call the final set $S$.
4. Give $i\in S$ mass proportional to $\exp(-v_i-R_i)$ and zero elsewhere. In the same limit the total free energy minus the best empirical score $\min_i\{n\beta_n\widehat L_{ni}+\lambda_i\log n-(m_i-1)\log\log n\}$ is $-\log\sum_{i\in S}\exp(-v_i-R_i)$.

The benchmark excludes the fixed prior adjustment so that the order-one term includes its normalization. The field selecting $S$ also supplies the integrals on $S$. No conditional independence is assumed. For deterministic schedules `fixed_recurrent` makes every point of the posterior's weak support a subsequential limit almost surely on one iid stream. The recurrent excursions of §15 show why the reverse inclusion needs more information.

**Nested temperature windows.** The same theorem admits prior log masses
$$
n\beta_n d_i+\sqrt n\,u_i+\log n\,p_i+\log\log n\,q_i+w_i.
$$
In descending order of scale, maximize $\beta(d_i-L_i)$, $\beta Z_i+u_i$, $p_i-\lambda_i$ and $q_i+m_i-1$. Use $w_i-R_i$ as the terminal log weight. To hold the prior schedule fixed at a design value $\beta$, replace $\beta_n$ in the prior by $\beta$. If
$$
n(\beta_n-\beta)=s\sqrt n+t\log n+r\log\log n+c+o_P(1),
$$
`TiltProfile.crossing` gives the resulting posterior law by subtracting $(s,t,r,c)d_i$ from $(u_i,p_i,q_i,w_i)$. This includes misspecified equalities of adjusted population losses. Shifts of size $1/n$ can still change the split after all four faces are fixed.

The [finite hierarchy theorem](../RatiSLT/Phase/Selection.lean) works for any finite list of separated diverging scales. It needs limiting coefficient ties to be exact sample ties almost surely. A vanishing difference in a leading coefficient could otherwise dominate the next scale. For the Gaussian layer `exact_reference_ties` verifies this from the scalar iid CLT and the zero-variance identity, even when two misspecified log references differ by a constant.

### 25. Which singularities have a Gaussian WBIC correction?

[Correction](../RatiSLT/Analytic/Correction.lean) proves the fluctuation in [Watanabe (2013), Theorem 4](https://www.jmlr.org/papers/v14/watanabe13a.html) and sharpens Corollary 2. Fix a basin, let $t=n\beta$, and use the same iid data at every temperature. Assume $\beta\to0$ in probability and $\Pr(\beta\log n\ge c)\to1$ for some $c>0$. The power may be chosen after seeing the data. These conditions include $a/\log n$ for every $a>0$ and the fitted optimal power.

Write $\widehat L_n$ for the empirical loss at the reference, $A$ for the population Laplace amplitude and $S(t)=t^{-\lambda}(\log t)^{m-1}$. There is one centered, square-integrable function $h$ of an observation. With $H_n=n^{-1/2}\sum_{i=1}^n h(X_i)$,

$$
\begin{aligned}
W_n(\beta)-n\widehat L_n &= \lambda/\beta-H_n/\sqrt\beta+O_p(1),\\
nG_g(\beta)&=\lambda/\beta+H_n/\sqrt\beta+O_p(1),\\
F_n(\beta)&=t\widehat L_n-\log S(t)-\log A-2\sqrt\beta\,H_n+O_p(\beta).
\end{aligned}
$$

The first line is the extensive Gibbs training excess. The second uses the population excess under the **empirical posterior**. The signs imply cancellation when the two are averaged. For every positive date $H_n$ has variance $\operatorname{Var}_q h$, and it converges in law to the centered Gaussian of that variance. For measurable adaptive schedules `wbic_clt` also gives the Gaussian limit of the centered, $\sqrt\beta$-scaled observed training excess. The paper's normalization is $U_n=-H_n/\sqrt{\lambda/2}$.

**What determines the variance?** [Radial](../RatiSLT/Analytic/Radial.lean) integrates over the essential primary faces with the weights from the resolution. Write $T$ for this positive linear functional. On a chart with half-monomial $z=u^k$ the log density ratio factors as $z\,a(x,u)$, with $E_q a=z$. [Moments](../RatiSLT/Analytic/Moments.lean) and [Influence](../RatiSLT/Analytic/Influence.lean) give

$$
A=\Gamma(\lambda)T(1),\qquad
h(x)=\frac{\Gamma(\lambda+1/2)}{2\Gamma(\lambda)}
\frac{T(z-a(x,\cdot))}{T(1)}.
$$

`bounded_iff` characterizes a bounded-in-probability remainder after subtracting just $\lambda/\beta$ by $h=0$ almost surely. For two basins the corresponding difference stays bounded exactly when $h_1=h_2$ almost surely. In particular two choices of resolution give the same $h$ up to null sets. Equal marginal variances by themselves say nothing about this cancellation.

[Realizable](../RatiSLT/Analytic/Realizable.lean) proves the strict bound

$$
\operatorname{Var}_q h\ \le\ \frac{\Gamma(\lambda+1/2)^2}{2\Gamma(\lambda)^2}<\frac{\lambda}{2}.
$$

It suffices that each likelihood ratio $e^{-f(X,w)}$ be integrable with expectation at most one. This follows from realizability at the reference for densities with a common dominating measure. Fatou's lemma applied to $(e^{-za}-1+za)/z^2$ gives $E_q a^2\le2$ at **every** zero of the monomial. Positivity of $T$ then gives the first inequality. The strict second inequality follows by integrating $(\sqrt x-\sqrt\lambda)^2$ against the unnormalized Gamma density. We require no exponential envelope for the chart quotient.

**Why the remainder is bounded.** The quantitative radial estimate handles signed insertions with pullback $K^p a$. Their normalized moments have leading coefficient $\Gamma(\lambda+p)T(a)$ with uniform $O(1/\log t)$ error under the chart bounds. [Perturbation](../RatiSLT/Analytic/Perturbation.lean) uses $p=0,1/2,1,3/2$ and the relative deviation bound from §14. The Taylor error is bounded by a constant times $\beta e^{-tK/2}$ under the prior. This controls both Gibbs numerators and the random denominator with a common scaled error $O(\beta+1/\log t)$. The sample event is independent of the proposed temperature. These stochastic conclusions are in probability. [Section 36](#36-what-remains-at-order-one-in-wbic) identifies the complete order-one term.

**Calibration through multiplicity.** Put $L=\log n$ and $\Phi=\int_W\varphi$. For **any** proposed power $b$, `calibration_iff` proves

$$
 W_n(b)-F_n(1)-\log\Phi=O_p(1)
 \quad\Longleftrightarrow\quad
 b^{-1}=L+\frac{H_n}{\lambda}\sqrt L-\frac{m-1}{\lambda}\log L+O_p(1).
$$

The left side already forces $bL\to1$ by §14. This applies to the exact root $\beta_*$, yielding $\sqrt L(\beta_*L-1)+H_n/\lambda\to0$ in probability. Even when the Gaussian term vanishes, multiplicity can still force a diverging $\log L$ correction.

### 26. How much does a measured crossing move?

[Crossing](../RatiSLT/Analytic/Crossing.lean) measures the crossing of two **empirical** free energies at a vanishing inverse temperature. Let $d=L_B-L_C>0$. Assume both reference log likelihoods are integrable and their difference has a finite second moment. The reference distributions may both be misspecified. Sample both basins on the same data.

Choose a nominal power $b$ as in §25. For each basin set a log weight
$$
w_i=nbL_i-\log S_i(nb)-\log A_i.
$$
Add $\eta=O_p(b\sqrt n)$ to $w_B$. Hold the weights fixed while varying the power $t$. This design compensates the leading disadvantage of $B$. In general the weights change with $n$ and may use the data. [The threshold construction](../RatiSLT/Phase/Crossing.lean) uses only rational probes and is measurable for measurable designs. With probability tending to one, the log odds $E(t)=(F_B(t)-w_B-\eta)-(F_C(t)-w_C)$ for $C$ over $B$ are strictly increasing on $[b/2,2b]$ and cross zero at a unique interior $b_*$. Other basins can change the two shares but preserve their ordering.

Set $Y_n=\sqrt n\,[d-(\widehat L_B-\widehat L_C)]$. The location satisfies
$$
 n d(b_*-b)=\eta+b\sqrt n\,Y_n+2\sqrt b\,(H_{B,n}-H_{C,n})+O_p(b).
$$
After subtracting $\eta$, divide by $b\sqrt n$ to see the reference shift. Subtract $b\sqrt n\,Y_n$ as well and divide by $2\sqrt b$ to see the singular correction. `crossing_clt` gives the joint Gaussian law in all directions. For coefficients $(u,v)$ the variance is that of $u(\log p_B^*-\log p_C^*)+v(h_B-h_C)$ under $q$. The second displacement can be absorbed into the $O_p(b)$ error exactly when $h_B=h_C$ almost surely.

Even for data-dependent probes $t$ in the interval with high probability, $E(t)\to a$ in probability iff $n(t-b_*)\to a/d$ in probability. Thus at power $b_*+s/n$ the pairwise odds tend to $\exp(ds)$. This describes the width of the transition separately from the fluctuations in its location.

At an **exact tie** of reference likelihoods, RLCT and multiplicity, choose prior weights proportional to $1/A_i$. The two posterior odds tend to one by §14. If the influences differ, `tie_half` gives limiting probability $1/2$ of each strict ordering for eventually positive powers. The distinction survives on the $\sqrt b$ scale even though it disappears from the limiting odds.

### 27. Detecting the Gaussian correction from the original model

Let $f(x,w)=\log(p^*(x)/p(x\mid w))$ and $K(w)=E_q f(X,w)$. [PopulationScore](../RatiSLT/Analytic/PopulationScore.lean) gives a formula on the original parameter space. For almost every $x$,

$$
 \frac{\sqrt t}{2}
 \frac{\int_W (K(w)-f(x,w)) e^{-tK(w)} \varphi(w)\,dw}
      {\int_W e^{-tK(w)} \varphi(w)\,dw}
 = h(x) + O_x(1/\log t).
$$

The error constant may depend on the observation. The proof uses the one-observation case of the vendored empirical process Lipschitz bound and the signed radial estimates from §25. This limit makes the cancellation test applicable without constructing a resolution by hand.

For example, let a finite nonempty family of maps $T_i$ preserve the prior measure and $K$. If
$$
 \left|\sum_i(K-f_x)(T_i w)\right|\le C_x K(w)
$$
for almost all observations and prior-almost every $w$, then $h=0$ almost surely. `Orbit.cancellation` uses the population Gibbs first moment $E_t[tK]\to\lambda$. The maps need neither form a group nor give exact cancellation.

**A sharp separation.** In [SignalParity](../RatiSLTExamples/SignalParity.lean), the monomial signal has powers $k_i+1$ and prior exponents $2r_i$. Write $g(\lambda)=\Gamma(\lambda+1/2)/(2\Gamma(\lambda))$. For every dimension in §10,

$$
 \operatorname{Var}_q h =
 \begin{cases}
  0 & \text{if any } k_i+1 \text{ is odd},\\
  2g(\lambda)^2 & \text{otherwise}.
 \end{cases}
$$

An odd power gives a sign-reversing reflection. For **any nonnegative analytic signal** in this family the two supported observations have opposite quotients of magnitude $\sqrt2$ on every zero face. The sign follows from nonnegativity of the signal. The exact magnitude follows by expanding the two likelihood ratios, whose sum is two. This attains the first variance inequality in §25, even in the presence of an additional positive loss offset.

[Watanabe (2013), equation (20) and Corollary 1](https://www.jmlr.org/papers/v14/watanabe13a.html) give a sufficient parity condition using a critical coordinate and a support condition in each essential chart. The reflection proof here also works at a **noncritical** coordinate. It gives an iff for this family and makes no assertion that the existential parity invariant of a general resolution is necessary for cancellation.

Starting with even powers, linearize one noncritical factor. The contributing coordinates, multiplicity, RLCT and prior stay fixed. The variance goes from $2g(\lambda)^2$ to zero. At equal loss the balanced pair exhibits the half-probability strict ordering in §26. With a positive constant gap $d$ the first shift is identically zero and $nd(b_*-b)/(2\sqrt b)$ has a nondegenerate limiting normal law. With sign-dependent positive offsets $\delta$ and $\gamma$, the two shifts have a joint Gaussian limit on a line. If $a=h_B(+)-h_C(+)$ and $y=[(\gamma_+-\delta_+)-(\gamma_- -\delta_-)]/2$, the limiting variance in direction $(u,v)$ is $(uy+va)^2$.

### 28. Recovering empirical evidence from two sublevel volumes

[Tauberian](../RatiSLT/Tauberian.lean) proves the converse to the vendored forward Laplace theorem. For a finite measure, a nonnegative measurable loss $K$, $C,\lambda>0$ and real $m$,

$$
\mu\{K\le\varepsilon\}\sim C\varepsilon^\lambda(-\log\varepsilon)^{m-1}
\quad\Longleftrightarrow\quad
\int e^{-tK}d\mu\sim C\Gamma(\lambda+1)S(t),\qquad
S(t)=t^{-\lambda}(\log t)^{m-1}.
$$

The proof is a Karamata argument. Tilt by one exponential and approximate continuous functions of $e^{-tK}$ by polynomials. This needs only the Laplace limits at integer multiples of $t$. The version for a moving loss allows small negative excesses, changing weights and arbitrary convergence filters.

[Sublevels](../RatiSLT/Analytic/Sublevels.lean) applies this to the **training sample itself**. In the regime of §14, $\beta\to0$, $t=n\beta\to\infty$, the conditional posterior CDF of $tK_n$ converges at every real threshold to the Gamma CDF with shape $\lambda$ and rate one. Let $b$ be the prior essential infimum of the scaled empirical negative log likelihood $tL_n(w)$ and $V_r$ the prior mass where $tL_n(w)\le b+r$. For $r>0$,

$$
b-tL_n(w_0)\longrightarrow0,\qquad
\frac{V_r}{S(t)}\longrightarrow \frac{A r^\lambda}{\Gamma(\lambda+1)}.
$$

Consequently $\widehat\lambda=\log(V_2/V_1)/\log 2$ recovers the RLCT, and

$$
\widehat F=b-\log\!\left(\Gamma(1+\widehat\lambda)V_1\right),\qquad
\widehat F-F_n\longrightarrow0.
$$

The estimates require neither a true reference nor the pole data. They use **exact** prior volumes and the essential minimum. Convergence holds in probability on general observation spaces, including data-dependent powers. The finite-alphabet strong law holds simultaneously for all basins and schedules with $\beta\log n$ converging to a finite limit and $n\beta$ diverging. In finite competition the multiplicative error on *every* nonnegative posterior expectation tends to one uniformly over additive shifts of the energies, even for rare basins.

### 29. Which sublevel moments see a switch?

[LevelTrace](../RatiSLT/Analytic/LevelTrace.lean) treats signed observables $g$ pulling back to $K^p a$ on a resolution, $p\ge0$, with the bounds in §25. Write $T$ for the essential trace and $E_\varepsilon$ for prior expectation conditional on $K\le\varepsilon$. Applying the positive theorem to $|g|$ and $g+|g|$ gives

$$
\frac{E_\varepsilon g}{\varepsilon^p}
\longrightarrow \frac{\lambda}{\lambda+p}\frac{T(a)}{T(1)}.
$$

This includes a zero trace. Products add their orders. The scaled absolute mean tends to zero exactly when the scaled second moment does. For almost every $x$, the influence in §§25–27 equals

$$
g(\lambda+1)\lim_{\varepsilon\downarrow0}
  \frac{E_\varepsilon[K-f(x,\cdot)]}{\sqrt{\varepsilon}},
\qquad g(s)=\frac{\Gamma(s+1/2)}{2\Gamma(s)}.
$$

The shift by one converts the hard cutoff law into the exponential law. Equality of these limits with their respective factors is the cancellation criterion between two competitors. The [analytic signal family](../RatiSLTExamples/SignalParity.lean) has absolute mean at the positive outcome asymptotic to $\sqrt{2\varepsilon}\,\lambda/(\lambda+1/2)$ regardless of sign symmetry. An odd power can cancel the signed limit entirely.

### 30. The whole temperature diagram for fixed models and priors

Take two fixed basins with $d=L_B-L_C>0$, integrable reference log likelihoods and any fixed log prior advantage $r$ on $B$. Put $t=n\beta$ and let $Z_i(t)=\int \exp(-tK_i)\,d\mu_i$. The deterministic and measured log odds for $C$ over $B$ are respectively $G(t)-r$ and $G_n(t)-r$, with

$$
G(t)=td-\log Z_B(t)+\log Z_C(t),\qquad
G_n(t)=F_{n,B}(t/n)-F_{n,C}(t/n).
$$

Other competitors leave this pairwise comparison unchanged. [Diagram](../RatiSLT/Analytic/Diagram.lean) proves the following under the standing basin hypotheses.

* For **each** $r$ the set of population ties on $[0,\infty)$ is finite. Only finitely many $r$ give even one stationary tie. They are the critical values of $G$ on the ray.
* For every other fixed $r$, with probability tending to one the *entire* empirical list of ties has the same length, order and crossing directions. The corresponding $n\widehat\beta$ converge to the population locations. A simple tie at zero stays exactly at zero. The search uses countably many probes.
* Even at exceptional odds, the rankings agree with high probability **everywhere** outside prescribed neighborhoods of the population ties. The theorem makes no simple-root claim inside a window containing a tangency.
* On finite alphabets the pathwise version holds on one event for all basin pairs and all fixed shifts. The eventual horizon may depend on the pair, the shift and the tolerance.

[The proof](../RatiSLT/Phase/Diagram.lean) uses the resolved deviation bound to control the difference of each sample energy from its population curve by $o_p(1)|t|$, uniformly in $t$. Concavity controls derivatives by secants, including those to $t/2$ and $2t$ in the tail. Analyticity and $G'(t)\to d>0$ make the critical set finite. There is no global monotonicity assumption.

**Large prior advantage.** For all sufficiently large $r$ there is exactly one population switch $\tau(r)$ on the entire ray. There is also a deterministic $R$ such that with probability tending to one this is true of $G_n$ for *all* $r\ge R$ at once. Write $\widehat\tau=n\widehat\beta$ for the measured switch. Define

$$
C_i(t)=\lambda_i\log t-(m_i-1)\log\log t-\log A_i,\qquad
D(r)=r-C_B(r/d)+C_C(r/d).
$$

As $r\to\infty$, $d\tau(r)=D(r)+o(1)$. For any possibly data-dependent $r\to\infty$ in probability with $r/n\to0$, the sample formula is $(\widehat L_B-\widehat L_C)\widehat\tau=D(r)+o_p(1)$, using the empirical reference losses. The observed slope matters for absolute accuracy. For **any** diverging shift, including a superlinear one, $\widehat\tau/r\to1/d$. For all nonnegative powers, $G_n(n\beta)-r\to a$ in probability iff $n\beta-\widehat\tau\to a/d$. This gives the transition width even for powers that diverge.

### 31. Fluctuations of the global threshold

Continue with §30 and suppose the reference log-likelihood contrast $g=\log p_{B,0}-\log p_{C,0}$ lies in $L^2(q)$. Write $S_n f=n^{-1/2}\sum_{k\le n}(f(X_k)-E_q f)$. Exact population centering matters because the deterministic remainder in §30 can exceed the sampling noise.

[Displacement](../RatiSLT/Analytic/Displacement.lean) gives, for **any** diverging measurable log prior advantage $r$ (possibly adaptive),

$$
U_n=d\,\frac{\sqrt n}{\tau}(\widehat\tau-\tau)= S_n g+o_p(1).
$$

To expose the smaller effect of singularity, replace $d$ in $G$ by the observed reference gap and keep both population Laplace transforms. Call its high crossing $\tau_{\rm fit}$. If additionally $r/n\to0$ in probability, then

$$
V_n=d\,\frac{\widehat\tau-\tau_{\rm fit}}{2\sqrt{\widehat\tau/n}}
=S_n(h_B-h_C)+o_p(1).
$$

Here $h_i$ is the influence from §25. Every linear combination $aU_n+cV_n$ converges in law to a centered Gaussian of variance $\operatorname{Var}_q(ag+c(h_B-h_C))$. The fine displacement $V_n$ vanishes in probability **iff** the influences agree almost everywhere. This includes arbitrarily slowly growing $r$. The argument uses exact population integrals and needs no lower bound on $\beta\log n$.

### 32. How several fixed crossings fluctuate together

Let $t>0$ be any transverse crossing at log prior odds $G(t)$, with either sign of $G'(t)$. The losses may be equal. Write $\nu_{i,t}(dw)\propto e^{-tK_i(w)}\mu_i(dw)$ and

$$
R_{i,t}(x)=\int [K_i(w)-\log(p_{i,0}(x)/p_i(x\mid w))]\,d\nu_{i,t}(w),
\qquad g_t=g+R_{B,t}-R_{C,t}.
$$

[LocalSwitch](../RatiSLT/Analytic/LocalSwitch.lean) proves that the measurable local root $\widehat t$ from §30 satisfies

$$
G'(t)\frac{\sqrt n}{t}(\widehat t-t)= S_n g_t + o_p(1).
$$

The result assumes integrable reference log likelihoods and $g\in L^2(q)$. The relative variance bound gives the remaining square integrability by Fubini. An explicit Taylor bound at fixed $t$ controls the empirical exponential under the prior before taking logs.

The **whole vector** of normalized displacements at any finite list of such crossings, even across different pairs, converges weakly to a centered Gaussian with entries $\operatorname{Cov}_q(g_{t_i},g_{t_j})$ using each pair's own contrast. The same law works for every sufficiently small search radius. It can be singular. The proof uses the joint empirical process on the common observation space. Here the whole population Gibbs distributions matter, including parameters far from the minimum.

### 33. Expected evidence under the second-moment assumptions

The distinction between a typical sample and an average over samples matters even for a single phase. The vendored mean free energy theorem assumes fourth moments. [Uniform](../RatiSLT/Analytic/Uniform.lean) proves uniform integrability of the **squared** supremum of Wat09's empirical process under the local summable $L^2$ expansions. For each scalar coefficient, truncate the observation, use a fourth-moment estimate on the bounded part, and bound the discarded part by the $L^2$ contraction for centered independent sums. Minkowski's inequality on small events and dominated convergence for the coefficient series give the patch bound. A finite cover handles the entire field.

[Tempering](../RatiSLT/Analytic/Tempering.lean) applies this to both the resolved charts and the region away from the minima. In the notation of §14, one may take $D_n$ **uniformly integrable**. [Expectation](../RatiSLT/Analytic/Expectation.lean) then proves three results.

1. With an integrable reference log likelihood and deterministic $\beta_n\to\beta>0$,

   $$
   E F_{n,i}(\beta_n)=n\beta_n L_i+\lambda_i\log n-(m_i-1)\log\log n+c_i(\beta)+o(1).
   $$

   The constant is the expected negative log of the local stochastic integral from §24, independent of the rate at which $\beta_n$ approaches $\beta$. In particular, expected log odds diverge to $+\infty$ exactly when the corresponding deterministic score difference does, including arbitrary deterministic log prior charges.
2. For a finite family, the empirical free energy of the combined evidence differs from the minimum empirical score by a uniformly integrable bound, simultaneously for all common reweightings of the two calculations. In §24 this gives convergence of expectations of every continuous statistic of the posterior and the centered total free energy with at most linear growth in the latter. The same Gaussian field works for every tilt. Adaptive powers may converge in probability, provided that from some deterministic date they lie almost surely in a fixed compact subinterval of $(0,\infty)$. As in §24, the reference contrasts are square integrable.
3. At fixed $\beta>0$, choose any minimum-loss reference $a$. Write $Z_i$ for the centered Gaussian limit of the normalized log-likelihood contrasts against $a$ and $F_n^{\rm total}$ for the negative log of the sum of local evidences. Then

   $$
     \frac{n\beta L_a-E F_n^{\rm total}}{\beta\sqrt n}
       \longrightarrow E\max_{i:L_i=L_a} Z_i.
   $$

   This coefficient is **strictly positive iff** some optimal reference log likelihood differs from the anchor on a set of positive $q$-probability. The Gaussian maximum contains the zero coordinate of the anchor. A zero mean forces every tied coordinate to equal that maximum almost surely. The covariance identity and the equal-loss constraint give the converse. Thus even when expected *pairwise* log odds are ordered logarithmically, competition can lower expected *total* free energy at the square-root scale.

### 34. Which crossings can the same local singularities produce?

The number of crossings at fixed prior odds in §30 has no uniform bound from the loss, learning coefficient, pole order, amplitude and WBIC influence. Even keeping all of these fixed, one can prescribe arbitrarily many simple switches or contacts. This is a statement about the entire population evidence at effective sample size $t=n\beta$, including the prior far from the optimum.

Write $Y_i=L_i+K_i$, let $\nu_i$ be the pushforward of the prior by $Y_i$, and write $Z_i(t)=\int e^{-ty}\,d\nu_i(y)$. Suppose a finite family has common support points away from the optima with a finite accumulation point. **At equal optimal losses this is automatic**. [Analytic/Interpolation](../RatiSLT/Analytic/Interpolation.lean) uses the construction of a Hironaka atlas with chart weights positive at the origin. Along a short positive diagonal the chart has positive weight and monomial loss. Transport puts a whole right interval above each optimum into the support of its loss distribution.

For distinct $t_j>0$, any finite order $k$ and arbitrary numbers $z_{ijp}$, there are fixed new priors with equal total masses such that

$$
  (-Z_i^{\rm new})^{(p)}(t_j)-(-Z_a^{\rm new})^{(p)}(t_j)=z_{ijp}-z_{ajp}
  \qquad (0\le p\le k).
$$

The change multiplies each prior by $1+f_i(Y_i)$, with $f_i$ smooth, nonnegative, compactly supported and zero near $L_i$. The weighted sublevel measures are identical for all sufficiently small cutoffs, so both the amplitude and almost-everywhere influence in the unnormalized model are preserved. The new masses can be large. A common normalization has no effect on posterior odds.

[Phase/Interpolation](../RatiSLT/Phase/Interpolation.lean) proves this by showing that the vectors of exponential monomials $y^p e^{-t_jy}$ span the probe space on the common support. Analytic continuation and successive removal of the slowest exponential and highest polynomial degree give independence. Smooth bumps approximate evaluations. The convex cones of attainable increments therefore contain a common open set. A large common multiple of an interior vector absorbs the original evidence and all prescribed offsets. This is an exact existence proof.

Order zero gives the energy rankings. At a tie the derivative of the energy difference is $(z_{ij1}-z_{aj1})/Z_a^{\rm new}(t_j)$. When this vanishes, the second derivative has the same formula with index two. With integrable reference logs all strict rankings and simple switches occur simultaneously in the empirical diagram with probability tending to one. The search windows can be disjoint and arbitrarily small. Additional switches outside them are allowed. This gives no uniform lower bound on the sizes of the normalized posterior gaps.

[Reentry](../RatiSLTExamples/Reentry.lean) realizes the construction for two misspecified normal crossings of arbitrary dimensions, even signal powers and arbitrary prior orders. The signals have opposite signs. Every strictly positive offset and gap $0<c-a<-\tfrac12\log(3/4)$ works, since the loss ranges overlap. The reference losses are deterministic but the variance in §32 is positive at every time. For **every** sample of size $n>0$, the empirical log odds in favor of the positive signal exceed their population value at **all** $t>0$ exactly when true votes outnumber false votes. A balanced sample gives equality everywhere. Consequently the joint probability of winning any nonempty family of positive population ties tends to $1/2$, independently of how many ties are specified.

### 35. When a tie splits into two switches

Let the population free-energy difference satisfy
$G(t+u)-G(t)=a u^k+O(u^{k+1})$ at $t>0$, with $a\ne 0$ and $k\ge 1$. Every isolated analytic tie has this form. Set the extra log prior odds at $G(t)+\sigma z_n$ with $\sigma=t/\sqrt n$. The correction $z_n$ can depend on the data.

[Phase/Contact](../RatiSLT/Phase/Contact.lean) controls the **whole** of each sufficiently small fixed half-window. In direction $s=\pm1$ divide the gap by $a s^k$ and let $R_s$ be the supremum of rational distances with strictly negative normalized gap, or zero if none. This measurable statistic locates a switch whenever the side starts negative and has a single crossing. A uniform derivative bound prevents extra roots even near a flat contact.

[Analytic/Contact](../RatiSLT/Analytic/Contact.lean) proves this bound at order $O_P(n^{-1/2})$ on compact intervals, using the same assumptions as §32. For tight $z_n$,

$$
  \frac{R_s^k}{\sigma}
  = \left(\frac{Z_n+z_n}{a s^k}\right)_+ + o_P(1),
$$

where $Z_n$ is the normalized centered sum of the equilibrium contrast. If $z_n\to d$ in probability, the joint limit for any finite list of basins, times, directions and orders replaces $Z_n$ by the correlated Gaussian of §32 and $z_n$ by $d$. Thus the displacement scale in effective time is $n^{-1/(2k)}$. The distance theorem includes zero variance.

With positive variance, with probability tending to one **all** roots in the closed window are simple. Odd order gives exactly one. Even order gives two with limiting probability $\Pr((Z+d)/a>0)$ and zero with the complementary probability. At fixed prior odds these are both $1/2$. When the variance vanishes, these counts need additional information about smaller fluctuations.

For §34 the first unequal prescribed derivative at order $k$ gives $a=(z_{ijk}-z_{ajk})/(k! Z_a^{\rm new}(t_j))$. In [Reentry](../RatiSLTExamples/Reentry.lean) one can choose arbitrary positive orders and assign each even contact to either possible majority. With high probability exactly the contacts assigned to the winning majority split, and the other even contacts disappear. If any order is even, the two complementary configurations of counts in disjoint windows each have limiting probability $1/2$. This is a joint law for one sample and one fixed pair of misspecified singular models.

### 36. What remains at order one in WBIC?

Use $H_n$ and the positive face integral $T$ of §25. Let $\xi_n$ be the normalized sum of the centered observations $z-a(X_i,\cdot)$ on the resolution. Define

$$
Q_n=\frac{\lambda}{2}\frac{T(\xi_n^2)}{T(1)}-2H_n^2.
$$

This is half the variance of $\sqrt u\,\xi_n$ under an independent Gamma$(\lambda,1)$ radial coordinate and the normalized face measure. [Quadratic](../RatiSLT/Analytic/Quadratic.lean) bounds it above and below by positive multiples of $T(\xi_n^2)/T(1)$. Thus it vanishes exactly when that second moment vanishes. Opposing signs can cancel $H_n$ while leaving $Q_n$ positive.

**Empirical expansion.** For $\beta\to0$ and $\beta\log n$ bounded away from zero with high probability, [WBICLimit](../RatiSLT/Analytic/WBICLimit.lean) proves

$$
\begin{aligned}
 W_n(\beta)-n\widehat L_n
 &=\frac{\lambda}{\beta}-\frac{m-1}{\beta\log n}
      -\frac{H_n}{\sqrt\beta}-Q_n+o_p(1),\\
 nG_{\rm gen}(\beta)
 &=\frac{\lambda}{\beta}-\frac{m-1}{\beta\log n}
      +\frac{H_n}{\sqrt\beta}+Q_n+o_p(1).
\end{aligned}
$$

At $\beta=1/\log n$ the two corrections to WBIC after the Gaussian term are $-(m-1)$ and $-Q_n$. The calculation uses second moments, even for adaptive temperatures. With $t=n\beta$ and $S(t)=-t\,\partial_t\log Z(t)$ for the population excess evidence $Z$, both formulas hold with $S(t)/\beta$ for the common part whenever $t\to\infty$ and $\sqrt\beta\log t\to\infty$ as $\beta\to0$. In that range the reference-centered empirical evidence satisfies

$$
\log\frac{Z_n(\beta)}{Z(t)}
   =2\sqrt\beta H_n+\beta Q_n+o_p(\beta).
$$

**Why the deterministic term is identifiable.** A limit for the normalized evidence alone cannot be differentiated. [Multiplicity](../RatiSLT/Analytic/Multiplicity.lean) raises one primary weight exponent in a resolved cube. This removes one copy of the leading pole, increasing the learning coefficient exactly at a simple pole. [LogDerivative](../RatiSLT/Analytic/LogDerivative.lean) integrates by parts with zero flux at both faces. The resulting insertions gain precisely that factor of the primary coordinate. This proves existence of a limit for $\log t\,(S(t)-\lambda)$. The normalized evidence tends to a positive constant, forcing the limit to be $1-m$ by comparison between $t$ and $t^2$.

**Calibration at vanishing error.** Write $R_n=F_n(1)-n\widehat L_n-\lambda L+(m-1)\log L$, $L=\log n$ and $\Phi=\int_W\varphi$. The exact solution in §14 satisfies

$$
\lambda(\beta_*^{-1}-L)
=H_n\sqrt L-(m-1)\log L+
 R_n+\log\Phi+(m-1)+Q_n+\frac{H_n^2}{2\lambda}+o_p(1).
$$

The last term comes from replacing $1/\sqrt{\beta_*}$ by $\sqrt L$ in the linear correction. For any proposed power $b$ and any tight target bias $g_n$, `inverse_iff` gives

$$
 W_n(b)-F_n(1)-\log\Phi=g_n+o_p(1)
 \quad\Longleftrightarrow\quad
 \lambda(b^{-1}-\beta_*^{-1})=g_n+o_p(1).
$$

### 37. When do the random corrections agree?

Write $v_x=z-a(x,\cdot)$. [PairInfluence](../RatiSLT/Analytic/PairInfluence.lean) polarizes §36 to obtain a centered symmetric kernel

$$
 J(x,y)=\frac{\lambda}{2}\frac{T(v_xv_y)}{T(1)}-2h(x)h(y),\qquad
 Q_n=\frac1n\sum_{i,j=1}^n J(X_i,X_j).
$$

Its diagonal mean is $E\,Q_n$ for **every** $n>0$. Under the likelihood-ratio bound of §25 it is at most $\lambda-2\operatorname{Var}_q h$. Both $h$ and $J$ are intrinsic up to null sets. With $g_x=K-f(x,\cdot)$ and brackets denoting the prior mean on $K\le\epsilon$, recover $J$ by taking the limit of

$$
 \frac{\lambda+1}{2\epsilon}\langle g_xg_y\rangle_\epsilon
   -2h_\epsilon(x)h_\epsilon(y),
$$

where $h_\epsilon$ is the hard sublevel score in §29. The quadratic correction tends to zero in probability exactly when $\langle |g_x|\rangle_\epsilon/\sqrt\epsilon\to0$ for almost every $x$.

**Comparison.** Subtract each basin's deterministic pole terms from its extensive Gibbs training excess. In the WBIC window their difference converges in probability to a constant iff both $h_B=h_C$ almost surely and $J_B=J_C$ almost everywhere under $q\otimes q$. That constant is zero. At $\beta\log n\to a>0$, omitting the multiplicity adjustment changes the constant to $(m_C-m_B)/a$. The same two tests are necessary and sufficient for log posterior odds minus the fitted log odds of §31, divided by $\beta$, to have a deterministic limit in the wider response window of §36. This uses the exact population evidence in the fitted odds. Its first-order asymptotic alone need not be accurate to $o(\beta)$.

**Why both tests are necessary.** [PairKernel](../RatiSLT/Phase/PairKernel.lean) treats arbitrary integrable centered symmetric kernels with integrable diagonal. For bounded centered $u$ the product $\prod_i(1+\mathrm i u(X_i)/\sqrt n)$ has mean one and uniformly bounded modulus. The real part of its expectation against the pair statistic equals the diagonal mean minus $(1-1/n)E[J(X,Y)u(X)u(Y)]$ for independent $X,Y$. Uniform integrability makes these tests applicable at a constant limit. Polarization and rectangles force the difference kernel to vanish under the product law. Continuity in the resolved features upgrades equality to a conull square, so the statistics agree **exactly** at all dates, even with dependent draws of the same marginal.

### 38. Which side of the fitted crossing wins?

For the high switch in §31 let $s$ be the log prior advantage of the higher-loss basin, $d=L_B-L_C>0$ and $b=s/(nd)$. Under the response window $s\to\infty$, $s/n\to0$, $\sqrt{s/n}\log s\to\infty$ in probability, [QuadraticSwitch](../RatiSLT/Analytic/QuadraticSwitch.lean) gives

$$
 d(\widehat\tau-\tau_{\rm fit})=2\sqrt b\,(H_B-H_C)+b(Q_B-Q_C)+o_P(b).
$$

It holds with either the proposed $b$ or the measured $\widehat\tau/n$. Both times are in effective sample units. The expansion uses an estimate of the fitted chord slope and the root identity. The fitted root is accurate to $o_P(b)$ exactly when both kernels in §37 agree. No nonzero deterministic order-$b$ shift fixes a failed test.

**Joint law.** [WBICLaw](../RatiSLT/Analytic/WBICLaw.lean) puts all resolved fields in a finite product, even for heterogeneous basins. A centered Gaussian $Z$ has the covariance of the one-observation innovation vector. Its support is specified by all almost-sure linear relations of that vector. At the limit $H_i$ and $Q_i$ are the linear and quadratic forms of §36 evaluated at $Z_i$. For simultaneous terminal powers converging in probability to positive constants, the same $Z$ drives every Wat09 remainder. A measurable rational cut of the empirical WBIC curve in the logarithmic window equals the unique calibrating temperature with probability tending to one. The order-one terms in its reciprocal converge jointly to the adjustments of §36 on this field.

**Direction.** For $h_B=h_C$ the normalized displacement has limit $Q_B(Z_B)-Q_C(Z_C)$. [QuadraticOrder](../RatiSLT/Analytic/QuadraticOrder.lean) gives three cases.

* Equal pair kernels give zero.
* A nonzero positive semidefinite difference $J_B-J_C$ gives a strictly positive shift almost surely in the limit. Reverse the order for a negative shift. Positive semidefinite means that every finite Gram matrix on a single conull observation set is positive semidefinite.
* If neither order holds, the limit law is equivalent to Lebesgue measure on every bounded interval.

Every nonzero quadratic combination has a density. [Rotation](../RatiSLT/Analytic/Rotation.lean) proves the underlying dichotomy for statistics analytic along rotations of independent draws, allowing infinite rank and singular covariance. On each rotation arc the statistic is constant or pulls null sets back to null sets. Invariance and Fubini force any singular mass to imply a constant statistic almost surely.

**Simultaneous comparisons.** Subtracting the fitted log odds from the empirical log odds and dividing by the power gives the same quadratic difference when the linear influences match. If the fitted log odds divided by the power tend to $r_{ij}$, use threshold $a_{ij}-r_{ij}$ on the limiting form for the empirical comparison at $a_{ij}$. The probability limit holds for any finite conjunction, excluding a zero adjusted threshold with zero difference kernel. Its positivity is an observation-space feasibility test. On **every** conull set there must be a finite list of observations and one real weight vector making all the corresponding Gram forms strictly exceed their thresholds together. The analogous switch test allows different prior advantages across pairs on the same training stream.

### 39. Sharing observations changes who wins

[Refinement](../RatiSLT/Analytic/Refinement.lean) lifts a basin to observations $y$ by $p'(w,y)=a(y)p(w,T(y))$ where $T$ has the original sampling law and $a$ is measurable and positive on a set of full probability. Composition is an isometry of the $L^2$ spaces onto its range. This transports the analytic hypotheses, the full empirical excess-loss process, the sublevel volumes and both intrinsic kernels. Normalization of densities requires a suitable factor. On a product of two finite alphabets the reference density on the unused coordinate does this exactly.

Take **two independent copies of the observations** and give one coordinate to each model, with the unused coordinate at reference. Their reference densities agree pointwise and their population integrals agree for every effective size. If $h=0$ and $J$ is nonzero under two independent observations, then
$$
 (F_C-F_B)/\beta \ \Rightarrow\ U,\qquad
 \Pr(F_B<F_C)\to\tfrac12 .
$$
The law of $U$ is symmetric and absolutely continuous. This holds for **adaptive** powers in the response window of §36. Swapping the coordinates need not preserve the chosen power. The proof first swaps at a deterministic power, then transfers the limit using the temperature-independent quadratic correction. Giving both models the same coordinate instead produces an exact tie.

[SignalParity](../RatiSLTExamples/SignalParity.lean) supplies normalized witnesses in every dimension of §10 with any odd effective power. In fact for all the analytic signals of §27 the exact quadratic statistic at each sample is
$$
 Q=(\lambda-2\operatorname{Var} h)\,Z_n^2,
$$
where $Z_n$ is the standardized sum of the observed signs. The multiplier is strictly positive. In the high crossing of §38, for two signals on the **same** coordinate with unequal offsets and equal linear influence, the fitted time equals the population time and $d(\widehat\tau-\tau_{\rm fit})/(\widehat\tau/n)$ converges in law to $(\lambda_B-\lambda_C)Z^2$ with $Z$ standard normal.

### 40. Detecting selection when the winning side is random

[Hidden](../RatiSLT/Phase/Hidden.lean) gives the full common learnable partition for **arbitrary** mixtures of iid panels on a fixed finite alphabet. Write $p_n(\omega)$ and $q_n(\eta)$ for the conditional report laws in two states and $N_n$ for the number of reports. Each panel uses one unobserved training environment throughout. The two averaged panel laws have total variation tending to one exactly when there are sets of environments of probability tending to one on which
$$
 \left(\sum_y\sqrt{p_n(\omega)_y q_n(\eta)_y}\right)^{N_n}\to0
$$
**uniformly over every pair** $(\omega,\eta)$ of good environments. Only the one-report laws enter the test. It covers bounded and oscillating panel sizes. For $N_n\to\infty$ this is equivalent to uniform divergence of $N_n H^2(p_n,q_n)$, with $H^2=\sum_y(\sqrt p_y-\sqrt q_y)^2$. The proof extracts good sets from a test on the averaged experiments. In reverse, the empirical histogram has expected squared Hellinger error at most the alphabet size divided by $N_n$, including cells at zero. The common part consists of the components formed by joining states failing the criterion for any required reader.

**Two boundaries.** Consider a fixed baseline $p$, with no new symbols in the perturbed row $p_n$ with high probability. Suppose $(p_n-p)/s_n\Rightarrow Z$ for a possibly sample-dependent positive scale tending to zero. [Readout](../RatiSLT/Analytic/Readout.lean) proves
$$
 H^2(p_n,p)/s_n^2 \Rightarrow \sum_{p_y>0} Z_y^2/(4p_y).
$$
If this limit is positive almost surely, the averaged panel distance tends to **one** iff $N_n s_n^2\to\infty$ in probability and to **zero** iff $N_n s_n^2\to0$ in probability. For necessity at zero the proof splits the panel into halves, multiplies two bounded centered statistics and recovers a square of the conditional bias. A random sign can disappear from a single averaged draw but cannot escape this test. A positive finite limiting budget precludes both endpoint limits.

**Actual singular posterior.** [Detection](../RatiSLT/Analytic/Detection.lean) takes any finite family with a common reference and identical population excess integrals at all effective sizes. Use fixed prior weights $\pi_i>0$, normalized to sum to one, and a sensor $K_i(y)$, with baseline $p=\sum_i\pi_i K_i$. For a heterogeneous family the result also holds after subtracting each fitted energy. This second experiment requires sample-dependent calibration. Let $c_i(y)=\pi_i(K_i(y)-p_y)$. In the response window of §36 test the following contrasts in order.

| First visible term | Test for at least one symbol $y$ | Information budget |
|---|---|---|
| Linear | $\sum_i c_i(y)h_i$ nonzero on a set of positive sampling probability | $N\beta$ |
| Quadratic, after all linear contrasts vanish | $\sum_i c_i(y)(J_i+2 h_i\otimes h_i)$ nonzero on pairs of positive product probability | $N\beta^2$ |

The outer product comes from going back to evidence before averaging. The tests apply to adaptive temperatures. For each visible order, both boundaries above are sharp. The bit distinguishing empirical selection from the baseline can be decoded by every reader exactly when **each** reader's own budget diverges in probability. If both contrasts vanish, these orders give no decision at finer scales.

For two basins, any sensor with distinct rows preserves the order. On the independent-coordinate witnesses in §39, the budget is $N\beta$ for all-even effective powers and $N\beta^2$ as soon as one effective power is odd. Thus at WBIC temperature the threshold rises from $\log n$ to $(\log n)^2$, even when changing a noncritical coordinate preserves the prior, RLCT and multiplicity.

### 41. The critical experiment for a hidden panel

A finite information budget in §40 determines an entire experiment. Fix a finite report alphabet and baseline $p$. For each hypothesis $i$ suppose the latent row $p_{i,n}$ has exactly the support of $p$ almost surely for all sufficiently large $n$. Let $N_n\to\infty$ and
$$
  \sqrt{N_n}\,(p_{i,n}-p)\ \Rightarrow\ V_i .
$$
The signal laws may live on unrelated spaces and need no moment bounds. Center the report counts at $N_np$ and divide by $\sqrt{N_n}$. Under hypothesis $i$ the result converges in law to
$$
  G + V_i,\qquad G\sim\mathcal N(0,\operatorname{diag}(p)-pp^\top),\qquad G\perp V_i .
$$
All sums below omit symbols with $p_y=0$. On this same Gaussian reference the likelihood is
$$
  L_i(g)=\mathbb E\exp\!\left(\sum_y \frac{g_y V_{i,y}-V_{i,y}^2/2}{p_y}\right).
$$
[PanelLikelihood](../RatiSLT/Analytic/PanelLikelihood.lean) uses $Z=2G$ to match the normalization of the count bridge. It proves an exact finite likelihood identity and bounds the ratio by the likelihood maximized over all rows at the observed histogram. This yields joint weak convergence under the baseline, even when a rare signal can be very large. Every limiting likelihood integrates to one. [PanelShift](../RatiSLT/Analytic/PanelShift.lean) proves the additive representation by tilting on the tangent space, allowing singular covariance. Gaussian characteristic functions never vanish. Thus the total variation between two panel laws tends to zero **iff the two shifts have the same distribution**. Their limiting overlap is always positive at this scale.

**What can the reader do?** [PanelRisk](../RatiSLT/Analytic/PanelRisk.lean) computes the limit of every column sum with a continuous positively homogeneous summand. Examples include mutual information, the optimal weighted error $\mathbb E\min(tL_i(G),(1-t)L_j(G))$ and the optimal reward
$$
  \mathbb E\max_{a}\sum_i u(i,a)L_i(G).
$$
Here $u$ includes the prior weight. The general [experiment comparison theorem](../Rati/Learning/LimitExperiment.lean) upgrades pointwise convergence to uniform convergence over all priors, utilities in $[0,1]$ and finite action sets. The limiting directed deficiency, measured in worst-state total variation, is the supremum of the limiting decision gains of the target over the source. The proof constructs one finite set of approximate decision problems for any tolerance. This also characterizes Cauchy sequences in Le Cam distance and gives the simultaneous limiting cost of simulating all stages of a refining target.

**Stochastic phase selection.** [PanelExperiment](../RatiSLT/Analytic/PanelExperiment.lean) takes the empirical posterior of §40. Write $\Xi$ for the joint limiting chart field and $H_i,Q_i$ for the limiting linear and quadratic scores. For $k$ the first visible order and $N_n\beta_n^k\to d$ in probability, the signals against the null $V=0$ are
$$
  V_y=\sqrt d\begin{cases}
     2\sum_i c_i(y)H_i(\Xi) & k=1,\\
     \sum_i c_i(y)(Q_i(\Xi)+2 H_i(\Xi)^2) & k=2 .
  \end{cases}
$$
The same formula holds for a continuous budget $d(\Xi)$ if the difference between the actual budget and that function of the empirical field tends to zero in probability. This retains their dependence. The equal-prior optimal error for a visible signal at $0<d<\infty$ is strictly between zero and one half.

[PanelOrder](../RatiSLT/Analytic/PanelOrder.lean) proves strict comparison. Multiply **every** shift by a common factor of absolute value less than one. The stronger experiment can simulate the weaker one asymptotically. Reverse simulation has vanishing cost iff all the original shift laws agree. For any individual decision, equality holds precisely when a constant action was already optimal in the stronger experiment. The proof smooths the likelihoods using a rotation of independent Gaussian copies. Equality forces a conditional optimizer to work throughout the tangent space. In particular increasing the budget from $d'$ to $d$, with $0\le d'<d<\infty$, strictly improves the experiment of detecting a visible empirical response. This compares different panel sizes and temperature schedules without requiring the experiments to be nested.

### 42. Recovering switches and pole data from posterior expectations

Write $W_n(w)$ for the posterior mean of the **total** negative log likelihood at power $w$ (§14), $Z(t)$ for the population excess integral, and $S(t)=-t(\log Z)'(t)$. All the queries below are exact conditional expectations computed on the same training sample. There is no Monte Carlo error model.

**One query per component.** [Quarter](../RatiSLT/Analytic/Quarter.lean) considers a target power $b$ in the response regime of §36 and a fraction $u$ converging in probability to any positive constant. Both can depend on the sample. At $t=nb$ set
$$
  \widehat F_n(b,u)=b W_n(bu)-\log Z(t)-S(tu)/u.
$$
The estimation error divided by $b$ is $(2-u^{-1/2}) H_n/\sqrt b+o_p(1)$. The entire quadratic term cancels. Thus $u=1/4$ works on any basin. For log odds the error is $o_p(b)$ **iff** the two influence functions agree almost everywhere or $u-1/4=o_p(\sqrt b)$. The converse divides out a random score using its atomless Gaussian limit.

- If $Z_i=rZ_j$, the deterministic correction to the difference is just $-\log r$. Common excess curves need no correction, even with different references. One high-probability event bounds all nonnegative posterior expectations under every log-prior tilt by factors $\exp(\pm\epsilon b)$. The squared Hellinger distance after any channel is at most $2(\epsilon b)^2$ there. For $Nb^2=O_p(1)$, replacing the actual posterior with these readings preserves hidden-panel laws in total variation. This includes both critical experiments of §41.
- For a contest with loss gap $D>0$ and log-prior advantage $s$ on the higher-loss component, assume $s/n$ is in the response regime. Query both components at $w=s/(4nD)$. Use $(wW_n(w)-S(nw))/(nw)$ as each slope in place of its population loss, retaining the exact excess curves. The resulting global switch in effective time differs from the observed switch $\hat\tau$ by $o_p(\hat\tau/n)$. This resolves the entire quadratic displacement. Only deterministic curves enter the subsequent root search. `Contest.readRoot_iff` characterizes all comparably scaled queries that achieve this precision.

**Two queries recover the tie-breakers.** [WBICRecovery](../RatiSLT/Analytic/WBICRecovery.lean) proves for *every* $b\to0$, $t=nb\to\infty$,
$$
  b(W_n(b)-n\,\mathrm{fit}_n)=S(t)-\sqrt b\, H_n+o_p(\sqrt b).
$$
Take a second power $v\to0$, $nv\to\infty$, with $\sqrt b\log t\to0$ and $b\log t/v\to0$. In particular $b=n^{-\alpha}$, $0<\alpha<1$, and $v=1/\log n$ work. For $z=b(W_n(b)-W_n(v))$, §36 gives $\log t\,(z-\lambda)\to 1-m$. The decoder searches the first $n$ entries of a fixed enumeration of rationals for the first value within $1/\sqrt{\log t}$ of $z$. Resolution guarantees a rational target. At each fixed model every earlier distinct candidate eventually lies outside this band with probability tending to one. Round $1-\log t\,(z-\hat\lambda)$ to recover $m$. Both values are **exact with probability tending to one**. This pointwise guarantee gives no uniform sample bound as the denominator grows.

**A third reading separates the fluctuations.** Choose $v$ in the WBIC window and a fixed $r>0$, $r\ne1$. With $p=(\hat\lambda-(\hat m-1)/\log n)/v$, compute
$$
  Y=(r+1)p-\frac{W_n(v/r^2)-W_n(v)}{r-1},\qquad
  I=W_n(v)-p+Y .
$$
Then $Y=H_n/\sqrt v+o_p(1)$ and $I=n\,\mathrm{fit}_n-Q_n+o_p(1)$. Any fixed positive cutoff on $|Y_i-Y_j|$ consistently tests first-order cancellation. $I_n-I_{n+1}$ recovers the next observation's reference log density up to $o_p(1)$ because $Q_{n+1}-Q_n\to0$ in probability. This requires no reference moment. A difference of intercepts has a deterministic limit iff the references agree almost everywhere and the two pair kernels agree on independent data pairs. That limit is zero.

The same three fixed readings at $n^{-\alpha},1/\log n,1/(r^2\log n)$ give $w(I-2\sqrt{v/w}\,Y)$ at **any** adaptive target $w$ in the WBIC window. Add $-\log Z(nw)$ for local energy with $o_p(w)$ error. At common population excess profiles this offset cancels in every log odds comparison. The scale of an unnormalized prior remains external information because it cancels in posterior expectations.

### 43. What survives when a new symbol first appears?

For a finite set of states and finite symbols $y$, let $p$ be a baseline law and $r_{i,n}$ a random report law in state $i$. Draw the hidden row once per panel, and then draw $N_n$ reports independently from that row. Training samples, priors and latent spaces may differ across states. Define $r^\circ(y)=1_{\{p(y)=0\}}r(y)$. [MarkedExperiment](../RatiSLT/Analytic/MarkedExperiment.lean) needs just $N_n\to\infty$ and joint weak convergence in each state,
$$
  (N_n r_{i,n}^\circ,\sqrt{N_n}(r_{i,n}-p)) \Rightarrow (U_i,V_i).
$$
There are no moment bounds on the limiting signals. $U_i$ is nonnegative, and $V_i$ is tangent to the baseline face. Rows may temporarily lose support. Adding baseline noise of order $N^{-2}$ costs $o(1)$ in panel total variation and ensures the ordinary conditional row is well-defined. `Homogeneous.transfer` in [PanelRisk](../RatiSLT/Analytic/PanelRisk.lean) controls the resulting error for **every** continuous homogeneous column statistic, uniformly in output alphabet size.

[MarkedPanels](../RatiSLT/Phase/MarkedPanels.lean) separates the ordered list of novel symbols from the ordinary word. For a list $u=(u_1,\ldots,u_k)$ and the twice-standardized ordinary histogram $z$ of §41, the limiting likelihood relative to counting measure on lists and the baseline Gaussian law is
$$
  D_i(u,z)=\mathbb E_i\!\left[
   \frac{e^{-\sum_y U_i(y)}}{k!}\prod_{j=1}^k U_i(u_j)
   \exp\!\left(\sum_{p(y)>0}\frac{z_y V_i(y)-V_i(y)^2}{2p(y)}\right)\right].
$$
The expectation encloses the product. Even knowing both marginal signal laws can leave the likelihood undetermined. [MarkedLikelihood](../RatiSLT/Analytic/MarkedLikelihood.lean) proves normalization and summation over the unbounded list length. `Scaling.column_limit` takes all continuous positively homogeneous statistics to the sum and integral of their values at this vector. Consequences include mutual information, all binary risks, the uniform finite decision profile and hence directed simulation errors via §41.

**Identification.** Total variation converges to a number in $[0,1)$, zero exactly for equal **joint** laws of $(U,V)$. The empty list forces positive overlap. For injectivity, continuity extends equality of the list densities to the entire Gaussian support. Generating functions of the lists recover local moment generating functions of the joint law weighted by
$e^{-\sum U-\sum_{p>0}V_y^2/(2p_y)}$. Analytic continuation along each real projection identifies this finite measure. Its weight is strictly positive, so it identifies the original law.

**When every mark names the state.** [Novel](../RatiSLT/Analytic/Novel.lean) subtracts the full-information value of each column. Only the empty-list density remains, with $e^{-\sum U}$ still inside the expectation when ordinary and novel signals are dependent. If $V=0$, `Revealing.finite_limit` proves two-way simulation with [disclosure](../Rati/Learning/Disclosure.lean). In state $i$ the channel stays silent with probability $d_i=\mathbb E_i e^{-\sum U_i}$ and otherwise reveals $i$. The risk for distinct $i,j$ with weights $a,b\ge0$ tends to $\min(a d_i,b d_j)$. With at least two states one such sequence simulates another with vanishing error exactly when its silence probability is no higher **in each state**.

**Posterior evidence.** A gate of probability $G_n$ replaces an ordinary report by a signal of law $q$. At finite exposure $N_nG_n\Rightarrow L$, the advantage in TV over baseline tends to $1-\mathbb E e^{-\eta L}$, where $\eta=\sum q^\circ$. For the calibrated pooled evidence ratio of §21 put $s_n=$ `rarity (difficulty B C) t n` and $G_n/s_n\to c>0$ in probability. The multiplier $c$ is the ratio of the total prior-weighted volume amplitudes across the two leading classes. For $\eta>0$ [PanelWidths](../RatiSLT/Phase/PanelWidths.lean) and `Anchor.novel_curve` give
$$
 \sup_{m\ge0}\big|\operatorname{TV}_n(m)-(1-e^{-m s_n c\eta})\big|\longrightarrow0,
 \qquad
 s_n\min\{m:\operatorname{TV}_n(m)\ge\delta\}
 \longrightarrow\frac{-\log(1-\delta)}{c\eta},\quad 0<\delta<1.
$$
The second result is `Anchor.novel_width`. It applies to actual posterior shares and bounded tilted costs through the gate identities in §21. Here the width is chosen before the hidden row is sampled.

### 44. When two signals share rare reports

[GaussianWindow](../RatiSLT/Analytic/GaussianWindow.lean) resolves the two widths in §21, including their constants. Let the same random posterior gate have $G_n/s_n\to c>0$ in probability, $s_n\to0$ with positive $s_n$, and let $\nu$ be the ordinary background. A gate success reports from one of two distinct finite laws $p,q$. Set $p^\circ(y)=p(y)1_{\{\nu(y)=0\}}$ and similarly for $q$. For **all integer widths** $m$, `Anchor.comparison_curve` and `Curve.uniform` give
$$
  \sup_{m\ge0}|\operatorname{TV}_n(m)-F(m h_n)|\longrightarrow0.
$$
The deterministic $s_n,c$ for empirical evidence are those in §43. The finite panel law integrates over the shared hidden draw *after* drawing all reports.

| Condition | $h_n$ | Limiting TV $F(t)$ |
|---|---|---|
| $p^\circ\ne q^\circ$ | $s_n$ | TV of two marked Poisson processes at time $t$ with rates $c p^\circ,c q^\circ$ |
| $p^\circ=q^\circ$ | $s_n^2$ | $\Phi(d/2)-\Phi(-d/2)$ for $d=\sqrt t\,c\sqrt{\sum_{\nu(y)>0}(p(y)-q(y))^2/\nu(y)}$ |

Both curves increase strictly and continuously from 0 to a limit of 1. For every $0<\delta<1$, `Anchor.comparison_width` gives the unique positive solution $a$ of $F(a)=\delta$ as the limit of $h_n$ times the **least** panel width achieving advantage $\delta$. `Curve.limit_iff` and `Curve.full_iff` also handle arbitrary oscillating schedules. Observing a novel symbol is informative at the first scale exactly when its rates differ.

**Strictness with overlapping marks.** [MarkCounts](../RatiSLT/Phase/MarkCounts.lean) sums the smaller of the two word probabilities from §43, including the empty word. For distinct rates $a,b$,
$$
  0<1-F(t)\le \exp\left(-\tfrac t2\sum_y(\sqrt{a_y}-\sqrt{b_y})^2\right).
$$
Split time into two intervals. If the first list is empty, favor the law with lower total rate. The other law has at least one higher individual rate. A sufficiently long run of that symbol in the increment reverses the decision with positive probability, giving strict improvement even if the supports coincide.

**Common marks.** At the second scale the number of marks may diverge. [Mask](../RatiSLT/Phase/Mask.lean) records their types and positions and fills each position with a fresh background draw. [SharedMarks](../RatiSLT/Analytic/SharedMarks.lean) assumes the total mark probability tends to zero in probability and the resulting ordinary shift $\sqrt N(\mathrm{clear}(\nu,r_n)-\nu)$ tends in probability to a fixed vector per state. Here $\mathrm{clear}(\nu,r)=r-r^\circ+(\sum r^\circ)\nu$. `Mask.factorization` shows two-way simulation with vanishing error by the actual mark record and an independent ordinary local experiment of size $N$, conditional on the state. The proof controls the squared Hellinger errors on ordinary cells and marked positions separately. Any finite limit experiment of the record can be substituted in this product. If the records merge in TV one can discard them altogether. The ordinary shifts retain their difference. `NormalTest.weighted` computes the optimal Gaussian testing risk at arbitrary positive weights using a scalar likelihood threshold.

**All states at once.** Let label $f(i)$ identify the rare-rate vector $p_i^\circ$, with duplicates sharing a label. At $N s_n\to\infty$, $N s_n^2\to t<\infty$, `Anchor.classified_reports` gives all limiting finite decision values, hence the comparison errors of §41. The observer learns $f(i)$ exactly in the limit and gets a Gaussian observation with shift $\sqrt t\, c(\mathrm{clear}(\nu,p_i)-\nu)$ within the class. At $t=0$ this leaves exactly the intermediate learnable part of §21.

### 45. Measuring a singular response without the reference

Use two adjacent iid blocks $U,V$ of sizes $n,k_n\to\infty$ and their union $T$. For each basin compute the three-reading intercept $I$ of §42 on each block. [BlockRecovery](../RatiSLT/Analytic/BlockRecovery.lean) uses
$$
  D=I(T)-I(V),\qquad R=D-I(U).
$$
The powers in `BlockQuery.standard` use only the size of the block. The observer need not know a reference density, a prior mass, a chart, a pole or a population integral. There is no reference moment condition. Each reading is an exact posterior expectation of total training loss.

**Recovering the law.** Across any finite family of basins, write $Z$ for the joint limiting chart field from §38, $Z'$ for an independent copy and $Q$ for the vector of quadratic forms from §36. For arbitrary relative block sizes, even oscillating ones, `ChartLaw.block_joint` gives
$$
   (\text{field of }T,\ R)\Rightarrow (Z,Q(Z')).
$$
Correlations between basins are preserved. A signed contrast $c\cdot R$ has an absolutely continuous limit unless $\sum_i c_i J_i=0$ almost everywhere on independent observation pairs. Exactly in that exceptional case it converges in probability to zero. In particular comparing two basins tests equality of their kernels without having to match their references or losses.

**Recovering the realized value.** The extensive reference loss is additive on the blocks. For $r=\sqrt{n/(n+k_n)}$ and $s=\sqrt{1-r^2}$ write $x,y$ for the two normalized fields. Then the pooled field is $rx+sy$ and
$$
  R = Q(x)+Q(y)-Q(rx+sy)+o_p(1)= Q(-sx+ry)+o_p(1).
$$
[Blocks](../RatiSLT/Analytic/Blocks.lean) proves the rotation argument for arbitrary continuous bilinear forms. A second rotation diagonalizes $Q(y)-Q(rx+sy)$ exactly as $r$ times a difference with independent-copy weak limit. The reading error remains $o_p(1)$ before scaling. Thus `ChartLaw.recover_iff` and `reference_iff` give the same necessary and sufficient condition for two tasks,
$$
\begin{aligned}
 c\cdot(R-Q(x))&\to_p0\\
 &\Longleftrightarrow c\cdot(D-n\,\mathrm{fit}(U))\to_p0\\
 &\Longleftrightarrow k_n/n\to\infty\quad\text{or}\quad\sum_i c_i J_i=0\quad (q\otimes q)\text{-a.e.}
\end{aligned}
$$
For an individual basin the exception is exactly zero trace. This threshold concerns the displayed estimators. It gives no lower bound on all procedures.

### 46. Fixed positive temperatures and a shorter pilot

Let $Z_n$ be the empirical chart field from §38, $\rho$ the Watanabe measure on the essential faces, and $z$ a possible field. At inverse temperature $b>0$ use the probability measure proportional to
$$
   \exp\{-b Y_z(u,t)\}\, d\rho(u)\,t^{\lambda-1}dt,\qquad
   Y_z(u,t)=t-\sqrt t\, z(u),\quad t>0.
$$
Write $M_k(b,z)$ for its $k$-th moment of $Y_z$ and $G_b(z)=M_1(b,z)$. The normalizer is the integral of §24. Its negative logarithm has first derivative $G_b$ and second derivative $-(M_2-G_b^2)$.

**Uniform thermal response.** [Thermodynamics](../RatiSLT/Analytic/Thermodynamics.lean) proves, for every integer $k\ge0$ and compact $K\subset(0,\infty)$,
$$
 \sup_{b\in K}\left|\mathbb E_{w\mid X^n,b}[(n K_n(w))^k]-M_k(b,Z_n)\right|\to_p0.
$$
The Lean statement bounds every $b$ on one high-probability event. Here $K_n$ is empirical excess relative to the basin's reference. At order one this controls the posterior mean $W_n(b)$ after subtracting $n\,\mathrm{fit}_n$. At order two it controls $-W'_n(b)$, the posterior variance of **total** loss including cross terms. WAIC uses a sum of pointwise variances. `ChartLaw.thermal_joint` couples the first-order limits across arbitrary finite families on the same sample, allowing random temperatures with positive constant limits.

[Thermal](../RatiSLT/Phase/Thermal.lean) obtains all orders from the order-zero result alone. Two additional temperatures bound each derivative locally by exponential domination. Fixed secants then give derivative convergence by induction. Weak convergence of the field lets us work near a single limiting chart function and cover a high-probability compact set by finitely many such neighbourhoods. Thus the standing second-moment hypothesis on observations suffices even for high **posterior** moment orders.

**Two readings for the reference, five for the realized quadratic term.** Keep the two blocks of §45. [Pilot](../RatiSLT/Analytic/Pilot.lean) needs just one fixed $b>0$ and computes
$$
  D_b=W_T(b)-W_V(b),\qquad R_b=D_b-I(U).
$$
For $k_n/n\to\infty$, $D_b=n\,\mathrm{fit}(U)+o_p(1)$ and $R_b=Q(x)+o_p(1)$. The two ordinary readings can use $b=1$. Only the target intercept needs the three probing powers of §42.

For signed weights $c_i$ and fixed $b_i>0$, let $G(z)=\sum_i c_i G_{b_i}(z_i)$. If $\sqrt{n/(n+k_n)}\to r$, the reference estimation error of the contrast has weak limit
$$
   G(rZ+\sqrt{1-r^2}\, Z') - G(Z')
$$
with independent copies of the joint field. For arbitrary growing block sizes `ChartLaw.pilot_iff` and `five_iff` give consistency of each estimate exactly if the pilot dominates or $G(Z)=G(0)$ almost surely. This exception concerns the full nonlinear response at the chosen temperatures. The nine-reading law in §45 remains useful even at equal block sizes.

### 47. When is the fixed-temperature contrast random?

[Rays](../RatiSLT/Analytic/Rays.lean) separates the two coordinates in §46. Draw $U$ from the normalized essential face measure and independently $T\sim\operatorname{Gamma}(\lambda,1)$. For a **fixed** field $z$, set
$$
   R_z=\sqrt{T}\,z(U),\qquad C_z(s)=\log\mathbb E e^{sR_z}.
$$
These auxiliary draws describe a deterministic integral at $z$. The random field in the sample limit still comes from the data. All real exponential moments exist. If $A$ denotes the basin's volume amplitude then its terminal response satisfies
$$
   F_b(z)=\lambda\log b-\log A-C_z(\sqrt b),\qquad
   G_b(z)=\lambda/b-C_z'(\sqrt b)/(2\sqrt b).
$$
The radial cumulants start at $C_z'(0)=2H(z)$ and $C_z''(0)=2Q(z)$. Writing $T_0$ for the unnormalized chart trace of §36, the full moment sequence is
$$
  \mathbb E R_z^k = \frac{\Gamma(\lambda+k/2)}{\Gamma(\lambda)}
       \frac{T_0(z^k)}{T_0(1)} .
$$

**Two basins.** [TerminalOrder](../RatiSLT/Analytic/TerminalOrder.lean) gives a test requiring no choice of a Gaussian realization. Take any finite linear combination of the joint one-observation innovations on a single conull observation set. Call the resulting component fields $z_i,z_j$. Require the laws of $R_{z_i}, R_{z_j}$ to coincide for every such combination. Equivalently, require the displayed moments to agree at every order. This is `ChartLaw.EqualMoments`. By `gap_iff` and `gap_mean_iff`, the following statements are equivalent.

- The test passes.
- The difference of the terminal free energies at one common positive temperature is constant almost surely.
- The difference of terminal Gibbs training errors at one common positive temperature is constant almost surely.

Either temperature can then be chosen arbitrarily. The constants are the differences of the values at zero field. The necessity proof rescales every direction in the Gaussian support. It probes the **whole** scalar transform even at one temperature. In particular the influences and pair kernels agree almost everywhere.

**Signed contrasts and unequal temperatures.** For any finite family, evaluate at possibly adaptive powers tending to $b_i>0$ in probability. For a contrast with coefficients $c_i$, `residual_contrast_iff` says the weighted sum of empirical free energy residuals converges to a deterministic constant exactly if, on the same finite combinations as above,
$$
   \sum_i c_i\, b_i^{k/2} C_{z_i}^{(k)}(0) = 0\qquad(k\ge1).
$$
The constant is $\sum_i c_i(\lambda_i\log b_i-\log A_i)$. For total Gibbs training excess, replace $c_i$ in the test by $c_i/b_i$. Its constant is $\sum_i c_i\lambda_i/b_i$. The equivalence follows by differentiating in a common radial scale. For a single basin the entire test reduces to zero trace. Thus `Atlas.pilotReading_iff` and `fiveReading_iff` give exactly the same individual pilot threshold as §45.

**No intermediate case.** If the relevant test fails, the contrast has an absolutely continuous limiting law. [ArcIntegral](../RatiSLT/Analytic/ArcIntegral.lean) complexifies the rotation of two independent field draws. Exponential domination gives analyticity of the denominator and its first insertion along every arc. The dichotomy of §38 then applies without requiring nonsingular field covariance. In particular a fixed threshold has zero tie probability in the nonconstant limit.

### 48. Which coarse observations survive competition?

[EmpiricalFace](../RatiSLT/Analytic/EmpiricalFace.lean) treats finite families with adaptive inverse temperature $b_n\to b>0$ in probability and possibly random negative log prior weights $d_{n,i}$. Include the sample fit in the leading cost
$$
    D_{n,i}=b_n n\widehat L_{n,i}+\lambda_i\log n-(m_i-1)\log\log n+d_{n,i}.
$$
A nonempty face $S$ survives if the within-face differences converge in probability to $v_i-v_j$ and every outsider has some rival beating it by a diverging margin. For common reference likelihoods, fixed prior weights leave the optimal $(\lambda,m)$ face. Subtracting the pole penalty from each $v_i$ keeps all basins in competition. Both constructions use the same sample throughout.

For each $i\in S$ put $a_i=\exp(-v_i)A_i b^{-\lambda_i}$, and put $a_i=0$ outside. [Coexistence](../RatiSLT/Analytic/Coexistence.lean) and §§46–47 give the random limiting posterior
$$
    p_i(Z)=\frac{a_i\,\mathbb E e^{\sqrt b R_{Z_i}}}
                    {\sum_j a_j\,\mathbb E e^{\sqrt b R_{Z_j}}}.
$$
Here the expectation integrates the radial law for a given field, and $Z$ has the joint Gaussian field law. The empirical posterior tracks this formula in probability with the **sample** fields, and converges in distribution to $p(Z)$. It converges in probability to a deterministic vector exactly when each surviving pair passes §47's equal-moments test.

**A single observation can require less.** For a readout $u_i$ such as membership in a group of basins, set $\bar u=\sum_i a_i u_i/\sum_i a_i$. By `Window.constant_iff` the readout converges in probability to a constant exactly when, on every joint innovation combination of §47,
$$
    \sum_i (u_i-\bar u)a_i\,\mathbb E R_{z_i}^k=0 \qquad(k\ge 0).
$$
The constant must be $\bar u$. This is a moment test because the posterior combines evidence before taking ratios.

Otherwise the limiting readout has a density, positive almost everywhere between any two attained support values. `Window.uniform` gives convergence of cutoff probabilities uniformly over the real line. By `Window.quantile` each $0<p<1$ has a unique limiting quantile $t$, and a deterministic cutoff sequence $s_n$ satisfies $\Pr(\sum_i u_i p_{n,i}\le s_n)\to p$ **if and only if** $s_n\to t$. The finite-sample laws may have atoms.

### 49. How many moments does a binary observation need?

[MomentOrder](../RatiSLT/Analytic/MomentOrder.lean) calls the first nonvanishing order in §48 `First`. It exists uniquely whenever the limiting readout is random. The lower signed sums vanish **exactly** on the empirical fields almost surely at every horizon. The first surviving sum is a homogeneous polynomial of the Gaussian field with a density. At odd order it has either sign with probability one half. The Taylor bound for its signed transform holds uniformly on bounded field sets.

**Exact test for analytic signal models.** The class of §§7 and 27 uses an arbitrary analytic signal of the parameters and one fair sign on the support. In [RadialCompetition](../RatiSLTExamples/RadialCompetition.lean), write $M_i(k)$ for the radial moment in the direction of one positive vote and $h_i$ for that vote's influence. Every innovation combination is a common scalar times this direction. On the essential faces the signed quotient has square two. Hence
$$
   M_i(0)=1,\qquad M_i(1)=2h_i,\qquad
   M_i(k+2)=(2\lambda_i+k)M_i(k).
$$
Let $e_i=(u_i-\bar u)a_i$ as in §48. The readout is deterministic in the limit precisely if, for every distinct learning coefficient $\ell$,
$$
   \sum_{\lambda_i=\ell} e_i=0,\qquad
   \sum_{\lambda_i=\ell} e_i h_i=0 .
$$
With distinct active learning coefficients this requires $u$ to be constant on the active set. For a pair, equality of all radial laws amounts to equality of $(\lambda,h)$. The multiplicity already enters the comparison of the leading costs.

**Sharp depth.** With $r$ distinct coefficients, orders $0,\ldots,2r-1$ suffice. [MomentRecurrence](../RatiSLT/Phase/MomentRecurrence.lean) proves the underlying finite identification result over any field. At the last possible order, the required contrasts are reciprocal Vandermonde weights after adjusting for the initial moments. A zero-sum contrast with no zero entries becomes a binary readout at any baseline $0<p<1$ by choosing positive local prior weights $a_i=e_i/(1-p)$ for $e_i>0$ and $a_i=-e_i/p$ otherwise.

The upper bound is attained. For any $d\ge0$, use the cube in dimension $d+2$ with uniform prior. For each $i=0,\dots,r-1$ take
$$
        u_{i,b}(w)=w_0^{1+b}\prod_{j=1}^{d+1}w_j^{2i+4},
        \qquad b\in\{0,1\}.
$$
Both components have $\lambda_i=1/(4i+8)$ and $m=d+1$. The first has zero influence and the second has positive influence on a positive vote. Using only the first components realizes order $2r-2$ for $r\ge2$. Using both realizes order $2r-1$. Thus **every positive order** $k$ occurs with at most $k+1$ basins. The geometry and the readout calculation hold for every resolution. The offset may be zero or strictly positive. `Attains.law` applies the explicit sample-size prior correction of §48 to obtain the empirical cutoff law at any positive limiting inverse temperature.

### 50. How far does a posterior decision move under annealing?

Set $s=\sqrt{\beta}$ and $t=n\beta$. [MomentExpansion](../RatiSLT/Analytic/MomentExpansion.lean) uses the signed chart integrals of §25 to expand the empirical excess evidence $Z_{ni}$ relative to its exact population counterpart $Z_i$,
$$
 \frac{Z_{ni}(\beta)}{Z_i(t)} =
 \sum_{j=0}^k \frac{s^j}{j!} M_{ij}(\xi_{ni})
       +O_P(s^{k+1}+s/\log t).
$$
Here $\xi_{ni}$ is the empirical chart field and $M_{ij}$ the radial moment from §47. The constant term is exactly one. Each remaining insertion carries at least one power of $s$. A single bound on controlled fields works for every $0<\beta\le1$ at sufficiently large $t$, so selecting the temperature on the training data is allowed.

**Precision.** For $k\ge1$, assume $\beta\to0$, $t\to\infty$ and $s^{k-1}\log t\to\infty$ in probability. This makes the remainder $o_P(s^k)$. When $\beta(\log n)^a\to w>0$ with $a>0$, the precision condition holds exactly when $a(k-1)<2$. This criterion describes the bound. Particular models may have smaller errors. The single choice $\beta=1/(\log\log n)^2$ works at every fixed order.

**Balancing the competitors.** In [AnnealedFace](../RatiSLT/Analytic/AnnealedFace.lean) the weight before applying the empirical correction is
$$
 w_{ni}^0=e^{H_n-\beta n L_{ni}-d_{ni}} Z_i(t)
          = a_i+s^k\delta_i+o_P(s^k),\qquad A=\sum_i a_i>0.
$$
$L_{ni}$ is the empirical reference fit, $d_{ni}$ the charge and $H_n$ an arbitrary common shift. A component can contribute drift with $a_i=0$. For references equal almost everywhere, $d_{ni}=\log Z_i(t)-\log a_i$ works exactly for positive target weights. With precision through $k+1$, charges $v_i-\lambda_i\log t+(m_i-1)\log\log t$ suffice, giving $a_i=e^{-v_i}$ times the local amplitude and zero drift. Matching pole types then permit ordinary fixed charges.

Write $U_n=\sum_i u_i p_{ni}$ for the actual posterior readout, $e_i=(u_i-r)a_i$ and $M_j=\sum_i e_i M_{ij}$. The quantity $(U_n-r)/s^k$ is tight **iff** every $M_j$ for $j<k$ vanishes on the joint innovation directions. The zeroth test checks the chosen center $r$. Under those cancellations the limit is
$$
  Y=\frac{M_k(G)/k!+\sum_i(u_i-r)\delta_i}{A}
$$
for the joint Gaussian field $G$. Further cancellation at $k$ gives exactly the deterministic limits. Otherwise $Y$ has a density and the CDF approximation is uniform in the cutoff.

**Switching a decision.** Multiply each weight by $e^{\theta v_i}$, where $(u_i-r)v_i\ge0$ with a strict change on each side among the leading basins. [ReadoutThreshold](../RatiSLT/Phase/ReadoutThreshold.lean) gives the unique sample threshold $\widehat\theta$ for $U_n=r$ and both strict inequalities. [AnnealedSwitch](../RatiSLT/Analytic/AnnealedSwitch.lean) shows that $\widehat\theta/s^k$ has the same tightness criterion and limit $-Y/\sigma$, with $\sigma=\sum_i a_i(u_i-r)v_i/A$. At a first surviving moment the canonical tilt $v_i=u_i-r$ always works. Its slope is the leading variance. At tilt $s^kx$ the probability of the high decision tends to the CDF of $-Y/\sigma$ at $x$. Without signed drift, odd orders split evenly.

### 51. The cost of seeing a high-order transition

[AnnealedPanel](../RatiSLT/Analytic/AnnealedPanel.lean) compares a hidden training sample followed by $N$ independent reports of fresh posterior draws with $N$ reports from a fixed baseline $p$. Each output symbol of a finite channel supplies one readout $u_i=K_i(y)$ and center $p(y)$. Suppose the report support is unchanged, every column cancels below order $k$, and some column has a surviving moment or nonzero drift at order $k$. Then the total variation distance tends to one exactly when $N\beta^k\to\infty$ in probability and to zero exactly when $N\beta^k\to0$. At finite positive exposure §41 gives a strictly interior error and the Gaussian mixture experiment, now shifted by the vector of degree-$k$ responses. The budget may also converge jointly with the training field. For newly appearing symbols see §§43–44.

[RadialCompetition](../RatiSLTExamples/RadialCompetition.lean) realizes these costs at **every positive integer** $k$. For the designs in §49 with pole charges and precision through $k+1$, let $Z$ be standard normal. The scaled readout and threshold have joint limit
$$
   \frac{Z^k}{k! A}\left(1,-\frac{1}{p(1-p)}\right).
$$
Here $p$ is the prescribed interior baseline of the binary readout. In this orientation the unshifted high decision wins with limiting probability one at even orders and one half at odd orders. The same prices, channel and geometry witness the panel-size threshold.

### 52. Which alternatives become distinguishable first?

[Hierarchy](../RatiSLT/Phase/Hierarchy.lean) compares whole experiments, including all the report counts between transitions. Let $b$ denote a null state and let $D_{ij}(m)$ be total variation between states $i,j$ at width $m$, for a fixed training horizon. Suppose these distances are nondecreasing in width. If $i$ precedes $j$, use a width $W_i$ that separates $i$ from $b$ while leaving $j$ indistinguishable from $b$. The triangle inequality gives the uniform bound
$$
  |D_{ij}(m)-D_{ib}(m)|\le 1-D_{ib}(W_i)+D_{jb}(W_i)
  \qquad \text{for every }m .
$$
Thus each pair has the transition of its earlier member. For empirical panels of distinct positive orders $k_i$ from §51 with common $-\log\beta/t_n\to1$ in probability, $t_n\to\infty$, take $W_i=\lceil\exp((k_i+1/2)t_n)\rceil$. This requires only the leading log rate. For arbitrary widths $N_n$ the exact exposure test uses $N_n\beta^{k_i}$, including the lower-order randomness.

**All decisions.** Reveal the states whose separating widths have been reached in order, and use one common label for the rest. Within this class retain the original row of the earliest unresolved alternative and replace all later rows by the null. [LabelLimit](../Rati/Learning/LabelLimit.lean) proves that attaching a recovered label to the original observation costs exactly the simulation error for that label alone. If every displayed bound is at most $\epsilon$ for a family of $h$ states, the full experiment simulates the reduced one with error at most $(h+1)\epsilon$ and conversely with error at most $\epsilon$. These bounds hold simultaneously for every width. Between successive exponents the experiment converges to a deterministic label. A partial transition can leave real decision value beyond that label.

**Readers of one posterior.** Each non-null state specifies a noisy channel for reading fresh posterior draws. The state here indexes the reporting mechanism. The likelihoods, prior schedule and training data are shared. Against the common null, a state becomes a singleton of the common learnable part iff every reader distinguishes it. Each reader may use a different order and schedule. All other states connect through the null.

**Sharp dimension.** [AnnealedPanel](../RatiSLT/Analytic/AnnealedPanel.lean) proves that contrasts with distinct first surviving orders are linearly independent, even for arbitrary observation laws. Normalization uses the zeroth direction. Thus $m$ basins support at most $m-1$ distinct positive radial orders. This bounds the number of different orders, independently of the numerical size of the first surviving index. A drift at a cancelled order is outside this count.

[RadialCompetition](../RatiSLTExamples/RadialCompetition.lean) attains this bound on one family. Use $\lceil m/2\rceil$ components with zero odd moments and $\lfloor m/2\rfloor$ with nonzero first moments, taking distinct poles within each group as in §49. The odd tests recover the second group, after which the even tests recover the first. The initial $m$ tests are bijective. At any fixed positive design weights a sufficiently small multiple of a chosen contrast fits inside a strictly positive binary channel. Thus the same $m$ basins can realize **all** orders from 1 through $m-1$. With $\beta=1/(\log\log n)^2$, `Suite.common_part` computes the common partition for any assignment of distinct orders per reader. Reader $r$ resolves alternative $i$ precisely when
$$
     \frac{N_r(n)}{(\log\log n)^{2 k_{ri}}}\longrightarrow\infty .
$$

### 53. Beyond the leading logarithm

The remainder in §50 contains $s/\log t$. When $s^{k-1}\log t$ stays bounded, this error can obscure the effect of order $k$. The first step is to recover *all* log powers for each insertion.

Let $K$ denote the local excess loss, $\phi$ the prior density and $(\lambda,m)$ the singularity type. For $p\ge0$, take a signed mark $g$ as in §25, with $g\circ\pi_\alpha=K(\pi_\alpha)^p a_\alpha$ and Lipschitz $a_\alpha$ on each closed chart. [Poles](../RatiSLT/Analytic/Poles.lean) proves
$$
 \frac{t^{\lambda+p}}{(\log t)^{m-1}}
 \int_W g(w)e^{-tK(w)}\phi(w)\,dw
 = \sum_{j=0}^{m-1} \frac{C_j(p,g)}{(\log t)^j} + O(t^{-\delta}), \qquad \delta>0.
$$
The bound is simultaneous for all such marks with common sup and Lipschitz bounds on the charts and a common bound off them. The first coefficient is $\Gamma(\lambda+p)$ times the Watanabe face projection of $a$. All coefficients are intrinsic, by uniqueness of the polynomial after multiplying back the leading log power. The term *leading pole* here includes every log power at $\lambda$. Smaller terms at other exponents are inside the remainder. In particular at $p=0$, $g=1$ the constant coefficient is the amplitude $A$.

**Why the regularity suffices.** Put $u^{2k}=K\circ\pi$ and include the chart weight in a continuous insertion $a$. In log time $\ell=\log t$, write $J_p(a)$ for the chart integral after multiplying by $t^{\lambda+p}$. For a primary coordinate $i$ let $a_0$ be the insertion with $u_i=0$, $e=(u_i/b)a_0$ and $r=a-a_0+e$, where $b$ is the chart width. [RadialSlice](../RatiSLT/Analytic/RadialSlice.lean) integrates by parts in this coordinate alone and obtains
$$
  \frac{d}{d\ell}J_p(a)
    =(\lambda+p)J_p(r)-J_{p+1}(r)+\frac{J_p(e)}{2k_i}.
$$
Both new insertions vanish on the selected face and preserve vanishing on any other face. Only the explicit radial factors and cutoff are differentiated.

[LogChart](../RatiSLT/Analytic/LogChart.lean) iterates this identity. Once all primary faces vanish, split according to whether some primary coordinate is below $t^{-\eta}$. The insertion is then $O(t^{-\eta})$. On the other part one can pay $t^{m\eta}$ to increase all primary weight exponents by one, which strictly raises the threshold. Small enough $\eta>0$ yields a power saving in both cases. [LogPolynomial](../RatiSLT/Phase/LogPolynomial.lean) integrates back one coordinate at a time with continuous coefficients and a uniform exponential error in $\ell$. Each chart contributes at most its multiplicity in coefficients at the common RLCT. Charts with larger RLCT contribute none.

### 54. When the limiting field detects exact cancellation

The chart CLT in [WBICLaw](../RatiSLT/Analytic/WBICLaw.lean) uses the uniform norm. The coefficients in §53 are continuous on each ball with a common Lipschitz bound. Treating them as continuous on the whole space would leave a gap.

[LocalSupport](../RatiSLT/Analytic/LocalSupport.lean) works with increasing compact convex sets $K_n$ containing zero, with each dilation of a set contained in a later one. Suppose the centered Gaussian field $G$ and the centered square-integrable innovation $W(X)$ with matching covariance both lie in their union almost surely. Call a constraint closed if its intersection with each $K_n$ is closed. The intersection of all almost sure closed constraints on $G$ is a conull linear space. Rotation of two draws proves linearity. To see that $W(X)$ lies there, separate a missed closed convex neighborhood from a compact section containing a large dilation of a fixed high-probability ball. A scalar Gaussian tail controls the variance of the separating functional. Chebyshev then bounds the probability of the missed neighborhood by the inverse square of the dilation. This argument needs no moment bound on the index of the ball containing $W(X)$.

[FieldSupport](../RatiSLT/Analytic/FieldSupport.lean) applies the result to all basins on the same sample. The vendored whole-chart process bound and the uniform integrability in §33 give common Lipschitz bounds in probability uniformly in sample size. For a constraint closed on every such ball the following are equivalent.

1. It holds almost surely for the joint limiting Gaussian.
2. It holds almost surely for the empirical field at every sample size.
3. It holds on every finite linear combination of the joint innovations drawn from a single conull observation set.

Consequently the empirical field converges jointly with every fixed finite vector of log coefficients evaluated on its powers. A strict inequality between these statistics has positive probability under the Gaussian law exactly when it occurs with positive probability at some finite sample size. For a statistic analytic on rotations of regular fields the law either has a density or equals its value at zero almost surely. For pole coefficients, linearity on Lipschitz insertions and a finite binomial expansion give this analyticity.

### 55. Empirical log corrections at every order

Let $t=n\beta$, $L=\log t$, $u=\sqrt\beta$. Write $E_{ni}$ for the local empirical integral relative to the reference likelihood, divided by $t^{-\lambda_i}L^{m_i-1}$. Each coefficient $C_{ijr}(z_i)$ below is the $r$th coefficient of §53 with $p=j/2$ and chart insertion $z_i^j$. In particular $C_{i00}=A_i$, $C_{ij0}=A_i M_{ij}$, and $C_{i0r}$ is the population coefficient. [EmpiricalPoles](../RatiSLT/Analytic/EmpiricalPoles.lean) proves
$$
 E_{ni}=\sum_{j=0}^k \sum_{r=0}^{m_i-1}
   u^j L^{-r}\frac{C_{ijr}(\xi_{ni})}{j!}
   + O_P(u^{k+1}+t^{-\delta}).
$$
For given bounds on the data the estimate is simultaneous for all $0<\beta\le1$ with $t$ large enough. With probability tending to one all empirical coefficients agree exactly with their intrinsic values computed before resolution. This follows by applying §53 to powers of the **actual** empirical perturbation, with the control from §54.

Assume $t\to\infty$ and $uL^a\to w$ in probability for $a,w>0$. It suffices that $\beta(\log n)^{2a}\to w^2$ in probability. The power and its limiting constant can be arbitrary positive reals. At ordinary WBIC, $a=1/2$ and $w=1$. Any real order $\rho$ is accessible using a Taylor depth with $a(k+1)>\rho$. The error after multiplication by $L^\rho$ vanishes, resolving the precision boundary in §50.

### 56. Which term wins when the powers tie?

For fixed real contrasts $c_i$ and nonnegative integer delays $g_i$, consider $S_n=\sum_i c_i L^{-g_i}E_{ni}$. A smaller multiplicity can cause such a delay. Extend $C_{ijr}$ by zero outside $0\le r<m_i$. [MixedOrder](../RatiSLT/Analytic/MixedOrder.lean) defines
$$
 D_{jr}(z)=\sum_i c_i\,C_{ij,r-g_i}(z_i)/j!,\qquad
 Y_\rho(z)=\sum_{aj+r=\rho} w^j D_{jr}(z).
$$
A zero test on $D_{jr}$ means vanishing on the joint innovation span in §54. It includes dependence across basins. For example, at WBIC order one the candidate is $D_{01}+D_{20}$, while at order $3/2$ it is $D_{11}+D_{30}$. On any ray, the tied terms have distinct degrees. Polynomial uniqueness separates them even at a tie. The positive value of $w$ can affect the winning probability while leaving all the zero tests unchanged.

[MixedLimit](../RatiSLT/Analytic/MixedLimit.lean) proves the following exact criteria.

* $L^\rho S_n$ is tight iff all tests with $aj+r<\rho$ vanish. Under this condition it equals $Y_\rho(\xi_n)+o_P(1)$ and converges in law to $Y_\rho(G)$ for measurable schedules.
* Convergence to zero is equivalent to cancellation up to and including equality. Convergence to a constant requires all tied positive degrees to cancel. Only integer orders can then give a nonzero constant. If any tied positive degree survives, the limit has a density and the CDF approximation is uniform in the cutoff.
* At the first surviving order the limit avoids zero almost surely. Every larger scaling exponent sends the absolute value to infinity in probability. The statistic $-\log |S_n|/\log L$ estimates this order consistently from the one realized contrast.

These are finite tests at each given precision. If all entries vanish at every order, the contrast is smaller than every inverse log power. The expansion does not decide its first term on smaller scales.

### 57. Ordinary priors and a random phase boundary

[Practical charges](../RatiSLT/Analytic/PolePricing.lean) enter through a price multiplying $E_{ni}$,
$$
 R_{ni} = e^{H_n-t L_{ni}-d_{ni}} t^{-\lambda_i} L^{m_i-1}
        = p_i L^{-g_i} + \delta_i L^{-\rho} + o_P(L^{-\rho}),
$$
where $L=\log t$, $\rho>0$ and $H_n$ cancels from the posterior. The empirical reference loss $L_{ni}$ may be different in each basin.

**Fixed charges.** Choose a minimum-loss index $j$ with smallest RLCT there and largest multiplicity at those two values. Assume the other loss minimizers have the same reference prediction almost surely. For a strictly worse fit assume both reference log likelihoods are integrable. With fixed $d_i=v_i$, use $p_i=e^{-v_i}$ at the best loss and RLCT and zero elsewhere. The delay is $g_i=m_j-m_i$ on that tier. All drifts are zero. This works at **every** log precision. The proof uses the law of large numbers across different losses, exact empirical equality on the loss tie, and the actual ratio of Laplace scales. When loss minimizers make different predictions the empirical comparison can take place on a larger scale.

**Balanced charges.** When all references agree almost surely, add the log of the Laplace scale and $g_i\log L$ to $v_i$. This realizes arbitrary nonnegative integer delays with at least one zero delay on arbitrary pole types. No amplitude or reference integrability assumption is needed.

**Posterior.** Let $h_i=p_i A_i$ on zero-delay components and zero elsewhere, $H=\sum_i h_i>0$. For any readout $U_n=\sum_i u_i p_{ni}^{\mathrm{post}}$ and center $y$, use $c_i=(u_i-y)p_i$ in §56. [MixedPosterior](../RatiSLT/Analytic/MixedPosterior.lean) proves that $L^\rho(U_n-y)$ is tight exactly when all lower tests vanish. At order zero this checks $Hy=\sum_i h_i u_i$. Given the tests, the scaled answer tracks
$$
  R(\xi_n) = \frac{Y_\rho(\xi_n)+\sum_i (u_i-y)\delta_i A_i}{H}.
$$
This yields the law $R(G)$, an exact criterion for convergence to a constant, and consistent estimation of the first surviving order for zero signed drift.

**Decision.** Tilt the prior weights by $e^{\theta v_i}$ with the crossing conditions of §50. The unique threshold $\widehat\theta$ has exactly the same tightness tests. Its scaled limit is $-R(G)/\sigma$, where $\sigma=\sum_i h_i(u_i-y)v_i/H>0$. When a positive degree survives, the probability of $U_n\ge y$ at tilt $\theta=t_0/L^\rho$ converges to the threshold CDF at $t_0$ uniformly over the entire real line.

### 58. A fixed prior and an entire temperature curve

Vary $\beta_n(w)=w^2/(\log n)^{2a}$ on $0<l\le w\le r$. Use the **same sample** and fixed charges from §57 throughout. The lower-order cancellations in §56 imply a functional limit in the uniform topology,
$$
  w\longmapsto (\log n)^\rho (U_n(w)-y)
  \ \Rightarrow\
  w\longmapsto H^{-1}\sum_{aj+d=\rho} w^j D_{jd}(G).
$$
Here $D_{jd}$ is the signed coefficient including multiplicity delays, and all terms use one Gaussian field $G$. [LogCurve](../RatiSLT/Analytic/LogCurve.lean) proves the stronger approximation by the polynomial evaluated on the empirical fields. The key estimate tracks any tight multiplier approximating $\sqrt{\beta}(\log(n\beta))^a$ in probability. A choice of a point violating a bound would itself be an admissible multiplier. This gives simultaneous control even for a choice made after seeing the data. If contact without a sign change has probability zero in the limit, ties and switches have the same limiting probability.

**Two terms.** Suppose the only possible contributions at the first order $m>0$ are $D_{0m}=-b<0$ and $D_{k0}=J$ with $ak=m$. The integer $m$ here counts inverse log powers. For $m=1$ only $D_{j0}$ for $j<k$ need to cancel. [LogCrossing](../RatiSLT/Analytic/LogCrossing.lean) gives
$$
 \lim_n P\{\text{the posterior decision takes both signs on }[l,r]\}
 =P\{b/r^k<J(G)<b/l^k\}.
$$
At a single $w$ the upper decision has limiting probability $P\{J(G)>b/w^k\}$. For every $l<r$ the switch probability in the display is positive precisely when a finite sample can produce a positive $J$ with positive probability. The proof uses homogeneous scaling in Gaussian support and the absence of atoms at positive levels. The gain can vanish identically. For each $\varepsilon>0$, with probability tending to one **every** empirical tie in the interval has $J(\xi_n)>0$ and $|w^k-b/J(\xi_n)|<\varepsilon$. This controls even multiple nearby roots.

### 59. A vanishing basin can decide the majority

[MultiplicityDuel](../RatiSLT/Analytic/MultiplicityDuel.lean) compares equally priced leaders $B,C$ and a third basin $E$ with prior odds $e^{-v}$ relative to either. The three share a reference and RLCT. The leaders have the same multiplicity, population excess integral at every power and linear influence. The third basin has multiplicity one lower. Write $b=e^{-v}A_E/A_B$. For $\beta\to0$ and $t=n\beta\to\infty$, $(\log t)p_E\to_P b/2$. In the critical window $\beta=w^2/\log n$, the signed majority $2p_B-1$ obeys
$$
  (\log n)(2p_B-1)=\tfrac12\big[w^2(Q_B-Q_C)-b\big]+o_P(1)
$$
uniformly over compact positive ranges of $w$. The $Q$'s are the empirical quadratic scores. Equality of the first influences allows the use of variance corrections, and the equal population integrals cancel all deterministic coefficients of the two leaders. A general refinement identity transports the quadratic scores on a common conull square including the diagonal.

[WBICTransition](../RatiSLTExamples/WBICTransition.lean) realizes this law with two independent sign coordinates. The leaders use different coordinates and $E$ uses the first. For every $d,i\ge0$ the normal crossings have uniform local prior, common $\lambda=1/(4i+8)$ and multiplicities $d+2,d+2,d+1$. Every density is normalized for $c\ge0$, with reference loss $2(\log 2+c)$. At $c=0$ each reference realizes the source. At $c>0$ every parameter gives positive mass to a common source-null outcome.

On the training sample $Q_B-Q_C=\lambda(S_1^2-S_2^2)$ exactly, with $S_j$ the signed count on coordinate $j$ divided by $\sqrt n$. Let $J=\lambda(Z_1^2-Z_2^2)$ for independent standard normals. The limiting majority probability $P\{J>b/w^2\}$ increases strictly, staying between zero and one half for finite $w>0$. On $[l,r]$ with $0<l<r$ the limiting switch probability $P\{b/r^2<J<b/l^2\}$ is strictly positive. Every tie is located by the same observed pair of counts. These results hold for every fixed real $v$ and any iid source implementing the product law.

### 60. Both sides of the transition under arbitrary cooling

[Cooling](../RatiSLT/Analytic/Cooling.lean) treats all schedules with $\beta\to_P0$ and $n\beta\to_P\infty$, including oscillating and data-dependent schedules. Fix $a>0$, put $L=\log(n\beta)$, and write
$$
T=(\beta^{1/(2a)}+1/L)^{-1},\qquad s=T\beta^{1/(2a)} .
$$
Then $T\to_P\infty$ and $s$ lies in $(0,1)$ with high probability. If the coefficients of weight $aj+r<\rho$ vanish on the innovation span, multiplying the signed evidence by $T^\rho$ retains the terms of weight $\rho$ with coefficients $s^{aj}(1-s)^r$. The error tends to zero in probability without a limit for $s$. The posterior result includes the price drift of §57 multiplied by $(1-s)^\rho$ and the common normalization. A limiting fraction gives a distributional limit for measurable prices and temperatures.

For the two terms of §58 the sign is controlled by $s^m J-(1-s)^m B$. If $\beta^{1/(2a)}\log n\to_P w\in[0,\infty)$ then $s\to_P w/(1+w)$. Divergence gives $s\to_P1$. The limiting decision probability uses this fraction and any tie convention. Only the endpoint $1$ requires a nonzero gain almost surely. If the gain vanishes identically there, higher orders may decide.

In §59, $a=1/2$. `WBICTransition.cooling_diagram` gives the full limit for $P\{p_B>1/2\}$. As $\beta\log n$ tends in probability to zero, a positive finite $u$, or infinity, the limits are respectively $0$, $P\{J>b/u\}$ and $1/2$. The interior probability is strictly increasing. The proof uses an outer probability estimate for the actual decision, allowing the cooling rule to depend on the same votes as the posterior.

### 61. A finite bound on transition scales

[Newton](../RatiSLT/Analytic/Newton.lean) gives a phase diagram in the exponent $a$ of $\beta=w^2/(\log n)^{2a}$. Place a point at $(j,r)$ if $D_{jr}$ in §56 survives the joint zero test. At fixed $r$, only the smallest such $j$ can minimize $aj+r$. If there is any point, the first order is a continuous, nondecreasing, concave lower envelope of finitely many affine functions. It is affine near every $a>0$ where there is only one minimizer.

As $a$ increases, minimizing $j$ can only fall and minimizing $r$ can only rise. Every tie between different points spans at least one step in $r$. Different ties consume disjoint steps. At fixed prior odds under the hypotheses of §57, even a delayed active basin has $g_i+m_i=m$, the winning multiplicity. Every point thus has $r<m$. There are **at most $m-1$ candidate exponents**, all positive rational numbers.

This constrains the empirical posterior itself. Center a decision at its limiting readout and assume some coefficient survives. Outside that finite set, on any compact positive multiplier interval, the posterior keeps one strict decision throughout with probability tending to one. The decision can vary from sample to sample. The bound counts exponents. A single exponent may have several roots in $w$, and a candidate may yield no sign change.

For any finite list of scales and multipliers, `Newton.pattern` computes the limiting probability of a joint pattern of strict decisions from the same chart field. `Newton.feasible` tests positivity by simultaneous strict inequalities on a finite linear combination of innovations from every conull set. Marginal probabilities alone would not settle this question.

### 62. Computing the diagram before resolution

[PoleTransport](../RatiSLT/Analytic/PoleTransport.lean) replaces a chart direction $\sum_l v_l\xi(x_l)$ in each degree-$j$ test by the insertion $(\sum_l v_l\,\mathrm{centeredLog}(x_l))^j$ in the original parameter integral. A single conull set works for every finite list, every real weight, every degree and every logarithmic order. Thus the set of points in §61 and all its corners are intrinsic.

The zero test is equivalent to vanishing almost surely at every finite sample size with the ordinary empirical weights $1/\sqrt n$. This equivalence includes repeated observations. Adding observations with a parameter-independent conditional density preserves the entire diagram if all basins use the same sufficient statistic. For different statistics the formula projects each insertion separately, retaining their coupling on the data.

### 63. Every finite list of positive rational scales is possible

[ScaleChain](../RatiSLT/Phase/ScaleChain.lean), [SignedDirections](../RatiSLTExamples/SignedDirections.lean) and [NewtonSharp](../RatiSLTExamples/NewtonSharp.lean) give a converse to §61 for one binary posterior decision under **fixed equal priors**. Given $a_1<\cdots<a_s$ with $a_k=p_k/q_k>0$ rational, take $s+1$ groups. From group $k$ to the next the degree falls by $q_k$ and the multiplicity falls by $p_k$, ending at degree zero and multiplicity one. The winning multiplicity is $1+\sum_k p_k$. Taking successive exponents $1/s,1/(s-1),\ldots,1$ attains the bound $m-1$.

Each group consists of normalized normal crossings with common $\lambda=1/(4i+8)$. A draw selects a uniform coordinate out of $K$ and a fair sign. Each orientation $\sigma\in\{\pm1\}^K$ sends the sign through the corresponding oriented signal model. The loss is $\log K+\log 2+c$ throughout. An offset $c=0$ gives exact realization and $c>0$ makes every basin misspecified.

The readout labels each basin by a fixed sign. In group $j$ it uses the parity on a nested block of $d_j$ coordinates, with alternating group sign. Summing over orientations cancels every degree below $d_j$ at **all** log orders. At degree $d_j$ the leading coefficient on empirical directions is a signed positive constant times the product of those coordinates. The pairs of minimizing points are exactly the neighbors at the requested exponents. The products on successive block differences can be independently assigned to place every sign change in any prescribed interval of positive multipliers.

For each $k$ choose $0<l_k<r_k$. At sample size $N$ use the two inverse temperatures $\beta_k(w)=w^2/(\log N)^{2a_k}$ with $w=l_k,r_k$. `Cascade.simultaneous` gives a **positive limiting probability** of opposite strict majorities at all pairs of endpoints on the same sample. On that event, almost surely for sufficiently large $N$, there is an actual half-mass tie inside each interval. These intervals are disjoint and ordered. For a nonempty list, `Cascade.off_scale` gives uniform stability on any compact positive multiplier interval at every other fixed positive exponent. No uniqueness of the finite-sample roots is assumed.

**Optimality for prescribed exponents.** `Newton.Transition` asks only that along some subsequence a positive fraction of samples have opposite strict decisions somewhere within a fixed compact positive multiplier interval. Both multipliers can depend on the sample. For a centered fixed-prior decision with a surviving term under §61, `Newton.transition_budget` proves that any finite list of distinct such exponents in lowest terms $p_k/q_k$ satisfies
$$
 \sum_k p_k\le m-1,\qquad \sum_k q_k\le d_0,
$$
where $d_0$ is the first surviving degree in the lowest occupied log row. The transitions need not occur simultaneously. At each corner the differences in log order and Taylor degree between two minimizing terms are a common positive integer multiple of $(p_k,q_k)$. Both sets of integer intervals are disjoint across corners. `Cascade.efficient` and `Cascade.transitions` attain both minima together for every nonempty list.

### 64. How likely are the switches?

`Newton.sign_law` treats any measurable test invariant under separate positive scalings of its inputs. It covers every Boolean combination of finitely many sign comparisons on the same training sample. In [PoleTransport](../RatiSLT/Analytic/PoleTransport.lean), `Represents.joint_law` replaces the entire joint score law by a weak limit of observable statistics if they recover every signed coefficient on finite data directions. This computation preserves dependence between basins and across temperatures.

In §63 each draw contributes to just one signed coordinate count. The counts are dependent at finite sample sizes. The joint limit of the counts divided by $\sqrt N$ consists of independent $Z_i\sim N(0,1/K)$ by [Wat09, Theorem 5.9] and their diagonal covariance. Let $S_k$ be the nested blocks and $A_k>0$ the amplitudes in `Cascade.exposed`. Across edge $k$ of degree drop $q_k$, the two monomials share the product over $S_{k+1}$. Its sign affects the orientation of a switch. Whether the two endpoint majorities differ is determined by
$$
 \frac{A_{k+1}}{A_k r_k^{q_k}} <
 \prod_{i\in S_k\setminus S_{k+1}} Z_i <
 \frac{A_{k+1}}{A_k l_k^{q_k}} .
$$
[GaussianProducts](../RatiSLT/Phase/GaussianProducts.lean) proves independence for disjoint blocks and equivalence of each nonempty product law to Lebesgue measure by conditioning on one coordinate. Consequently the probability $p_k$ of this interval lies strictly between zero and one half.

`Cascade.subset_law` gives the limiting probability of **every event on the switch indicators**. It is the product law of Bernoulli variables with probabilities $p_k$. When all comparisons switch the orientation is forced in the limit, since every block difference has positive product and the last block is empty. The prescribed alternating event itself has probability tending to $\prod_k p_k$. Over fixed brackets the supremum of these limits is $2^{-s}$, unattained for $s>0$. `Cascade.widen` lets the brackets grow after taking the sample-size limit. This is a theory of changing strict majorities. The deviations of the masses from one half shrink at the orders in §61.

### 65. Detecting and locating every tie on a two-term face

Suppose exactly two points $(k+d,h),(k,m)$ minimize $aj+r=\rho$, with $d>0$. Up to a positive constant, the limiting curve of §58 is $w^k(Uw^d+B)$. The joint field supplies both coefficients. They may be dependent and neither has to be deterministic.

For any fixed $0<l<r$, let $x$ and $y$ be the empirical readouts at the two endpoints, centered at the decision threshold. [Edge](../RatiSLT/Analytic/Edge.lean) proves that, with probability tending to one, a tie occurs somewhere on the closed interval **if and only if** $xy<0$. On the same event every empirical tie lies within any prescribed positive error in $w^d$ of
$$
 \widehat{w^d}=\frac{(x/l^k)r^d-(y/r^k)l^d}{x/l^k-y/r^k}.
$$
`Edge.noisy` allows errors $o_P((\log n)^{-\rho})$ in both readings. The proof uses a closed bad event in the space of continuous curves together with the two errors. It permits several nearby finite-sample ties.

The limiting probability of either a tie or opposite strict decisions anywhere on the interval is
$$
 \Pr\{UB<0,\ l^d<-B/U<r^d\}.
$$
It is positive for every such interval or zero for all of them. Scaling a direction in the support by $t>0$ multiplies $U$ by $t^{k+d}$ and $B$ by $t^k$, so any positive root can be moved into any prescribed interval. `Edge.transition_iff` gives a resolution-independent test once the face is known. At some finite sample size the two statistics of §62 must have opposite signs with positive probability. In §64, `Cascade.tie_subset_law` therefore gives the same product law for **which intervals contain any exact half-mass tie** as for the endpoint comparisons.

### 66. Can two nearby ties survive?

On the two-term faces of §65 the answer is **no** with probability tending to one. On any fixed $[l,r]\subset(0,\infty)$ the posterior reaches the threshold either zero times or exactly once. In the second case the tie is interior and the derivative of the actual readout in $w$ is nonzero. The sign of the higher-degree empirical statistic in §62 determines the orientation. `Edge.threshold` in [EdgeCount](../RatiSLT/Analytic/EdgeCount.lean) identifies the strict decision at **every** multiplier on both sides of that tie.

Here is the extra analytic step. A uniform approximation to the values alone can miss additional nearby zeros. Let $Z(\beta)$ be the signed unnormalized evidence, with the common empirical reference factored out. Write $T(\beta)=(n\beta)^{-\lambda}L^{m-1}$ with $L=\log(n\beta)$ and $(\lambda,m)$ the leading pole. [SecantExpansion](../RatiSLT/Analytic/SecantExpansion.lean) evaluates both endpoints of a relative step $L^{-(\rho+1)}$ to accuracy $o_P(L^{-(2\rho+1)})$ before dividing by the step. [ThermalSlope](../RatiSLT/Analytic/ThermalSlope.lean) bounds each component's secant error by its evidence at $\beta/4$ and $2\beta$. Together they give, for any real $t$ and any face at positive order $\rho$,
$$
 \frac{L^\rho}{T(\beta)}
 \left[\beta Z'(\beta)-(-\lambda+t)Z(\beta)\right]
 =\sum_{aj+r=\rho}(j/2-t)w^jD_{jr}(\xi_n)+o_P(1).
$$
The expansion holds at data-dependent multipliers in a fixed positive compact interval. At $t=k/2$ the lower power disappears, leaving $(d/2)w^{k+d}U_n$. The leading coefficient has no limiting atom at zero. Thus $\beta^{\lambda-k/2}Z(\beta)$ is strictly monotone with high probability. Its positive normalization preserves all signs and simplicity of the root. The raw posterior itself need not be monotone.

In the experiments of §63, `Cascade.count_law` therefore gives the product law of §64 for **exact crossing counts**. For any chosen subset of scales, count a sample only if every selected interval contains one simple half-mass crossing and all other intervals contain no tie. The limiting probability is $\prod_{k\in S}p_k\prod_{k\notin S}(1-p_k)$. The conclusion is local to the specified intervals.

### 67. First and permanent sample-size crossings

Let $B$ be the incumbent and $C$ the challenger. Suppose their reference densities agree almost surely under the data law. Write $p_i(n)=\lambda_i\log n-(m_i-1)\log\log n$, set $G_n=p_C(n)-p_B(n)$, and charge $B$ an additional **tempered** loss $d_n$ per observation. The comparison starts at $n$. Freeze the model, charge and temperature while the stream continues. At $n+k$ the log odds for $C$ are

$$
f_n(k)=F_B(n+k)-F_C(n+k)+(n+k)d_n.
$$

[Passage](../RatiSLT/Analytic/Passage.lean) takes $H_n=o(n)$, $d_n\to0$, $c_n=G_n-nd_n\to+\infty$ and $H_nd_n-c_n\to+\infty$. Such a sweep exists **iff** $\lambda_B<\lambda_C$ or $\lambda_B=\lambda_C$ and $m_B>m_C$. For example take $c_n=\sqrt{G_n}$ for large $n$ and $H_n=\lceil 2c_n/d_n\rceil$. Any growing $c_n=o(G_n)$ works.

Measure dates from $n$. Let $\tau_r$ be the first $k$ with $f_n(k)\ge r$, and $\sigma_r$ the first $k$ with $f_n(j)>r$ for **all** $j\ge k$. With probability tending to one both exist, $0<\tau_r\le\sigma_r\le H_n$, and uniformly for every $k$ between them,

$$
d_n k-c_n = r+R_C(n,\beta)-R_B(n,\beta)+o_p(1).
$$

This holds simultaneously for bounded $r$ and compact positive temperature ranges. `Passage.joint` gives the joint weak limit of any finite list of these centered dates, allowing a different comparison, target and convergent starting temperature for each. Replace the residuals on the right by the corresponding negative log Watanabe integrals of the **same joint Gaussian field**. The dates need not coincide. The result rules out later returns and leaves the history before the chosen starting date unrestricted.

[StreamControl](../RatiSLT/Analytic/StreamControl.lean) applies a maximal inequality to centered log likelihoods with the prior-essential $\sqrt K$ envelope. [SamplePath](../RatiSLT/Analytic/SamplePath.lean) compares prefix integrals at two slightly shifted temperatures. For each deterministic block the maximum change in reference-centered free energy is $O_p(\sqrt{H_n/n})$. [FutureBound](../RatiSLT/Analytic/FutureBound.lean) spends summable error probabilities on doubling intervals to control the entire infinite tail. [`NormalCrossing.sample_size_passage`](../RatiSLTExamples/PhaseTransition.lean) realizes the law with normalized singular densities, even with a positive common loss offset that makes all components misspecified.

### 68. First and permanent recovery by several readers

[SharedPassage](../RatiSLT/Analytic/SharedPassage.lean) conditions on the training stream. In a false world each reader gives the default report. In a true world it draws from its binary posterior, and selecting the challenger certifies the label. This specifies the observation channel. At row-overlap tolerance $t\in(0,1)$, put $r=\log((1-t)/t)$. The conditional `partAt` partition is the two fibers exactly when **every** reader's log odds reach $r$ (for a nonconstant label). A single failure still pools all worlds. `Readers.learnable` identifies the full `learnablePart` almost surely for every sufficiently late start and all positive starting temperatures, even on infinite world spaces.

`Readers.recovery` identifies the actual first date of separation and the first date from which separation persists, counting equality as success. For active readers let $d_{in}$ be the tempered differential and $c_{in}$ the starting deficit in §67. Choose shared units $a_n>0,z_n$ such that $a_n/d_{in}\to v_i$ and $(a_n/d_{in})c_{in}-z_n\to w_i$. For either date $T_n(r)$ measured from the prefix, `Readers.Clock.law` gives

$$
a_n T_n(r)-z_n \;\Rightarrow\;
\max_{i\ \mathrm{active}}\{w_i+v_i[r+R_{C_i}^\infty-R_{B_i}^\infty]\}.
$$

The joint law at finitely many tolerances uses the same field throughout. These are random times for conditional report channels. They need not agree with dates calculated after averaging out the training stream. `Readers.design` supplies common units and a common charge whenever at least one challenger has a strictly higher asymptotic penalty. With a $\sqrt{\log\log n}$ cushion the active set consists exactly of readers maximizing $(\lambda_C-\lambda_B,m_B-m_C)$ lexicographically.

### 69. What one infinite data stream guarantees

Fix a basin on an **arbitrary measurable observation space**, and draw an iid stream. Use the Watanabe assumptions of §4. In particular the reference can be misspecified. Write $K_n$ for the empirical excess loss and $K$ for its population counterpart. [IteratedLog](../RatiSLT/Analytic/IteratedLog.lean) gives deterministic $c,C,T>0$ (enlarging the constants if needed) such that on almost every stream, eventually at every date,

$$
n(K_n(w)-K(w))^2 \le c K(w)\log\log n
\quad\text{for prior-almost every }w.
$$

Consequently, with $s=n\beta$ and reference fit $\widehat L_n$,

$$
\left|F_n(\beta)-s\widehat L_n-\lambda\log s+(m-1)\log\log s\right|
\le C+\tfrac12 c\beta\log\log n
\qquad (\beta>0,\ s\ge T).
$$

The same event works for every temperature, including choices based on the future. For $s\to\infty$ and $\beta\log\log n\to0$, `tempering_path` and `Tempering.energy_limit` give the **signed** limit $-\log A_B$ for the expression inside the absolute value. In particular the optimal inverse temperature, the two-temperature estimator and the three-energy estimators in §14 have almost-sure guarantees for general data. On a compact positive temperature interval the residual is $O(\log\log n)$ almost surely. This leaves room for fluctuations on the multiplicity scale.

**Why second moments suffice.** Measure the centered partial sum by its prior-essential bound in units of $\sqrt K$. The fixed-date quantile bound and one-step second moment come from the resolved processes. [Excursions](../RatiSLT/Analytic/Excursions.lean) restarts at each first exit from a ball of radius $2r$. If an exit by time $T$ has probability at most $1/4$, the probability of $k$ exits by $sT$ is at most $4^s2^{-k}$. At horizon $2^{j+1}$ take $s=1+\lfloor\log_2(j+1)\rfloor$, $T=\lfloor 2^{j+1}/s\rfloor+1$, $r$ a constant times $\sqrt T$ and $k=4s$. The failure probabilities are summable. Each exit costs at most $3r$ plus its squared last jump divided by $r$. The sum of squared one-step bounds is eventually at most linear by the scalar strong law. This yields the $\sqrt{n\log\log n}$ upper bound. A sharp limsup constant would require further analysis.

The event here can be intersected over any fixed countable family. The finite-alphabet bound in §14 still has the stronger quantifier over **all** basins on the same event, with a confidence level specified in advance.

### 70. Which reference deviations recur on one path?

A central limit theorem describes the fluctuation at a particular date. It does not tell us how large the excursions will be if we keep watching. Let $C$ be an anchor basin, and let $f_i=\ell_i-\ell_C$ for the reference log likelihoods of a finite family. Assume only $f_i\in L^2(q)$, and put $g_i=f_i-E_q f_i$. The individual $\ell_i$ can have infinite first absolute moments. Set

$$
R_n=\sqrt{2n\log\log n},\qquad Z_{n,i}=R_n^{-1}\sum_{j<n}g_i(X_j).
$$

For almost every iid stream the sequence $Z_n$ is relatively compact with cluster set

$$
\mathcal E=\left\{z:\ \left(\sum_i u_i z_i\right)^2
  \le E_q\left[\left(\sum_i u_i g_i\right)^2\right]\quad\text{for every }u\right\}.
$$

[CovarianceBall](../RatiSLT/Analytic/CovarianceBall.lean) proves this vector law of the iterated logarithm and two ways to evaluate it. With $\Sigma_{ij}=E_q[g_i g_j]$ the set is exactly $\{\Sigma u:u^\top\Sigma u\le 1\}$, including rank-deficient matrices. In each direction the upper bound is attained. Taking separate intervals in each coordinate can yield impossible joint predictions.

**Proof in Lean.** [LogDeviation](../RatiSLT/Analytic/LogDeviation.lean) tilts bounded scores at rate $R_n/n$. A first-crossing bound on the likelihood ratio gives the upper law via a fine geometric grid. The same change of measure in a direction $h$ with $E_q h^2<1$ gives a probability at least $1/(2\log n)$ of approaching every covariance $E_q[g_i h]$ simultaneously. [BoundedLaw](../RatiSLT/Analytic/BoundedLaw.lean) gets infinitely many visits on disjoint geometric blocks, controlling the older prefix by choosing a large block ratio. [SquareLaw](../RatiSLT/Analytic/SquareLaw.lean) uses §69 to bound the cost of removing the tails by a constant times their centered $L^2$ norms. This is an endpoint vector law. For the stronger functional invariance principle see [Strassen (1964)](https://doi.org/10.1007/BF00534910).

**Transfer to empirical free energy.** [PathSelection](../RatiSLT/Analytic/PathSelection.lean) takes $s=n\beta_n\to\infty$, arbitrary log prior charges $v_{n,i}$ and a multiplier $w_n$ with a finite limit and $w_n\beta_n R_n\to a$. Write

$$
D_{n,i}=-sE_q f_i+\lambda_i\log s-(m_i-1)\log\log s-\log A_i + v_{n,i}.
$$

On one event for all these choices, including data-dependent schedules and any common centering $r_n$, if $w_n(D_n-r_n)\to d$ then

$$
\operatorname{Cluster}\left(w_n(F_n+v_n-s\widehat L_{C,n}-r_n)\right)
 = \{d-a z : z\in\mathcal E\}.
$$

When $w_n=1$, allow also $D_{n,i}-r_n\to+\infty$ off a nonempty set $S$ of finite limits. The exact posterior cluster set consists of the weights $\mathbf1_{i\in S}\exp(a z_i-d_i)$ normalized over the family, for $z\in\mathcal E$. At fixed priors this places the first nonconstant recurrent mixtures at $\beta_n$ of order $1/R_n$ when there are different predictions among the champions. For a vanishing positive multiplier, strict victory in one feasible direction implies a subsequence with posterior mass tending to one. Strict victory in every direction gives convergence to one along the entire stream. The comparison allows diverging scaled gaps against other basins.

### 71. Which tied mixtures are attainable?

Suppose $w_n>0$ tends to zero and the scaled centers in §70 tend to $d$. A perturbation $V_n$ of the charges is **subleading** if $w_n V_{n,i}\to0$ for all $i$. It can still have an arbitrarily large effect on the unscaled odds.

[Robustness](../RatiSLT/Phase/Robustness.lean) characterizes the mixtures that can recur under some such perturbation. In the empirical setting, `SampleLaw.attainable` says that $p$ can occur along a subsequence exactly when

$$
\exists z\in\mathcal E,\qquad
\operatorname{supp}(p)\subseteq\arg\min_i(d_i-a z_i).
$$

All supported labels need **one common direction**. The construction `steer` only inspects present and past charges and energies. Given $p$, propose moving its positive coordinates to energies $\min_j(F_{n,j}+v_{n,j})-\log p_i-1/\sqrt{w_n}$, leaving all other coordinates alone. Accept the proposal only if its scaled cost in every coordinate is at most $1/(k+1)$ after $k$ earlier acceptances. The adjustment is subleading on every input path. Whenever the displayed condition holds, the rule accepts infinitely often and the posterior tends to $p$ along the accepted dates. This is a sensitivity result for adaptive reweighting. It makes no claim that one fixed prior realizes arbitrary mixing proportions.

Write $\sigma_{ji}^2=\operatorname{Var}_q(\ell_j-\ell_i)$. The scaled log odds of $i$ against $j$, less their deterministic center, fill the exact interval $[-|a|\sigma_{ji},|a|\sigma_{ji}]$ in the limit. By `SampleLaw.robust_iff` the posterior on $i$ tends to one under **every** subleading perturbation precisely when

$$
\forall j\ne i,\qquad d_j-d_i>|a|\sigma_{ji}.
$$

Equality is enough to lose robustness. For a fixed prior, lower-order terms at that boundary can still matter.

### 72. Can concentration in probability coexist with recurrent reversals?

Yes, even for fixed prior weights. Let $h_n=\log\log n$, $R_n=\sqrt{2nh_n}$, $u_n=\beta_n R_n$. Suppose $c h_n\le u_n\le C\log n$ eventually for positive constants, with $u_{n+1}-u_n\to0$. The deterministic gap $G_{ji,n}=D_{n,j}-D_{n,i}$ from §70 favors $i$ when positive. Require vanishing one-date changes in this gap and

$$
G_{ji,n}/u_n=d_j+O(1/h_n),\qquad d_j>0
$$

for every rival $j$. Only reference contrasts against $i$ need moments. At any prescribed late date, the log odds of $i$ against $j$ divided by $u_n$ tend to $d_j$ in probability under second moments. Thus $P_n(i)\to1$ in probability, where $P_n$ denotes the posterior. Under third absolute moments, [Recrossing](../RatiSLT/Analytic/Recrossing.lean) proves the following alternatives on almost every iid stream.

* If $\sigma_{ji}<d_j$ for all rivals, then $P_n(i)\to1$.
* If **any** rival satisfies $\sigma_{ji}\ge d_j$, the set of subsequential limits of $P_n(i)$ is **all of** $[0,1]$. In particular, equality already permits arbitrarily confident reversals.

`Basin.recrossing` allows an arbitrary finite family, dependent score fluctuations and moving deterministic charges. Its conclusion concerns one marginal. The possible *joint* limiting posterior vectors must respect common directions as in §71.

**Why equality counts.** For a centered iid sum $S_n$ of variance $n\sigma^2>0$, [Overshoot](../RatiSLT/Analytic/Overshoot.lean) proves $h_n(\pm S_n/R_n-\sigma)$ is unbounded above in both directions, almost surely. This is a specific lower-class result in the sense of [Erdős (1942)](https://www.renyi.hu/~p_erdos/1942-04.pdf). [GaussianComparison](../RatiSLT/Analytic/GaussianComparison.lean) replaces one observation at a time inside a cubic spline. For a variance-one summand with finite third absolute moment, testing beyond $u+K/u$ standard deviations gives a positive multiple of $e^{-u^2/2}/u$ less an error of order $u^3/\sqrt n$ for fixed $K\ge0$. Taking $u=\sqrt{2h_n}$ on disjoint blocks of length $(2+\lceil\log j\rceil)^{6j}$ gives a divergent probability sum and makes the old prefix negligible at this precision.

[Moderate](../RatiSLT/Analytic/Moderate.lean) transfers the overshoot to the moving boundary. The third moment also controls the one-observation change in the walk. The tempered Watanabe remainder after subtracting its amplitude tends to zero on the same path. The posterior therefore takes arbitrarily small steps at late dates. Its visits near zero and one force visits to every intermediate probability.

### 73. The critical inverse temperatures in closed form

[PathThreshold](../RatiSLT/Analytic/PathThreshold.lean) reduces §72 to two comparisons with no asymptotic remainder hypotheses on the user’s side. Use $c>0$ and $R_n=\sqrt{2n\log\log n}$. The favored label $i$ must beat each rival in the lexicographic order in the table. For each listed rival take the indicated cutoff.

| Order, best first | Inverse temperature | Rivals contributing a cutoff | Cutoff $c_j$ |
| --- | --- | --- | --- |
| Lower loss, smaller RLCT | $c\log n/R_n$ | Equal loss, $\sigma_{ji}>0$ | $(\lambda_j-\lambda_i)/(2\sigma_{ji})$ |
| Lower loss, smaller RLCT, larger multiplicity | $c\log\log n/R_n$ | Equal loss and RLCT, $\sigma_{ji}>0$ | $(m_i-m_j)/\sigma_{ji}$ |

A loss comparison can always be read as the sign of the mean log likelihood ratio. Let $c_*$ be the smallest listed cutoff or $+\infty$ if there are no such rivals. With finite third absolute moments of the reference contrasts, almost surely

* $0<c<c_*$ gives posterior mass on $i$ tending to one.
* $c_*\le c$ gives every mass in $[0,1]$ along subsequences.

`Penalty.simultaneous` uses a single event over **all** $c$ and all charges converging to finite limits. Thus the pathwise conclusion also holds for a coefficient picked after inspecting the data. At deterministic dates with prescribed $c$ and convergent charges, `Penalty.dated` gives concentration in probability on both sides under second moments alone.

The factor of two follows from $\log(n\beta_n)/\log n\to1/2$. The multiplicity coefficient is unchanged because $\log\log(n\beta_n)-\log\log n\to-\log2$. Even the finer correction at equality is covered by §72. `FamilyPath.recross` discards larger gaps only after proving that their full posterior contribution vanishes. Its subsequence with all centered reference fluctuations close to zero comes from the joint covariance ellipsoid in §70.

### 74. A common label can be recoverable at late dates and lost along the stream

[Erasure](../RatiSLT/Phase/Erasure.lean) lets a reader disclose a finite label $f(\theta)$ with probability $p_r$ and return an erasure otherwise. Conditional on the training data the disclosure probability is independent of the hidden state. Different fibers have total variation distance $p_r$. With $p=\min_r p_r$ the common partition at tolerance $0<t<1$ is the fiber partition exactly when $p\ge 1-t$ for nonconstant $f$, and the universal cell otherwise. The learnable part on the whole stream is the fiber partition if $p_n\to1$ and the universal cell otherwise.

[SharedReversal](../RatiSLT/Analytic/SharedReversal.lean) takes $p_r$ to be the **actual posterior probability** of a designated basin. Readers may have different observation spaces, singular models, priors and temperatures. Their streams may have arbitrary dependence across readers. Each stream is i.i.d. under its own law.

* With second moments of reference contrasts, `dated_part` gives recovery at every fixed interior tolerance in probability for each prescribed admissible rule.
* With third moments, `coordinate` supplies one deterministic subsequence. Almost surely every reader returns to reliability one along it for **all** admissible rules. This uses simultaneous convergence in probability of a finite vector of normalized reference scores.
* For the plans in §73, `Reader.stable_plan` and `JointPath.learns_iff` give permanent recovery of a nonconstant label exactly when **every** reader lies strictly below its cutoff. One equality or violation suffices for both partitions to recur at every interior tolerance and for $p_n$ to visit every nonempty relatively open subinterval of $[0,1]$ infinitely often.

For any finite decision problem, let $V_0$ and $V_f$ denote the optimal expected rewards without and with the label. The minimum of the individual optimal rewards is exactly $(1-p)V_0+pV_f$. In the reversal regime its subsequential limits fill $[V_0,V_f]$. By `JointPath.value_limit_iff` the reward still converges to $V_f$ precisely when one action is optimal on every label. This concerns individual Bayes choices conditional on each report, with no assumption on how the reports are coupled.

### 75. When a whole group wins and its members keep switching

Suppose $A$ is a nonempty group tied for the lead through the chosen penalty in §73. For an outside rival $j$ tied at all earlier orders, write $g_a$ for the centered log reference contrast of $j$ against $a\in A$. Replace the pairwise standard deviation in §73 by

$$
d(j,A)=\min_{p\in\Delta(A)}\Big\|\sum_{a\in A}p_a g_a\Big\|_{L^2(q)}.
$$

Equivalently this is the distance from the rival’s centered log reference to the convex hull of the group’s centered references, measured relative to any common anchor. Only the contrasts need moments. In [GroupDistance](../RatiSLT/Analytic/GroupDistance.lean), `Hull.minimax` proves that $d(j,A)$ is the largest **simultaneous** advantage $\min_a y_a$ over joint covariance excursions $y$. It is zero exactly when a convex combination of the contrasts vanishes almost surely. In particular pairwise comparisons can all suggest vulnerability while the group is fully protected.

Let $U_n=\beta_n R_n$ and let $\delta_j$ be the deterministic margin divided by $U_n$ in the limit. For §73 this is $(\lambda_j-\lambda_i)/(2c)$ or $(m_i-m_j)/c$ for any $i\in A$. Write $\Pi_n(A)=\sum_{a\in A}\Pi_n(a)$. [GroupContact](../RatiSLT/Analytic/GroupContact.lean) and [GroupThreshold](../RatiSLT/Analytic/GroupThreshold.lean) give the exact almost-sure interval of subsequential limits

$$
\operatorname{Clust}_{n\to\infty}\left(\frac{1}{U_n}\log\frac{\Pi_n(A)}{\Pi_n(j)}\right)
=
\left[\delta_j-d(j,A),\ \delta_j+\max_{a\in A}\|g_a\|_2\right].
$$

With third moments of reference contrasts this holds on one event for every group and both schedules. `GroupDrift` also allows more general time-varying charges and inverse temperatures. Group selection in probability at prescribed late dates requires only second moments for the fixed plans.

* All lower endpoints positive imply $\Pi_n(A)\to1$. A single negative endpoint gives every group mass in $[0,1]$ along subsequences.
* At a zero endpoint the same recurrence follows if the closest point is a member $g_a$ with $\langle g_b,g_a\rangle>\|g_a\|_2^2$ for every distinct score $g_b$ in $L^2$. Duplicates are allowed. One such contact suffices even with several simultaneous critical rivals.
* On a line the contact condition is automatic at positive width. For $g_a=s_a f$ and $\|f\|_2=1$, the width is $\max(0,\min_a s_a,-\max_a s_a)$. `Leads.line` settles the full threshold including equality. At an unexposed contact in higher dimension the first-order trace alone is inconclusive. §§78–79 resolve equality using the rank of the closest face.

### 76. Which mixtures persist together at the two critical scales?

Consider any finite list of empirical basins. On its lowest-loss set let the log reference ratios be $(a_j-a_i)f(X)$, where $f$ is centered, has standard deviation $\sigma>0$ and finite third absolute moment. Higher-loss alternatives only need integrable log references. With $U_n=\log(n\beta_n)$, $V_n=\log U_n$, write the scalar fluctuation as $\beta_n\sum_{k<n} f(X_k)$. A pair $(x,y)$ describes fluctuations $xU_n+yV_n+t+o(1)$ for finite offset $t$.

| Schedule in §73 | Accessible pairs $(x,y)$ |
| --- | --- |
| RLCT | $[-2c\sigma,2c\sigma]\times\mathbb R$ |
| Multiplicity | $\{0\}\times[-c\sigma,c\sigma]$ |

[TiltWindows](../RatiSLT/Analytic/TiltWindows.lean) proves that **every** finite offset occurs at each listed pair, even on the boundary. The strict overshoot in §72 is essential there. At the RLCT scale some sequences escape all fixed secondary offsets. [Windows](../RatiSLT/Phase/Windows.lean) clips that secondary coordinate beyond all pairwise cut locations, preserving strict decisions.

At each pair minimize $(L_i,\lambda_i-a_i x,1-m_i-a_i y)$ lexicographically. On the minimizing set take weights proportional to $A_i e^{t a_i-w_i}$, with Laplace amplitude $A_i$ and limiting negative log prior $w_i$. Take the closure in $t$ separately at every pair. `TiltPath.clusters` proves that the union is exactly the posterior cluster set. Every infinite itinerary of these mixtures occurs in order with any prescribed positive errors and finite block lengths. This holds on one full-measure event for all $c>0$ and convergent charges. A posterior expectation converges exactly when all accessible slope classes have the same conditional mean, including classes in the interior of a tied face.

For bounded positive panels a reader confuses two states precisely when some common pair makes two sources optimal that can emit the same report. Separate accessibility in the two states is insufficient. `Basin.tilt_readers` computes the shared learnable partition by taking components of these links. Each reader can have a different law and schedule. Only the two states being compared by that reader need the same scalar fluctuation.

### 77. Two independently chosen cutoffs in one normalized experiment

[Reversals](../RatiSLTExamples/Reversals.lean) takes any $u,v>0$, a dimension index $d\ge0$ and any finite list of interior or endpoint positions $p_j\in[0,1]$. Each row is a normal crossing. The true data are fair signs $f=\pm1$ with the first bit always true. At the optimum the log likelihood is $-\log 2-(1+u+v)+a f$ for the listed slope $a$. The remaining probability on observations with first bit false normalizes the model. This mass is positive throughout each parameter region, so every basin is strictly misspecified. All basins have the same optimal expected loss.

| Label | Slope | RLCT | Multiplicity |
| --- | --- | --- | --- |
| Home | $0$ | $1/4$ | $d+3$ |
| Kin | $u$ | $1/4$ | $d+2$ |
| Inside $j$ | $p_j u$ | $1/2$ | arbitrary $e_j+2$ |
| Outer | $u+v$ | $1/2$ | $d+2$ |

The distance in §75 from an inside rival to the leading group is zero. Only Outer can force a group reversal. On the same infinite sample, with any convergent log charges, `Design.reversals` and `Design.mixtures` give the following exact diagram. Each segment includes **all** mixtures of its endpoints. The report column uses a sensor reading a fine label on Home, its coarsening on Kin and silence elsewhere.

| Schedule | Condition | Recurrent posterior vectors | Persistently recoverable report |
| --- | --- | --- | --- |
| Multiplicity | $c<1/u$ | Home alone | Fine |
| Multiplicity | $c\ge1/u$ | Home–Kin | Coarse |
| RLCT | $c<1/(8v)$ | Home–Kin | Coarse |
| RLCT | $c\ge1/(8v)$ | Home–Kin and Kin–Outer | Silent |

The larger recurrent set contains no mixture assigning positive mass to both Home and Outer. Their posterior product tends to zero even in the last row. At fixed late dates the leading group on the RLCT schedule and Home on the multiplicity schedule still have mass tending to one in probability.

`Gibbs.closure_simplex_iff` gives the general principle behind the segments. The closure fills the whole simplex exactly when the score map realizes arbitrary log odds. `Line.ActiveSets.layers` applies it to an accessible collection of supports. `Design.hierarchy` computes the common part of the reports in the last column for arbitrary finite groups of readers, bounded positive panel sizes and state-dependent converging log charges. Readers’ training histories can be coupled. The sensor reads the labels by construction, so the conclusion concerns preservation of information transmitted by that sensor.

### 78. How many displacements can recur at a critical contact?

A first-order cluster set says which scores approach an endpoint. At the cutoff in §75, selection depends on **how closely they approach it together**. Write $T_n=\log\log n$, $H_n=\sqrt{2T_n}$ and $Y_n(f)=\sum_{k<n}f(X_k)/(H_n\sqrt n)$. For a finite orthonormal family of centered scores in $L^2(q)$ with finite third absolute moments, designate one score $i$ as radial. Put $u_n=T_n(Y_n(i)-1)$. [JointExclusion](../RatiSLT/Analytic/JointExclusion.lean), `Joint.dimension_iff`, gives the almost-sure equivalence

$$
\exists C<\infty,\quad
u_n\ge -C,\qquad
\max_{j\ne i}|T_nY_n(j)|\le C(1+|u_n|)
\quad\text{infinitely often}
\quad\Longleftrightarrow\quad
\#\{\text{scores}\}\le4.
$$

The side condition is vacuous for a single score. No independence between coordinates within an observation is needed.

* Through four constrained scores, [JointRecurrence](../RatiSLT/Analytic/JointRecurrence.lean), `Joint.recurrence`, allows every integer $k\ge0$ as a target. Infinitely often $k<u_n<k+30$ and each constrained tangent satisfies $|T_nY_n(j)|\le14$. Any number of additional orthonormal coordinates may simultaneously satisfy $|H_nY_n(j)-b_j|\le30$ for prescribed centers $b$. The constants are proof bounds.
* Starting at five scores, `Joint.exclusion` rules out every fixed allowance eventually, even one chosen after seeing the sample path.

**Why the boundary is four.** [VectorComparison](../RatiSLT/Analytic/VectorComparison.lean) matches the first two moments of one observation at a time against a smooth product test. [BoxBounds](../RatiSLT/Analytic/BoxBounds.lean) uses this to bound the probability of a short radial interval with $r-1$ confined tangents. At a fixed date near $m$ the Gaussian contribution has scale $1/(\log m\,H_m^r)$. The comparison error is $O(H_m^3/\sqrt m)$ uniformly in the centers. The radial bands in the upper estimate have an exponentially decreasing factor that absorbs the wider tangential intervals.

Testing the whole block $[m,2m]$ gains order $H_m^2$ opportunities. For the lower bound, keep a disjoint part of each success on a spaced grid by restricting future increments. At $r=4$ the resulting probabilities on independent blocks of lengths $2(2+\lceil\log j\rceil)^{6j}$ dominate a positive multiple of $1/(j\log j\log\log j)$. Restoring the old prefix costs only a bounded displacement. For the upper bound [ExcursionCover](../RatiSLT/Analytic/ExcursionCover.lean) conditions on the first visit in each short interval. Each such visit has at least half a chance to leave a trace in an enlarged box at its right endpoint. At $r=5$ the resulting bound $O(1/(\log m\,H_m^3))$ is summable over $m=2^\ell$. This is a directional question with shrinking transverse allowances. For background on upper and lower classes of Euclidean norms see [Einmahl](https://arxiv.org/abs/2107.13229).

### 79. The exact group cutoff, including every tie

At the zero margin of §75 let $d>0$ be the hull distance. Among variance-minimizing mixtures $p$ take one with **largest support**. Define

$$
r(j,A)=\operatorname{rank}\left(p_a p_b\,\mathbb E_q[g_a g_b]\right)_{a,b\in A}.
$$

This is the dimension of the linear span of the closest face, counting the direction from zero to the nearest point. Repeated or dependent scores count only through that span. [NearestFace](../RatiSLT/Analytic/NearestFace.lean) proves that the support contains every index used by any minimizer and the rank is intrinsic. Counting every point on the supporting hyperplane can give a larger number.

On the common event of §75, [GroupThreshold](../RatiSLT/Analytic/GroupThreshold.lean) (`GroupPath.ranked_odds`, `GroupPath.classification`) gives the following rule for each active rival, with $\delta_j>0$.

| Margin and contact | Log odds $\log(\Pi_n(A)/\Pi_n(j))$ |
| --- | --- |
| $\delta_j>d(j,A)$ | Tend to $+\infty$ |
| $\delta_j=d(j,A)$ and $r(j,A)\ge5$ | Tend to $+\infty$ |
| $\delta_j=d(j,A)$ and $r(j,A)\le4$ | Tend to $-\infty$ along a subsequence |
| $\delta_j<d(j,A)$ | Tend to $-\infty$ along a subsequence |

If all rivals are in the first two rows, the group mass tends to one. **One rival in either of the last two rows gives the entire interval $[0,1]$ of subsequential group masses.** The statement uses actual integrated evidences, with the reference contrasts on one common iid stream having finite third absolute moments. The bounded correction allowed in `Drift` and the almost-sure Watanabe remainder are both absorbed at the finer scale. All active rivals may be dependent.

In particular `Penalty.Leads.ranked_cutoff` settles the boundary for both schedules of §73. Below the minimum threshold over positive-width challengers the group wins permanently. Above it, all masses recur. **At equality permanence holds exactly when every challenger attaining the minimum has rank at least five.** If there are no positive-width challengers, `Leads.ranked` gives permanence for every $c>0$. The in-probability conclusion at prescribed late dates still holds on both sides.

The rank distinction comes from [ContactRank](../RatiSLT/Analytic/ContactRank.lean). In [ScoreFrame](../RatiSLT/Analytic/ScoreFrame.lean) we take the normalized closest point as the first coordinate. At rank at least five, a joint advantage within any fixed short-scale tolerance bounds every supported weighted displacement by a constant times one plus the radial excess. The exclusion in §78 then forces at least one group member to win with a diverging margin at every late date. At rank at most four, use the recurrence in §78 on the supported coordinates. Unsupported ties admit one common strict displacement in the orthogonal complement. Otherwise a small change in mixture coefficients would add a new index while retaining all old ones at the same distance. That displacement requires only ordinary standard-deviation precision, which costs no extra powers of height.

### 80. Matching every comparison with the outsider still leaves the endpoint open

[ReferenceDesign](../RatiSLT/Analytic/ReferenceDesign.lean) adds a finite mark to an arbitrary experiment. The truth chooses a uniform coordinate $j$, a fair sign and a bit that is always on. For code $v_i$ and sufficiently large charge $a_i$ the on-bit likelihood factor is

$$
\frac{\exp(\pm\sqrt{|J|}\,v_i(j)-a_i)}{2|J|}.
$$

The other bit receives the complement for that coordinate and sign. This preserves normalization, makes every model strictly misspecified and adds $a_i+\log(2|J|)$ to its reference loss. The factor cancels from all local likelihood ratios. In `augment`, factoring any positive semidefinite matrix into row inner products realizes the corresponding increment to all reference contrast covariances. All relative loss increments are free. Only the common additive constant needs to be large.

For [ContactRanks](../RatiSLTExamples/ContactRanks.lean) choose any $0<d<s$ and any finite set of leaders. Each has a normal-crossing minimum and the same population loss as a single outsider. The deterministic advantage is $1/8$ on the RLCT scale or one on the multiplicity scale. The centered comparisons against the outsider occupy $R$ distinct vertices in a regular simplex at distance $d$ from the origin, each of norm $s$. Repetitions are arbitrary. Writing $r=R(s^2-d^2)/(R-1)$, the comparison Gram matrix is

$$
G_{ab}=d^2-r/R+r\,\mathbf{1}_{p(a)=p(b)} .
$$

Equal weight per vertex, divided among its copies, gives $Gu=d^2\mathbf{1}$. `Hull.certificate` and `Hull.Blocks.distance_rank` in [NearestFace](../RatiSLT/Analytic/NearestFace.lean) give distance $d$ and contact rank $R$.

**The entire empirical comparison with each individual leader can be held fixed in law.** Use one radial coordinate and repeat each directed edge of the simplex $t$ times. Each row has $t(R-1)$ copies of each nonzero tangential entry. For $(R,t)=(4,4)$ and $(5,3)$ these histograms agree after padding by zeros. For each leader a permutation preserving the truth matches its free energy and the outsider’s, jointly for every sample, date and inverse temperature. The permutation can depend on the leader.

`ContactRanks.sharp` fixes the number of leaders at any integer at least five, the two widths, every loss and both geometric coefficients. Almost surely on **the same iid stream**, for all converging log charges, at the common cutoff $1/(8d)$ or $1/d$ the rank-four group revisits every mass in $[0,1]$ along subsequences and the rank-five group tends to mass one. The missing information is the dependence among comparisons.

### 81. How many reports preserve a label through reversals?

Suppose a reader knows the training history. Each report independently samples the Bayesian posterior. If the draw lands in group $A$, the output in hidden state $x$ has law $K_x$. Otherwise it has background law $\nu$. Only the output is visible. With $p_n=\Pi_n(A)$ one observation has law $(1-p_n)\nu+p_n K_x$.

For distinct $K_x,K_y$ let $r=1$ if they differ at any zero of $\nu$, and $r=2$ otherwise. Add $\log N_n/r$ to the free energies of basins **outside** $A$ and write $b_n$ for the resulting group mass. [PanelTrace](../RatiSLT/Analytic/PanelTrace.lean) gives the identity

$$
N_n p_n^r =
\left(\frac{b_n}{1-b_n+N_n^{-1/r}b_n}\right)^r
\qquad (N_n>0).
$$

This is a change of variables. The reports still come from the original posterior. As $N_n\to\infty$, a subsequential limit $b<1$ gives the curve of §43 at exposure $(b/(1-b))^r$, with a Poisson limit for new letters and a Gaussian limit for ordinary differences. At $b=1$ the testing distance tends to one. The resulting map of $[0,1]$ is strictly increasing and onto. `Conditional.limit_iff` recovers $b$ from the total variation limit as well.

[GroupLearning](../RatiSLT/Analytic/GroupLearning.lean) applies this to the empirical schedules of §73. Write $g_j$ for the group's advantage against peer $j$ and $d_j$ for its hull distance. Use $\lceil u n^a\rceil$ reports on the RLCT scale or $\lceil u(\log n)^a\rceil$ on the multiplicity scale, with $u,a>0$. For temperature coefficient $c$, **permanent separation requires and suffices that every active outsider satisfy**

$$
a>r(c\,d_j-g_j)
\quad\text{or}\quad
a=r(c\,d_j-g_j)\ \text{and}\ \operatorname{rank}_j\ge5.
$$

Failure makes **every** testing distance in $[0,1]$ recur. More generally `panel_limit` allows any moderate schedule with a common drift, and a growing width whose logarithm satisfies the same drift control. The added margin is the normalized log width divided by $r$.

| Orders passing the test | Reader's permanent view |
| --- | --- |
| Neither | A constant |
| Only 1 | Probabilities of all letters impossible under $\nu$ |
| Both | The full row $K_x$ |

`common` gives the shared learnable part as the connected components generated by equality of each reader's view. Sampling laws, basins, temperatures, sensors and widths can differ across readers. Their streams may be dependent. For any finite question, vanishing worst-state decoding error for every reader is equivalent to factoring through every view. At prescribed late dates, `dated_partition` recovers the common part of the full rows in probability with only finite second moments and finitely many states.

[ContactRanks.panels](../RatiSLTExamples/ContactRanks.lean) realizes this distinction with the matched experiments of §80. Set the common shortfall to $\rho>0$ and choose any two nested finite labels. The background is uniform on the fine alphabet. A successful draw reports either the fine or the coarse label with equal probability, using disjoint alphabets. At $a=\rho$ the persistent partitions are trivial and coarse for ranks four and five respectively. At $a=2\rho$ they are coarse and fine. Off these two endpoints the partitions agree.

### 82. Countably many rivals on a single stream

Take a summable budget $a_i>0$ and nonnegative test supermartingales with initial means $a_i$, all observed through one filtration. [Sequential](../RatiSLT/Phase/Sequential.lean) bounds the probability that **any** finite subset ever reaches $b>0$ by $\sum_i a_i/b$. The same non-strict bound applies to the entire sum. Almost surely, for each $\epsilon>0$ one finite subset leaves out less than $\epsilon$ at every date. This gives pathwise dominated convergence for signed payoffs bounded by these changing capitals. It does not require an integrable supremum over time.

[BinaryEvidence](../RatiSLT/BinaryEvidence.lean) puts coherent binary records on the filtration of the first $n$ draws, starting with the empty word. The induction imports now use the uniform Boolean law directly. For **any** countable library of history-dependent proper forecasters and total stake at most one, [score_barrier](../RatiSLT/InductionScore.lean) bounds by $e^{-b}$ the chance that any forecaster $i$ ever saves at least $b-\log a_i$ nats over the fair law on a prefix to which it assigned positive probability.

[Universal](../RatiSLT/Analytic/Universal.lean) takes a benchmark log score $g$ and the one-step condition $\int \exp(\log p_w-g)\,dq\le1$ with explicit integrability. `likelihoodBound_of_density` proves this for dominated (sub)probability models with $g$ the true log density, including support mismatch. The restricted prior mass is $M_i$. For each fixed $0<\beta_i\le1$ use

$$
R_{i,n}=M_i^{-1}\exp\left(-F_{i,n}(\beta_i)-\beta_i\sum_{t<n}g(X_t)\right),
\qquad Z_n=\sum_i a_i R_{i,n}.
$$

With common temperature the normalized shares are exactly the empirical Bayesian shares for the specified model weights and normalized within-model priors. Different temperatures compare benchmark-relative bets. The ratio is a test process by independence, convexity and integration over parameters. Its factor at the optimum is also a test. The almost sure Wat09 remainder from §69 makes the log of the remaining factor $-\lambda_i\log n+o(\log n)$. Thus $n^u R_{i,n}\to0$ for every $u<\lambda_i$, even without a finite mean reference log score. The total $Z_n\to0$ almost surely, so a positive benchmark atom wins.

Without that atom, suppose for every $v>l$ some basin has benchmark reference almost everywhere and $\lambda_i<v$. Then $n^v Z_n\to\infty$ for every $v>l$, and every fixed finite group with all $\lambda_i>l+u$ has share $o(n^{-u})$. If $l=0$, the relative code length $-\log Z_n$ diverges but divided by $\log n$ tends to zero. Every fixed share vanishes although the shares sum to one at every date. The argument takes a countable intersection of path events and never interchanges a nonuniform Wat09 expansion with the sum.

### 83. Why finite universal mixtures can give the wrong learning coefficient

[SingularPrior](../RatiSLTExamples/SingularPrior.lean) connects the rational [UniversalPrior](../Rati/LogicalInduction/UniversalPrior.lean) API to the analytic integrals. In the [signal family](../RatiSLT/Phase/Signal.lean) take any normalized prior with rational signal moments. To integrate a prefix weighted by signal power $j$, read the next Boolean sign $b=\pm1$ and use the suffix integrals at powers $j$ and $j+1$ with multipliers $1/2$ and $b/4$. `table_eq` verifies a triangular table sharing the repeated calculations. On a cube with signal $\prod w_i^{k_i+1}$ and prior density $\prod w_i^{2r_i}$ the moments are explicit products of rationals, with independent coordinate orders. For any natural-valued horizon function $H$, scale the signal of member $i$ by $1/(1+H(i))$.

- `rationalCode_exact` proves that $2^n$ times the rational `univMixN` prefix weight is the sum of the corresponding empirical likelihood ratios with weights $2^{-i-1}$ for $i<N$. It works on **every** binary word. Truncation converges uniformly in the observation date almost surely in absolute ratio error.
- Every member has the same optimal loss, RLCT $\lambda$ and multiplicity $m$. Every fixed nonempty truncation pays $\lambda\log n+o(\log n)$ almost surely relative to the fair code. The more general `Catalogue.finite_rate` uses the minimum coefficient among all members of a finite fitting subfamily.
- Choose any $u(n)\to\infty$ and any natural cutoff floor $s(n)\to\infty$. `Law.slow` produces **one** $H$ for which the full mixture and every truncation eventually larger than $s(n)$ pay a divergent cost that is both $o(u(n))$ and $o(\log n)$ almost surely. The floor and scale are fixed before choosing the family. The actual cutoff may depend on the path. Every fixed finite group loses its share at least as fast as $o(n^{-a})$ for each $a<\lambda$.

Indeed, member $i$ loses at most a factor two on every word of length $\le H(i)$. Pick $j(n)$ to be the least of the floor $s(n)$ and the integer parts of $\sqrt{u(n)}$ and $\sqrt{\log n}$. It diverges, so one can choose finite horizons with $H(j(n))\ge n$. The mixture ratio is at least $2^{-j(n)-2}$, while §82 gives almost sure decay. The program takes $H$ as input. The existence proof does not compute a modulus of divergence from arbitrary sequences.

Thus even fixed local exponents and absolute approximation uniform over dates give no uniform approximation of the logarithmic bill. The example concerns this countable singular class. It assumes no enumeration of all computable measures.

### 84. What the learner loses on the next observation

For a nonnegative supermartingale $Z$ starting at one, set $g_i=\log Z_{i+1}-\log Z_i$ and $D_n=-\sum_{i<n} E[g_i\mid\mathcal F_i]$. For a likelihood ratio against the truth, $D_n$ sums the KL losses of the **successive mixture predictions**. The order matters. First mix the predictions using the updated weights, then take the logarithm. Tempered evidence generally gives a different score.

[Prediction](../RatiSLT/Phase/Prediction.lean) assumes $g_i\ge-L$ via the multiplicative inequality $Z_{i+1}\ge e^{-L}Z_i$. There is no upper bound on $g_i$. For each $|t|\le1$ it proves

$$
\Pr\{\exists n:\ t(\log Z_n+D_n)-t^2 e^{2L}D_n\ge b\}\le e^{-b}.
$$

The proof compares second derivatives of $e^{ty}$ and $e^y$ on $[-L,\infty)$, then applies Ville's inequality to a second test process. Taking both signs as $t\to0$ gives $|-\log Z_n-D_n|\le\epsilon D_n+O_\epsilon(1)$ simultaneously in time almost surely. Conditional losses are summable exactly on the event $Z_\infty>0$. On any divergent scale, a finite limiting coefficient for code length transfers to $D_n$.

- [Universal](../RatiSLT/Analytic/Universal.lean) transfers a common loss bound through integration over the **empirical** posterior and countable mixing. When the benchmark equals the reference, $D_n/\log n\to\lambda$ almost surely. Accessible coefficient zero gives divergent $D_n=o(\log n)$ for a normalized library.
- [Law.slow_prediction](../RatiSLTExamples/SingularPrior.lean) realizes this separation with **identical positive** coefficients for all individual learners. The full dyadic mixture has infinite cumulative conditional loss below any prescribed divergent scale, by choice of one library for that scale. Changing a truncation at each date injects new capital, so the corresponding code bounds in §83 do not automatically give a sequential risk bound.
- Without the loss floor use $H_n=\sum_{i<n}2(1-E[\sqrt{Z_{i+1}}\mid\mathcal F_i]/\sqrt{Z_i})$. For normalized prediction this sums squared Hellinger distances in the convention with range $[0,2]$. The process $e^{H_n/2}\sqrt{Z_n}$ is a supermartingale even at extinction. Thus $\Pr\{\exists n:Z_n>0,\ H_n+\log Z_n\ge 2b\}\le e^{-b}$. For a matching singular basin $H_n\le(\lambda+\epsilon)\log n$ eventually almost surely.

### 85. Cumulative Wat09 Bayes error on a single stream

[Predictive](../RatiSLT/Analytic/Predictive.lean) starts with an arbitrary basin, with exactly the two-moment assumptions of §69. Write $f(x,w)=\log(p_{w_0}(x)/p_w(x))$, $Z_i(b)$ for reference-relative empirical evidence including the original prior mass, and $\Pi_{i,b}$ for the vendored posterior after $i$ draws. The next factor and its log loss are

$$
R_i(b,x)=\int e^{-b f(x,w)}\,d\Pi_{i,b}(w),\qquad
D_i(b)=-\int\log R_i(b,x)\,dq(x).
$$

At $b=1$, $D_i(1)$ is exactly [Wat09 Definition 6.5](../vendor/slt/SLT/BayesGibbs/Defs.lean), `bayesGeneralizationError`. This is relative to the local optimum, so with misspecification the sign can vary. For $b\ne1$ the fresh likelihood has the same power as the posterior. Ordinary Bayes generalization at another training temperature uses an unpowered fresh likelihood.

- `cumulative_bayes` proves $\sum_{i<n} D_i(1)/\log n\to\lambda$ almost surely. This holds for $D_i(b)$ at every fixed $b>0$, with no realizability, likelihood normalization or bounded-loss premise.
- `predictive_expansion` gives $\sum_{i<n} E D_i(b)=\lambda\log n-(m-1)\log\log n+c_b+o(1)$ at fixed power. The exact identity adds log prior mass and mean residual to the two penalties. It remains valid without integrability of the reference log density. The almost sure statement by itself does not resolve the multiplicity term.
- A predictable $b_i$ may depend on the first $i$ data. Assume an eventual deterministic upper bound and $i b_i\to\infty$ almost surely. Each realized factor is $Z_{i+1}(b_i)/Z_i(b_i)$. `accounting` proves

$$
\sum_{i<n}D_i(b_i)=-\log Z_n(b_n)+\log Z_0+
\sum_{i<n}\log\frac{Z_{i+1}(b_{i+1})}{Z_{i+1}(b_i)}+o(\log n)
\quad\text{almost surely}.
$$

The last sum charges changes of temperature on the **same** data. On a compact positive interval the tangents of the empirical log evidence bound its size by $O(1+\log\log n\sum_{i<n}|b_{i+1}-b_i|)$ along a typical path. Thus variation $o(\log n/\log\log n)$ suffices for the same learning coefficient even without a limiting temperature.

The proof uses resolution twice. A one-draw bound gives $f(x,w)^2\le U(x)K(w)$ with $K$ the population excess loss and $U$ integrable. Along a typical history $n(K_n-K)^2\le D K$ with $D=O(\log\log n)$. To control even a very unlikely fresh draw, integrate a scaled exponential of $|f|$ against the posterior. Completing the square reduces it to the ratio $Z_i(b/2)/Z_i(b)$. Its log is $O(1+D b)$ once $i b$ is large. Interpolation bounds $|\log R_i|$ by $O((1+D)\sqrt{U/(i+2)}+U/(i+2))$ for bounded powers.

[LogAverage](../RatiSLT/Phase/LogAverage.lean) then clips at $(\log(i+2))^{1/4}\sqrt{U/(i+2)}$. The centered clipped scores weighted by $1/\log(i+2)$ have summable second moments. Martingale convergence and summation by parts control their accumulated innovations. Clipping eventually changes no realized draws, and its conditional bias is $o(1/i)$ by the integrable tail of $U$. All these steps use arbitrary measurable observation spaces.

### 86. One-step Bayes and Gibbs errors at different powers

[PredictiveBounds](../RatiSLT/Analytic/PredictiveBounds.lean) allows a fresh likelihood power $\gamma$ different from the posterior power $b$. Write $D_n(b,\gamma)$ for its predictive loss and $G_n(b)$ for Wat09 Gibbs generalization error. For effective size $nb$ large enough, `error_bound` gives, simultaneously for every $\gamma\in\mathbb R$,

$$
0\le nb G_n(b)\le C(1+b D),\qquad
0\le nb\bigl(\gamma G_n(b)-D_n(b,\gamma)\bigr)\le C(1+b D)\gamma^2 .
$$

Here $D$ bounds $n(K_n-K)^2/K$ as in §85. The posterior exponential moment of $nbK/(4A)$ is at most $e$ for $A=O(1+bD)$. A scalar estimate for $y^2\le ar$ gives $e^{-a+y}\le 1+y+3ae^r$. Together they bound the Jensen gap using only an integrable one-draw envelope. In particular $nb$ times the usual Bayes generalization error ($\gamma=1$) is uniformly integrable for bounded positive inverse temperatures at large effective size. This argument uses no exponential moment of the observation law.

At **matched powers** $\gamma=b$, the gap after scaling by $n$ is $O(b(1+bD))$. Hence $nD_n(b,b)\to\lambda$ in probability when $b\to0$ and $nb\to\infty$ in probability. Two stronger versions are useful.

- `cooling_L1` gives mean absolute convergence for bounded nonnegative predictable powers, even if occasionally zero. The direct bound $|D_n(b,b)|\le C b$ handles small effective sizes.
- `predictive_path` works simultaneously on almost every path for all schedules with $nb\to\infty$ and $b\log\log n\to0$, including $b=c/\log n$ for $c>0$.

For fixed $b>0$ the sum of **mean absolute** one-step losses is $O(\log n)$, so any history-dependent weighting in $[0,1]$ preserves this budget. The harmonic averaging lemma upgrades the cumulative law in §85 to $L^1$ convergence (`predictive_L1`) for predictable powers confined to a positive compact interval with the same variation condition. This includes ordinary Bayes prediction at $b=1$.

### 87. How much does switching basins save in prediction?

[Ensemble](../RatiSLT/Analytic/Ensemble.lean) uses the [learning pillar's KL divergence](../Rati/Learning/Information.lean) on the actual posterior over an arbitrary finite family. Let $p_k$ denote these weights, $F_k$ the pooled free energy, $\ell_i$ the reference log likelihood, $L_i=-E_q\ell_i$, and $D_{i,k}$ the local error in §85. The pooled next likelihood factor is

$$
\sum_i p_k(i)e^{\beta\ell_i(X_k)}R_{i,k}(\beta,X_k)=\exp(F_k-F_{k+1}).
$$

At unit power with normalized likelihoods this is the Bayesian predictive density. For general powers it is a score factor. Sampling a basin under the old weights instead and using its forecast costs exactly $\mathrm{KL}(p_k\Vert p_{k+1})$ more in log loss, averaging over that choice for the same new datum. `conditional_change` proves the identity given the first $k$ observations. The sampled strategy's conditional expected loss is $\sum_i p_k(i)(\beta L_i+D_{i,k}(\beta))$.

Fix $\beta>0$ and a loss minimizer $a$. Assume integrable reference log likelihoods and square-integrable contrasts from $a$. A strictly inferior basin has mass smaller than every inverse polynomial almost surely. Its **mean** mass is $o(1/k)$ (`excluded_mean`). The proof charges large reference excursions to their squared normalized scores and large local remainders to their absolute values, two uniformly integrable bounds. Thus cumulative expected population regret is $o(\log n)$. By §86 the within-basin cost contributes $O(\log n)$ even in absolute value.

With $Z$ the centered joint Gaussian of the reference contrasts from $a$, `Joint.change_limit` proves

$$
\frac{\sum_{k<n} E\,\mathrm{KL}(p_k\Vert p_{k+1})}{\beta\sqrt n}
\longrightarrow E\max_{i:L_i=L_a} Z_i .
$$

The Gaussian maximum comes from the mean free energy of the union. `Ensemble.gain_iff` says this limit is positive exactly when a loss minimizer disagrees with $a$ on a set of positive observation probability. Equal learning coefficients are unnecessary. KL measures the size of weight changes, so this is distinct from counting changes of the most likely label.

### 88. From posterior motion to the crossings of empirical leaders

Keep the assumptions and notation of §87. Put $S_i(n)=\sum_{k<n}\ell_i(X_k)$ and $A=\{i:L_i=L_a\}$. A predictable allocation $b_k$ may split its mass arbitrarily among maximizers of $S_i(k)$ on $A$. It is a comparison strategy with access to $A$. Define

$$
T_n=\frac{\sum_{k<n}\mathrm{KL}(p_k\Vert p_{k+1})}{\beta\sqrt n},\qquad
H_n=\frac{\max_{i\in A} S_i(n)-\sum_{k<n}\sum_i b_k(i)\ell_i(X_k)}{\sqrt n}.
$$

[Tracking](../RatiSLT/Analytic/Tracking.lean) and [Turnover](../RatiSLT/Analytic/Turnover.lean) prove `Follows.mean_tracking`, $E|T_n-H_n|\to0$. This compares variables on the **same stream**. As a consequence, the $T_n$ for any two fixed positive powers differ by $o_{L^1}(1)$. Neither the leading posterior weights nor the order of their switches need be the same at the two powers.

The proof works in three steps.

1. With $p_k$ in place of $b_k$ the comparison holds almost surely. The final pooled energy follows the leading empirical fit up to $o(\sqrt n)$. The local log forecast errors weighted by any predictable fractions are negligible by the fresh-draw envelope and logarithmic martingale law.
2. Distinct optimal reference functions separate at a typical date. The weight $p_k(i)b_k(j)$ vanishes in probability when the reference functions differ. A predictable variance identity handles the cumulative difference, and the contribution of strictly worse fits vanishes on the same scale. This allows infinitely many late recrossings.
3. $H_n$ has uniformly bounded second moment and its expectation converges to the Gaussian maximum in §87. Since $T_n\ge0$, the negative part of $T_n-H_n$ is uniformly integrable. Equality of limiting means controls the positive part as well.

**Optimal segments.** [RevisionLaw](../RatiSLT/Analytic/RevisionLaw.lean) assumes every optimal reference log density is a convex combination of two distinct optimal endpoints $\ell_a,\ell_d$ almost everywhere. This includes any two-way tie and the extreme slopes of `OnLine`. Strictly inferior competitors can lie off this segment. Write $\sigma=\mathrm{sd}_q(\ell_d-\ell_a)/2>0$, $g=(\ell_d-\ell_a)/(2\sigma)$ and $S_n=\sum_{k<n}g(X_k)$. Choose $d$ if $S_k>0$ and $a$ otherwise. At every date the exact regret identity is

$$
\sqrt n H_n=\sigma\left(|S_n|+\sum_{k<n}(1-2\mathbf 1_{S_k>0})g(X_k)\right).
$$

The bracket is a discrete local time. Each crossing contributes twice the distance beyond zero, counting a departure from zero to the positive side. [Reflection](../RatiSLT/Phase/Reflection.lean) proves its discrepancy from the running maximum of the signed walk is at most the largest jump. A predictable-sign CLT and reflection after first passage give the joint law with the terminal signed walk, at just two moments and without assuming symmetric increments.

Set $C_n=T_n+(\log p_n(a)+\log p_n(d))/(2\beta\sqrt n)$. For $Z$ standard normal, `Segment.half_normal`, `Segment.centered_normal` and `Segment.joint_tail` give

$$
T_n\Rightarrow\sigma |Z|,\qquad C_n\Rightarrow\sigma Z,\qquad
\Pr(T_n>\sigma r,\ C_n\le\sigma s)\longrightarrow \Pr(Z>2r-s)
\quad (r\ge0,\ s\le r).
$$

These are statistics of posterior weights. The formula identifies a dependence that cannot be read from the marginals. For example, at $s=0$ and $r>0$ independence would give $\Pr(Z>r)$. This law concerns cumulative KL and terminal weights under i.i.d. sampling with fixed power. It does not assert a diffusion model for optimizer trajectories.

### 89. A covariance formula for the joint limit in any dimension

Keep §88's assumptions, with **any** finite set of loss minimizers. Take
$G_i=\ell_i-\ell_a$ on $A$ and $G_i=0$ off $A$. Let $\mu$ be the centered Gaussian with covariance $\mathbb E_q[GG^\top]$, including singular covariance. The following finite recursion uses fresh independent $X\sim\mu$ at each step, starting from $(z,y)=(0,0)$.

$$
(z,y)\ \mapsto\ (z+X,\ y+\mathrm{softmax}(z)\cdot X).
$$

[BlockLaw](../RatiSLT/Analytic/BlockLaw.lean), [LeaderLag](../RatiSLT/Analytic/LeaderLag.lean) and [LeaderLaw](../RatiSLT/Analytic/LeaderLaw.lean) prove that the law of $(z_k,y_k)/\sqrt{k}$ converges to a unique $\nu$. For $(Z,Y)\sim\nu$, set $H=\max_i Z_i-Y$. Then `revision_limit` gives

$$
\left(
\left[\frac{\log (p_n(i)/p_n(a))}{\beta\sqrt n}\right]_{i\in A},
T_n\right)\ \Rightarrow\ ((Z_i)_{i\in A},H).
$$

The Lean vector pads the remaining entries with zero. Their unscaled log odds generally have linear drift. Every label still participates in the posterior and every KL increment. `Limit.congr` identifies the full law across observation spaces by equality of the variances of all linear score contrasts. Thus even for several simultaneous competitors, the limit is independent of tie selection, fixed positive power and local pole data once the optimum and reference covariance are fixed.

**Why the recursion works.** Split the history into $k$ equal blocks, freezing the weights at a softmax of the scores divided by the square root of block length. For fixed $k$ the multivariate CLT and block independence give the displayed recursion. For growing $k$, a distinct pair of score functions is unlikely to be close at a late block boundary on the scale of the within-block change. Equal functions give identical returns. The predictable variance identity controls the entire account error, including an incomplete final block. A tightness and diagonal argument identifies a single limit for both procedures. This avoids assuming continuity of a tie-breaking rule.

`Follows.revision_L1` compares the observed pair to normalized scores and $H_n$ in mean norm. The terminal comparison uses the Watanabe residual envelope at second moments. `revision_expectation` gives convergence of expectations for **every continuous test of at most linear growth** in the two statistics. In particular $H\ge0$ almost surely and $\mathbb E H$ equals the Gaussian gain of §87, strictly positive exactly when two minimizing references differ on positive $q$-mass. The explicit segment law in §88 is the collinear case.

### 90. When the revision law has a density

[PositiveTurnover](../RatiSLT/Analytic/PositiveTurnover.lean) and [TurnoverDensity](../RatiSLT/Analytic/TurnoverDensity.lean) give a dichotomy for the limiting variable $H$ from §89.

* If all optimal reference logs agree $q$-almost everywhere, $H=0$ almost surely. This says nothing about lower orders of the cumulative KL.
* Otherwise $H>0$ almost surely and its law is absolutely continuous with respect to Lebesgue measure. `movement_diverges` proves that **on almost every stream**, cumulative posterior KL tends to infinity. The statement does not require a permanent leader or a lower bound on individual jumps.

Two different mechanisms exclude singular mass.

**At zero.** For any optimal score $i$, compare the leader account to that score, writing $M_n$ for the difference in square-root units. For any test $w$ of the first $n$ observations,
$\mathbb E[w M_{4n}]=\mathbb E[w M_n]/2$ for bounded $w$. The raw shortfall never decreases, so $H_{4n}\ge H_n/2$. Put $w_k(x)=(1-k\max(x,0))_+$. Then $w_{2k}(H_{4n})\le w_k(H_n)$, and the limiting expectations of these tests agree as $k\to\infty$ after $n\to\infty$. A uniform second moment bound controls the cost of changing tests. On $H=0$, the limiting account equals the largest score. Its advantage over each score must have nonpositive restricted mean, forcing a tie of every score there. Any nonzero Gaussian contrast excludes such a tie.

**Away from zero.** On a deterministic window of $o(n)$ steps after $n$, all distinct optimal scores keep their order with probability tending to one. The starting gaps avoid small neighborhoods of zero on the $\sqrt n$ scale by the CLT, and a maximal inequality controls all subsequent increments. This freezes the raw shortfall throughout the window even when the tie allocation changes. `Pauses.variation` couples the limit to small dilations of itself with arbitrarily high probability of equality. For a Lebesgue-null set $A$ and any nonzero $x$, almost every dilation of $x$ misses $A$. Fubini and this coupling transfer the conclusion to $H$ itself. The proof uses exact pauses of the comparison account. It never requires the posterior to be exactly stationary.

### 91. How long until a posterior spends its revision budget?

Let $M_k(\beta)=\sum_{i<k}\mathrm{KL}(p_i^\beta\Vert p_{i+1}^\beta)$ and assume the conflicting-reference case in §90. Choose any deterministic $s_n\to\infty$ and measurable budgets $B_n$ with $B_n/(\beta s_n)\to d>0$ in probability. The budget may depend on the data. Hold it fixed while finding the first date with $M_k\ge B_n$ and the first date with $M_k>B_n$. For any measurable `Passage.Choice` rule between those dates, [BudgetPassage](../RatiSLT/Analytic/BudgetPassage.lean) gives

$$
\frac{\tau_n}{s_n^2}\ \Rightarrow\ \left(\frac dH\right)^2,\qquad
\frac{M_{\tau_n}(\beta)-B_n}{s_n}\ \xrightarrow{P}\ 0.
$$

`budget_limit` decides a deadline $t>0$ by the sign of the balance at $\lfloor t s_n^2\rfloor$. Its normalized limit $\sqrt t\,H-d$ has no tie. This also works for two different fixed powers on the **same history**. If the budgets at the respective powers have the same limiting $d$, `budget_temperatures` proves $(\tau_n^\beta-\tau_n^\gamma)/s_n^2\to0$ in probability even for different choices of arrival and settlement. One only needs agreement against finitely many deadlines per precision level and tightness of one date.

For `budget_overshoot`, add both directions of KL and cancel a common energy increment. The result is bounded by the sum of absolute changes of log odds against any anchor. The square-integrable reference contrasts and the logarithmic relative evidence rates make **every single update** $o(\sqrt k)$ almost surely. This last bound applies even with a common optimum reference. No convergence of expected hitting times is claimed.

### 92. Which revision costs and passage times occur?

Under the hypotheses of §91, both limiting laws have **exactly the same null sets as Lebesgue measure restricted to the positive half-line**. In particular, a density of either law is positive almost everywhere there. [TurnoverSupport](../RatiSLT/Analytic/TurnoverSupport.lean) proves `turnover_positive_density` for $H$ and `budget_positive_density` for $(d/H)^2$. The change of variables and its inverse are differentiable at every positive value. For each $0\le x<y$, `revision_windows` gives convergence to strictly positive probabilities for the events that normalized posterior KL or rescaled duration lands in $(x,y)$. These are marginal probabilities. The theorem makes no independence assertion about cost and passage on the same stream.

**Large costs.** [AdaptiveTail](../RatiSLT/Phase/AdaptiveTail.lean) proves a distribution-free estimate for a predictable choice from any finite menu of integrable centered scores, each nonzero with positive probability. If $M_n$ denotes the accumulated score, then for every $R\ge0$ there is an $\epsilon>0$ with
$$
\mathbb E[(-M_n/\sqrt n-R)_+]\ge\epsilon
$$
for all sufficiently large $n$, uniformly over such choices. For each score $g_i$, use the centered tilt $v_i=\Pr(g_i>0)-1_{\{g_i>0\}}$. The minimum $\delta$ of the positive-part means is positive. Update a density by multiplying by $1+t v_i$ while it is below a cap $K$. Its mean stays one and its second moment at step $k$ is at most $\exp(kt^2)$. Taking $t=2(R+1)/(\delta\sqrt n)$ and $K=2\exp(nt^2)$ retains at least half of the mean density for the next update. The drift under this change of law gives $\epsilon=1/(2K)$.

[LeaderSupport](../RatiSLT/Analytic/LeaderSupport.lean) subtracts an interior mixture of two distinct scores that avoids every listed score up to almost-sure equality. A pure predictable leader's shortfall dominates its deficit against this mixture. The square-integrable comparison in §89 transfers the estimate to the limit. Hence $H$ has unbounded upper support, even with duplicate labels or singular covariance.

**Smaller costs.** On an open region where one forecast beats every distinct competitor by a fixed margin $h>0$, append a short independent block with the same leader and margin. The block has uniformly positive probability of bounded internal excursions by the maximal inequality. Thus the old leader can stay ahead throughout. Adding the two endpoint margins gives a strictly larger normalized margin because $\sqrt n+\sqrt k>\sqrt{n+k}$. The raw shortfall stays fixed, which contracts its normalized value by $\sqrt{n/(n+k)}$.

[DilationLaw](../RatiSLT/Analytic/DilationLaw.lean) uses both inequalities of Portmanteau, inner and outer regularity, and this strictly larger margin to transfer null sets on each such region. Iterating small contractions gives every factor in $(0,1)$. The regions with margins $1/(m+1)$ cover the limiting state almost surely. Fubini and the unbounded upper tail force any null set for the cost to be Lebesgue-null on the entire positive axis. The converse is §90.

### 93. What recurs along one history?

Fix a temperature and a deterministic sequence of inspection dates $r_n\to\infty$, with no spacing condition. Under the same optimal-reference conflict as in §92, [RevisionPath](../RatiSLT/Analytic/RevisionPath.lean) proves in `turnover_trace` that almost surely the finite cluster set of $M_{r_n}/(\beta\sqrt{r_n})$ is $[0,\infty)$ and arbitrarily high levels are exceeded infinitely often.

`budget_trace` fixes only the scale calendar $s_n\to\infty$. Almost every path works **simultaneously** for every $d>0$, every sequence $B_n$ on that path satisfying $B_n/(\beta s_n)\to d$, and every choice of $\tau_n$ eventually between first weak arrival and permanent strict crossing. The same cluster and unboundedness conclusions hold for $\tau_n/s_n^2$. This pathwise statement uses convergence of the budgets on the realized history. The distributional statement of §91 needs only convergence in probability.

The proof compares any two diverging deterministic calendars $r_n,t_n$. For $0\le a<b$, the event that normalized cost is below $b$ at the first and above $a$ at the second has probability bounded away from zero by the gap between the two limiting CDF values. A finite permutation changes all sufficiently late cumulative KL totals by a single constant. Shrinking the interval before applying Hewitt–Savage absorbs the vanishing normalized discrepancy and gives infinitely many joint visits. Taking $r_n=t_n$ handles costs. For durations, take $r_n=\lfloor x s_n^2\rfloor$ and $t_n=\lfloor y s_n^2\rfloor$ at rational $0<x<y$. Joint visits for thresholds $d/\sqrt y<a<b<d/\sqrt x$ place every admissible crossing inside this window. A countable choice of rational windows preserves the common event.

### 94. Comparing temperatures on the same path

For each fixed $p>1$, [Tracking](../RatiSLT/Analytic/Tracking.lean) sharpens §88 to the almost-sure estimate
$$
\frac{M_n(\beta)}{\beta}-\sqrt n H_n
=o\!\left(n^{1/4}(\log n)^p\right).
$$
`Follows.tracking_rate` permits any predictable selection or mixture of tied empirical leaders. By using the same leader for both powers, `temperature_path` gives the identical rate for $M_n(\beta)/\beta-M_n(\gamma)/\gamma$. Both temperatures are fixed and positive. The estimates require only integrable references and square-integrable contrasts. They also apply to duplicate forecasts and a single optimal reference. The exponent here is an upper bound on approximation error.

The new ingredient is a visit count for centered, nonconstant iid contrast walks $S_k$. Uniformly over translations $z$ and radii $R\ge0$, [Occupation](../RatiSLT/Phase/Occupation.lean) gives
$$
\sum_{k<n}\Pr(|S_k-z|\le R)\le C(R+1)\sqrt n.
$$
The potential $V(x)=\max_{|u|\le R+1}(2ux-u^2)$ has slope bounded by $2(R+1)$. Inside the interval, move the maximizing $u$ by the fresh increment clipped to $[-1,1]$. Beyond the linear term of mean zero, the expected gain is at least the second moment of the clipped increment. Outside the interval the expected gain is nonnegative. Telescoping and the second moment of $S_n$ give the bound without a local central limit theorem.

For tied but distinct references, `Follows.strip` bounds the product of posterior and leader weights by $n^{-3}$ outside an interval of radius $C'\log(n+2)$, eventually almost surely. This uses the actual empirical relative-evidence rates. Inside the interval, the visit count bounds the sum of expected squared weights by $O(\sqrt n\log n)$. Summing over dyadic blocks and applying the weighted martingale law yields the stated rate. Within-basin prediction errors and the final evidence penalty are negligible on this scale.

### 95. Relative cost and growth exponents

Suppose two optimal reference log densities disagree with positive probability. Write $R_n=\sqrt n H_n$ for the accumulated shortfall of any predictable empirical leader. [SmallCost](../RatiSLT/Analytic/SmallCost.lean) proves that there are $m\ge2$, $a,K>0$ and $0<\rho<1$ such that, for every sufficiently large integer $r$ and every $k\ge0$,
$$
\Pr(R_{m^k r}\le a\sqrt r)\le K\rho^k.
$$
The estimate allows singular score covariance and only needs second moments of reference contrasts. The leader can randomize on ties.

For two distinct scores use the leader's earnings minus each score, both divided by the square root of the date. On a fresh block, the increments of these two margins have conditional mean zero and bounded second moments. The positive part of their difference has conditional mean bounded below on sufficiently long blocks, by independence and §92. Small shortfall bounds both margins from below. Weight the event that shortfall is still small by a constant plus a small multiple of the sum of squared margins. The new increments cost little in this weight, and old margins shrink by the square root of the ratio of the dates. `SmallCost.contract` gives a strict contraction of the weighted probability for sufficiently separated dates. This accounts for a large lead inherited from the past.

At $r=m^{k^2}$ both this bound and the second moment bound for $H_n$ give summable exceptional probabilities. Successive log dates have ratio tending to one. Monotonicity and §94 then give [CostGrowth](../RatiSLT/Analytic/CostGrowth.lean)
$$
\frac{\log R_n}{\log n},\ \frac{\log M_n(\beta)}{\log n}\longrightarrow \tfrac12,
\qquad
\frac{M_n(\beta)}{M_n(\gamma)}=\frac\beta\gamma+o(n^{-s})
\quad(s<1/4)
$$
almost surely for each pair of fixed positive powers on the same data. `Follows.relative_tracking` gives the analogous comparison to $R_n$. The common event for all $s<1/4$ does not require a positive pathwise lower bound on $H_n$, which §93 rules out for normalized KL.

By `budget_growth`, on one probability-one event, **every** diverging budget $B_n$ and every pathwise choice $\tau_n$ between first arrival and strict settlement satisfy $\log\tau_n/\log B_n\to2$. Here the budget may fluctuate arbitrarily and use the whole history. On late dates the bracket implies $M_{\tau_n-1}\le B_n\le M_{\tau_n}$, so the result follows by logarithmic inversion.

### 96. How heavy are the duration tails?

Keep the optimal-reference conflict of §95. Let $H$ have the limiting shortfall law of §89 and let $T_d=(d/H)^2$ be the limiting budget duration at multiple $d>0$. [DurationTail](../RatiSLT/Analytic/DurationTail.lean) gives a constant $C$ independent of $d,x,t$ such that
$$
\Pr(H\le x)\le Cx,\qquad \Pr(T_d\ge t)\le Cd/\sqrt t\qquad (x,t>0).
$$
To see the first estimate, stop betting just after the leader spends more than $x\sqrt n$. The sum of its two margins over distinct tied scores is a fair account. Until the stop, this account plus twice the budget dominates the absolute score separation. The extra draw that crosses the budget costs at most the largest one-step envelope, which is $o(\sqrt n)$ in mean under the second-moment assumption. Thus low spend with separation above $\delta\sqrt n$ has probability at most $3x/\delta$ at late dates. Apply this at $n$ and $2n$. If neither separation is large, the independent score difference in the second block has to be small. For sufficiently small fixed $\delta$ the CLT bounds this probability by $1/4$. The limiting CDF satisfies $F(x)\le F(2x)/4+C'x$, giving the result by iteration.

[DurationMoments](../RatiSLT/Analytic/DurationMoments.lean) proves a finite critical order $\theta\ge1/2$, common to all $d>0$. For $0\le p<\theta$ the moment $\mathbb E[T_d^p]$ is finite, and for $p>\theta$ it diverges. The lower bound on $\theta$ follows by summing over geometric time intervals. For finiteness of $\theta$, choose a strict-lead region with positive mass below $H=1$. Repeating the contraction of §92 in that region gives $\Pr(H<e^k)\ge A c^k$ for some $A,c>0$ and $0<e<1$. This rules out all sufficiently high moments.

On any nontrivial optimal segment, `Segment.duration_iff` gives the exact condition $p<1/2$ for $p\ge0$. The Gaussian density stays positive near zero, where the integrand has order $|z|^{-2p}$. The **actual rescaled passage times** also have extended $p$-th moments tending to infinity for $p\ge1/2$ on a segment, and for sufficiently large $p$ in general, by lower semicontinuity. Convergence of the finite moments and the exact critical order for higher-dimensional faces remain open.

### 97. A common resolution for analytic costs and the jumping loci of observables

Fix a basin and finitely many nonnegative analytic costs $u_i$. Each must have a nonzero germ at every zero of $K$, but can vanish there pointwise. [MarkedAtlas](../RatiSLT/Analytic/MarkedAtlas.lean) adds the redundant inequalities $u_i\ge0$ to the description of $W$ **before** resolving. This preserves the domain and makes each cost available as a monomial times a strictly positive smooth unit on every closed cube. Write $2k_{aj}$ for the loss orders, $h_{aj}$ for the original density orders and $v_{iaj}$ for the orders of the marks. For $r_i\ge0$ form $\varphi_r=\varphi\prod_i u_i^{r_i}$ with $0^0=1$.

[JumpingLocus](../RatiSLT/Analytic/JumpingLocus.lean) and [MarkedVolume](../RatiSLT/Analytic/MarkedVolume.lean) give, over the active coordinates $k_{aj}>0$,
$$
L_{aj}(r)=\frac{h_{aj}+1+\sum_i r_i v_{iaj}}{2k_{aj}},
\qquad \lambda(r)=\min_{a,j} L_{aj}(r),
\qquad m(r)=\max_a \#\{j:L_{aj}(r)=\lambda(r)\}.
$$
These are the two sublevel exponents for **all nonnegative real powers**. [RealCube](../RatiSLT/Analytic/RealCube.lean) folds the vendored real-order volume theorem onto the positive cube. Continuity gives an upper bound on the weight and positivity at the origin gives the matching lower bound on a smaller cube. The sum of chart masses is exact below a common cutoff. The coefficient is continuous, concave and nondecreasing. It is affine on a segment exactly when the endpoints have a minimizing row in common. Multiplicity is upper semicontinuous. Ties across different charts cannot simply be added.

For integer powers [AtlasTilt](../RatiSLT/Analytic/AtlasTilt.lean) constructs a `Basin.Tilt` including the two zero-germ conditions, strict sublevel mass, analytic prior factorization and volume law. Thus `Family.moment_rate` gives the empirical posterior order $n^{\lambda(0)-\lambda(r)}(\log n)^{m(r)-m(0)}$ at fixed positive inverse temperature. The old likelihood and reference are shared with every tilt.

Take $u_i=f_i^2$ for globally analytic functions $f_i$ nonzero somewhere. For every integer multi-index $n$, `Family.analytic_ideals` decides membership of $\prod_i f_i^{n_i}$ in the sublevel ideal at $(s,t)$. Require $s\le L_{aj}(n)$ in every active row. In every chart with equality, the number of equalities must be strictly below $t$. At $t=0$ this is the strict halfspace test for the weighted inverse-loss moment, including the convention on the exact zero set. This computes the filtration on every prescribed finite family of products. Coherence of an analytic sheaf and a resolution independent of the observables are separate questions.

### 98. Prior changes, surviving observables and empirical reviews

[Reweight](../RatiSLT/Analytic/Reweight.lean) handles any integrable nonnegative density $\rho$ supported, up to null sets, by the original prior. Supply two-sided volume exponents $(l,m)$ for this density. For $t\ge2$ with $n\beta/t$ in a fixed compact positive interval, it gives
$$
\left|F_n(\rho)-n\beta L_n(w_0)-l\log t+(m-1)\log\log t\right|
\le C_\rho + D_n\beta/2 .
$$
Here $D_n$ is the original resolution's deviation bound. There is a tight choice in probability, and one sample event giving an $O(\log\log n)$ choice simultaneously for every prior change. The result gives a tight error for tight, adaptive positive inverse temperatures on such a window. It does not assert a distributional limit for that error. `Modification.select_iff` gives the exact concentration test across different models with log prior offsets and bounded deterministic powers at diverging effective size. The modified population score gap must dominate the reference noise, of order one for constant contrasts and $1+\beta\sqrt n$ otherwise.

[MarkedMoments](../RatiSLT/Analytic/MarkedMoments.lean) uses §97 to supply the volume law for every real $r\ge0$. Under $\varphi_r$, the empirical moment of $\prod u_i^{s_i}$, $s_i\ge0$, has two-sided order
$$
t^{\lambda(r)-\lambda(r+s)}(\log t)^{m(r+s)-m(r)}.
$$
For each minimizing row at $r$ retain it exactly when $v_{iaj}=0$ for every $i$ with $s_i>0$. Let $k$ be the largest count of retained rows on any one chart. If $k=0$ the moment decays polynomially. Otherwise its order is $(\log t)^{k-m(r)}$. At bounded positive temperatures on a compact interval it goes to zero in probability exactly when the cost vanishes on every image of an intersection of $m(r)$ minimizing coordinate divisors. Each such image lies in the optimum set. Changing the positive powers without changing their support preserves this trichotomy.

[EmpiricalIdeals](../RatiSLT/Analytic/EmpiricalIdeals.lean) removes the finite alphabet hypothesis for a fixed basin or any countable catalogue. On **one** probability-one event choose a basin, a nonnegative measurable integrable cost, a power calendar $n\beta_n\asymp n^r$ with $0<r<1$, and nonnegative review weights with block exposure $(x,y)$. The realized weighted discounts are summable exactly at sublevel budget $(\lambda+x,m-1+y)$. This is the precise logical-inductor criterion for the single-claim desks with a uniform short limit. Failure gives an exploit by buying one unit each day. For a squared observable the criterion is ideal membership, and for products of analytic costs it is the finite row test in §97. The comparison of empirical and deterministic kernels uses only the original volume law and works even for irregular cost-weighted sublevels.

### 99. From local types to the support of the empirical posterior

[LocalBasins](../RatiSLT/Analytic/LocalBasins.lean) proves existence for the [vendored local type](../vendor/slt/SLT/SingularIntegrals/LocalType.lean). A point $x$ admits a type precisely if $K(x)=0$ and $x$ belongs to the support of the prior **restricted to** $W$. This permits zero density at $x$ and excludes isolated null components. The criterion is unchanged by any of the real reweightings in §97.

For a supported optimum add $\sum_j(w_j-x_j)^2$ to the resolved functions. If a chart meets $x$, some coordinate in the extra monomial vanishes, so its origin also maps to $x$. The other finitely many compact images miss a whole neighborhood. Compare every contributing integral from above by the whole cube, and the leading contribution from below by a smaller cube. This gives one radius within which **all** measurable neighborhoods have the same type, simultaneously for all mark powers. The same argument works for the zero set of an admissible mark meeting a supported minimizer.

[LocalPosterior](../RatiSLT/Analytic/LocalPosterior.lean) restricts the actual empirical evidence to these regions. At deterministic effective scale $t$ as in §98, the posterior mass of a sufficiently small fixed neighborhood with local exponents $(l,k)$ has two-sided order
$$
t^{\lambda-l}(\log t)^{k-m}.
$$
The extensive empirical fit cancels. Even for adaptive diverging $t$ on the same window, this mass vanishes in probability exactly if $l>\lambda$, or $l=\lambda$ and $k<m$. These are fixed neighborhoods. The constants need not be uniform for shrinking radii.

Let $S$ consist of points with local pair $(\lambda,m)$. Then $S$ is a nonempty compact set of minimizers. It is the smallest closed set whose every open neighborhood receives posterior mass tending to one in probability. For **every** continuous nonnegative $g$ on $W$,
$$
\mathbb E_{\Pi_{n,\beta}}[g]\longrightarrow 0\ \text{in probability}
\quad\Longleftrightarrow\quad g|_S=0 .
$$
`Basin.intrinsic_zero_iff` requires no second volume law for $g$. Compactness reduces every positive superlevel of $g$ disjoint from $S$ to finitely many negligible neighborhoods. Away from the minimizers the excess loss itself controls the mass. Its prior tilt raises the coefficient by one. This identifies the attracting set, leaving the relative weights inside $S$ free to fluctuate.

### 100. Detecting the logarithmic filtration without choosing charts

[SublevelClosure](../RatiSLT/SublevelClosure.lean) treats finite mass on compact regions of arbitrary Hausdorff spaces. Fix budget $(s,t)$ from §97. Keep a point if every neighborhood of it has unbounded unweighted bills. This defines a compact set. The **compact-open closure** of the observable ideal is precisely the continuous functions vanishing there. The approximants converge uniformly even on a noncompact ambient space. Subtract from $f$ its clipping to $[-a,a]$ and let $a\downarrow0$. The part of the parameter region carrying each approximant has a finite subcover by neighborhoods of bounded bill.

In a metric space with local laws at the supported minima, the obstruction set consists of points with $l<s$ or $l=s$ and $k\ge t$, where $(l,k)$ denotes local type. In particular, at the global pair it is exactly the minimal attracting set in §99. Hence `Modification.posterior_ideal` identifies the closed critical ideal with the continuous observables of vanishing empirical posterior mean square.

[IntrinsicLoci](../RatiSLT/Analytic/IntrinsicLoci.lean) takes this further at the leading coefficient. Write
$$
S_j=\{w:\lambda(w)=\lambda,\ m(w)\ge j\}.
$$
These are nested compact sets. For **every** globally real analytic $f$,
$$
 f\in I_{\lambda,t}\quad\Longleftrightarrow\quad
 f\in\overline{I_{\lambda,t}}\quad\Longleftrightarrow\quad
 f|_{S_{\max(1,\lceil t\rceil)}}=0 .
$$
This includes the ordinary inverse-moment test at $t=0$ and the empirical mean-square test at $t=m$. A single collection of intrinsic sets works for all such observables, also after real reweightings. The proof can use different auxiliary resolutions.

For the costs in §98 the exact surviving count is the largest $j$ with positive cost somewhere on $S_j$, or zero if there is none. To see necessity, observe that after one cost insertion preserving the coefficient, a second insertion preserves the entire new multiplicity. The first tilted posterior must therefore detect a point of positive cost at its leading local type. The original type at that point is the same by local comparison with a positive unit. This proves equivalence of the two vanishing tests without identifying every chart image with a point of the same local type.

### 101. What continuous priors can hide beyond multiplicity

The restriction to analytic observables in §100 matters. [LogWeight](../RatiSLT/LogWeight.lean) proves the strict inclusions
$$
 I_{s,t}\subsetneq\sqrt{I_{s,t}}\subsetneq\overline{I_{s,t}}
$$
for **every proper budget ideal** in the continuous ring, under a positive-coefficient volume law, continuous nonnegative loss on the compact region and the stated topological hypotheses. One continuous function belongs to *all* these closures while no positive power belongs to *any* proper ideal.

For the endpoint calculation let $D(x)=\max(1,-\log x)$ for $x>0$. Weight the prior by
$D(K)^{-p}\max(1,\log D(K))^{-r}$ off the optimum, with $p,r\ge0$. At $s=\lambda$, the new bill is bounded exactly if $m-p<t$, or $m-p=t$ and $r>1$. A shell carrying a fixed fraction of the mass transfers the volume law. The endpoint then reduces to the logarithmic series test. Halving the exponents $m-t,1$ gives a continuous observable whose square enters the ideal before the observable itself.

[SlowCost](../RatiSLT/Analytic/SlowCost.lean) proves an empirical version for any modification in §98 with $\lambda>0$. If $T$ is a possibly data-dependent scale comparable to $n\beta$ in the window there and diverges in probability, the posterior mean of $f(K)$ has tight log ratio to $f(1/T)$ for every continuous nonnegative nondecreasing $f$ positive off zero with $f(x^2)\gtrsim f(x)$ near zero. Insertions of $K$ and $K^2$ control the first two moments of $TK$ from the same empirical integral.

For the weights above, including the unit weight when both exponents vanish, the negative log evidence is
$$
 n\beta L_n+\lambda\log T-(m-1-p)\log\log T+
 r\log\log\log T+O_P(1).
$$
Thus a **third** logarithm suffices to separate otherwise tied components with the same base prior. For arbitrary finite competitors, `marked_selection` adds the deterministic price $-\log f_i(1/(n\beta))$ to each prior offset in the necessary and sufficient reference-contrast test. Such prior factors can fall outside Watanabe's analytic hypotheses. The underlying model and its empirical fluctuation bound still come from the resolution theorem.

### 102. A fixed prior that follows a changing profile

For a prior density $\rho$ as in §98 with $\lambda>0$, use total density $K\rho$. At a point of positive loss allocate a share
$$
 f\big(\log\max(1,-\log K)\big)
$$
to one label, where $f:\mathbb R\to[0,1]$ is uniformly continuous. Both the assigned and the remaining factors multiplying $\rho$ extend continuously by zero to the optimum. The conditional fraction itself can oscillate there. These are fixed densities, chosen before observing any data. An overall normalizing constant cancels.

[LossSplit](../RatiSLT/Analytic/LossSplit.lean) proves that the empirical share differs from $f(\log\log T)$ by $o(1)$ almost surely, with $T=n\beta$. The event is simultaneous for all profiles, all such priors on the given basin, and all schedules satisfying $T\to\infty$ and $\beta\log\log n=o(\log T)$. This includes arbitrary bounded adaptive powers whenever the effective size diverges. Two loss insertions give bounds on the first two moments of $TK$. After weighting by $K$, the log of $TK$ lies with high posterior probability in an interval of radius $o(\log T)$. Uniform continuity controls the change of the assigned fraction there.

The **hard cutoff** fraction of total volume at $K\le1/T$ tracks the very same curve. This holds deterministically as $T\to\infty$. In particular the component has the total volume exponents $(\lambda+1,m)$ **if and only if** $f$ is eventually bounded away from zero. Thus tying the full exponent pair does not force convergence of posterior weights for continuous modifications. This phenomenon uses the freedom left by two-sided volume bounds. No analytic factorization or limiting volume constant for the individual components is assumed.

### 103. Which posterior mixtures can keep returning?

[ClusterPaths](../RatiSLT/Phase/ClusterPaths.lean) and [MixturePaths](../RatiSLT/Analytic/MixturePaths.lean) split the density $K\rho$ of §102 among any finite label set. Choose a uniformly continuous simplex-valued curve $a$. The component densities are $K\rho\,a_i(\log\max(1,-\log K))$. They sum pointwise to the same total density, and their actual empirical evidence fractions form a probability vector whenever the two base evidences are positive. This holds eventually on one full-measure event.

**Prescribed visits.** Fix a deterministic temperature schedule satisfying §102. There is a strictly increasing calendar $N_k$, independent of the chosen target vectors $p_k$, with the following property. For every sequence of mixtures, a single fixed allocation gives $\|P_{N_k}-p_k\|_\infty\to0$ almost surely, where $P_n$ is the vector of empirical label shares. Uniformly positive targets suffice to retain both exponents in each component.

**All sample sizes.** For ordinary Bayesian evidence the possible exact sets of subsequential limits are precisely the compact connected subsets $S$ of the simplex. Here connected includes nonempty. The labels with exponents $(\lambda+1,m)$ are exactly
$$
 \{i:\ \forall p\in S,\ p_i>0\}.
$$
In particular the possible recurrent sets under a full tie in those exponents are exactly the compact connected subsets of the relative interior. This classification is for the fixed continuous splittings above. A label identically absent from the allocation can have zero mass. The statements about arbitrary schedules with a vanishing step on the log-log clock hold simultaneously along almost every stream.

For necessity, successive changes of the profile shrink to zero, so an eventual jump across a gap separating two compact limit sets is impossible. For sufficiency, start with a dense sequence visiting every neighborhood infinitely often. Within the target set insert finite chains of successively smaller mesh between visits. Linear interpolation can leave the target set but contributes no new limits. This works without path connectedness. A diverging clock with vanishing steps visits every prescribed sequence of late phases up to errors tending to zero, even if it sometimes goes backwards.

### 104. The groups of labels that can coexist

Suppose one posterior draw is passed through a noisy sensor. The sensor may depend on an unknown state. The reader is given the sensor output. Condition on one growing training sample as in §103, with the same posterior mixture in all states. For any compact trace $S$, let
$$
 \mathcal F(S)=\{T:\exists p\in S,\ \forall i\in T,\ p_i>0\}.
$$
[JointSupport](../RatiSLT/Phase/JointSupport.lean) and [MixturePaths](../RatiSLT/Analytic/MixturePaths.lean) prove that these families are exactly the downward closed families with a vertex and a connected graph on their active labels. The realization uses the union of closed simplex faces in the family. Any two active vertices can be joined along edges. Isolated inactive labels never occur in a limiting support.

**What is shared?** For each reader join states $x,y$ if for some $\{i,j\}\in\mathcal F(S)$ a single report is possible both from $i$ in state $x$ and from $j$ in state $y$. Here $i=j$ is allowed. The components of all such links are exactly `CommonRecovery.learnablePart`. This follows by taking the whole trace of the total variation distance. The two label weights must stay positive in the *same* limit. Conversely a collection of two-state readers with one shared erasure symbol recovers every edge from their learnable partitions.

**What does pairwise recovery miss?** Ask the reader to name a state to rule out. An error means ruling out the true state. At each report the optimal decision for the sum of statewise errors excludes a state of minimum likelihood. Vanishing error under every state is impossible precisely when one face can generate a common symbol in all states. Even binary outputs suffice to query an arbitrary face $T$. An extra state always sends false. For each $i\in T$, state $i$ sends false exactly when the label is $i$. Other states always send false. Thus false has persistent simultaneous overlap exactly when $T$ is a face.

`Allocation.hierarchy` realizes every support-size bound $k\ge2$ on the same empirical stream with the same model and total prior. With at least two labels, every individual posterior share has the full recurrent interval $[0,1]$. Every family of one-draw sensors has the same learnable partition at all levels. Yet the exclusion query has vanishing error exactly when $|T|>k$. All these posterior channels use the actual evidence fractions at every valid sample, including the initial sample. The proof of positivity for arbitrary modified priors uses their population integral.

### 105. Where does the empirical posterior go inside a singular basin?

[PosteriorKernel](../RatiSLT/Analytic/PosteriorKernel.lean) and [ParameterLaw](../RatiSLT/Analytic/ParameterLaw.lean) keep the original parameter location throughout the radial integration. Fix a Watanabe basin, any of its admissible resolutions, and the vendored essential-face measure $\rho$. For a continuous chart field $z$, define a probability on parameter space by
$$
 \Pi(z)=g_*\frac{D(z(u))\,d\rho(u)}{\int D(z(v))\,d\rho(v)},\qquad
 D(x)=\int_0^\infty s^{\lambda-1}e^{-s+\sqrt{s}x}\,ds .
$$
Here $g$ maps a resolved point to the parameter it represents. Overlapping chart images contribute additively. Write $\xi_n$ for the field with sign $\sqrt n(K-K_n)=\sqrt K\,\xi_n$ on charts and $T=n\beta$. For any fixed upper temperature bound $U$, test bound $H$, Lipschitz constant $L$ and failure probability $\varepsilon>0$, there are constants $C,R$ such that at each sufficiently large $n$ the following holds with outer failure probability at most $\varepsilon$.
$$
 \sup_{|h|_W\le H,\ \mathrm{Lip}_W h\le L}
 \left|\int h\,dP_{n,\beta}-\int h\,d\Pi(\sqrt\beta\,\xi_n)\right|
 \le C/\log T
 \qquad (0<\beta\le U,\ T\ge R).
$$
The tests are continuous on ambient parameter space, with size and Lipschitz bounds only on $W$. The estimate compares the actual `SLT.BayesGibbs` posterior with a continuous function of the same sample. The two uniformities permit simultaneous selection of temperature and test.

[WeakLaws](../RatiSLT/Analytic/WeakLaws.lean) identifies the weak Borel and evaluation σ-algebras on probabilities over second countable σ-compact metric spaces. Lipschitz ramps give a Lévy–Prokhorov bound of order $1/\sqrt{\log T}$. Thus for a tight adaptive inverse temperature, $T\to\infty$ in probability and joint weak convergence $(Y_n,\beta_n,\xi_n)\Rightarrow(Y,b,Z)$ imply
$$
 (Y_n,P_{n,\beta_n})\Rightarrow (Y,\Pi(\sqrt b\,Z)).
$$
The extra coordinate may retain correlated measurements. `ChartLaw.parameters` gives the corresponding simultaneous limit for any finite family of basins with possibly different dimensions and deterministic temperature limits. All share one Gaussian process. When $\beta_n\to0$ and $T\to\infty$, $P_{n,\beta_n}\to\Pi(0)$ weakly in probability. In particular $\Pi(0)$ is independent of the atlas.

**Exactly which local singularities remain?** Every $D(x)$ is strictly positive. The projected measures for all fields have the same null sets. Testing the cooling limit by bounded continuous distances and using §99 proves that their common support is precisely the set where the local pair equals the global $(\lambda,m)$. This identifies the support even for fields outside the Gaussian support. It gives no deterministic division of mass at positive limiting temperature. The regularity here is that of the original Watanabe basin. Continuous prior splittings as in §103 need not converge.

### 106. The law of a draw from competing singular basins

[SpatialSelection](../RatiSLT/Analytic/SpatialSelection.lean) combines §24 and §105. Give each label $i$ its own parameter space, likelihood, prior and resolution. Assume integrable reference scores and square-integrable contrasts to one anchor. At adaptive $\beta_n\to\beta>0$ in probability we have joint convergence in distribution
$$
 \left((p_{n,i})_i,\ F_n^{\rm centered},\ (P_{n,i})_i\right)
 \ \Rightarrow\
 \left((p_i)_i,\ F^{\rm terminal},\ (\Pi_i(\sqrt\beta\,Z_i))_i\right).
$$
Here $p_{n,i}$ is the posterior weight of basin $i$, while $P_{n,i}$ is the conditional probability measure over its parameters. The Gaussian score, the terminal integrals deciding relative weights and all the chart fields $Z_i$ come from **one** empirical process. The selection keeps the dependences, including at ties. The same process works for each choice of §24's tilt profile. The joint outcome law is independent of the anchor, the resolution atlases and the realization of the limiting process. At the feedback-controlled square-root transition of §19 the analogous joint result has random weights and deterministic conditional laws $\Pi_i(0)$.

For continuous observations $f_i$ in any common second countable σ-compact metric space, [PosteriorMixture](../RatiSLT/Analytic/PosteriorMixture.lean) gives the whole conditional observation law. Integrating a bounded continuous test against it equals the ratio of the two tilted sums of **raw empirical evidences**, with the test inserted in the numerator. In particular labels with different parameter dimensions may produce the same observation. The limit at positive power is
$$
 \sum_i p_i\,(f_i)_*\Pi_i(\sqrt\beta\, Z_i),
 \qquad
 \mathrm{supp} = \bigcup_{i\ \mathrm{survives}} f_i(S_i),
$$
where $S_i$ is the leading local locus in basin $i$. The support formula is pointwise in the limit field. It follows from positivity exactly on the final face and compactness of the local loci. An observable can lose all trace of a switch when the pushforwards coincide.

### 107. What if the cooling schedule never settles into a single regime?

[Cooling](../RatiSLT/Phase/Cooling.lean) and [CoolingSelection](../RatiSLT/Analytic/CoolingSelection.lean)
classify **every weak cluster law** for finitely many basins at deterministic
$\beta_n\to0$, $t_n=n\beta_n\to\infty$ and arbitrary deterministic log prior
multipliers $w_{i,n}$. Only log likelihood ratios to one anchor $a$ need second
moments. Write $g_i$ for the reference log likelihood ratio of $i$ to $a$,
$G$ for a centered Gaussian vector with covariance $\operatorname{Cov}_q(g)$
and $s_n=\beta_n\sqrt n$. The deterministic scores are

$$
v_{i,n}=w_{i,n}+t_n E_q g_i-\lambda_i\log t_n+
          (m_i-1)\log\log t_n+\log A_i .
$$

Here $A_i$ is the intrinsic Laplace amplitude. When the losses exist,
$E_q g_i=L_a-L_i$. The empirical log evidence relative to the common
anchor fit is $v_{i,n}+s_n Z_{i,n}+o_P(1)$ with $Z_n$ the centered
sample sums divided by $\sqrt n$. The code uses the exact log of
`laplaceScale`, equal to the displayed logarithmic terms for $t_n>1$.

* If $s_n\to c<\infty$, take $p=\lim\operatorname{softmax}(v_n)$.
  The limiting weights are proportional to $p_i e^{c G_i}$.
* If $s_n\to\infty$, take $p=\lim\operatorname{softmax}(v_n/s_n)$.
  Keep the maximizers of $p_i e^{G_i}$. Almost surely they make up
  one block of labels with the same positive $p_i$ and identical
  $g_i-E_q g_i$ almost everywhere. Split that block according to the
  limit of the softmax of **unscaled** $v_n$ restricted to the block.

Pass to subsequences for the indicated deterministic limits. Every sequence
admits such an extraction. `Pattern.Describes.cluster_iff` gives exactly the
resulting laws and `limit_iff` says when they agree. `Experiment.observed`
retains the posterior distribution of any continuous observation and the
pooled free energy centered at the best empirical benchmark. The latter
converges to $\log\max_i P_i$ for the same limiting shares $P$.

For log priors with $w_{i,n}/t_n\to r_i$, the base must be supported on
maximizers of $r_i+E_q g_i$. At each fixed limiting noise scale, every
such base and every conditional split is attainable. Even for an oscillating
calendar a target law can be attained by one sequence of priors iff each
recurring scale individually admits it (`Experiment.design`).

There is a sharp simplification when $s_n$ has neither a finite limit
nor limit $+\infty$. At finite $c$ the log odds of two positive labels
have variance $c^2\operatorname{Var}_q(g_i-g_j)$. At an infinite scale
two labels with distinct centered references never coexist. Consequently
a common limiting law must be a point mass at a distribution on a single
class of identical centered references. Every such distribution on the
maximizing face is attainable (`Experiment.oscillating_iff`). This is a
statement about convergence in law over repeated samples. Single-stream
recurrence and adaptive temperature rules require separate arguments.

### 108. Can a single posterior draw identify the law of the weights?

Let $m_i=E[\pi_i]$ be the unconditional chance of drawing label $i$.
The probability averages over fresh training samples as well as over
the posterior draw. Estimating it requires repeated samples.

[Calibration](../RatiSLT/Phase/Calibration.lean) first solves the inverse
problem for arbitrary random finite scores $Z$. There is exactly one
choice of shifts $v$ modulo common translation on a nonempty face $A$
such that $E[\operatorname{softmax}_A(Z+v)]=m$, for each $m$ positive on
$A$ and zero elsewhere. The proof minimizes

$$
E\left[\log\frac{\sum_{i\in A}e^{Z_i+v_i}}
                    {\sum_{i\in A}e^{Z_i}}\right]-\sum_i m_i v_i .
$$

The log ratio is bounded by $\|v\|_\infty$. The argument needs no
integrability of $Z$. Coordinate descent inequalities and a uniform
lower boundary estimate locate a minimizer in a compact box.
`Cooling.calibrate_mass` applies this directly to the empirical
Watanabe energies at every fixed sample size.

In §107, fix the leading log-prior rates $r_i$ and let
$A=\arg\max_i(r_i+E_q g_i)$. The limits of the mean posterior
range over the **closed** simplex on $A$ for every admissible
calendar, including an oscillating one (`Experiment.mean_design`).
At any one limiting scale the mean uniquely determines the entire
limiting law for the given contrast experiment.

* At finite scale the inverse calculation determines the base weights
  on the positive support of $m$.
* At infinite scale draw $i$ with probabilities $m_i$ and return
  $m$ conditioned on the class of $i$ under equality of centered
  contrasts. This describes every attainable weak limit, even at
  singular covariance (`Experiment.diverging_iff`).

For a fixed prior sequence, `Experiment.converges_iff` says that
convergence of the means is sufficient and necessary for convergence
in law whenever $s_n$ has an extended limit. For oscillating $s_n$
one must also require the limiting mean to be supported in a single
class.

### 109. What if the noise scale is unknown?

[Information](../RatiSLT/Phase/Information.lean) connects the cooling
classification to Shannon entropy in [Learning](../Rati/Learning/Information.lean).
Use the mean $m=E[\pi]$ and one more number, the expected conditional
entropy $h=E[-\sum_i \pi_i\log\pi_i]$ of a label given the data. At
fixed $m$, increasing the noise scale strictly reduces $h$ unless
all positive labels share their centered reference score. Equivalently,
the label reveals more about the sample because $H(m)$ stays fixed.

The proof compares two entropy-regularized maximizations on their
positive supports. A weighted sum of the two inequalities cancels
the noise before integration. The terms in the deterministic log
priors cancel because the means agree. At infinite scale, equality
requires both allocations to select the same maximizing class.
`RegularLaw.recover` shows that equal $(m,h)$ forces almost sure
agreement on the **same** score vector, even when the scale is unknown.

For the empirical posteriors of §107, `Experiment.joint_iff` gives
a test of any proposed valid limit in the same contrast experiment.
Convergence of the means and expected conditional entropies to its
two summaries is equivalent to joint weak convergence of the
standardized contrast scores and posterior weights. These are
ensemble summaries over repeated samples.

### 110. What is missing when a posterior never settles?

Let two basins have equal loss and reference log likelihoods $\ell_i,\ell_j$ that differ with positive probability. [MissingMix](../RatiSLT/Analytic/MissingMix.lean) proves that on almost every stream each of the two posterior shares returns arbitrarily close to zero, at every fixed power $\beta>0$ and for all learning coefficients (`never_settles`). The model then lacks a better idea, and one can name it. The average of the two reference densities has the loss

$$
L-E_q\log\cosh\frac{\ell_i-\ell_j}{2},\qquad
0<E_q\log\cosh\frac{\ell_i-\ell_j}{2}\le\frac{\operatorname{Var}_q(\ell_i-\ell_j)}8 .
$$

If no basin has smaller loss, this is also the rate per observation at which the average beats the pooled posterior on almost every stream (`falls_behind`). The variance on the right is the one that drives the reversals in §§87–88. [Markets in general](threads/MARKETS_IN_GENERAL.md#6-shocks) compares this with other reasons for changing one's mind again and again.

## Mathematical context and open questions

- Watanabe, [*Algebraic Geometry and Statistical Learning Theory*](https://doi.org/10.1017/CBO9780511800474) (2009), Theorem 5.9, Corollary 6.1 and the Bayes/Gibbs equations, supplies the analytic inputs. The [vendored setting](../vendor/slt/SLT/Setting.lean) uses relatively finite variance from *Mathematical Theory of Bayesian Statistics* (2018), Definition 7. Equations 52–53 of Watanabe's [review](https://arxiv.org/abs/2211.10049) distinguish empirical and mean free energy. For nonunique optimal distributions see [Nagayasu and Watanabe](https://arxiv.org/abs/2012.08338), *Neurocomputing* 500 (2022), 528–536.
- [Lau et al.](https://arxiv.org/abs/2308.12108) study localization and estimation of the learning coefficient. Here the coefficients are certified by volume exponents on named regions. [Chen, Lau, Mendel, Wei and Murfet](https://arxiv.org/abs/2310.06301) study sample-size transitions in superposition. Their equations (7)–(8) motivate the local evidence calculation. We keep the empirical reference loss and multiplicity correction that their approximate comparison (9) simplifies. See also [Wat09, §7.6](https://doi.org/10.1017/CBO9780511800474) and [Wat18, §9.4](https://doi.org/10.1201/9781315373010). [Hoogland et al.](https://arxiv.org/abs/2402.02364) investigate developmental stages during training. Their equation (4) groups the multiplicity correction into a lower-order term. These motivate the Bayesian comparison and observable questions. The results above concern Bayesian evidence and exact posterior expectations. They make no claim about SGD trajectories.
- [Armstrong and Mindermann, §4](https://arxiv.org/abs/1712.05812) discuss reward ambiguity under a planner/reward decomposition. The sign symmetries here give a continuous statistical instance of preference ambiguity with explicit Bayesian risks. They do not identify a human planner.
- [`p1-slt-for-theory`](STATUS.md) now includes sublevel budgets and weighted ideals in logical induction. The dated disclosure test covers unrestricted portfolios and InfraLI widening. Sections 82–83 connect countable evidence to rational UniversalPrior truncations. Disclosure at uncertain terminal payouts remains open. Further questions include nonvertex limits beyond collinear references above the critical power, terms beyond the leading pole after cancellation at every log order, alternatives at the same disclosure order and experiments with random ordinary shifts correlated with a growing mark record.

## Build and audit

The two umbrella modules keep full resolution optional. The first command checks both umbrellas and the general empirical theorem. The second builds all the optional applications and runs the same audit as CI. To work on one application, build its module path directly, for example `lake build RatiSLT.Analytic.RevisionLaw`.

```sh
lake build RatiSLT RatiSLTExamples RatiSLT.Analytic
bash tools/check_slt.sh
lake test
python3 docs/map/build.py
```

[CheckSLT.lean](../tools/CheckSLT.lean) lists the optional imports used by the build script. It rejects any source module missing from the combined import graph. It checks the named interfaces and every declaration of the two integration libraries, the optional examples and the decision-splitting and limit-experiment modules. It permits only `propext`, `Classical.choice` and `Quot.sound`.
