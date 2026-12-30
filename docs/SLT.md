# Singular Learning Theory in `Rati`

`Rati` vendors a complete, comparator-verified Lean 4.36 formalization of Watanabe [Wat09] in [vendor/slt/](../vendor/slt/README.md) (with [vendor/hironaka/](../vendor/hironaka/README.md) for analytic resolution of singularities) and builds cross-pillar bridges in `RatiSLT/` and `RatiSLTExamples/`.

> **Historical note:** Earlier 1D binary logistic-coin (`DiscountProbe`) finite-sample decision-theory sprawl and 156 narrow `SLT_*.md` micro-notes were pruned so `RatiSLT/` stays focused on genuine Singular Learning Theory and its bridges to agency and logical induction. Every historical file remains preserved at git tag `archive/pre-prune-2026-12-29`.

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
- [ProductCoin.lean](../RatiSLTExamples/ProductCoin.lean) & [ProbeRates.lean](../RatiSLTExamples/ProbeRates.lean): singular product coin $K(w) = (\prod_{i=0}^d w_i)^2$ with $(\lambda, m) = (1/2, d+1)$, and normal-crossing cost-rate separation.

### 3. SLT $\leftrightarrow$ Logical Induction & Concept Reuse (`RatiSLT/Induction*`)
See [LOGICAL_SLT.md](LOGICAL_SLT.md) for the full guide:
- [InductionEvidence.lean](../RatiSLT/InductionEvidence.lean), [InductionPosterior.lean](../RatiSLT/InductionPosterior.lean), [InductionOptimum.lean](../RatiSLT/InductionOptimum.lean): links Watanabe partition-function ratios $Z(0)/Z(n) = \Theta(n^\lambda (\log n)^{1-m})$ directly to optimal market capital and one-share logical-induction profit $\lambda\log n - (m-1)\log\log n + O(1)$.
- [InductionThreshold.lean](../RatiSLT/InductionThreshold.lean): exact phase boundary $r(\lambda_g - \lambda) < 1$ (or equality with $m_g - m \ge -1$) for unbounded settled gains.
- [InductionQuery.lean](../RatiSLT/InductionQuery.lean), [InductionConcept.lean](../RatiSLT/InductionConcept.lean), [InductionReuse.lean](../RatiSLT/InductionReuse.lean), [InductionRegion.lean](../RatiSLT/InductionRegion.lean): equates optimal acceptance-sampling query budgets with market capital and derives exact amortization criteria (`speedup_iff`, `rejection_iff`) for concept-restricted search.
- [InductionProduct.lean](../RatiSLTExamples/InductionProduct.lean), [InductionCopies.lean](../RatiSLTExamples/InductionCopies.lean), [InductionAudit.lean](../RatiSLTExamples/InductionAudit.lean): singular product-coin instantiation and axiom audit.

## Priority research directions

See [docs/STATUS.md](STATUS.md) (`p1-slt-for-theory`):
1. **Competing-singularity Bayesian phase transitions** ($F_n(W_i) \approx n L_i + \lambda_i \log n$) driving dynamical shifts in concepts, beliefs, and value basins.
2. **Deep SLT $\leftrightarrow$ Logical Induction & Infra-Bayesianism** (replacing discrete prefix complexity in `UniversalPrior`/`InfraLI` with singular effective dimension; non-asymptotic multiplier-ideal / tropical formulations).
3. **First genuine singular witness discharging `SLT.free_energy_formula`** (currently only the regular 1D coin in `vendor/slt/SLT/Witnesses.lean` discharges it).

## Build and audit

```sh
lake build RatiSLT RatiSLTExamples   # Core SLT bridges, Induction* bridge, and examples
lake build RatiSLT.Analytic          # Free-energy bridge (imports SLT.FreeEnergy)
lake build SLT                       # Full vendored Watanabe SLT + Hironaka resolution
bash tools/check_slt.sh              # Full build + axiom audit via tools/CheckSLT.lean
```
