/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Minimax
import Rati.Learning.RobustInference

/-!
# Non-Realizable / Out-of-Support Bayesian Model Averaging Bounds

Information-theoretic and posterior-TV guarantees for Bayesian Model Averaging (BMA) when the
true observation channel `K_star : Channel Θ Y ℝ` need **not** belong to the model family
`{K.slicePsi ψ | ψ ∈ supp(ν)}`, strictly independent of `Rati/Irrationality/`:

## Main definitions & results

1. **Out-of-Support / Non-Realizable BMA Log-Loss Bounds** (`ψ* ∉ supp(ν)`):
   * `klDiv_self`: `D_KL(p ‖ p) = 0`.
   * `absCont_of_const_mul_le` & `klDiv_le_log_inv_add_klDiv`: mixture-dominance KL comparison
     `D_KL(p ‖ r) ≤ log (1 / c) + D_KL(p ‖ q)` whenever `∀ y, c * q y ≤ r y` and `AbsCont p q`.
   * `bma_nonrealizable_joint_support`, `bma_nonrealizable_modelCovers`: automatic support
     coverage of `K_bma := K.marginalizePsi ν` from a supported, covering comparator.
   * `bma_nonrealizable_logLoss_le_sub_kl` & `bma_nonrealizable_logLoss_le`:
     `LogLoss(K_bma ‖ K_star) ≤ H(Θ | Y_{K_star}) + log (1 / ν ψ) + 𝔼_μ[D_KL(K_star ‖ K_ψ)]`.
   * `bma_pointwise_logLoss_le_of_nonrealizable`: exact recovery of realizable pointwise BMA
     when `K_star = K.slicePsi ψ*`.
2. **Oracle-Projection / Best-in-Class Bound**:
   * `bmaComparatorCost`: comparator cost `log (1 / ν ψ) + ∑ θ, μ θ * D_KL(K_star θ ‖ K_ψ θ)`.
   * `bma_nonrealizable_oracle_projection_sub_kl`, `bma_nonrealizable_oracle_projection`, and
     `bma_nonrealizable_oracle_projection_univ`: excess log loss is bounded by the minimum
     cost over a nonempty set of supported, covering comparators.
3. **Finite-`T` i.i.d. Non-Realizable BMA Decomposition**:
   * `bma_iid_nonrealizable_logLoss_le_sub_kl` & `bma_iid_nonrealizable_logLoss_le`:
     `LogLoss(K_{T,bma} ‖ K_star^{\otimes T}) ≤ H(Θ | Y^T) + log (1 / ν ψ) + T * 𝔼_μ[D_KL]`.
   * `bma_iid_nonrealizable_rate`: per-sample amortized excess bound
     `(1 / T) * log (1 / ν ψ) + 𝔼_μ[D_KL(K_star ‖ K_ψ)]`, separating the vanishing `O(1 / T)`
     prior penalty from the comparator approximation term.
   * `bma_iid_nonrealizable_oracle_projection`: `T`-step best-in-class comparator bound.
4. **Expected Posterior TV Bound Under Non-Realizability**:
   * `expect_sqrt_le_sqrt_expect_learning`: discrete Cauchy–Schwarz / Jensen inequality for `√`.
   * `expectedPosteriorTV`, `expected_posterior_tv_le_sqrt_expectedPosteriorKL`, and
     `expected_posterior_tv_le_sqrt_excess_logLoss`:
     `𝔼_y[TV(P_{K_star}(· | y), P_{K_hat}(· | y))] ≤ √((LogLoss - H(Θ | Y)) / 2)`.
   * `bma_nonrealizable_expected_posterior_tv_le`,
     `bma_nonrealizable_oracle_expected_posterior_tv_le`, and
     `bma_iid_nonrealizable_expected_posterior_tv_le`.
-/

namespace Rati.Learning

/-! ### §1 Out-of-Support / Non-Realizable BMA Log-Loss Bounds -/

section NonRealizableBMA

variable {Θ Ψ Y : Type*} [Fintype Θ] [Fintype Ψ] [Fintype Y]

omit [Fintype Θ] [Fintype Ψ] in
/-- KL divergence of any finite probability distribution to itself vanishes: `D_KL(p ‖ p) = 0`. -/
@[simp]
lemma klDiv_self (p : ProbDist Y ℝ) : klDiv p p = 0 :=
  (klDiv_eq_zero_iff (AbsCont.refl p)).mpr rfl

omit [Fintype Θ] [Fintype Ψ] in
/-- Mixture-dominance preservation of absolute continuity: if `0 < c`, `∀ y, c * q y ≤ r y`,
and `AbsCont p q`, then `AbsCont p r`. -/
lemma absCont_of_const_mul_le {p q r : ProbDist Y ℝ} {c : ℝ}
    (hc : 0 < c) (hdom : ∀ y, c * q y ≤ r y) (hac : AbsCont p q) :
    AbsCont p r := by
  intro y hp
  have hq_pos : 0 < q y := lt_of_le_of_ne (q.nonneg y) (Ne.symm (hac y hp))
  have hr_pos : 0 < r y := lt_of_lt_of_le (mul_pos hc hq_pos) (hdom y)
  exact ne_of_gt hr_pos

omit [Fintype Θ] [Fintype Ψ] in
/-- **Mixture-Dominance KL Comparison**: for any `p, q, r : ProbDist Y ℝ` and `c > 0` with
`∀ y, c * q y ≤ r y` and `AbsCont p q`,
`D_KL(p ‖ r) ≤ log (1 / c) + D_KL(p ‖ q)`. -/
theorem klDiv_le_log_inv_add_klDiv {p q r : ProbDist Y ℝ} {c : ℝ}
    (hc : 0 < c) (hdom : ∀ y, c * q y ≤ r y) (hac : AbsCont p q) :
    klDiv p r ≤ Real.log (1 / c) + klDiv p q := by
  unfold klDiv
  have hterm : ∀ y : Y,
      p y * Real.log (p y / r y) ≤ p y * Real.log (1 / c) + p y * Real.log (p y / q y) := by
    intro y
    by_cases hp0 : p y = 0
    · simp [hp0]
    · have hp_pos : 0 < p y := lt_of_le_of_ne (p.nonneg y) (Ne.symm hp0)
      have hq_pos : 0 < q y := lt_of_le_of_ne (q.nonneg y) (Ne.symm (hac y hp0))
      have hcq_pos : 0 < c * q y := mul_pos hc hq_pos
      have hr_pos : 0 < r y := lt_of_lt_of_le hcq_pos (hdom y)
      have hdiv_le : p y / r y ≤ p y / (c * q y) :=
        div_le_div_of_nonneg_left (le_of_lt hp_pos) hcq_pos (hdom y)
      have hlog_le : Real.log (p y / r y) ≤ Real.log (p y / (c * q y)) :=
        Real.log_le_log (div_pos hp_pos hr_pos) hdiv_le
      have hsplit : p y / (c * q y) = (1 / c) * (p y / q y) := by
        field_simp [ne_of_gt hc, ne_of_gt hq_pos]
      rw [hsplit, Real.log_mul (ne_of_gt (div_pos one_pos hc))
        (ne_of_gt (div_pos hp_pos hq_pos))] at hlog_le
      have hmul := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hp_pos)
      linarith
  calc ∑ y : Y, p y * Real.log (p y / r y)
      ≤ ∑ y : Y, (p y * Real.log (1 / c) + p y * Real.log (p y / q y)) :=
        Finset.sum_le_sum fun y _ => hterm y
    _ = (∑ y : Y, p y * Real.log (1 / c)) + ∑ y : Y, p y * Real.log (p y / q y) :=
        Finset.sum_add_distrib
    _ = Real.log (1 / c) + ∑ y : Y, p y * Real.log (p y / q y) := by
        rw [← Finset.sum_mul, p.sum_eq_one, one_mul]

/-- Automatic joint support containment for BMA under an arbitrary true channel `K_star` whenever
some comparator `ψ` has positive prior mass `0 < ν ψ` and covers `K_star` on `supp(μ)`. -/
theorem bma_nonrealizable_joint_support (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (K_star : Channel Θ Y ℝ)
    {ψ : Ψ} (hν : 0 < ν ψ)
    (hcov : ∀ θ y, μ θ * K_star θ y ≠ 0 → μ θ * K (θ, ψ) y ≠ 0) :
    ∀ θ y, μ θ * K_star θ y ≠ 0 → μ θ * K.marginalizePsi ν θ y ≠ 0 := by
  intro θ y hne
  have hμ : μ θ ≠ 0 := left_ne_zero_of_mul hne
  have hk_ne : K.slicePsi ψ θ y ≠ 0 := right_ne_zero_of_mul (hcov θ y hne)
  have hk_pos : 0 < K.slicePsi ψ θ y :=
    lt_of_le_of_ne ((K.slicePsi ψ θ).nonneg y) (Ne.symm hk_ne)
  have hbma_pos : 0 < K.marginalizePsi ν θ y :=
    lt_of_lt_of_le (mul_pos hν hk_pos) (slicePsi_mul_le_marginalizePsi ν K ψ θ y)
  exact mul_ne_zero hμ (ne_of_gt hbma_pos)

/-- Automatic `ModelCovers` condition for BMA under an arbitrary true channel `K_star` whenever
some comparator `ψ` has `0 < ν ψ` and covers `K_star` on `supp(μ)`. -/
theorem bma_nonrealizable_modelCovers (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (K_star : Channel Θ Y ℝ)
    {ψ : Ψ} (hν : 0 < ν ψ)
    (hcov : ∀ θ y, μ θ * K_star θ y ≠ 0 → μ θ * K (θ, ψ) y ≠ 0) :
    ModelCovers μ K_star (K.marginalizePsi ν) :=
  modelCovers_of_joint_support μ (bma_nonrealizable_joint_support μ ν K K_star hν hcov)

/-- Prior-averaged channel-KL bound for BMA relative to any comparator `ψ` with `0 < ν ψ`. -/
lemma bma_nonrealizable_channelKL_le (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (K_star : Channel Θ Y ℝ)
    {ψ : Ψ} (hν : 0 < ν ψ)
    (hcov : ∀ θ y, μ θ * K_star θ y ≠ 0 → μ θ * K (θ, ψ) y ≠ 0) :
    ∑ θ : Θ, μ θ * klDiv (K_star θ) (K.marginalizePsi ν θ) ≤
      Real.log (1 / ν ψ) + ∑ θ : Θ, μ θ * klDiv (K_star θ) (K.slicePsi ψ θ) := by
  have hterm : ∀ θ : Θ,
      μ θ * klDiv (K_star θ) (K.marginalizePsi ν θ) ≤
        μ θ * Real.log (1 / ν ψ) + μ θ * klDiv (K_star θ) (K.slicePsi ψ θ) := by
    intro θ
    by_cases hμ0 : μ θ = 0
    · simp [hμ0]
    · have hac : AbsCont (K_star θ) (K.slicePsi ψ θ) := fun y hy =>
        right_ne_zero_of_mul (hcov θ y (mul_ne_zero hμ0 hy))
      have hkl := klDiv_le_log_inv_add_klDiv hν
        (slicePsi_mul_le_marginalizePsi ν K ψ θ) hac
      have hmul := mul_le_mul_of_nonneg_left hkl (μ.nonneg θ)
      linarith
  calc ∑ θ : Θ, μ θ * klDiv (K_star θ) (K.marginalizePsi ν θ)
      ≤ ∑ θ : Θ, (μ θ * Real.log (1 / ν ψ) +
          μ θ * klDiv (K_star θ) (K.slicePsi ψ θ)) :=
        Finset.sum_le_sum fun θ _ => hterm θ
    _ = (∑ θ : Θ, μ θ * Real.log (1 / ν ψ)) +
          ∑ θ : Θ, μ θ * klDiv (K_star θ) (K.slicePsi ψ θ) :=
        Finset.sum_add_distrib
    _ = Real.log (1 / ν ψ) + ∑ θ : Θ, μ θ * klDiv (K_star θ) (K.slicePsi ψ θ) := by
        rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]

/-- **Exact Out-of-Support / Non-Realizable BMA Inequality (with Marginal-KL Slack)**:
For an arbitrary true channel `K_star` (not required to lie in `{K.slicePsi ψ | ψ : Ψ}`) and any
comparator `ψ` with `0 < ν ψ` covering `K_star` on `supp(μ)`:
`LogLoss(K_bma ‖ K_star) ≤ H(Θ | Y_{K_star}) + log (1 / ν ψ) + 𝔼_μ[D_KL(K_star ‖ K_ψ)]
  - D_KL(P_{Y, K_star} ‖ P_{Y, bma})`. -/
theorem bma_nonrealizable_logLoss_le_sub_kl (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (K_star : Channel Θ Y ℝ)
    {ψ : Ψ} (hν : 0 < ν ψ)
    (hcov : ∀ θ y, μ θ * K_star θ y ≠ 0 → μ θ * K (θ, ψ) y ≠ 0) :
    expectedLogLoss μ K_star (K.marginalizePsi ν)
        (bma_nonrealizable_modelCovers μ ν K K_star hν hcov) ≤
      condEntropy μ K_star + Real.log (1 / ν ψ) +
        (∑ θ : Θ, μ θ * klDiv (K_star θ) (K.slicePsi ψ θ)) -
        klDiv (K_star.marginal μ) ((K.marginalizePsi ν).marginal μ) := by
  have hsupp := bma_nonrealizable_joint_support μ ν K K_star hν hcov
  have hEq := expectedLogLoss_sub_condEntropy_eq_channelKL_sub_marginalKL
    μ K_star (K.marginalizePsi ν) hsupp
  have hsum := bma_nonrealizable_channelKL_le μ ν K K_star hν hcov
  linarith

/-- **Out-of-Support / Non-Realizable BMA Log-Loss Bound**:
For any true channel `K_star` and any comparator `ψ` with `0 < ν ψ` covering `K_star` on `supp(μ)`,
`LogLoss(K_bma ‖ K_star) ≤ H(Θ | Y_{K_star}) + log (1 / ν ψ) + 𝔼_μ[D_KL(K_star ‖ K_ψ)]`. -/
theorem bma_nonrealizable_logLoss_le (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (K_star : Channel Θ Y ℝ)
    {ψ : Ψ} (hν : 0 < ν ψ)
    (hcov : ∀ θ y, μ θ * K_star θ y ≠ 0 → μ θ * K (θ, ψ) y ≠ 0) :
    expectedLogLoss μ K_star (K.marginalizePsi ν)
        (bma_nonrealizable_modelCovers μ ν K K_star hν hcov) ≤
      condEntropy μ K_star + Real.log (1 / ν ψ) +
        ∑ θ : Θ, μ θ * klDiv (K_star θ) (K.slicePsi ψ θ) := by
  have hsub := bma_nonrealizable_logLoss_le_sub_kl μ ν K K_star hν hcov
  have hkl : 0 ≤ klDiv (K_star.marginal μ) ((K.marginalizePsi ν).marginal μ) :=
    klDiv_nonneg
      (marginal_absCont_of_joint_support μ (bma_nonrealizable_joint_support μ ν K K_star hν hcov))
  linarith

/-- Exact recovery of realizable pointwise BMA: when `K_star = K.slicePsi ψ_star`, the KL
approximation term vanishes identically (`klDiv_self = 0`), recovering `log (1 / ν ψ_star)`. -/
theorem bma_pointwise_logLoss_le_of_nonrealizable (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) {ψ_star : Ψ} (hν : 0 < ν ψ_star) :
    expectedLogLoss μ (K.slicePsi ψ_star) (K.marginalizePsi ν)
        (bma_modelCovers μ ν K hν) ≤
      condEntropy μ (K.slicePsi ψ_star) + Real.log (1 / ν ψ_star) := by
  have h := bma_nonrealizable_logLoss_le μ ν K (K.slicePsi ψ_star) hν (fun _ _ hne => hne)
  simpa [klDiv_self] using h

end NonRealizableBMA

/-! ### §2 Oracle-Projection / Best-in-Class Bound -/

section OracleProjection

variable {Θ Ψ Y : Type*} [Fintype Θ] [Fintype Ψ] [Fintype Y]

/-- Total comparator cost of a model `ψ ∈ Ψ` under BMA prior `ν` and true channel `K_star`:
prior penalty `log (1 / ν ψ)` plus prior-averaged KL approximation error
`∑ θ, μ θ * D_KL(K_star θ ‖ K_ψ θ)`. -/
noncomputable def bmaComparatorCost (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (K_star : Channel Θ Y ℝ) (ψ : Ψ) : ℝ :=
  Real.log (1 / ν ψ) + ∑ θ : Θ, μ θ * klDiv (K_star θ) (K.slicePsi ψ θ)

/-- The comparator cost is nonnegative for every supported comparator `ψ` covering `K_star`. -/
lemma bmaComparatorCost_nonneg (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (K_star : Channel Θ Y ℝ)
    {ψ : Ψ} (hν : 0 < ν ψ)
    (hcov : ∀ θ y, μ θ * K_star θ y ≠ 0 → μ θ * K (θ, ψ) y ≠ 0) :
    0 ≤ bmaComparatorCost μ ν K K_star ψ := by
  unfold bmaComparatorCost
  have hlog : 0 ≤ Real.log (1 / ν ψ) :=
    Real.log_nonneg ((one_le_div hν).mpr (ν.le_one ψ))
  have hsum : 0 ≤ ∑ θ : Θ, μ θ * klDiv (K_star θ) (K.slicePsi ψ θ) := by
    refine Finset.sum_nonneg fun θ _ => ?_
    by_cases hμ0 : μ θ = 0
    · simp [hμ0]
    · have hac : AbsCont (K_star θ) (K.slicePsi ψ θ) := fun y hy =>
        right_ne_zero_of_mul (hcov θ y (mul_ne_zero hμ0 hy))
      exact mul_nonneg (μ.nonneg θ) (klDiv_nonneg hac)
  linarith

/-- **Sharp Oracle-Projection / Best-in-Class BMA Bound (with Marginal-KL Slack)**:
over any finite nonempty set `S : Finset Ψ` of valid comparators, BMA simultaneously competes
with the minimum comparator cost in `S`, retaining the `- D_KL(P_{Y, K_star} ‖ P_{Y, bma})`
slack. -/
theorem bma_nonrealizable_oracle_projection_sub_kl (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (K_star : Channel Θ Y ℝ)
    (S : Finset Ψ) (hS : S.Nonempty)
    (hν : ∀ ψ ∈ S, 0 < ν ψ)
    (hcov : ∀ ψ ∈ S, ∀ θ y, μ θ * K_star θ y ≠ 0 → μ θ * K (θ, ψ) y ≠ 0) :
    expectedLogLoss μ K_star (K.marginalizePsi ν)
        (bma_nonrealizable_modelCovers μ ν K K_star
          (hν _ hS.choose_spec) (hcov _ hS.choose_spec)) ≤
      condEntropy μ K_star + S.inf' hS (bmaComparatorCost μ ν K K_star) -
        klDiv (K_star.marginal μ) ((K.marginalizePsi ν).marginal μ) := by
  have hle :
      expectedLogLoss μ K_star (K.marginalizePsi ν)
        (bma_nonrealizable_modelCovers μ ν K K_star
          (hν _ hS.choose_spec) (hcov _ hS.choose_spec)) - condEntropy μ K_star +
          klDiv (K_star.marginal μ) ((K.marginalizePsi ν).marginal μ) ≤
        S.inf' hS (bmaComparatorCost μ ν K K_star) := by
    refine Finset.le_inf' hS _ fun ψ hψ => ?_
    have h := bma_nonrealizable_logLoss_le_sub_kl μ ν K K_star (hν ψ hψ) (hcov ψ hψ)
    unfold bmaComparatorCost
    linarith
  linarith

/-- **Oracle-Projection / Best-in-Class BMA Bound**:
over any finite nonempty subset `S : Finset Ψ` of valid comparators, BMA simultaneously achieves
the minimum comparator cost `min_{ψ ∈ S} (log (1 / ν ψ) + 𝔼_μ[D_KL(K_star ‖ K_ψ)])`. -/
theorem bma_nonrealizable_oracle_projection (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (K_star : Channel Θ Y ℝ)
    (S : Finset Ψ) (hS : S.Nonempty)
    (hν : ∀ ψ ∈ S, 0 < ν ψ)
    (hcov : ∀ ψ ∈ S, ∀ θ y, μ θ * K_star θ y ≠ 0 → μ θ * K (θ, ψ) y ≠ 0) :
    expectedLogLoss μ K_star (K.marginalizePsi ν)
        (bma_nonrealizable_modelCovers μ ν K K_star
          (hν _ hS.choose_spec) (hcov _ hS.choose_spec)) ≤
      condEntropy μ K_star + S.inf' hS (bmaComparatorCost μ ν K K_star) := by
  have hle :
      expectedLogLoss μ K_star (K.marginalizePsi ν)
        (bma_nonrealizable_modelCovers μ ν K K_star
          (hν _ hS.choose_spec) (hcov _ hS.choose_spec)) - condEntropy μ K_star ≤
        S.inf' hS (bmaComparatorCost μ ν K K_star) := by
    refine Finset.le_inf' hS _ fun ψ hψ => ?_
    have h := bma_nonrealizable_logLoss_le μ ν K K_star (hν ψ hψ) (hcov ψ hψ)
    unfold bmaComparatorCost
    linarith
  linarith

/-- Full-space `[Nonempty Ψ]` specialization of `bma_nonrealizable_oracle_projection`. -/
theorem bma_nonrealizable_oracle_projection_univ [Nonempty Ψ]
    (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (K_star : Channel Θ Y ℝ)
    (hν : ∀ ψ : Ψ, 0 < ν ψ)
    (hcov : ∀ ψ : Ψ, ∀ θ y, μ θ * K_star θ y ≠ 0 → μ θ * K (θ, ψ) y ≠ 0) :
    expectedLogLoss μ K_star (K.marginalizePsi ν)
        (bma_nonrealizable_modelCovers μ ν K K_star (hν (Classical.arbitrary Ψ)) (hcov _)) ≤
      condEntropy μ K_star +
        Finset.univ.inf' Finset.univ_nonempty (bmaComparatorCost μ ν K K_star) :=
  bma_nonrealizable_oracle_projection μ ν K K_star Finset.univ Finset.univ_nonempty
    (fun ψ _ => hν ψ) (fun ψ _ => hcov ψ)

end OracleProjection

/-! ### §3 Finite-`T` i.i.d. Non-Realizable BMA Decomposition -/

section IIDNonRealizable

variable {Θ Ψ Y : Type*} [Fintype Θ] [Fintype Ψ] [Fintype Y]

omit [Fintype Θ] [Fintype Ψ] in
/-- The `T`-step i.i.d. joint channel `p ↦ (K.slicePsi p.2).iid T p.1` is definitionally
`K.iid T`. -/
lemma iid_eq_slicePsi_iid (K : Channel (Θ × Ψ) Y ℝ) (T : ℕ) :
    (⟨fun p => (K.slicePsi p.2).iid T p.1⟩ : Channel (Θ × Ψ) (Fin T → Y) ℝ) = K.iid T := rfl

omit [Fintype Ψ] in
/-- Joint support containment lifts from single-step channels to `T`-fold i.i.d. channels. -/
lemma iid_joint_support_of_single (μ : ProbDist Θ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (K_star : Channel Θ Y ℝ) (T : ℕ) {ψ : Ψ}
    (hcov : ∀ θ y, μ θ * K_star θ y ≠ 0 → μ θ * K (θ, ψ) y ≠ 0) :
    ∀ θ ξ, μ θ * K_star.iid T θ ξ ≠ 0 → μ θ * K.iid T (θ, ψ) ξ ≠ 0 := by
  intro θ ξ hne
  have hμ : μ θ ≠ 0 := left_ne_zero_of_mul hne
  have hprod : ∏ t : Fin T, K_star θ (ξ t) ≠ 0 := right_ne_zero_of_mul hne
  have hprod_ψ : ∏ t : Fin T, K (θ, ψ) (ξ t) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t ht =>
      right_ne_zero_of_mul
        (hcov θ (ξ t) (mul_ne_zero hμ (Finset.prod_ne_zero_iff.mp hprod t ht)))
  exact mul_ne_zero hμ hprod_ψ

/-- Automatic joint support containment for `T`-step i.i.d. BMA under an arbitrary true channel
`K_star`. -/
theorem bma_iid_nonrealizable_joint_support (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (K_star : Channel Θ Y ℝ) (T : ℕ)
    {ψ : Ψ} (hν : 0 < ν ψ)
    (hcov : ∀ θ y, μ θ * K_star θ y ≠ 0 → μ θ * K (θ, ψ) y ≠ 0) :
    ∀ θ ξ, μ θ * K_star.iid T θ ξ ≠ 0 → μ θ * (K.iid T).marginalizePsi ν θ ξ ≠ 0 :=
  bma_nonrealizable_joint_support μ ν (K.iid T) (K_star.iid T) hν
    (iid_joint_support_of_single μ K K_star T hcov)

/-- Automatic `ModelCovers` condition for `T`-step i.i.d. BMA under an arbitrary true channel
`K_star`. -/
theorem bma_iid_nonrealizable_modelCovers (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (K_star : Channel Θ Y ℝ) (T : ℕ)
    {ψ : Ψ} (hν : 0 < ν ψ)
    (hcov : ∀ θ y, μ θ * K_star θ y ≠ 0 → μ θ * K (θ, ψ) y ≠ 0) :
    ModelCovers μ (K_star.iid T) ((K.iid T).marginalizePsi ν) :=
  modelCovers_of_joint_support μ
    (bma_iid_nonrealizable_joint_support μ ν K K_star T hν hcov)

omit [Fintype Ψ] in
/-- Prior-averaged i.i.d. channel KL scales linearly in `T` under `supp(μ)` coverage. -/
lemma sum_mul_klDiv_iid_slicePsi (μ : ProbDist Θ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (K_star : Channel Θ Y ℝ) (T : ℕ) {ψ : Ψ}
    (hcov : ∀ θ y, μ θ * K_star θ y ≠ 0 → μ θ * K (θ, ψ) y ≠ 0) :
    ∑ θ : Θ, μ θ * klDiv (K_star.iid T θ) ((K.iid T).slicePsi ψ θ) =
      (T : ℝ) * ∑ θ : Θ, μ θ * klDiv (K_star θ) (K.slicePsi ψ θ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  by_cases hμ0 : μ θ = 0
  · simp [hμ0]
  · have hac : AbsCont (K_star θ) (K.slicePsi ψ θ) := fun y hy =>
      right_ne_zero_of_mul (hcov θ y (mul_ne_zero hμ0 hy))
    change μ θ * klDiv ((K_star θ).iid T) ((K.slicePsi ψ θ).iid T) =
      (T : ℝ) * (μ θ * klDiv (K_star θ) (K.slicePsi ψ θ))
    rw [klDiv_iid hac T]
    ring

/-- **Sharp `T`-Step i.i.d. Non-Realizable BMA Decomposition (with Marginal-KL Slack)**:
noting that `K.iid T` has kernel `p ↦ (K.slicePsi p.2).iid T p.1`, the excess log-loss decomposes
into the horizon-independent prior penalty `log (1 / ν ψ)` plus linear-in-`T` approximation error
`T * 𝔼_μ[D_KL(K_star ‖ K_ψ)]`, minus marginal-KL slack. -/
theorem bma_iid_nonrealizable_logLoss_le_sub_kl (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (K_star : Channel Θ Y ℝ) (T : ℕ)
    {ψ : Ψ} (hν : 0 < ν ψ)
    (hcov : ∀ θ y, μ θ * K_star θ y ≠ 0 → μ θ * K (θ, ψ) y ≠ 0) :
    expectedLogLoss μ (K_star.iid T) ((K.iid T).marginalizePsi ν)
        (bma_iid_nonrealizable_modelCovers μ ν K K_star T hν hcov) ≤
      condEntropy μ (K_star.iid T) + Real.log (1 / ν ψ) +
        (T : ℝ) * (∑ θ : Θ, μ θ * klDiv (K_star θ) (K.slicePsi ψ θ)) -
        klDiv ((K_star.iid T).marginal μ) (((K.iid T).marginalizePsi ν).marginal μ) := by
  have h := bma_nonrealizable_logLoss_le_sub_kl μ ν (K.iid T) (K_star.iid T) hν
    (iid_joint_support_of_single μ K K_star T hcov)
  rw [sum_mul_klDiv_iid_slicePsi μ K K_star T hcov] at h
  exact h

/-- **`T`-Step i.i.d. Non-Realizable BMA Decomposition**:
for any horizon `T : ℕ` and comparator `ψ` with `0 < ν ψ` covering `K_star` on `supp(μ)`,
`LogLoss(K_{T,bma} ‖ K_star^{\otimes T}) ≤ H(Θ | Y^T) + log (1 / ν ψ)
  + T * ∑ θ, μ θ * D_KL(K_star θ ‖ K_ψ θ)`. -/
theorem bma_iid_nonrealizable_logLoss_le (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (K_star : Channel Θ Y ℝ) (T : ℕ)
    {ψ : Ψ} (hν : 0 < ν ψ)
    (hcov : ∀ θ y, μ θ * K_star θ y ≠ 0 → μ θ * K (θ, ψ) y ≠ 0) :
    expectedLogLoss μ (K_star.iid T) ((K.iid T).marginalizePsi ν)
        (bma_iid_nonrealizable_modelCovers μ ν K K_star T hν hcov) ≤
      condEntropy μ (K_star.iid T) + Real.log (1 / ν ψ) +
        (T : ℝ) * ∑ θ : Θ, μ θ * klDiv (K_star θ) (K.slicePsi ψ θ) := by
  have h := bma_nonrealizable_logLoss_le μ ν (K.iid T) (K_star.iid T) hν
    (iid_joint_support_of_single μ K K_star T hcov)
  rw [sum_mul_klDiv_iid_slicePsi μ K K_star T hcov] at h
  exact h

/-- **Per-Sample Amortized Excess Rate for Non-Realizable BMA**:
for `0 < T`, dividing the `T`-step excess log-loss by `T` separates the vanishing `O(1 / T)` prior
penalty `(1 / T) * log (1 / ν ψ)` from the comparator approximation term
`𝔼_μ[D_KL(K_star ‖ K_ψ)]`. -/
theorem bma_iid_nonrealizable_rate (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (K_star : Channel Θ Y ℝ) {T : ℕ} (hT : 0 < T)
    {ψ : Ψ} (hν : 0 < ν ψ)
    (hcov : ∀ θ y, μ θ * K_star θ y ≠ 0 → μ θ * K (θ, ψ) y ≠ 0) :
    (expectedLogLoss μ (K_star.iid T) ((K.iid T).marginalizePsi ν)
        (bma_iid_nonrealizable_modelCovers μ ν K K_star T hν hcov) -
        condEntropy μ (K_star.iid T)) / (T : ℝ) ≤
      (1 / (T : ℝ)) * Real.log (1 / ν ψ) +
        ∑ θ : Θ, μ θ * klDiv (K_star θ) (K.slicePsi ψ θ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hle := bma_iid_nonrealizable_logLoss_le μ ν K K_star T hν hcov
  have hdiff :
      expectedLogLoss μ (K_star.iid T) ((K.iid T).marginalizePsi ν)
        (bma_iid_nonrealizable_modelCovers μ ν K K_star T hν hcov) -
          condEntropy μ (K_star.iid T) ≤
        Real.log (1 / ν ψ) +
          (T : ℝ) * ∑ θ : Θ, μ θ * klDiv (K_star θ) (K.slicePsi ψ θ) := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hdiff (le_of_lt hT_pos)
  have hEq :
      (Real.log (1 / ν ψ) +
          (T : ℝ) * ∑ θ : Θ, μ θ * klDiv (K_star θ) (K.slicePsi ψ θ)) / (T : ℝ) =
        (1 / (T : ℝ)) * Real.log (1 / ν ψ) +
          ∑ θ : Θ, μ θ * klDiv (K_star θ) (K.slicePsi ψ θ) := by
    field_simp [ne_of_gt hT_pos]
  linarith

/-- `T`-step i.i.d. oracle-projection bound over any finite nonempty comparator subset `S`. -/
theorem bma_iid_nonrealizable_oracle_projection (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (K_star : Channel Θ Y ℝ) (T : ℕ)
    (S : Finset Ψ) (hS : S.Nonempty)
    (hν : ∀ ψ ∈ S, 0 < ν ψ)
    (hcov : ∀ ψ ∈ S, ∀ θ y, μ θ * K_star θ y ≠ 0 → μ θ * K (θ, ψ) y ≠ 0) :
    expectedLogLoss μ (K_star.iid T) ((K.iid T).marginalizePsi ν)
        (bma_iid_nonrealizable_modelCovers μ ν K K_star T
          (hν _ hS.choose_spec) (hcov _ hS.choose_spec)) ≤
      condEntropy μ (K_star.iid T) +
        S.inf' hS (fun ψ => Real.log (1 / ν ψ) +
          (T : ℝ) * ∑ θ : Θ, μ θ * klDiv (K_star θ) (K.slicePsi ψ θ)) := by
  have hle :
      expectedLogLoss μ (K_star.iid T) ((K.iid T).marginalizePsi ν)
        (bma_iid_nonrealizable_modelCovers μ ν K K_star T
          (hν _ hS.choose_spec) (hcov _ hS.choose_spec)) -
          condEntropy μ (K_star.iid T) ≤
        S.inf' hS (fun ψ => Real.log (1 / ν ψ) +
          (T : ℝ) * ∑ θ : Θ, μ θ * klDiv (K_star θ) (K.slicePsi ψ θ)) := by
    refine Finset.le_inf' hS _ fun ψ hψ => ?_
    have h := bma_iid_nonrealizable_logLoss_le μ ν K K_star T (hν ψ hψ) (hcov ψ hψ)
    linarith
  linarith

end IIDNonRealizable

/-! ### §4 Expected Posterior TV Bound Under Non-Realizability -/

section ExpectedPosteriorTV

variable {α Θ Ψ Y : Type*} [Fintype α] [Fintype Θ] [Fintype Ψ] [Fintype Y]

omit [Fintype Θ] [Fintype Ψ] [Fintype Y] in
/-- **Discrete Cauchy–Schwarz / Jensen Inequality for `√`**:
for any finite distribution `p` and nonnegative function `f : α → ℝ`,
`𝔼_p[√f] ≤ √(𝔼_p[f])`. -/
theorem expect_sqrt_le_sqrt_expect_learning (p : ProbDist α ℝ) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) :
    p.expect (fun a => Real.sqrt (f a)) ≤ Real.sqrt (p.expect f) := by
  unfold ProbDist.expect
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun a => Real.sqrt (p a)) (fun a => Real.sqrt (p a) * Real.sqrt (f a))
  have hL :
      ∑ a : α, Real.sqrt (p a) * (Real.sqrt (p a) * Real.sqrt (f a)) =
        ∑ a : α, p a * Real.sqrt (f a) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (p.nonneg a)]
  have hR1 : ∑ a : α, Real.sqrt (p a) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (p.nonneg _)]
    exact p.sum_eq_one
  have hR2 : ∑ a : α, (Real.sqrt (p a) * Real.sqrt (f a)) ^ 2 = ∑ a : α, p a * f a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_pow, Real.sq_sqrt (p.nonneg a), Real.sq_sqrt (hf a)]
  rw [hL, hR1, hR2, one_mul] at hcs
  exact Real.le_sqrt_of_sq_le hcs

omit [Fintype α] [Fintype Ψ] in
/-- Expected posterior total variation distance between the true Bayesian posterior under `K_true`
and the assumed Bayesian posterior under `K_assumed`:
`𝔼_{y ∼ P_{K_true}}[TV(P_{K_true}(· | y), P_{K_assumed}(· | y))]`. -/
noncomputable def expectedPosteriorTV (prior : ProbDist Θ ℝ)
    (K_true K_assumed : Channel Θ Y ℝ)
    (_hcov : ModelCovers prior K_true K_assumed) : ℝ :=
  ∑ y : Y,
    if h : 0 < K_true.marginal prior y ∧ 0 < K_assumed.marginal prior y then
      K_true.marginal prior y *
        tvDist (K_true.posterior prior y h.1) (K_assumed.posterior prior y h.2)
    else 0

omit [Fintype α] [Fintype Ψ] in
lemma expectedPosteriorTV_nonneg (prior : ProbDist Θ ℝ)
    (K_true K_assumed : Channel Θ Y ℝ)
    (hcov : ModelCovers prior K_true K_assumed) :
    0 ≤ expectedPosteriorTV prior K_true K_assumed hcov := by
  unfold expectedPosteriorTV
  refine Finset.sum_nonneg fun y _ => ?_
  split_ifs with h
  · exact mul_nonneg (le_of_lt h.1) (tvDist_nonneg _ _)
  · exact le_rfl

omit [Fintype α] [Fintype Ψ] in
lemma expectedPosteriorTV_le_one (prior : ProbDist Θ ℝ)
    (K_true K_assumed : Channel Θ Y ℝ)
    (hcov : ModelCovers prior K_true K_assumed) :
    expectedPosteriorTV prior K_true K_assumed hcov ≤ 1 := by
  unfold expectedPosteriorTV
  calc ∑ y : Y,
          (if h : 0 < K_true.marginal prior y ∧ 0 < K_assumed.marginal prior y then
            K_true.marginal prior y *
              tvDist (K_true.posterior prior y h.1) (K_assumed.posterior prior y h.2)
          else 0)
      ≤ ∑ y : Y, K_true.marginal prior y := by
        refine Finset.sum_le_sum fun y _ => ?_
        split_ifs with h
        · calc K_true.marginal prior y *
                  tvDist (K_true.posterior prior y h.1) (K_assumed.posterior prior y h.2)
              ≤ K_true.marginal prior y * 1 :=
                mul_le_mul_of_nonneg_left (tvDist_le_one _ _) (le_of_lt h.1)
            _ = K_true.marginal prior y := mul_one _
        · exact (K_true.marginal prior).nonneg y
    _ = 1 := (K_true.marginal prior).sum_eq_one

omit [Fintype α] [Fintype Ψ] in
/-- `ModelCovers` implies absolute continuity of the true posterior with respect to the assumed
posterior at every jointly supported observation `y`. -/
lemma posterior_absCont_of_modelCovers (μ : ProbDist Θ ℝ)
    {K_star K_hat : Channel Θ Y ℝ} (hcov : ModelCovers μ K_star K_hat)
    {y : Y} (hy : 0 < K_star.marginal μ y) (hy' : 0 < K_hat.marginal μ y) :
    AbsCont (K_star.posterior μ y hy) (K_hat.posterior μ y hy') := by
  intro θ hne
  simp only [Channel.posterior_apply] at hne ⊢
  have hnum : μ θ * K_star θ y ≠ 0 := fun h => hne (by simp [h])
  exact div_ne_zero (mul_ne_zero (left_ne_zero_of_mul hnum) (hcov θ y hnum)) (ne_of_gt hy')

omit [Fintype α] [Fintype Ψ] in
/-- Expected posterior TV is bounded by the square root of half the expected posterior KL
(via pointwise Pinsker + discrete Jensen for `√`). -/
theorem expected_posterior_tv_le_sqrt_expectedPosteriorKL (μ : ProbDist Θ ℝ)
    (K_star K_hat : Channel Θ Y ℝ) (hcov : ModelCovers μ K_star K_hat) :
    expectedPosteriorTV μ K_star K_hat hcov ≤
      Real.sqrt (expectedPosteriorKL μ K_star K_hat hcov / 2) := by
  let g : Y → ℝ := fun y =>
    if h : 0 < K_star.marginal μ y ∧ 0 < K_hat.marginal μ y then
      klDiv (K_star.posterior μ y h.1) (K_hat.posterior μ y h.2) / 2
    else 0
  have hg_nn : ∀ y : Y, 0 ≤ g y := by
    intro y
    dsimp only [g]
    split_ifs with h
    · exact div_nonneg
        (klDiv_nonneg (posterior_absCont_of_modelCovers μ hcov h.1 h.2))
        (by norm_num)
    · exact le_rfl
  have htv_le :
      expectedPosteriorTV μ K_star K_hat hcov ≤
        (K_star.marginal μ).expect (fun y => Real.sqrt (g y)) := by
    unfold expectedPosteriorTV ProbDist.expect
    refine Finset.sum_le_sum fun y _ => ?_
    dsimp only [g]
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left
        (tvDist_le_sqrt_klDiv _ _ (posterior_absCont_of_modelCovers μ hcov h.1 h.2))
        (le_of_lt h.1)
    · rw [Real.sqrt_zero, mul_zero]
  have hjensen := expect_sqrt_le_sqrt_expect_learning (K_star.marginal μ) g hg_nn
  have hexp_eq :
      (K_star.marginal μ).expect g = expectedPosteriorKL μ K_star K_hat hcov / 2 := by
    unfold ProbDist.expect expectedPosteriorKL
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [g]
    by_cases hy : 0 < K_star.marginal μ y <;> by_cases hy' : 0 < K_hat.marginal μ y
    · rw [dite_eq_left ⟨hy, hy'⟩, dite_eq_left hy, dite_eq_left hy']
      ring
    · rw [dite_eq_right (fun h => hy' h.2), dite_eq_left hy, dite_eq_right hy']
      simp
    · rw [dite_eq_right (fun h => hy h.1), dite_eq_right hy]
      simp
    · rw [dite_eq_right (fun h => hy h.1), dite_eq_right hy]
      simp
  rw [hexp_eq] at hjensen
  exact le_trans htv_le hjensen

omit [Fintype α] [Fintype Ψ] in
/-- **Expected Posterior TV Bound from Excess Log-Loss**:
for any channels `K_star, K_hat` satisfying `ModelCovers μ K_star K_hat`,
`𝔼_{y ∼ P_{K_star}}[TV(P_{K_star}(· | y), P_{K_hat}(· | y))]
  ≤ √((LogLoss(K_hat ‖ K_star) - H(Θ | Y_{K_star})) / 2)`. -/
theorem expected_posterior_tv_le_sqrt_excess_logLoss (μ : ProbDist Θ ℝ)
    (K_star K_hat : Channel Θ Y ℝ) (hcov : ModelCovers μ K_star K_hat) :
    expectedPosteriorTV μ K_star K_hat hcov ≤
      Real.sqrt ((expectedLogLoss μ K_star K_hat hcov - condEntropy μ K_star) / 2) := by
  have hdecomp := expectedLogLoss_eq_condEntropy_add_kl μ hcov
  have hkl : expectedPosteriorKL μ K_star K_hat hcov =
      expectedLogLoss μ K_star K_hat hcov - condEntropy μ K_star := by
    linarith
  rw [← hkl]
  exact expected_posterior_tv_le_sqrt_expectedPosteriorKL μ K_star K_hat hcov

omit [Fintype α] in
/-- **Expected Posterior TV Bound for Non-Realizable BMA**:
for an arbitrary true channel `K_star` and any comparator `ψ` with `0 < ν ψ` covering `K_star`
on `supp(μ)`,
`𝔼_y[TV(P_{K_star}(· | y), P_{bma}(· | y))]
  ≤ √((log (1 / ν ψ) + ∑ θ, μ θ * D_KL(K_star θ ‖ K_ψ θ)) / 2)`. -/
theorem bma_nonrealizable_expected_posterior_tv_le (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (K_star : Channel Θ Y ℝ)
    {ψ : Ψ} (hν : 0 < ν ψ)
    (hcov : ∀ θ y, μ θ * K_star θ y ≠ 0 → μ θ * K (θ, ψ) y ≠ 0) :
    expectedPosteriorTV μ K_star (K.marginalizePsi ν)
        (bma_nonrealizable_modelCovers μ ν K K_star hν hcov) ≤
      Real.sqrt
        ((Real.log (1 / ν ψ) + ∑ θ : Θ, μ θ * klDiv (K_star θ) (K.slicePsi ψ θ)) / 2) := by
  have hmc := bma_nonrealizable_modelCovers μ ν K K_star hν hcov
  have htv := expected_posterior_tv_le_sqrt_excess_logLoss μ K_star (K.marginalizePsi ν) hmc
  have hll := bma_nonrealizable_logLoss_le μ ν K K_star hν hcov
  refine le_trans htv (Real.sqrt_le_sqrt ?_)
  linarith

omit [Fintype α] in
/-- Oracle-projection expected posterior TV bound over any finite nonempty comparator subset `S`. -/
theorem bma_nonrealizable_oracle_expected_posterior_tv_le (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (K_star : Channel Θ Y ℝ)
    (S : Finset Ψ) (hS : S.Nonempty)
    (hν : ∀ ψ ∈ S, 0 < ν ψ)
    (hcov : ∀ ψ ∈ S, ∀ θ y, μ θ * K_star θ y ≠ 0 → μ θ * K (θ, ψ) y ≠ 0) :
    expectedPosteriorTV μ K_star (K.marginalizePsi ν)
        (bma_nonrealizable_modelCovers μ ν K K_star
          (hν _ hS.choose_spec) (hcov _ hS.choose_spec)) ≤
      Real.sqrt (S.inf' hS (bmaComparatorCost μ ν K K_star) / 2) := by
  rcases hS with ⟨ψ₀, hψ₀⟩
  have hmc := bma_nonrealizable_modelCovers μ ν K K_star (hν ψ₀ hψ₀) (hcov ψ₀ hψ₀)
  have htv := expected_posterior_tv_le_sqrt_excess_logLoss μ K_star (K.marginalizePsi ν) hmc
  have hll := bma_nonrealizable_oracle_projection μ ν K K_star S ⟨ψ₀, hψ₀⟩ hν hcov
  refine le_trans htv (Real.sqrt_le_sqrt ?_)
  linarith

omit [Fintype α] in
/-- **`T`-Step i.i.d. Expected Posterior TV Bound for Non-Realizable BMA**:
for any horizon `T : ℕ` and comparator `ψ` with `0 < ν ψ` covering `K_star` on `supp(μ)`,
`𝔼_{y^T}[TV(P_{K_star^{\otimes T}}(· | y^T), P_{K_{T,bma}}(· | y^T))]
  ≤ √((log (1 / ν ψ) + T * ∑ θ, μ θ * D_KL(K_star θ ‖ K_ψ θ)) / 2)`. -/
theorem bma_iid_nonrealizable_expected_posterior_tv_le (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (K_star : Channel Θ Y ℝ) (T : ℕ)
    {ψ : Ψ} (hν : 0 < ν ψ)
    (hcov : ∀ θ y, μ θ * K_star θ y ≠ 0 → μ θ * K (θ, ψ) y ≠ 0) :
    expectedPosteriorTV μ (K_star.iid T) ((K.iid T).marginalizePsi ν)
        (bma_iid_nonrealizable_modelCovers μ ν K K_star T hν hcov) ≤
      Real.sqrt ((Real.log (1 / ν ψ) +
        (T : ℝ) * ∑ θ : Θ, μ θ * klDiv (K_star θ) (K.slicePsi ψ θ)) / 2) := by
  have hmc := bma_iid_nonrealizable_modelCovers μ ν K K_star T hν hcov
  have htv := expected_posterior_tv_le_sqrt_excess_logLoss
    μ (K_star.iid T) ((K.iid T).marginalizePsi ν) hmc
  have hll := bma_iid_nonrealizable_logLoss_le μ ν K K_star T hν hcov
  refine le_trans htv (Real.sqrt_le_sqrt ?_)
  linarith

end ExpectedPosteriorTV

end Rati.Learning
