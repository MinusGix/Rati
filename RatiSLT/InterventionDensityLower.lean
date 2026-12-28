/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InterventionDrift

/-!
# A lower bound on the mean posterior density

Inside a fixed sublevel of the mean quadratic, a typical record under
the candidate has bounded loading score and a residual score of order
at most the square root of the log of the width. Split the prior at
unit residual score times reward. The second part is paid for by a
reward moment, saving exactly the required width.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Intervention

open Rati.Learning BinaryRegression ShiftedQuadratic MeasureTheory Set

variable {ι : Type*} [Fintype ι] (D : Intervention ι)

theorem noise_at (v : ι → ℝ) (a : ι → Bool) :
    D.diagonal.noise v a = projection v D.residual a ^ 2 / D.rewardScale +
      projection v D.loading a ^ 2 / D.biasScale := by
  simp [DiagonalBound.noise, diagonal, columns, Fin.sum_univ_two]

private theorem shifted_sq (u v : ℝ) {t : ℝ} (ht : 0 < t) :
    (u + v) ^ 2 / t ≤ 2 * (u ^ 2 / t + v ^ 2 / t) := by
  rw [← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (u - v)]) ht.le

theorem local_scores {w : ℝ × ℝ} (hw : w ∈ square)
    (hq : D.meanEnergy w ≤ curvature / 4)
    {a : ι → Bool} (hn : D.diagonal.noise (D.logits w.1 w.2) a ≤ 4) :
    D.directScore a ^ 2 / D.rewardScale ≤ 8 + curvature * D.inflation / 2 ∧
    D.biasScore a ^ 2 / D.biasScale ≤ 284 := by
  have hA := D.biasScale_pos
  have hT := D.rewardScale_pos
  have hk := (D.energy_compare w).trans (mul_le_mul_of_nonneg_left hq D.inflation_pos.le)
  let v := D.logits w.1 w.2
  rw [noise_at] at hn
  have hr : drift v D.residual ^ 2 / D.rewardScale ≤ D.energyAt w := by
    rw [div_le_iff₀ hT, mul_comm]
    exact D.directDrift_sq w
  have he : D.energyAt w ≤ 1 * D.inflation := by
    rw [one_mul]
    exact hk.trans (mul_le_of_le_one_right D.inflation_pos.le
      (by linarith only [curvature_le_half]))
  have hb := D.biasDrift_upper hw le_rfl he
  have hb' : D.biasEnergy w ≤ 1 := by
    rw [D.mean_split] at hq
    linarith only [hq, curvature_le_half, mul_nonneg (show 0 ≤ D.meanBase by
      linarith only [D.meanBase_ge]) (sq_nonneg w.1)]
  rw [directScore, biasScore, projection_shift v, projection_shift v D.loading]
  change projection v D.residual a ^ 2 / D.rewardScale +
    projection v D.loading a ^ 2 / D.biasScale ≤ 4 at hn
  constructor
  · refine (shifted_sq _ _ hT).trans ?_
    linarith only [hr, hk, hn, div_nonneg (sq_nonneg (projection v D.loading a)) hA.le]
  · refine (shifted_sq _ _ hA).trans ?_
    change drift v D.loading ^ 2 / D.biasScale ≤ _ at hb
    linarith only [hb, hb', hn, div_nonneg (sq_nonneg (projection v D.residual a)) hT.le]

private theorem quadratic_product (s x : ℝ) {t : ℝ} (ht : 0 < t) :
    s * x ≤ curvature / 2 * (t * x ^ 2) + s ^ 2 / t / (2 * curvature) := by
  rw [← mul_assoc]
  exact (score_product_bounds curvature_pos ht (div_mul_cancel₀ _ ht.ne').symm.le).2

private theorem direct_term (x R : ℝ)
    (hr : R ^ 2 / D.rewardScale ≤ 8 + curvature * D.inflation / 2) :
    Real.exp (R * x - curvature / 2 * (D.rewardScale * x ^ 2)) ≤
      Real.exp 1 + Real.exp (8 / curvature) * 8 * D.rewardScale * D.width * x ^ 2 := by
  have hT := D.rewardScale_pos
  have hk := curvature_pos
  have hw := D.width_pos
  by_cases hx : R * x ≤ 1
  · refine le_add_of_le_of_nonneg (Real.exp_le_exp.mpr ?_) (by positivity)
    exact sub_le_self _ (by positivity) |>.trans hx
  refine le_add_of_nonneg_of_le (Real.exp_pos _).le ?_
  let z := R ^ 2 / D.rewardScale / (2 * curvature)
  have hz : R ^ 2 / D.rewardScale ≤ Real.exp z := by
    refine le_trans ?_ (Real.add_one_le_exp z)
    have he : R ^ 2 / D.rewardScale ≤ z := by
      exact le_div_self (by positivity) (by positivity) (by linarith only [curvature_le_half])
    linarith only [he]
  have h₂ : z + z ≤ 8 / curvature + D.inflation := by
    unfold z
    rw [show R ^ 2 / D.rewardScale / (2 * curvature) +
      R ^ 2 / D.rewardScale / (2 * curvature) = R ^ 2 / D.rewardScale / curvature by ring,
      div_le_iff₀ hk, add_mul, div_mul_cancel₀ _ hk.ne']
    linarith only [hr, mul_pos hk D.inflation_pos]
  have hy : R ^ 2 ≤ Real.exp z * D.rewardScale := (div_le_iff₀ hT).mp hz
  calc
    _ ≤ Real.exp z := Real.exp_le_exp.mpr (sub_le_iff_le_add'.mpr
      (quadratic_product _ _ hT))
    _ ≤ Real.exp z * (R * x) ^ 2 := le_mul_of_one_le_right (Real.exp_pos _).le
      (one_le_pow₀ (le_of_not_ge hx))
    _ ≤ Real.exp z * (Real.exp z * D.rewardScale * x ^ 2) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy (sq_nonneg _))
        (Real.exp_pos _).le
    _ = Real.exp (z + z) * (D.rewardScale * x ^ 2) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (8 / curvature + D.inflation) * (D.rewardScale * x ^ 2) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h₂) (by positivity)
    _ = _ := by rw [Real.exp_add, D.exp_inflation]; ring

private def loadingFactor := Real.exp (4 * curvature + 284 / (2 * curvature))

private def directFactor := Real.exp (8 / curvature) * 8

variable [DecidableEq ι]

private theorem relative_majorant {a : ι → Bool}
    (hr : D.directScore a ^ 2 / D.rewardScale ≤ 8 + curvature * D.inflation / 2)
    (hb : D.biasScore a ^ 2 / D.biasScale ≤ 284) (w : ℝ × ℝ) (hw : w ∈ square) :
    D.relative a w ≤ loadingFactor * (Real.exp 1 * D.kernel (curvature / 2) w +
      (directFactor * D.rewardScale * D.width) * (w.1 ^ 2 * D.kernel (curvature / 2) w)) := by
  have hk := curvature_pos
  let R := D.directScore a
  let S := D.biasScore a
  let v := D.biasCoordinate w
  let u := R * w.1 - curvature / 2 * (D.rewardScale * w.1 ^ 2)
  have h : D.relative a w ≤ loadingFactor * (Real.exp u * D.kernel (curvature / 2) w) := by
    refine (D.relative_bounds a hw).2.trans ?_
    rw [loadingFactor, kernel, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have he := quadratic_product S v D.biasScale_pos
    have hh := div_le_div_of_nonneg_right hb (show 0 ≤ 2 * curvature by positivity)
    rw [D.energy_split, biasEnergy]
    unfold u R S v biasCoordinate at *
    linarith only [he, hh]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  refine (mul_le_mul_of_nonneg_right (D.direct_term w.1 R hr)
    (Real.exp_pos _).le).trans_eq ?_
  rw [add_mul, mul_assoc (_ * _ * D.width)]
  rfl

omit [DecidableEq ι] in
theorem width_second :
    D.rewardScale * D.width * second D.zeroScale D.biasScale ≤ D.volumeScale := by
  have hd := D.zeroScale_pos
  have hw := D.width_pos
  have ha := D.biasScale_pos
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right D.zeroScale_ge hw.le)
    (second_pos hd ha.le).le).trans_eq ?_
  change D.zeroScale * D.width * (D.zeroScale * _)⁻¹ = D.width / _
  field_simp

theorem normalizer_upper :
    ∃ C > (0 : ℝ), ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
      (D : Intervention ι) (a : ι → Bool),
      D.directScore a ^ 2 / D.rewardScale ≤ 8 + curvature * D.inflation / 2 →
      D.biasScore a ^ 2 / D.biasScale ≤ 284 → D.normalizer a ≤ C * D.volumeScale := by
  have hk := curvature_pos
  obtain ⟨_, _, u, hu, he⟩ := kernel_bounds (c := curvature / 2) (by positivity)
  have hl : 0 < loadingFactor := Real.exp_pos _
  have hd : 0 < directFactor := by unfold directFactor; positivity
  refine ⟨loadingFactor * (Real.exp 1 + directFactor) * u, by positivity, fun D a hr hb => ?_⟩
  have hK := D.continuous_kernel (curvature / 2)
  have h₁ := (hK.continuousOn.integrableOn_compact
    (μ := volume) compact_square).const_mul (Real.exp 1)
  have h₂ := (((continuous_fst.pow 2).mul hK).continuousOn.integrableOn_compact
    (μ := volume) compact_square).const_mul (directFactor * D.rewardScale * D.width)
  have hi := setIntegral_mono_on
    ((D.continuous_relative a).continuousOn.integrableOn_compact compact_square)
    ((h₁.add h₂).const_mul loadingFactor) compact_square.measurableSet (D.relative_majorant hr hb)
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add h₁ h₂, integral_const_mul, integral_const_mul] at hi
  simp only [Pi.mul_apply, Pi.pow_apply] at hi
  have ht := D.rewardScale_pos
  have hw := D.width_pos
  have h := (mul_le_mul_of_nonneg_left (he D).2.2
    (show 0 ≤ directFactor * D.rewardScale * D.width by positivity)).trans
    (show _ ≤ directFactor * (u * D.volumeScale) from by
      have hm := mul_le_mul_of_nonneg_left D.width_second (mul_pos hd hu).le
      linarith only [hm])
  exact hi.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (he D).2.1 (Real.exp_pos 1).le) h) hl.le).trans_eq (by ring))

/-- In the enlarged quadratic region, the average posterior is at
least a constant times reciprocal volume. -/
theorem density_lower :
    ∃ c > (0 : ℝ), ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
      (D : Intervention ι) (w : ℝ × ℝ), w ∈ square → D.meanEnergy w ≤ curvature / 4 →
      c / D.volumeScale ≤ D.density w := by
  obtain ⟨C, hC, he⟩ := normalizer_upper
  refine ⟨1 / (2 * C), by positivity, fun D w hw hq => ?_⟩
  let v := D.logits w.1 w.2
  have hv := D.volumeScale_pos
  have h (a : _ → Bool) : 1 ≤ C * D.volumeScale * (D.normalizer a)⁻¹ +
      D.diagonal.noise v a * (1 / 4) := by
    have hz := D.normalizer_pos a
    by_cases hn : D.diagonal.noise v a ≤ 4
    · obtain ⟨hr, hb⟩ := D.local_scores hw hq hn
      refine le_add_of_le_of_nonneg ?_ (mul_nonneg (Finset.sum_nonneg fun j _ =>
        div_nonneg (sq_nonneg _) (D.diagonal.pos j).le) (by norm_num))
      rw [← div_eq_mul_inv, one_le_div hz]
      exact he D a hr hb
    · exact le_add_of_nonneg_of_le (by positivity) (by linarith)
  have hi := (law v).expect_mono h
  rw [ProbDist.expect_const, ProbDist.expect_add, ProbDist.expect_const_mul,
    ProbDist.expect_mul_const] at hi
  have hn : (law v).expect (D.diagonal.noise v) ≤ 2 := by
    simpa using D.diagonal.noise_mean_le v
  change _ ≤ C * D.volumeScale * D.density w + _ at hi
  rw [div_le_iff₀ hv, div_le_iff₀ (by positivity)]
  linarith only [hi, hn]

end Rati.SLT.DiscountProbe.Intervention
