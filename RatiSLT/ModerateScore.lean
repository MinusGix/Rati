/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeReweight
import RatiSLT.ScoreRemainder

/-! # Two-sided bounds for moderate deviations of the fair score

The upper bound maximizes the likelihood ratio over all tilts.
For the lower bound tilt by (z + 3)/√t and keep a window of two
standard deviations under that alternative. The reverse likelihood
ratio gives the sharp quadratic exponent without a normal approximation.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter Set Rati.Learning
open scoped Topology

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
  {d : ι → ℝ} {Y : ι → Ω → Bool} {z u : ℝ}

theorem score_witness (d : ι → ℝ) (a : ι → Bool) :
    Real.exp (tilt d a ^ 2 / 2) ≤ likelihood d a (score d 0 a / time d) / likelihood d a 0 := by
  have ht := time_pos d
  have hu := divergence_upper d 0 (score d 0 a / time d)
  rw [sub_zero] at hu
  rw [tilt, div_pow, root_sq, likelihood_ratio, sub_zero, Real.exp_le_exp]
  have hv := hu.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_two) (sq_nonneg _)) zero_le_two)
  refine le_trans (le_of_eq ?_) (sub_le_sub le_rfl hv)
  unfold time at *
  field_simp
  ring

theorem moderate_upper [IsProbabilityMeasure P] (hx : IsProbeSample P d 0 Y) (z : ℝ) :
    P.real {ω | z < tilt d (fun i => Y i ω) ^ 2} ≤ 2 / Real.exp (z / 2) := by
  refine (measureReal_mono ?_).trans (hx.max_ratio id univ (Real.exp_pos (z / 2)))
  intro ω hω
  refine ⟨score d 0 (fun i => Y i ω) / time d, trivial, ?_⟩
  exact (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right hω zero_lt_two)).trans_le
    (score_witness _ _)

theorem score_shift (hd : ∀ i, |d i| ≤ 1) (hu : 0 ≤ u) (hb : u * (2 + u ^ 2) ≤ time d)
    (a : ι → Bool) (ha : score d (u / root d) a ^ 2 < 4 * time d) :
    u - 3 < tilt d a := by
  have hr := root_pos d
  have ht := time_pos d
  have hv : time d * (u / root d) ^ 2 = u ^ 2 := by
    rw [div_pow, root_sq, mul_div_cancel₀ _ ht.ne']
  have h₁ := (abs_le.mp (score_remainder hd a (u / root d))).2
  rw [hv, abs_of_nonneg (div_nonneg hu hr.le)] at h₁
  have h₂ : (2 + u ^ 2) * (u / root d) ≤ root d := by
    rw [← mul_div_assoc, div_le_iff₀ hr, ← sq, root_sq, mul_comm]
    exact hb
  have h₃ : -2 * root d < score d (u / root d) a := by
    nlinarith only [ha, sq_nonneg (score d (u / root d) a + 2 * root d), root_sq d, hr]
  rw [show time d * (u / root d) = u * root d by rw [← root_sq]; field_simp] at h₁
  rw [tilt, lt_div_iff₀ hr]
  linarith only [h₁, h₂, h₃]

theorem ratio_shift (hu : 0 ≤ u)
    (a : ι → Bool) (ha : score d (u / root d) a ^ 2 < 4 * time d) :
    likelihood d a (u / root d) / likelihood d a 0 ≤ Real.exp (u ^ 2 / 2 + 2 * u) := by
  have hr := root_pos d
  have ht := time_pos d
  have h₁ : score d (u / root d) a ≤ 2 * root d := by
    nlinarith only [ha, root_sq d, hr]
  have h₂ : score d (u / root d) a * (u / root d) ≤ 2 * u :=
    (mul_le_mul_of_nonneg_right h₁ (div_nonneg hu hr.le)).trans_eq (by field_simp)
  have h₃ : divergence d (u / root d) 0 ≤ u ^ 2 / 2 := by
    refine (divergence_upper _ _ _).trans ?_
    rw [zero_sub, neg_sq]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show strength d ≤ time d from le_add_of_nonneg_left zero_le_two)
      (sq_nonneg _)) zero_le_two).trans_eq ?_
    rw [div_pow, root_sq, mul_div_cancel₀ _ ht.ne']
  rw [← inv_div, likelihood_ratio, ← Real.exp_neg, Real.exp_le_exp]
  linarith only [h₂, h₃]

theorem ratio_total (hx : IsProbeSample P d 0 Y) (v : ℝ) :
    (∫ ω, likelihood d (fun i => Y i ω) v / likelihood d (fun i => Y i ω) 0 ∂P) = 1 := by
  classical
  have hh := hx.reweight v (fun _ => 1)
  simpa only [one_mul, ProbDist.expect, mul_one, (probeChannel d v).sum_eq_one] using hh

def tailCost (z : ℝ) := (z + 3) ^ 2 / 2 + 2 * (z + 3)

theorem moderate_lower [IsProbabilityMeasure P] (hx : IsProbeSample P d 0 Y)
    (hd : ∀ i, |d i| ≤ 1) (hz : 0 ≤ z)
    (hb : (z + 3) * (2 + (z + 3) ^ 2) ≤ time d) :
    (3 / 4) / Real.exp (tailCost z) ≤ P.real {ω | z ^ 2 < tilt d (fun i => Y i ω) ^ 2} := by
  classical
  let u := z + 3
  let v := u / root d
  let F (a : ι → Bool) := likelihood d a v / likelihood d a 0
  let X (ω : Ω) := fun i => Y i ω
  let G := (fun ω i => Y i ω) ⁻¹' {a | score d v a ^ 2 < 4 * time d}
  have hm : MeasurableSet G := hx.joint_law.measurable
    ((Set.toFinite {a | score d v a ^ 2 < 4 * time d}).measurableSet)
  have hu : 0 ≤ u := by unfold u; positivity
  have hi : Integrable (fun ω => F (X ω)) P :=
    hx.joint_law.integrable_comp_of_integrable (g := F) Integrable.of_finite
  have h₁ : (∫ ω in Gᶜ, F (X ω) ∂P) ≤ (4 : ℝ)⁻¹ :=
    hx.ratio_tail v (by norm_num) hm.compl fun _ hn => le_of_not_gt hn
  have h₂ : (∫ ω in G, F (X ω) ∂P) ≤ P.real G * Real.exp (tailCost z) := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on hi.integrableOn (integrable_const _).integrableOn hm
      fun _ hn => ratio_shift hu _ hn
  have h₃ : (∫ ω in G, F (X ω) ∂P) + (∫ ω in Gᶜ, F (X ω) ∂P) = 1 :=
    (integral_add_compl hm hi).trans (ratio_total hx v)
  have hh : (3 / 4) / Real.exp (tailCost z) ≤ P.real G := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith only [h₁, h₂, h₃]
  refine hh.trans (measureReal_mono fun ω hω => ?_)
  have hv : z < tilt d (X ω) := by
    simpa only [u, add_sub_cancel_right] using score_shift hd hu hb (X ω) hω
  exact pow_lt_pow_left₀ hv hz (by decide : (2 : ℕ) ≠ 0)

end Rati.SLT.DiscountProbe.Local
