/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.QuadraticPosterior
import RatiSLT.Intervention

/-!
# Information at zero reward

Minimizing the regularized discrepancy at fixed reward only allows the
amplitude to move inside the prior. This adds a boundary correction to
the unconstrained regression scale. Integration also contributes a log
factor. Together these imply consistency at zero under a strictly weaker
condition than recovery at every reward.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Intervention

open ShiftedQuadratic Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] (D : Intervention ι)

/-- The smallest information attainable with an admissible bias. -/
def zeroScale := minimum D.rewardScale D.biasScale D.slope

def totalStrength := strength D.adjustment + strength D.loading

def zeroRate := rate D.rewardScale D.biasScale D.slope

theorem zeroScale_ge : D.rewardScale ≤ D.zeroScale :=
  minimum_ge D.biasScale_pos.le _ _

theorem zeroScale_pos : 0 < D.zeroScale := D.rewardScale_pos.trans_le D.zeroScale_ge

theorem zeroRate_pos : 0 < D.zeroRate := rate_pos D.rewardScale_pos D.biasScale_pos.le _

theorem zeroRate_eq : D.zeroRate =
    (D.zeroScale * Real.log (2 + D.biasScale / D.zeroScale))⁻¹ := rfl

theorem at_amplitude (y : ℝ) :
    2 + strength (D.mismatch y) + 2 * y ^ 2 = quad D.rewardScale D.biasScale D.slope y := by
  have h := D.variational (-y)
  rw [show (fun i => D.adjustment i - -y * D.loading i) = D.mismatch y by
    ext; rw [mismatch]; ring, neg_sq] at h
  unfold quad
  linarith only [h]

theorem zeroScale_min :
    IsLeast ((fun y => 2 + strength (D.mismatch y) + 2 * y ^ 2) '' Set.Icc (-1 : ℝ) 1)
      D.zeroScale := by
  refine ⟨⟨center D.slope, abs_le.mp (center_mem _), ?_⟩, ?_⟩
  · dsimp only
    rw [D.at_amplitude, quad_center]
    rfl
  rintro _ ⟨y, hy, rfl⟩
  dsimp only
  rw [D.at_amplitude, quad, zeroScale, minimum, ← sq_abs (y + _),
    abs_shift _ (abs_le.mpr hy)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _)
    (le_add_of_nonneg_right (abs_nonneg _)) 2) D.biasScale_pos.le) _

theorem total_eq :
    4 + D.totalStrength = D.rewardScale + D.biasScale * D.slope ^ 2 + D.biasScale := by
  have h := D.at_amplitude 0
  rw [show D.mismatch 0 = D.adjustment by ext; simp [mismatch], quad] at h
  unfold totalStrength
  linarith only [h, show D.biasScale = 2 + strength D.loading from rfl]

theorem total_comparison :
    D.zeroScale + D.biasScale ≤ 4 + D.totalStrength ∧
    4 + D.totalStrength ≤ 3 * (D.zeroScale + D.biasScale) := by
  rw [D.total_eq]
  have hs : excess D.slope ≤ |D.slope| :=
    max_le (sub_le_self _ zero_le_one) (abs_nonneg _)
  have hs' : |D.slope| ≤ excess D.slope + 1 :=
    sub_le_iff_le_add.mp (le_max_left _ _)
  have hn : 0 ≤ excess D.slope := le_max_right _ _
  have hl : excess D.slope ^ 2 ≤ D.slope ^ 2 :=
    (pow_le_pow_left₀ hn hs 2).trans_eq (sq_abs _)
  have hu : D.slope ^ 2 ≤ 2 * excess D.slope ^ 2 + 2 := by
    rw [← sq_abs]
    nlinarith only [pow_le_pow_left₀ (abs_nonneg _) hs' 2, sq_nonneg (excess D.slope - 1)]
  have hb := D.biasScale_pos
  unfold zeroScale minimum
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hb.le]
  · linarith only [mul_le_mul_of_nonneg_left hu hb.le,
      mul_nonneg hb.le (sq_nonneg (excess D.slope)), D.rewardScale_pos]

/-- Coarse envelope interpolating between the pure product and direct
experiments. -/
theorem zeroRate_envelope :
    Real.log (4 + D.totalStrength) / 7 ≤ D.zeroRate⁻¹ ∧
    D.zeroRate⁻¹ ≤ 4 + D.totalStrength := by
  let d := D.zeroScale
  let A := D.biasScale
  have hd : 0 < d := D.zeroScale_pos
  have ha : 0 < A := D.biasScale_pos
  have hd' : 2 ≤ d := D.rewardScale_ge.trans D.zeroScale_ge
  have hh : 2 ≤ 2 + A / d := le_add_of_nonneg_right (by positivity)
  have hq : 0 < 2 + A / d := by positivity
  have hlog : 1 / 2 ≤ Real.log (2 + A / d) :=
    (show 1 / 2 ≤ Real.log 2 by linarith only [Real.log_two_gt_d9]).trans
      (Real.log_le_log (by norm_num) hh)
  have he : d * (2 + A / d) = 2 * d + A := by field_simp
  obtain ⟨h₁, h₂⟩ := D.total_comparison
  change d + A ≤ _ at h₁
  change _ ≤ 3 * (d + A) at h₂
  rw [zeroRate_eq, inv_inv]
  change _ ≤ d * Real.log (2 + A / d) ∧ d * Real.log (2 + A / d) ≤ _
  constructor
  · have hl := Real.log_le_log (by linarith : 0 < 4 + D.totalStrength)
      (show 4 + D.totalStrength ≤ (3 * d) * (2 + A / d) by linarith only [he, h₂, hd])
    rw [Real.log_mul (by positivity) hq.ne'] at hl
    linarith only [hl, Real.log_le_sub_one_of_pos (by positivity : 0 < 3 * d),
      mul_le_mul_of_nonneg_left hlog hd.le,
      mul_le_mul_of_nonneg_right hd' (by linarith : 0 ≤ Real.log (2 + A / d)), hlog]
  · linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hq) hd.le,
      h₁, he]

theorem zeroRate_tendsto_iff {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (Q : ∀ n, Intervention (I n)) :
    Tendsto (fun n => (Q n).zeroRate) atTop (𝓝 0) ↔
    Tendsto (fun n => (Q n).totalStrength) atTop atTop := by
  constructor
  · intro h
    have h' := tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h
        (Eventually.of_forall fun n => (Q n).zeroRate_pos))
    have ht := tendsto_atTop_mono (fun n => (Q n).zeroRate_envelope.2) h'
    simpa using tendsto_atTop_add_const_left _ (-4) ht
  · intro h
    have hl := (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 4 h)).atTop_div_const
      (by norm_num : (0 : ℝ) < 7)
    have ht := tendsto_atTop_mono (fun n => (Q n).zeroRate_envelope.1) hl
    simpa only [Pi.inv_def, inv_inv] using ht.inv_tendsto_atTop

end Rati.SLT.DiscountProbe.Intervention
