/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InterventionPosterior
import RatiSLTExamples.Schedules

/-!
# Reversing a small known adjustment within each pair

Both actions in pair i have the same unknown mismatch contribution aᵢ y/2.
One design repeats the known adjustment bᵢ/2, the other reverses it.
When a = b, the designs have identical column magnitudes and very different
abilities to identify reward.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Intervention

open BinaryRegression Rati.Learning Rati.Irrationality Filter MeasureTheory
open scoped Topology

variable {ι : Type*}

/-- The postulated choice law is the actual policy of the shaped MDP. -/
theorem policy (D : Intervention ι) (x : ℝ) {y : ℝ} (hy : |y| ≤ 1) (i : ι) (s : Bool) :
    (planner (D.mismatch y i)).fixedPointPolicy (planner_lipschitz (D.mismatch_bound hy i))
      (valid_discount (D.mismatch_bound hy i)).2 (world.pbrs (potential x)) s =
      choice (D.logits x y i) := by
  rw [fixedPointPolicy_eq_choice x (D.mismatch_bound hy i), logits, mul_comm]

variable {a b d : ι → ℝ}

/-- Reverse only the sign of the known adjustment in the second arm.
The factors of two ensure valid discounts for all |y| ≤ 1. -/
def paired (rev : Bool) (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) :
    Intervention (ι × Bool) where
  loading j := a j.1 / 2
  adjustment j := (if rev then sign j.2 else 1) * b j.1 / 2
  valid := by
    rintro ⟨i, s⟩
    cases rev <;> cases s <;> simp [sign, abs_div] <;> linarith [ha i, hb i]

theorem paired_magnitudes (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) (j : ι × Bool) :
    (paired true ha hb).loading j = (paired false ha hb).loading j ∧
    |(paired true ha hb).adjustment j| = |(paired false ha hb).adjustment j| := by
  obtain ⟨i, s⟩ := j
  cases s <;> simp [paired, sign, abs_div]

theorem paired_mismatch (rev : Bool) (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1)
    {y : ℝ} (hy : |y| ≤ 1) (j : ι × Bool) :
    |(paired rev ha hb).mismatch y j| ≤ (|a j.1| + |b j.1|) / 2 := by
  have h := mul_le_of_le_one_right (abs_nonneg (a j.1 / 2)) hy
  rw [mismatch]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  obtain ⟨i, s⟩ := j
  cases rev <;> cases s <;> simp [paired, sign, abs_div] at h ⊢ <;> linarith

variable [Fintype ι]

theorem paired_strengths (rev : Bool) (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) :
    strength (paired rev ha hb).loading = strength a / 2 ∧
    strength (paired rev ha hb).adjustment = strength b / 2 := by
  constructor <;> rw [strength, Fintype.sum_prod_type, strength, Finset.sum_div] <;>
    refine Finset.sum_congr rfl fun i _ => ?_ <;>
    cases rev <;> simp [paired, sign] <;> ring

theorem paired_total (rev : Bool) (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) :
    (paired rev ha hb).totalStrength = (strength a + strength b) / 2 := by
  rw [totalStrength, (paired_strengths rev ha hb).1, (paired_strengths rev ha hb).2]
  ring

theorem reversed_cross (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) :
    (paired true ha hb).cross = 0 := by
  rw [cross, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [paired, sign]
  ring

theorem reversed_scale (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) :
    (paired true ha hb).rewardScale = 2 + strength b / 2 := by
  rw [rewardScale_eq, reversed_cross, (paired_strengths true ha hb).2]
  ring

theorem reversed_zeroRate (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) :
    (paired true ha hb).zeroRate =
      ((2 + strength b / 2) * Real.log (2 + (2 + strength a / 2) / (2 + strength b / 2)))⁻¹ := by
  have h : (paired true ha hb).slope = 0 := by rw [slope, reversed_cross, zero_div]
  rw [zeroRate_eq, zeroScale, ShiftedQuadratic.minimum, h, reversed_scale, biasScale,
    (paired_strengths true ha hb).1]
  norm_num [ShiftedQuadratic.excess]

/-- Equal adjustments and loadings attain a bounded reward scale under
repetition, regardless of how much raw information is accumulated. -/
theorem repeated_scale (hd : ∀ i, |d i| ≤ 1) : (paired false hd hd).rewardScale ≤ 4 := by
  have h := (paired false hd hd).variational 1
  have he : (fun i => (paired false hd hd).adjustment i - 1 * (paired false hd hd).loading i) = 0 :=
    by ext; simp [paired]
  rw [he, show strength (0 : ι × Bool → ℝ) = 0 by simp [strength]] at h
  linarith only [h, mul_nonneg (paired false hd hd).biasScale_pos.le
    (sq_nonneg (1 - (paired false hd hd).slope))]

theorem repeated_zeroRate (hd : ∀ i, |d i| ≤ 1) :
    ((1 / 7) * Real.log (4 + strength d)) ≤ (paired false hd hd).zeroRate⁻¹ ∧
    (paired false hd hd).zeroRate⁻¹ ≤ 4 * Real.log (4 + strength d) := by
  let P := paired false hd hd
  have hm : P.mismatch (-1) = 0 := by ext; simp [P, paired, mismatch]
  have h := P.zeroScale_min.2 (Set.mem_image_of_mem _
    (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1))
  rw [hm, show strength (0 : ι × Bool → ℝ) = 0 by simp [strength]] at h
  have hT : P.totalStrength = strength d := (paired_total false hd hd).trans (by ring)
  have hz := P.rewardScale_ge.trans P.zeroScale_ge
  have hb : P.biasScale = 2 + strength d / 2 :=
    congrArg (2 + ·) (paired_strengths false hd hd).1
  have hl := P.zeroRate_envelope.1
  rw [hT, div_eq_mul_one_div, mul_comm] at hl
  refine ⟨hl, ?_⟩
  change P.zeroRate⁻¹ ≤ _
  rw [zeroRate_eq, inv_inv]
  have hd' := strength_nonneg d
  have hA := P.biasScale_pos
  have hp := P.zeroScale_pos
  have hlog : 0 < Real.log (2 + P.biasScale / P.zeroScale) :=
    Real.log_pos (by linarith only [div_pos hA hp])
  refine mul_le_mul (by linarith only [h]) (Real.log_le_log (by positivity) ?_)
    hlog.le (by norm_num)
  rw [show 4 + strength d = 2 + (2 + strength d) by ring, add_le_add_iff_left]
  rw [div_le_iff₀ hp]
  nlinarith only [hb, hz, hd', mul_le_mul_of_nonneg_left hz hd']

variable [DecidableEq ι]

/-- At y = -1 every adjustment cancels. No rule can do better in the
worst case than reporting zero. -/
theorem repeated_minimax (hd : ∀ i, |d i| ≤ 1) :
    let D := paired false hd hd
    (∀ est, 1 ≤ max (D.risk est (-1) (-1)) (D.risk est 1 (-1))) ∧
    (∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → D.risk (fun _ => 0) x y ≤ 1) := by
  let D := paired false hd hd
  have hz (x : ℝ) : D.logits x (-1) = 0 := by ext; simp [D, paired, logits, mismatch]
  constructor
  · intro est
    have he := two_point_square_loss (law 0) (law 0) (-1) 1 est
    norm_num only [tvDist_self, sub_zero, mul_one] at he
    change 1 ≤ max (D.risk est _ _) (D.risk est _ _)
    rw [risk, risk, hz, hz]
    exact le_trans (by norm_num) he
  · intro x y hx _
    rw [risk, ProbDist.expect_const]
    simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2

theorem repeated_posterior_floor (hd : ∀ i, |d i| ≤ 1) :
    1 / 8192 ≤ (paired false hd hd).posteriorError := by
  refine le_trans ?_ (paired false hd hd).posteriorError_bounds.1
  apply one_div_le_one_div_of_le (by have := (paired false hd hd).rewardScale_pos; positivity)
  linarith only [repeated_scale hd]

end Rati.SLT.DiscountProbe.Intervention
