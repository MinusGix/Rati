/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SingleCollision

/-! # Very close mismatches can be almost redundant

Split one mismatch into two distinct nearby values while
preserving the sum of squares with weights one and four.
An exact response collision at the center remains hard to
distinguish across the two panels together.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open TwoReports Real
variable {d : ℝ} {N : ℕ → ℕ} {D : ℕ → ℝ}
open Local

theorem linked_lipschitz (μ : Population) (d e : ℝ) :
    |linkedMoment d 1 μ - linkedMoment e 1 μ| ≤ |d - e| := by
  rw [linkedMoment, linkedMoment, ← integral_sub (linked_integrable d 1 μ)
    (linked_integrable e 1 μ), ← Real.norm_eq_abs]
  have hh (x : Signal) : ‖tanh (d * x.val) ^ 1 - tanh (e * x.val) ^ 1‖ ≤ |d - e| := by
    rw [Real.norm_eq_abs, pow_one, pow_one]
    refine (tanh_lipschitz _ _).trans ?_
    rw [← sub_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (signal_bound x)
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
    (μ := (μ : Measure Signal)) (.of_forall hh)

theorem linked_collision (h : (records 1 d).population μ = (records 1 d).population ν) :
    linkedMoment d 1 μ = linkedMoment d 1 ν := by
  have hh := linked_le_triangular μ ν d
  rw [h] at hh
  simp only [ProbDist.triangular, Rati.Math.Triangular.term_self, Finset.sum_const_zero,
    mul_zero] at hh
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _)))

theorem nearby_collision (h : linkedMoment d 1 μ = linkedMoment d 1 ν)
    {e : ℝ} (he : |e| ≤ 1 / 2) (hr : |e - d| ≤ r) :
    ((records 1 e).population μ).triangular ((records 1 e).population ν) ≤ (2 * r) ^ 2 := by
  refine (triangular_le_linked μ ν he).trans ?_
  rw [← sq_abs]
  have h₁ := abs_le.mp ((linked_lipschitz μ e d).trans hr)
  have h₂ := abs_le.mp ((linked_lipschitz ν e d).trans hr)
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
    ⟨by linarith only [h₁.1, h₂.2, h], by linarith only [h₁.2, h₂.1, h]⟩) _

def shiftSize (m : ℕ) (d : ℝ) := d / (20 * m)

def nearHigh (m : ℕ) (d : ℝ) := d + shiftSize m d

def nearLow (m : ℕ) (d : ℝ) := √((5 * d ^ 2 - nearHigh m d ^ 2) / 4)

variable {m : ℕ}

theorem shift_bounds (hm : 0 < m) (hd : 0 < d) :
    0 < shiftSize m d ∧ shiftSize m d ≤ d / 2 := by
  have hh : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact ⟨by unfold shiftSize; positivity, div_le_div_of_nonneg_left hd.le zero_lt_two
    (by linarith only [hh])⟩

theorem near_bounds (hm : 0 < m) (hd : 0 < d) :
    d / 2 ≤ nearLow m d ∧ nearLow m d < d ∧ d < nearHigh m d ∧ nearHigh m d ≤ 2 * d ∧
    |nearLow m d - d| ≤ shiftSize m d ∧ |nearHigh m d - d| ≤ shiftSize m d := by
  obtain ⟨h₁, h₂⟩ := shift_bounds hm hd
  have hh : d < nearHigh m d := by unfold nearHigh; linarith
  have ht : d - shiftSize m d ≤ nearLow m d := by
    apply Real.le_sqrt_of_sq_le
    unfold nearHigh
    nlinarith only [mul_le_mul_of_nonneg_right h₂ h₁.le, mul_pos hd h₁]
  have hu : nearLow m d < d := by
    apply (Real.sqrt_lt' hd).mpr
    nlinarith only [pow_lt_pow_left₀ hh hd.le (by decide : (2 : ℕ) ≠ 0)]
  exact ⟨by linarith, hu, hh, by unfold nearHigh; linarith,
    abs_le.mpr ⟨by linarith, by linarith⟩, by rw [nearHigh, add_sub_cancel_left, abs_of_pos h₁]⟩

theorem near_budget (hm : 0 < m) (hd : 0 < d) :
    nearHigh m d ^ 2 + 4 * nearLow m d ^ 2 = 5 * d ^ 2 := by
  obtain ⟨_, _, h₁, h₂, _⟩ := near_bounds hm hd
  have h : nearHigh m d ^ 2 ≤ (2 * d) ^ 2 := pow_le_pow_left₀ (hd.le.trans h₁.le) h₂ 2
  rw [nearLow, Real.sq_sqrt (by nlinarith only [h, sq_nonneg d])]
  ring

def signContrast (d : ℝ) (μ ν : Population) :=
  ((records 1 d).population μ).triangular ((records 1 d).population ν)

theorem signContrast_nonneg (d : ℝ) (μ ν : Population) : 0 ≤ signContrast d μ ν :=
  Finset.sum_nonneg (s := Finset.univ) fun a _ => Rati.Math.Triangular.term_nonneg
    (((records 1 d).population μ).nonneg a) (((records 1 d).population ν).nonneg a)

theorem near_contrast (hm : 0 < m) (hd : 0 < d) (hu : d ≤ 1 / 4)
    (h : (records 1 d).population μ = (records 1 d).population ν) :
    (m : ℝ) * signContrast (nearHigh m d) μ ν +
      4 * m * signContrast (nearLow m d) μ ν ≤ 1 := by
  obtain ⟨ha, hb, hc, hh, h₁, h₂⟩ := near_bounds hm hd
  have hh' : |nearHigh m d| ≤ 1 / 2 := by rw [abs_of_pos (hd.trans hc)]; linarith
  have hl' : |nearLow m d| ≤ 1 / 2 := by rw [abs_of_pos ((half_pos hd).trans_le ha)]; linarith
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (nearby_collision (linked_collision h) hh' h₂) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (nearby_collision (linked_collision h) hl' h₁)
      (by positivity))) ?_
  have h₃ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h₄ : (0 : ℝ) < m := by linarith
  unfold shiftSize
  field_simp
  nlinarith only [h₃, hd, hu]

end Rati.SLT.DiscountProbe.FreshPanel
