/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ReportTV
import Rati.Learning.OrderedReports

/-! # Gains from a decreasing retention probability

Under a monotone likelihood ratio, every decreasing rule has
nonnegative gain. The gain can be bounded below by two threshold
gains times the drop in retention between those thresholds.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g Z U V : Ω → ℝ}
  {a b r s c : ℝ}

theorem SamplingWeight.signed_gain (hf : SamplingWeight P f) (hg : SamplingWeight P g)
    (hu : Retention U) (t : ℝ) :
    let d := reportDifference P f g
    Integrable (fun x => (U x - t) * d x) P ∧
      (∫ x, (U x - t) * d x ∂P) = weightedMean P U f - weightedMean P U g := by
  intro d
  obtain ⟨hd, hz⟩ := hf.difference hg
  have h₁ := (hf.mul hu).div_const (∫ x, f x ∂P)
  have h₂ := (hg.mul hu).div_const (∫ x, g x ∂P)
  have hi : Integrable (fun x => U x * d x) P := by
    simp only [d, reportDifference, mul_sub, ← mul_div_assoc]
    exact h₁.sub h₂
  simp only [sub_mul]
  refine ⟨hi.sub (hd.const_mul t), ?_⟩
  rw [integral_sub hi (hd.const_mul t), integral_const_mul, hz, mul_zero, sub_zero]
  simp only [d, reportDifference, mul_sub, ← mul_div_assoc]
  rw [integral_sub h₁ h₂, integral_div, integral_div]
  rfl

namespace OrderedReports

variable (h : OrderedReports P f g Z)
include h

theorem sign_order {x y : Ω} (hx : 0 < reportDifference P f g x)
    (hy : reportDifference P f g y < 0) : Z x < Z y := by
  have hx' := (div_lt_div_iff₀ h.second.pos h.first.pos).mp (sub_pos.mp hx)
  have hy' := (div_lt_div_iff₀ h.first.pos h.second.pos).mp (sub_neg.mp hy)
  have hp := pos_of_mul_pos_left
    ((mul_nonneg (h.second.nonneg x) h.first.pos.le).trans_lt hx') h.second.pos.le
  by_contra! hl
  have hh := mul_le_mul_of_nonneg_right (h.ordered y x hl) h.first.pos.le
  linarith only [hh, mul_le_mul_of_nonneg_right hx'.le (h.first.nonneg y),
    mul_lt_mul_of_pos_right hy' hp]

theorem separating_level (hu : Retention U) (ho : ∀ x y, Z x ≤ Z y → U y ≤ U x) :
    ∃ t : ℝ, (∀ x, 0 < reportDifference P f g x → t ≤ U x) ∧
      (∀ x, reportDifference P f g x < 0 → U x ≤ t) := by
  let T := insert (0 : ℝ) (U '' {x | reportDifference P f g x < 0})
  have ht : T.Nonempty := ⟨0, mem_insert _ _⟩
  have hb : BddAbove T := by
    refine ⟨1, ?_⟩
    rintro _ (rfl | ⟨x, _, rfl⟩)
    · exact zero_le_one
    exact (hu.unit x).2
  refine ⟨sSup T, fun x hx => csSup_le ht ?_, fun x hx => le_csSup hb ?_⟩
  · rintro _ (rfl | ⟨y, hy, rfl⟩)
    · exact (hu.unit x).1
    exact ho x y (h.sign_order hx hy).le
  exact mem_insert_of_mem _ ⟨x, hx, rfl⟩

theorem decreasing (hu : Retention U) (ho : ∀ x y, Z x ≤ Z y → U y ≤ U x) :
    weightedMean P U g ≤ weightedMean P U f := by
  obtain ⟨t, hl, hr⟩ := h.separating_level hu ho
  rw [← sub_nonneg, ← (h.first.signed_gain h.second hu t).2]
  apply integral_nonneg
  intro x
  rcases lt_trichotomy 0 (reportDifference P f g x) with hx | hx | hx
  · exact mul_nonneg (sub_nonneg.mpr (hl x hx)) hx.le
  · simp [← hx]
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hr x hx)) hx.le

theorem cutoff (a : ℝ) :
    weightedMean P (belowScore Z a) g ≤ weightedMean P (belowScore Z a) f := by
  apply h.decreasing (Retention.below h.measurable _)
  intro x y hxy
  by_cases hy : Z y ≤ a
  · simp [belowScore, hy, hxy.trans hy]
  simp only [belowScore, indicator_of_notMem (show y ∉ {w | Z w ≤ a} from hy)]
  exact ((Retention.below h.measurable a).unit x).1

omit h [MeasurableSpace Ω] in
private theorem two_cuts (hrs : r ≤ s) (hl : ∀ x, Z x ≤ r → a ≤ U x)
    (hr : ∀ x, s < Z x → U x ≤ b) {x : Ω} {t d : ℝ}
    (hp : 0 < d → t ≤ U x) (hn : d < 0 → U x ≤ t) :
    max 0 (a - t) * ((belowScore Z r x - 0) * d) +
      max 0 (t - b) * ((belowScore Z s x - 1) * d) ≤ (U x - t) * d := by
  rw [← mul_assoc, ← mul_assoc _ (belowScore Z s x - 1), ← add_mul]
  rcases lt_trichotomy 0 d with hd | hd | hd
  · refine mul_le_mul_of_nonneg_right ?_ hd.le
    by_cases hx : Z x ≤ r
    · simpa only [belowScore, indicator_of_mem (show x ∈ {y | Z y ≤ r} from hx),
        indicator_of_mem (show x ∈ {y | Z y ≤ s} from hx.trans hrs), sub_zero, sub_self,
        mul_one, mul_zero, add_zero] using
        max_le (sub_nonneg.mpr (hp hd)) (sub_le_sub (hl x hx) (le_refl t))
    rw [belowScore, indicator_of_notMem (show x ∉ {y | Z y ≤ r} from hx), sub_zero,
      mul_zero, zero_add]
    exact (mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _)
      (sub_nonpos.mpr (by unfold belowScore indicator; split_ifs <;> norm_num))).trans
        (sub_nonneg.mpr (hp hd))
  · simp [← hd]
  refine mul_le_mul_of_nonpos_right ?_ hd.le
  by_cases hx : Z x ≤ s
  · rw [show belowScore Z s x = 1 by simp [belowScore, hx], sub_self, mul_zero, add_zero, sub_zero]
    exact (sub_nonpos.mpr (hn hd)).trans
      (mul_nonneg (le_max_left _ _) (by unfold belowScore indicator; split_ifs <;> norm_num))
  rw [show belowScore Z s x = 0 by simp [belowScore, hx],
    show belowScore Z r x = 0 by simp [belowScore, not_le.mpr (hrs.trans_lt (not_le.mp hx))],
    sub_zero, mul_zero, zero_add, zero_sub, mul_neg_one]
  rw [le_neg, neg_sub]
  exact max_le (sub_nonneg.mpr (hn hd)) (sub_le_sub le_rfl (hr x (not_le.mp hx)))

/-- A drop of at least a - b across an interval earns at least that fraction
of a common lower bound for the gain of either endpoint cutoff. -/
theorem drop_gain (hu : Retention U) (ho : ∀ x y, Z x ≤ Z y → U y ≤ U x)
    (hrs : r ≤ s) (hl : ∀ x, Z x ≤ r → a ≤ U x) (hr : ∀ x, s < Z x → U x ≤ b)
    (hc : 0 ≤ c)
    (h₁ : c ≤ weightedMean P (belowScore Z r) f - weightedMean P (belowScore Z r) g)
    (h₂ : c ≤ weightedMean P (belowScore Z s) f - weightedMean P (belowScore Z s) g) :
    (a - b) * c ≤ weightedMean P U f - weightedMean P U g := by
  obtain ⟨t, hp, hn⟩ := h.separating_level hu ho
  let x := max 0 (a - t)
  let y := max 0 (t - b)
  have ha : 0 ≤ x := le_max_left _ _
  have hb : 0 ≤ y := le_max_left _ _
  have he : a - b ≤ x + y := by
    rw [← sub_add_sub_cancel a t b]
    exact add_le_add (le_max_right _ _) (le_max_right _ _)
  obtain ⟨hi, hi'⟩ := h.first.signed_gain h.second (Retention.below h.measurable r) 0
  obtain ⟨hj, hj'⟩ := h.first.signed_gain h.second (Retention.below h.measurable s) 1
  obtain ⟨hk, hk'⟩ := h.first.signed_gain h.second hu t
  refine (mul_le_mul_of_nonneg_right he hc).trans ?_
  rw [add_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ ha)
    (mul_le_mul_of_nonneg_left h₂ hb)).trans ?_
  rw [← hi', ← hj', ← hk', ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul x) (hj.const_mul y)]
  exact integral_mono ((hi.const_mul x).add (hj.const_mul y)) hk fun ω =>
    two_cuts hrs hl hr (hp ω) (hn ω)

end OrderedReports
end Rati.Learning
