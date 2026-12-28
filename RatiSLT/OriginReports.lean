/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FourthGrowth
import RatiSLT.LogShiftModulus
import RatiSLT.ReportPath
import RatiSLT.LatentPrice

/-! # Decision coordinates at the zero cutoff

The natural direct scale is B(BD − 1). In the latent report
multiply the reciprocal cost by 1 − 1/B before centering it.
The exact product identity then leaves only a small multiple of
the direct report. Both recover the squared raw score near zero.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {M z u v t r : ℝ}
  {g : ℝ → ℝ} {D : Design} {a : ι → Bool}

open ProductModel Observable
open Real
variable {p s x y m e b k l : ℝ}

def originDirect (b x : ℝ) := b * (b * x - 1)

def originLatent (b y : ℝ) := b * (log b - logShift 0 - (1 - 1 / b) / y)

def originGap (b z : ℝ) := b * (logShift z - logShift 0)

theorem origin_identity (ht : 0 < strength d) (a : ι → Bool) :
    let b := strength d
    let x := directCost (likelihood d a)
    let y := latentCost (likelihood d a)
    let z := exactTilt d a
    originLatent b y = originGap b z + b * (exactCorrection d a - logShift z) -
      (1 / (b * y)) * originDirect b x := by
  have hf := factor_identity (continuous_likelihood d a) (likelihood_pos _ _)
  have hy := latentCost_pos (continuous_likelihood d a) (likelihood_pos _ _)
  dsimp only [originLatent, originDirect, exactCorrection, originGap]
  field_simp
  linarith only [congrArg (fun u => strength d ^ 2 * u) hf,
    congrArg (fun u => strength d * u) hf]

theorem origin_gap (hb : 0 < b) (z : ℝ) :
    originGap b z ≤ b * z ^ 2 ∧ b * z ^ 2 ≤ (1 + z ^ 2) * originGap b z := by
  have hh := logShift_gap (x := 0) le_rfl (abs_nonneg z)
  rw [sq_abs, logShift_report.abs, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hh
  rw [originGap, mul_left_comm (1 + z ^ 2)]
  exact ⟨mul_le_mul_of_nonneg_left hh.2 hb.le, mul_le_mul_of_nonneg_left hh.1 hb.le⟩

/-- Error control even for large scores. We only need to distinguish
levels up to m, so the large-score lower bound can stop at m. -/
theorem gap_floor (hb : 0 < b) (hm : 0 ≤ m) (hz : s = b * z ^ 2)
    (hs : s ≤ (1 + z ^ 2) * p) :
    min m s - m ^ 2 / b ≤ p := by
  have hl : 0 ≤ min m s := le_min hm (hz.symm ▸ mul_nonneg hb.le (sq_nonneg _))
  rcases le_total (min m s) p with h | h
  · exact (sub_le_self _ (by positivity)).trans h
  have hv := mul_le_mul_of_nonneg_left h (sq_nonneg z)
  have hu : min m s * (b - min m s) ≤ s * (b - min m s) ∨ b < min m s := by
    rcases le_or_gt (min m s) b with hh | hh
    · exact Or.inl (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hh))
    exact Or.inr hh
  have hp : 0 ≤ p := nonneg_of_mul_nonneg_right
    (le_trans (hl.trans (min_le_right _ _)) hs) (by positivity)
  rw [sub_le_comm, le_div_iff₀ hb]
  have hh := pow_le_pow_left₀ hl (min_le_left m s) 2
  rcases hu with hu | hu
  · linarith only [hu, hh, mul_le_mul_of_nonneg_left hs hb.le,
      mul_le_mul_of_nonneg_left hv hb.le, congrArg (fun r => r * min m s) hz]
  linarith only [hh, mul_le_mul_of_nonneg_left hu.le hl, mul_nonneg hb.le hp]

def originError (b m z k u e : ℝ) :=
  m ^ 2 / b + m * (k * (1 + z ^ 2)) + |u| + |e|

theorem origin_sandwich (hb : 0 < b) (hm : 0 ≤ m) (hz : s = b * z ^ 2)
    (hk : 0 ≤ k) (hk' : k * (1 + z ^ 2) ≤ 1)
    (he : y = originGap b z + e - k * x) :
    let E := originError b m z k (x - s) e
    min m s - E ≤ x ∧ x ≤ s + E ∧ min m s - E ≤ y ∧ y ≤ s + E := by
  obtain ⟨hl, hu⟩ := origin_gap hb z
  rw [← hz] at hl hu
  have h₁ := gap_floor hb hm hz hu
  have h₂ := sub_nonneg.mpr hk'
  have h₃ : min m s - m ^ 2 / b ≤ m :=
    (sub_le_self _ (by positivity)).trans (min_le_left _ _)
  have h₄ := mul_le_mul_of_nonneg_left h₁ h₂
  have h₅ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ k * (1 + z ^ 2) by positivity)
  have h₆ : k * |x - s| ≤ |x - s| :=
    mul_le_of_le_one_left (abs_nonneg _) ((le_mul_of_one_le_right hk
      (le_add_of_nonneg_right (sq_nonneg _))).trans hk')
  have h₇ := mul_le_mul_of_nonneg_left ((le_abs_self (x - s))) hk
  have h₈ := mul_le_mul_of_nonneg_left ((neg_le_abs (x - s))) hk
  have h₉ : 0 ≤ m ^ 2 / b + m * (k * (1 + z ^ 2)) := by positivity
  have hs : 0 ≤ s := hz.symm ▸ mul_nonneg hb.le (sq_nonneg _)
  dsimp only [originError]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [h₉, min_le_right m s, neg_le_abs (x - s), abs_nonneg e]
  · linarith only [h₉, le_abs_self (x - s), abs_nonneg e]
  · linarith only [he, h₄, h₅, h₆, h₇, mul_le_mul_of_nonneg_left hu hk, neg_le_abs e]
  linarith only [he, hl, h₆, h₈, h₉, mul_nonneg hk hs, le_abs_self e]

end Rati.SLT.DiscountProbe.Local
