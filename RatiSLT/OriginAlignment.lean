/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OriginPrices

/-! # Matched decisions around zero, including zero itself

A margin for S² gives a margin for |S|, at the cost of a square
root. The logarithmic accuracy of the origin reports absorbs the
loss uniformly even where the derivative vanishes.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation MeasureTheory Set Filter Local Real Tube NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
variable {a b c x y t B δ ε : ℝ} {i n : ℕ}
variable {k m : ℕ} {r e s p l u v : ℝ}
open ProductModel BinaryEvidence

theorem sqrt_margin (s r : ℝ) : (|s| - √r) ^ 2 ≤ |s ^ 2 - r| := by
  have hp := sqrt_nonneg r
  have hs := abs_nonneg s
  rcases le_total r 0 with hr | hr
  · rw [sqrt_eq_zero_of_nonpos hr, sub_zero, sq_abs]
    exact (show s ^ 2 ≤ s ^ 2 - r by linarith only [hr]).trans (le_abs_self _)
  have he := sq_sqrt hr
  rcases le_total |s| (√r) with h | h
  · refine le_trans ?_ (neg_le_abs _)
    linarith only [he, sq_abs s, mul_le_mul_of_nonneg_left h hs]
  refine le_trans ?_ (le_abs_self _)
  linarith only [he, sq_abs s, mul_le_mul_of_nonneg_left h hp]

theorem square_band (ht : 2 ≤ log t) (he : log t ^ 6 * |s ^ 2 - r| < 1) :
    offsetBand |s| t 0 (√r) := by
  rw [offsetBand, zero_mul, sub_zero, ← sq_le_sq₀ (by positivity) (by norm_num),
    mul_pow, sq_abs, ← pow_mul]
  have hh : 4 * (log t ^ (2 * 2) * (|s| - √r) ^ 2) ≤ log t ^ 6 * |s ^ 2 - r| := by
    rw [← mul_assoc, show log t ^ 6 = log t ^ 2 * log t ^ (2 * 2) by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith only [ht])
      (by positivity)) (sqrt_margin s r) (sq_nonneg _) (by positivity)
  exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 4)).mp
    ((hh.trans he.le).trans (by norm_num))

def originConflict (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (r : ℝ) (i : ℕ) :=
  H.conflict X ω i (H.originD X ω r i) (H.originL X ω r i)

theorem originAligned.agree (h : H.originAligned X ω r i) : ¬H.originConflict X ω r i := by
  intro hh
  rcases h with ⟨_, hd, hl⟩ | ⟨_, hd, hl⟩
  · exact hh.elim (fun he => hl.not_ge he.2) (fun he => hd.not_ge he.2)
  exact hh.elim (fun he => hd.not_ge he.1) (fun he => hl.not_ge he.1)

namespace TangentPath
variable (h : H.TangentPath X ω)
include h

theorem origin_aligned (B : ℝ) :
    UniformRare Occupation.count (fun r i => r ≤ B ∧ ¬H.originAligned X ω r i) := by
  have hv := h.toTypical.origin_margin (sublinear_of_harmonic h.order) 6 1
  apply ((h.bands (√B)).map (fun r => (0, √r))).eventually_mono count_weights
  filter_upwards [hv, h.approx.log_top.eventually (eventually_ge_atTop 2),
    h.approx.log_top.eventually (eventually_ge_atTop (B + 1))] with i hi ht hb r hr
  exact ⟨(abs_of_nonneg (sqrt_nonneg _)).trans_le (sqrt_le_sqrt hr.1),
    square_band ht (hi r (by rw [pow_one]; exact (add_le_add_left hr.1 1).trans hb) hr.2)⟩

theorem origin_uniform (B : ℝ) :
    UniformRare Occupation.count (fun r i => r ≤ B ∧ H.originConflict X ω r i) := by
  apply (h.origin_aligned B).eventually_mono count_weights
  filter_upwards with i r hr using ⟨hr.1, fun hh => hh.agree hr.2⟩

theorem origin_match (r : ℝ) :
    Tendsto (fraction Occupation.count (H.originConflict X ω r)) atTop (𝓝 0) := by
  simpa only [le_refl, true_and] using (h.origin_uniform r).limit count_weights r

end TangentPath
end Rati.SLT.DiscountProbe.ProbePlan
