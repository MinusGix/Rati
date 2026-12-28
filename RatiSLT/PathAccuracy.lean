/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LatentMargin
import RatiSLT.LogShiftSeries

/-! # Accuracy on the scale of the iterated logarithm

The normal prediction for the latent risk correction remains accurate
after multiplying by any fixed power of log log t. Thus every finite
order of the large-score expansion transfers to the posterior.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Filter
open scoped Topology
open ProbabilityTheory Observable

variable {D : Design} {a : (n : ℕ) → Fin n → Bool} {g : ℝ → ℝ}
  {f : ℕ → ℝ → ℝ} {q : ℝ}

namespace SublogScore

variable (h : SublogScore D a)
include h

omit h in
private theorem deterministic {l y E R G : ℝ} (hl : 1 ≤ Real.log l)
    (he : |E| ≤ 2 * Real.log l) (hg : |E - G| ≤ 1) (hr : |R - G| ≤ 1)
    (hy : |l ^ 2 * ((l - G) * y - 1)| ≤ 1) (hR : R = l * (l * y - 1)) :
    |l * (R - G)| ≤ 13 * Real.log l ^ 2 := by
  have hb : |G| ≤ 3 * Real.log l := by
    rw [abs_le] at hg he ⊢
    constructor <;> linarith only [hg.1, hg.2, he.1, he.2, hl]
  have hc : |R| ≤ 4 * Real.log l := by
    rw [abs_le] at hr hb ⊢
    constructor <;> linarith only [hr.1, hr.2, hb.1, hb.2, hl]
  have hi : l * (R - G) = l ^ 2 * ((l - G) * y - 1) + R * G := by rw [hR]; ring
  rw [hi]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul R]
  have hd := mul_le_mul hc hb (abs_nonneg _) ((abs_nonneg _).trans hc)
  linarith only [hy, hd, one_le_pow₀ hl (n := 2)]

theorem risk_accuracy (p : ℕ) :
    Tendsto (fun n => Real.log (Real.log (time (D n))) ^ p *
      (riskCorrection (D n) (a n) - logShift (tilt (D n) (a n)))) atTop (𝓝 0) := by
  have hv := ((isLittleO_log_rpow_rpow_atTop ((p + 2 : ℕ) : ℝ)
    zero_lt_one).tendsto_div_nhds_zero.comp h.log_top).const_mul 13
  simp only [mul_zero, Real.rpow_one, Real.rpow_natCast, Function.comp_apply] at hv
  have hu := h.log_relative_error 2
  simp only [Real.rpow_ofNat] at hu
  have hn {f : ℕ → ℝ} (ht : Tendsto f atTop (𝓝 0)) :
      ∀ᶠ i in atTop, |f i| ≤ 1 :=
    ht.abs.eventually (ge_mem_nhds (by simp))
  refine squeeze_zero_norm' ?_ hv
  filter_upwards [(Real.tendsto_log_atTop.comp h.log_top).eventually (eventually_ge_atTop 1),
    h.correction_bound, hn h.correction_error, hn h.risk_error, hn hu] with n hl he hg hr hy
  rw [Function.comp_apply] at hl
  have hd := deterministic hl he hg hr hy rfl
  rw [abs_mul, abs_of_pos (log_pos _)] at hd
  have hs := zero_le_one.trans hl
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hs, ← mul_div_assoc,
    le_div_iff₀ (log_pos _)]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hd (pow_nonneg hs p)).trans_eq ?_)
  · ring
  rw [pow_add]
  ring

end SublogScore
end Rati.SLT.DiscountProbe.Local
