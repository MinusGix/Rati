/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.CornerRectangle

/-!
# Prior mass in the one-sided rectangle
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open MeasureTheory Filter Set
open scoped Topology

def cornerScale (b : ℝ) (k : ℕ) (M : ℝ → ℝ) (n : ℕ) :=
  noise b n * noise b n ^ k * M (cornerWidth b n)

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} {ν : Measure ℝ}
  {x b : ℝ} {k q : ℕ} {M : ℝ → ℝ} {f : U → ℝ}
  (hf : SignalMass μ f x k) (he : SpeedEnvelope ν b q M) (hν : FasterMass ν b q M)
  (hx : |x| ≤ 1) (hx' : x ≠ 0) (hb : b ∈ Icc 0 (1 / 2))

include he hb

theorem SpeedEnvelope.corner_positive :
    ∀ᶠ n in atTop, 0 < M (cornerWidth b n) := by
  filter_upwards [(cornerWidth_zero hb).eventually he.growth, eventually_valid hb]
    with n hn hv using (pow_pos hv.corner_pos _).trans_le hn

theorem SpeedEnvelope.corner_scale_pos (k : ℕ) :
    ∀ᶠ n in atTop, 0 < cornerScale b k M n := by
  filter_upwards [he.corner_positive hb, eventually_valid hb] with n hn hv
  exact mul_pos (mul_pos hv.noise_pos (pow_pos hv.noise_pos _)) hn

theorem SpeedEnvelope.corner_floor (k : ℕ) :
    ∀ᶠ n in atTop, noise b n ^ degree k q ≤ cornerScale b k M n := by
  filter_upwards [eventually_valid hb, (cornerWidth_zero hb).eventually he.growth,
    (noise_zero hb).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
    with n h hn hh
  have hu : noise b n ^ 4 ≤ cornerWidth b n := by
    rw [pow_succ]
    refine (mul_le_mul h.corner_cube (show noise b n ≤ 1/4 from le_of_lt hh)
      h.noise_pos.le (by have := h.corner_pos; positivity)).trans_eq ?_
    ring
  have hl : noise b n ^ degree k q ≤ noise b n ^ (1 + k + 4*q) :=
    pow_le_pow_of_le_one h.noise_pos.le h.noise_small (by unfold degree; omega)
  rw [pow_add,pow_add,pow_one,pow_mul] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (pow_nonneg h.noise_pos.le 4) hu q).trans hn)
    (mul_nonneg h.noise_pos.le (pow_nonneg h.noise_pos.le _)))

omit he in
include hf hx hx' in
theorem inside_volume :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop,
      c * (noise b n * noise b n ^ k) ≤ μ.real (insideSignal f x b n) := by
  obtain ⟨c,hc,hl⟩ := hf.lower
  have hp := abs_pos.mpr hx'
  refine ⟨c * (|x|/4) * |x|^k,by positivity,?_⟩
  filter_upwards [eventually_valid hb] with n h
  have hu : |inward x b n| ≤ |x| := by
    linarith only [h.inward_gap x,mul_pos hp h.noise_pos]
  refine le_trans (le_of_eq ?_) (hl _ hu _ ⟨h.thickness_pos hx',
    (h.thickness_small hx).trans h.noise_small⟩)
  rw [h.inward_gap,thickness,mul_pow]
  ring

omit he in
include hf hν hx hx' in
theorem rectangle_volume [IsFiniteMeasure ν] :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop,
      c * cornerScale b k M n ≤ (μ.prod ν).real (rectangle f x b n) := by
  obtain ⟨c,hc,hl⟩ := inside_volume hf hx hx' hb
  obtain ⟨d,hd,hs⟩ := hν.lower
  refine ⟨c*d,mul_pos hc hd,?_⟩
  filter_upwards [hl,(cornerWidth_zero hb).eventually hs,hν.corner_positive hb]
    with n hn hm hp
  rw [rectangle,measureReal_prod_prod]
  exact le_trans (le_of_eq (by unfold cornerScale; ring)) (mul_le_mul hn hm
    (mul_pos hd hp).le measureReal_nonneg)

end Rati.SLT.DiscountProbe.Ages.SpeedBand
