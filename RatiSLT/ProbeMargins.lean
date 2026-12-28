/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PriceMargin
import RatiSLT.ProbeLocalGrid

/-! # Uniform margins on a harmonic record

If q > r + 1/2, require a cutoff at least t^(-r). Except on a
vanishing fraction of ordinary counts, both normalized prices
can move by t^(-q) without changing the decision. The statement
is uniform over the common cutoff, including very large cutoffs.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation MeasureTheory Set Filter Local Real Tube NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
variable {q r a δ x : ℝ}

private theorem separation (hq : r + 1 / 2 < q) :
    ∀ᶠ t : ℝ in atTop, 16 * log t ^ 4 * √t * t ^ r ≤ t ^ q := by
  have hh := ((isLittleO_log_rpow_rpow_atTop 4
    (sub_pos.mpr hq)).tendsto_div_nhds_zero).const_mul 16
  simp only [mul_zero, rpow_ofNat] at hh
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hh.eventually (ge_mem_nhds zero_lt_one)] with t ht hi
  rw [rpow_sub ht, rpow_add ht, ← sqrt_eq_rpow, ← mul_div_assoc,
    div_le_iff₀ (by positivity), one_mul, le_div_iff₀ (by positivity)] at hi
  linarith only [hi]

private theorem far {t : ℝ} (ht : 0 < t) (hl : 1 ≤ log t) (hx : x ≤ log t)
    (hp : 0 ≤ x) (hc : 16 * log t ^ 4 * √t * t ^ r ≤ t ^ q)
    (ha : 1 ≤ t ^ r * a) (hd : 1 / 2 < log t ^ 2 * √t * |x - a|) :
    4 * (1 + x ^ 2) < t ^ q * a * |x - a| := by
  have he : 4 * (1 + x ^ 2) ≤ 8 * log t ^ 2 := by
    linarith only [pow_le_pow_left₀ hp hx 2, one_le_pow₀ hl (n := 2)]
  have ha' := pos_of_mul_pos_right (zero_lt_one.trans_le ha) (rpow_nonneg ht.le r)
  have hv := zero_lt_one.trans_le hl
  have hh : 8 * log t ^ 2 < 16 * log t ^ 2 * (log t ^ 2 * √t * |x - a|) := by
    linarith only [mul_lt_mul_of_pos_left hd (sq_pos_of_pos hv)]
  refine he.trans_lt (hh.trans_le ?_)
  calc
    _ ≤ 16 * log t ^ 2 * (log t ^ 2 * √t * |x - a|) * (t ^ r * a) :=
      le_mul_of_one_le_right (by positivity) ha
    _ = 16 * log t ^ 4 * √t * t ^ r * a * |x - a| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc ha'.le) (abs_nonneg _)

def unclear (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (q : ℝ) (a : ℝ) (i : ℕ) :=
  ¬Clear (H.timePath X i ω ^ q) |H.standardized X i ω|
    (H.directLevel X ω i) (H.latentInverse X ω i) a

theorem Typical.margin_half (h : H.Typical X ω) (hp : 0 < q) (hq : q < 1) (hr : r + 1 / 2 < q) :
    ∀ᶠ i in atTop, ∀ a, 1 ≤ H.timePath X i ω ^ r * a →
      H.unclear X ω q a i → log (H.timePath X i ω) ^ 2 * √(H.timePath X i ω) *
        |(|H.standardized X i ω|) - a| ≤ 1 / 2 := by
  filter_upwards [h.lil.grow.eventually (separation hr), h.score_log,
    h.approx.log_top.eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop hp).comp h.lil.grow).eventually (eventually_ge_atTop 4),
    h.price_accuracy hq zero_lt_one] with i hs hx hl hc he a ha hn
  have ht := zero_lt_two.trans_le (H.time_ge X i ω)
  have ha' := pos_of_mul_pos_right (zero_lt_one.trans_le ha) (rpow_nonneg ht.le r)
  by_contra hd
  apply hn
  refine clear_of_far hc (abs_nonneg _) ha'.le ?_ ?_ (far ht hl hx (abs_nonneg _) hs ha
    (not_le.mp hd))
  · rw [sq_abs]
    exact he.1
  rw [logShift_report.abs]
  exact he.2

theorem Typical.margin (h : H.Typical X ω) (hp : 0 < q) (hq : q < 1) (hr : r + 1 / 2 < q) :
    ∀ᶠ i in atTop, ∀ a, 1 ≤ H.timePath X i ω ^ r * a →
      H.unclear X ω q a i → H.closeTo X ω a i := by
  filter_upwards [h.margin_half hp hq hr] with i hi a ha hn
  exact (hi a ha hn).trans (by norm_num)

structure HarmonicPath (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) : Prop
    extends H.SlowPath X ω where
  order : HarmonicOrder (H.infoStep X ω)
  close : UniformRare Occupation.count (H.closeTo X ω)

theorem Follows.ae_harmonic [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, HarmonicOrder (H.infoStep X ω) → H.HarmonicPath X ω := by
  filter_upwards [hx.ae_slow hb, hx.ae_close hb] with ω hh he hw
  exact ⟨hh (growing_of_harmonic hw), hw, he hw⟩

namespace HarmonicPath
variable (h : H.HarmonicPath X ω)
include h

theorem shrinking (hp : 0 < q) (hq : q < 1) (hr : r + 1 / 2 < q) :
    UniformRare Occupation.count (fun a i =>
      1 ≤ H.timePath X i ω ^ r * a ∧ H.unclear X ω q a i) := by
  refine h.close.eventually_mono count_weights ?_
  filter_upwards [h.toTypical.margin hp hq hr] with i hi a ha using hi a ha.1 ha.2

theorem margins (hq : q ∈ Ioo (1 / 2 : ℝ) 1) (hd : 0 < δ) :
    UniformRare Occupation.count (fun a i => δ ≤ a ∧ H.unclear X ω q a i) := by
  obtain ⟨r, hr, hr'⟩ := exists_between (sub_pos.mpr hq.1)
  have he := h.shrinking (by linarith only [hq.1]) hq.2
    (show r + 1 / 2 < q by linarith only [hr'])
  have ht := ((tendsto_rpow_atTop hr).comp h.lil.grow).atTop_mul_const hd
  refine he.eventually_mono count_weights ?_
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with i hi a ha
  exact ⟨hi.trans (mul_le_mul_of_nonneg_left ha.1
    (rpow_nonneg (zero_le_two.trans (H.time_ge X i ω)) r)), ha.2⟩

end HarmonicPath
end Rati.SLT.DiscountProbe.ProbePlan
