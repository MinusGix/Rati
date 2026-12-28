/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PathAccuracy
import RatiSLT.LatentPeak

/-! # The latent cost along large direct excursions

Transfer the entire Gaussian expansion along every subsequence on
which the absolute standardized score diverges.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
open NormalBand Local
variable {b c x y : ℝ}
open Real
variable {φ : ℕ → ℕ}

namespace Typical
variable (h : H.Typical X ω)
include h

theorem normalized_upper :
    UpperLimit (fun n => H.standardized X n ω ^ 2 / log (log (H.timePath X n ω))) 2 := by
  simp only [standardized_sq]
  exact h.lil.square_limit

theorem score_accuracy (p : ℕ) :
    Tendsto (fun n => (H.standardized X n ω ^ 2) ^ p *
      (H.latentLevel X ω n - logShift (H.standardized X n ω))) atTop (𝓝 0) := by
  have he : Tendsto (fun n => log (log (H.timePath X n ω)) ^ p *
      (H.latentLevel X ω n - logShift (H.standardized X n ω))) atTop (𝓝 0) :=
    h.approx.risk_accuracy p
  have hl := (he.abs.const_mul (3 ^ p))
  rw [abs_zero, mul_zero] at hl
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [h.normalized_upper.eventual 3 (by norm_num),
    h.lil.loglog_top.eventually (eventually_gt_atTop 0)] with n hn ht
  rw [norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (sq_nonneg _) p),
    abs_of_pos (pow_pos ht p), ← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) ((div_lt_iff₀ ht).mp hn).le p)
    (abs_nonneg _)

theorem expansion (ht : Tendsto φ atTop atTop)
    (hz : Tendsto (fun n => |H.standardized X (φ n) ω|) atTop atTop) (k : ℕ) :
    Tendsto (fun n => |H.standardized X (φ n) ω| ^ (2 * (k + 1)) *
      (H.latentLevel X ω (φ n) - LogExpansion.shift k |H.standardized X (φ n) ω|)) atTop
        (𝓝 (-(LogExpansion.coeff (k + 1) / (k + 1 : ℕ)))) := by
  have he := ((h.score_accuracy (k + 1)).comp ht).add
    ((LogExpansion.shift_asymptotic k).comp hz)
  rw [zero_add] at he
  refine he.congr fun n => ?_
  simp only [Function.comp_apply, pow_mul, sq_abs, logShift_report.abs, ← mul_add,
    sub_add_sub_cancel]

omit h in
private theorem log_ratio {A Y : ℕ → ℝ} (hy : Tendsto Y atTop atTop)
    (hd : Tendsto (fun n => A n - Y n) atTop (𝓝 1)) :
    Tendsto (fun n => A n * (log (A n) - log (Y n))) atTop (𝓝 1) := by
  have hr : Tendsto (fun n => A n / Y n) atTop (𝓝 1) := by
    have he := (hd.div_atTop hy).add_const 1
    rw [zero_add] at he
    refine he.congr' ?_
    filter_upwards [hy.eventually (eventually_gt_atTop 0)] with n hn
    rw [sub_div, div_self hn.ne', sub_add_cancel]
  have he := hr.mul hd
  rw [one_mul] at he
  have hp := (hy.eventually (eventually_gt_atTop 0)).and (hd.eventually (lt_mem_nhds zero_lt_one))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hd he ?_ ?_
  · filter_upwards [hp] with n hn
    have hu := hn.1.trans (sub_pos.mp hn.2)
    have hb := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos hn.1 hu)) hu.le
    rw [log_div hn.1.ne' hu.ne', mul_sub (A n) (_ / _), mul_div_cancel₀ _ hu.ne'] at hb
    linarith only [hb]
  filter_upwards [hp] with n hn
  have hu := hn.1.trans (sub_pos.mp hn.2)
  rw [← log_div hu.ne' hn.1.ne']
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hu hn.1)) hu.le).trans_eq ?_
  field_simp [hn.1.ne']

/-- A second term connecting only the two posterior reports.
The standardized score and the true signal do not enter the formula. -/
theorem large_direct (ht : Tendsto φ atTop atTop)
    (hd : Tendsto (fun n => H.directLevel X ω (φ n)) atTop atTop) :
    Tendsto (fun n => H.directLevel X ω (φ n) *
      (H.latentLevel X ω (φ n) - log (H.directLevel X ω (φ n)))) atTop (𝓝 (-2)) := by
  let A := fun n => H.directLevel X ω (φ n)
  let Y := fun n => H.standardized X (φ n) ω ^ 2
  let R := fun n => H.latentLevel X ω (φ n)
  have he : Tendsto (fun n => A n - Y n) atTop (𝓝 1) := by
    have hh := (h.direct_approx.comp ht).add_const 1
    rw [zero_add] at hh
    refine hh.congr fun n => ?_
    simp only [Function.comp_apply, A, Y]
    ring
  have hy : Tendsto Y atTop atTop :=
    (hd.atTop_add he.neg).congr fun n => by change A n + -(A n - Y n) = Y n; ring
  have hz : Tendsto (fun n => |H.standardized X (φ n) ω|) atTop atTop := by
    refine (Real.tendsto_sqrt_atTop.comp hy).congr fun n => ?_
    simp only [Function.comp_apply, Y, Real.sqrt_sq_eq_abs]
  have hx : Tendsto (fun n => Y n * (R n - log (Y n))) atTop (𝓝 (-1)) := by
    have hu := h.expansion ht hz 0
    norm_num [LogExpansion.coeff, LogExpansion.shift] at hu
    refine hu.congr fun n => ?_
    simp only [Y, R]
    rw [Real.log_pow]
    norm_num
  have hb : Tendsto (fun n => R n - log (Y n)) atTop (𝓝 0) := by
    refine (hx.div_atTop hy).congr' ?_
    filter_upwards [hy.eventually (eventually_gt_atTop 0)] with n hn
    rw [mul_div_cancel_left₀ _ hn.ne']
  have hv := (hx.add (he.mul hb)).sub (log_ratio hy he)
  norm_num only [mul_zero, add_zero, show (-1 : ℝ) - 1 = -2 by norm_num] at hv
  refine hv.congr fun n => ?_
  change _ = A n * (R n - log (A n))
  ring

/-- Inverting the latent correction underestimates the direct level
by exactly two units along all large excursions. -/
theorem peak_gap (ht : Tendsto φ atTop atTop)
    (hd : Tendsto (fun n => H.directLevel X ω (φ n)) atTop atTop) :
    Tendsto (fun n => H.directLevel X ω (φ n) - exp (H.latentLevel X ω (φ n)))
      atTop (𝓝 2) := by
  let A := fun n => H.directLevel X ω (φ n)
  let R := fun n => H.latentLevel X ω (φ n)
  let w := fun n => R n - log (A n)
  have he : Tendsto (fun n => A n * w n) atTop (𝓝 (-2)) := h.large_direct ht hd
  have hp : ∀ᶠ n in atTop, 0 < A n := hd.eventually (eventually_gt_atTop 0)
  have hw : Tendsto w atTop (𝓝 0) := by
    refine (he.div_atTop hd).congr' ?_
    filter_upwards [hp] with n hn
    rw [mul_div_cancel_left₀ _ hn.ne']
  have ha (n) (hn : 0 < A n) : A n * exp (w n) = exp (R n) := by
    unfold w
    rw [exp_sub, exp_log hn, mul_div_cancel₀ _ hn.ne']
  have hl := (he.mul hw.rexp).neg
  have hu := he.neg
  rw [exp_zero, mul_one, neg_neg] at hl
  rw [neg_neg] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hp] with n hn
    have hb := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-w n)) (exp_pos (R n)).le
    have hb' : exp (R n) * exp (-w n) = A n := by
      rw [← exp_add, ← sub_eq_add_neg, show R n - w n = log (A n) by unfold w; ring, exp_log hn]
    rw [hb'] at hb
    change -(A n * w n * exp (w n)) ≤ A n - exp (R n)
    rw [mul_right_comm, ha n hn]
    linarith only [hb]
  filter_upwards [hp] with n hn
  have hb := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (w n)) hn.le
  rw [ha n hn] at hb
  change A n - exp (R n) ≤ -(A n * w n)
  linarith only [hb]

/-- On all sufficiently late excursions above any growing boundary,
the gap is uniformly close to two. -/
theorem gap_at_boundary {B : ℕ → ℝ} (ht : Tendsto B atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, B n ≤ H.directLevel X ω n →
      |H.directLevel X ω n - exp (H.latentLevel X ω n) - 2| < δ := by
  by_contra hn
  have he : ∃ᶠ n in atTop, B n ≤ H.directLevel X ω n ∧
      δ ≤ |H.directLevel X ω n - exp (H.latentLevel X ω n) - 2| := by
    intro hbad
    apply hn
    filter_upwards [hbad] with n hc hb
    exact lt_of_not_ge fun hh => hc ⟨hb, hh⟩
  obtain ⟨φ, hφ, hp⟩ := extraction_of_frequently_atTop he
  have hg := h.peak_gap hφ.tendsto_atTop
    (tendsto_atTop_mono (fun n => (hp n).1) (ht.comp hφ.tendsto_atTop))
  obtain ⟨n, hne⟩ := ((Metric.tendsto_nhds.mp hg) δ hδ).exists
  rw [Real.dist_eq] at hne
  exact (hp n).2.not_gt hne

end Typical
end Rati.SLT.DiscountProbe.ProbePlan
