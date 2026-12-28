/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.LorenzRegion
import Rati.Learning.LorenzStability
import RatiSLT.RecordCurves

/-! # Retaining records by their contribution to two reward moments

At any fixed retained share b of the p-th moment, the asymptotically
smallest retained share of the q-th moment is b^((q+1)/(p+1)), for
0 ≤ p ≤ q. The same score ranks the records for every pair.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory

section
variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a b : ι → Bool} {r : ℝ}

theorem directMoment_pos (hr : 0 ≤ r) (hp : 0 ≤ p) (d : ι → ℝ) (a : ι → Bool) :
    0 < Atom.directMoment r p (likelihood d a) := by
  have hc := continuous_likelihood d a
  have hf := likelihood_pos d a
  have hh : Continuous (fun x : ℝ => |x| ^ p) :=
    continuous_abs.rpow_const (fun _ => Or.inr hp)
  refine div_pos (half_pos (unit_integral_pos (hh.mul hc) ?_ ?_))
    (add_pos_of_nonneg_of_pos (mul_nonneg hr (hf _).le) (direct_pos hc hf))
  · exact fun x => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hf x).le
  exact fun x hx => mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hx.ne') _) (hf x)

theorem directMoment_order (hr : 0 ≤ r) (hp : 0 ≤ p) (hpq : p ≤ q)
    (hs : |score d 0 a| ≤ |score d 0 b|) :
    Atom.directMoment r q (likelihood d a) * Atom.directMoment r p (likelihood d b) ≤
      Atom.directMoment r p (likelihood d a) * Atom.directMoment r q (likelihood d b) := by
  have hh := direct_ratio_mono (f := fun x => |x| ^ p) (g := fun x => |x| ^ (q - p)) hs
    (continuous_abs.rpow_const (fun _ => Or.inr hp))
    (continuous_abs.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hpq))) (fun x => by rw [abs_neg])
    (fun x => Real.rpow_nonneg (abs_nonneg x) _)
    (fun x hx => Real.rpow_pos_of_pos (abs_pos.mpr hx.ne') _)
    (fun x _ h => Real.rpow_le_rpow (abs_nonneg x) h (sub_nonneg.mpr hpq))
  have he (a : ι → Bool) : 0 < r * likelihood d a 0 + direct (likelihood d a) 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hr (likelihood_pos _ _ _).le)
      (direct_pos (continuous_likelihood _ _) (likelihood_pos _ _))
  rw [mul_comm (Atom.directMoment r p (likelihood d a)),
    ← div_le_div_iff₀ (directMoment_pos hr hp d a) (directMoment_pos hr hp d b)]
  simp only [Atom.directMoment, div_div_div_cancel_right₀ (he a).ne',
    div_div_div_cancel_right₀ (he b).ne']
  simpa only [← Real.rpow_add_of_nonneg (abs_nonneg _) (sub_nonneg.mpr hpq) hp,
    sub_add_cancel] using hh

end

theorem moment_order (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) (hp : 0 ≤ p) (hpq : p ≤ q) :
    ∀ᶠ n in atTop, OrderedReports P (momentReport D Y R p n) (momentReport D Y R q n)
      (scorePosition D Y (atomSize D R) n) := by
  have hm (n) : Measurable (scorePosition D Y (atomSize D R) n) :=
    (score_tracks hx hd (h.window ht) id (Set.univ : Set ℝ)).measurable n
  filter_upwards [momentReport_valid hx hd ht h hp, momentReport_valid hx hd ht h (hp.trans hpq),
    (h.window ht).basic] with n h₁ h₂ hn
  have hr := hn.2.2.2.le
  refine ⟨⟨momentReport_nonneg hr _, h₁.1, h₁.2.2⟩,
    ⟨momentReport_nonneg hr _, h₂.1, h₂.2.2⟩, hm n, fun ω ω' hs => ?_⟩
  apply directMoment_order hr hp hpq
  unfold scorePosition statistic tilt at hs
  rw [div_le_div_iff_of_pos_right (mul_pos zero_lt_two (Real.log_pos hn.1)), sq_le_sq,
    abs_div, abs_div, div_le_div_iff_of_pos_right (abs_pos.mpr (root_pos _).ne')] at hs
  exact hs

theorem reward_lorenz (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) (hp : 0 ≤ p) (hpq : p ≤ q) :
    PowerLorenz P atTop (momentReport D Y R p) (momentReport D Y R q)
      (scorePosition D Y (atomSize D R)) ((p + 1) / 2) ((q + 1) / 2) :=
  ⟨moment_order hx hd ht h hp hpq, score_distribution hx hd ht h hp,
    score_distribution hx hd ht h (hp.trans hpq)⟩

theorem retention_bounds (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) (hp : 0 ≤ p) (hpq : p ≤ q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : Ω → ℝ, Retention u →
      let b := weightedMean P u (momentReport D Y R p n)
      let a := weightedMean P u (momentReport D Y R q n)
      b ^ ((q + 1) / (p + 1)) - ε ≤ a ∧ a ≤ 1 - (1 - b) ^ ((q + 1) / (p + 1)) + ε := by
  simpa only [div_div_div_cancel_right₀ (show (2 : ℝ) ≠ 0 by norm_num)] using
    (reward_lorenz hx hd ht h hp hpq).bounds hε

theorem retention_optimal_iff (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) (hp : 0 ≤ p) (hpq : p < q)
    {B : ℕ → ℝ} (hb : ∀ᶠ n in atTop, B n ∈ Icc (0 : ℝ) 1)
    {U : ℕ → Ω → ℝ} (hu : ∀ᶠ n in atTop, Retention (U n)) :
    (Tendsto (fun n => weightedMean P (U n) (momentReport D Y R p n) - B n) atTop (𝓝 0) ∧
    Tendsto (fun n => weightedMean P (U n) (momentReport D Y R q n) -
      B n ^ ((q + 1) / (p + 1))) atTop (𝓝 0)) ↔
    Tendsto (fun n => weightedMean P (fun ω => |U n ω -
      belowScore (scorePosition D Y (atomSize D R) n) (B n ^ ((p + 1) / 2)⁻¹) ω|)
      (momentReport D Y R p n)) atTop (𝓝 0) := by
  simpa only [div_div_div_cancel_right₀ (show (2 : ℝ) ≠ 0 by norm_num)] using
    (reward_lorenz hx hd ht h hp hpq.le).optimal_iff (by linarith) hb hu

/-- Equality for one pair determines retained shares of all nonnegative moments. -/
theorem retention_transfer (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) (hp : 0 ≤ p) (hpq : p < q)
    {B : ℕ → ℝ} (hb : ∀ᶠ n in atTop, B n ∈ Icc (0 : ℝ) 1)
    {U : ℕ → Ω → ℝ} (hu : ∀ᶠ n in atTop, Retention (U n))
    (he : Tendsto (fun n => weightedMean P (U n) (momentReport D Y R p n) - B n) atTop (𝓝 0) ∧
    Tendsto (fun n => weightedMean P (U n) (momentReport D Y R q n) -
      B n ^ ((q + 1) / (p + 1))) atTop (𝓝 0)) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n => weightedMean P (U n) (momentReport D Y R r n) -
      B n ^ ((r + 1) / (p + 1))) atTop (𝓝 0) := by
  have he' : Tendsto (fun n => weightedMean P (U n) (momentReport D Y R q n) -
      B n ^ (((q + 1) / 2) / ((p + 1) / 2))) atTop (𝓝 0) := by
    simpa only [div_div_div_cancel_right₀ (show (2 : ℝ) ≠ 0 by norm_num)] using he.2
  have hh := (reward_lorenz hx hd ht h hp hpq.le).transfer
    (r := (r + 1) / 2) (g' := momentReport D Y R r)
    (Or.imp (reward_lorenz hx hd ht h hp) (reward_lorenz hx hd ht h hr) (le_total p r))
    (by linarith) hb hu he.1 he'
  simpa only [div_div_div_cancel_right₀ (show (2 : ℝ) ≠ 0 by norm_num)] using hh

theorem retention_attainable (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) (hp : 0 ≤ p) (hpq : p ≤ q)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b ∈ Icc (0 : ℝ) 1,
      ∀ a ∈ Icc (b ^ ((q + 1) / (p + 1))) (1 - (1 - b) ^ ((q + 1) / (p + 1))),
      ∃ x y : ℝ, 0 ≤ x ∧ x ≤ y ∧ y ≤ 1 ∧
        let G := scorePosition D Y (atomSize D R) n ⁻¹' Ioc x y
        |massShare P (momentReport D Y R p n) G - b| < ε ∧
        |massShare P (momentReport D Y R q n) G - a| < ε := by
  simpa only [div_div_div_cancel_right₀ (show (2 : ℝ) ≠ 0 by norm_num)] using
    (reward_lorenz hx hd ht h hp hpq).attainable he

end Rati.SLT.DiscountProbe.Local
