/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdjustedScale
import RatiSLT.AdjustedFactor
import RatiSLT.AdjustedMoment

/-! # A pointwise comparison with an integrable tail error -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory

theorem middle_budget (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 < p) :
    ∀ᶠ n in atTop, V n * (1 + S n * allowance (time (D n))) ≤
      combinedScale (atomPrecision D V n) (S n) p *
        (Real.exp (middleLimit D V n) / time (D n)) := by
  have hw := h.window ht
  have ht' := time_top (n := id) ht
  filter_upwards [hw.basic, hw.clock, hs, ht'.eventually (eventually_ge_atTop (p + 1)),
    (allowance_zero.comp ht').eventually (gt_mem_nhds zero_lt_one),
    (Real.tendsto_log_atTop.comp h.grows).eventually (eventually_ge_atTop 1),
    hw.middle_large (p + 4)] with n hn hc hs' hp' ha hb hm
  have hv := hn.2.2.2
  have hj := zero_lt_one.trans hn.2.1
  have ht₀ := time_pos (D n)
  have h₁ : atomPrecision D V n ≤ time (D n) :=
    hc.symm ▸ le_mul_of_one_le_right hj.le hb
  have h₂ : allowance (time (D n)) ≤ time (D n) := by
    have hh : (1 + 2 * allowance (time (D n))) / time (D n) < 1 := ha
    linarith only [(div_lt_one ht₀).mp hh, ht₀]
  have hh := combinedScale_bound hj h₁ hp hs' hp' h₂
  have hv' : V n ≤ atomSize D V n :=
    le_mul_of_one_le_left hv.le (Real.one_le_sqrt.mpr hn.2.2.1.le)
  refine (mul_le_mul hv' hh (by have := allowance_pos (D n); positivity)
    (zero_lt_one.trans hn.1).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by
    rw [le_div_iff₀ ht₀, mul_assoc, ← Real.rpow_add_one ht₀.ne',
      show p + 3 + 1 = p + 4 by ring]
    exact hm) (combinedScale_pos hj hs' hp).le

theorem scaledMoment_nonneg {ι : Type*} [Fintype ι] (d : ι → ℝ) (a : ι → Bool)
    {v : ℝ} (hv : 0 ≤ v) (p : ℝ) : 0 ≤ Atom.scaledMoment v p (likelihood d a) := by
  have hd := direct_pos (continuous_likelihood d a) (likelihood_pos d a)
  have h₀ := likelihood_pos d a 0
  refine mul_nonneg hv (div_nonneg (div_nonneg ?_ zero_le_two) (by positivity))
  exact integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _)
    (likelihood_pos d a x).le

theorem adjusted_pointwise (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 < p)
    (he : ∀ᶠ n in atTop, V n * (1 + S n * allowance (time (D n))) = R n) :
    ∀ᶠ n in atTop, ∀ a : Fin n → Bool,
      let F := likelihood (D n) a
      let A := R n * Atom.fullMoment (R n) (S n) p F
      Atom.blend (V n) (S n) p F - S n / p * Atom.scaledMoment (V n) p F ≤ A ∧
      A ≤ Atom.blend (relaxedOdds D V n) (S n) p F +
        combinedScale (atomPrecision D V n) (S n) p * (Real.exp (tilt (D n) a ^ 2 / 4) /
          time (D n)) := by
  filter_upwards [he, (h.window ht).basic, hs, ht.eventually (eventually_ge_atTop 1),
    middle_budget ht h hs hp, middle_factor hd ht h,
    (Real.tendsto_log_atTop.comp h.grows).eventually (eventually_ge_atTop 1)]
    with n hn hb hs' ht' hm hk hl a
  have hv := hb.2.2.2
  have hr : 0 ≤ R n := hn ▸ mul_nonneg hv.le (add_nonneg zero_le_one
    (mul_nonneg hs' (allowance_pos _).le))
  have hw : 0 ≤ relaxedOdds D V n := mul_nonneg hv.le (zero_le_one.trans hl)
  have hc := continuous_likelihood (D n) a
  have hf := likelihood_pos (D n) a
  have hh := combinedScale_pos (zero_lt_one.trans hb.2.1) hs' hp
  have ht₀ := time_pos (D n)
  dsimp only
  constructor
  · refine Atom.compare_lower hc hf hs' hp hr hv.le (le_trans ?_ hn.le)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (factor_upper (hd n) ht' a) hs')) hv.le
  rcases le_total (tilt (D n) a ^ 2 / 4) (middleLimit D V n) with ha | ha
  · refine (Atom.compare_upper hc hf hs' hp hr hw
      (hn.symm.trans_le (relaxed_bound hv.le hs' hl (hk a ha)))).trans ?_
    exact le_add_of_nonneg_right (by positivity)
  have hu := (Atom.fullMoment_mem hc hf hs' hp hr).2
  refine (mul_le_of_le_one_right hr hu).trans ?_
  refine (hn.symm.trans_le hm).trans (le_add_of_nonneg_of_le ?_ ?_)
  · exact add_nonneg (scaledMoment_nonneg _ _ hw _) (mul_nonneg (div_nonneg hs' hp.le)
      (scaledMoment_nonneg _ _ hw _))
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr ha) ht₀.le) hh.le

end Rati.SLT.DiscountProbe.Local
