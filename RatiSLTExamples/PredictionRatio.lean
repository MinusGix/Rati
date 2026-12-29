/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PowerPrecisionLimits

/-! # When a second measurement saves a diverging factor

The normalized residual consists of the fraction due to the mean
and the remaining uncertainty in spread. Both must vanish for a
diverging gain. Allow equality of prices at arbitrarily late times.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}
variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ}
variable {C : ℕ → ℝ}
open Asymptotics Rati.Math
variable {β : ℝ}
variable {δ t u : ℕ → ℝ}

theorem fraction_vanishes (hd : ∀ n, 0 ≤ δ n) (ht : ∀ᶠ n in atTop, 0 < t n) :
    Tendsto (fun n => t n / (δ n + t n)) atTop (𝓝 0) ↔
      Tendsto (fun n => δ n / t n) atTop atTop := by
  constructor
  · intro h
    have hp : Tendsto (fun n => t n / (δ n + t n)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨h, ht.mono fun n hn => div_pos hn
        (add_pos_of_nonneg_of_pos (hd n) hn)⟩
    have hi := tendsto_inv_nhdsGT_zero.comp hp
    apply (tendsto_atTop_add_const_left _ (-1) hi).congr'
    filter_upwards [ht] with n hn
    simp only [Function.comp_apply, inv_div, add_div, div_self hn.ne']
    ring
  intro h
  apply (tendsto_atTop_add_const_left _ 1 h).inv_tendsto_atTop.congr'
  filter_upwards [ht] with n hn
  rw [← inv_div, add_div, div_self hn.ne', add_comm]
  rfl

theorem ratio_bounds {d t u : ℝ} (hd : 0 ≤ d) (ht : 0 < t) (hu : u ∈ Icc (0 : ℝ) 1) :
    let r := (t + d * u) / (d + t)
    r ≤ t / (d + t) + u ∧ t / (d + t) + u ≤ 2 * r := by
  have h : 0 < d + t := add_pos_of_nonneg_of_pos hd ht
  have hm := mul_le_of_le_one_right ht.le hu.2
  dsimp only
  rw [div_add' _ _ _ h.ne']
  constructor
  · rw [div_le_div_iff_of_pos_right h]
    linarith only [mul_nonneg ht.le hu.1]
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right h]
  linarith only [hm, mul_nonneg hd hu.1]

theorem ratio_vanishes (hd : ∀ n, 0 ≤ δ n) (ht : ∀ᶠ n in atTop, 0 < t n)
    (hu : ∀ᶠ n in atTop, u n ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun n => (t n + δ n * u n) / (δ n + t n)) atTop (𝓝 0) ↔
      Tendsto (fun n => δ n / t n) atTop atTop ∧ Tendsto u atTop (𝓝 0) := by
  rw [← fraction_vanishes hd ht]
  have hp : ∀ᶠ n in atTop, 0 ≤ t n / (δ n + t n) :=
    ht.mono fun n hn => div_nonneg hn.le (add_nonneg (hd n) hn.le)
  have hm := (ht.and hu).mono fun n hn => ratio_bounds (hd n) hn.1 ⟨hn.2.1.le, hn.2.2⟩
  constructor
  · intro h
    have hh := h.const_mul 2
    rw [mul_zero] at hh
    constructor
    · exact squeeze_zero' hp (by
        filter_upwards [hm, hu] with n hn hv
        exact (le_add_of_nonneg_right hv.1.le).trans hn.2) hh
    exact squeeze_zero' (hu.mono fun _ hn => hn.1.le) (by
      filter_upwards [hm, hp] with n hn ht'
      exact (le_add_of_nonneg_left ht').trans hn.2) hh
  rintro ⟨h, h'⟩
  have ha := h.add h'
  rw [add_zero] at ha
  refine squeeze_zero' ?_ (hm.mono fun _ hn => hn.1) ha
  filter_upwards [ht, hu] with n hn hv
  exact div_nonneg (add_nonneg hn.le (mul_nonneg (hd n) hv.1.le)) (add_nonneg (hd n) hn.le)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
