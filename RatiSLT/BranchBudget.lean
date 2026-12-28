/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalScale

/-! # Tail budget for the direct branch inside a mixture

Reserving half of the exponential bound absorbs the possible growth
of the inverse latent evidence on records with large absolute score.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory
open Atom

private theorem half_large (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (k : ℝ) :
    ∀ᶠ n in atTop, atomSize D V n * time (D n) ^ k ≤ Real.exp (middleLimit D V n / 2) := by
  have hw := h.window ht
  filter_upwards [hw.middle_large (4 * k), hw.basic,
    (Real.tendsto_sqrt_atTop.comp hw.narrows).eventually (eventually_ge_atTop 4)]
    with n hh hn hj
  have ht₀ := time_pos (D n)
  have hu := zero_lt_one.trans hn.1
  change atomSize D V n * time (D n) ^ (4 * k) ≤ Real.exp (middleLimit D V n) at hh
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
    Real.log_mul hu.ne' (Real.rpow_pos_of_pos ht₀ _).ne', Real.log_rpow ht₀, Real.log_exp] at hh ⊢
  have hl : 4 * Real.log (atomSize D V n) ≤ middleLimit D V n :=
    mul_le_mul_of_nonneg_right hj (Real.log_pos hn.1).le
  linarith only [hl, hh, Real.log_pos hn.1]

theorem branch_budget (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hp : 0 ≤ p) :
    ∀ᶠ n in atTop, V n * time (D n) ^ 3 ≤
      directEstimate D V p n * (Real.exp (middleLimit D V n / 2) / time (D n)) := by
  have hw := h.window ht
  filter_upwards [hw.basic, hw.clock, half_large ht h ((p + 1) / 2 + 5),
    (time_top (n := id) ht).eventually (eventually_ge_atTop (p + 1)),
    (Real.tendsto_log_atTop.comp h.grows).eventually (eventually_ge_atTop 1)]
    with n hn hc hm hp' hb
  let t := time (D n)
  have hj := zero_lt_one.trans hn.2.1
  have ht₀ : 0 < t := time_pos (D n)
  have ht₁ : 1 ≤ t := hn.2.2.1.le
  have h₁ : atomPrecision D V n ≤ t := (le_mul_of_one_le_right hj.le hb).trans_eq hc.symm
  have h₂ : 1 ≤ directEstimate D V p n * (t * t ^ ((p + 1) / 2)) :=
    (momentScale_bound hj h₁ hp).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hp' (Real.rpow_nonneg ht₀.le _)) (momentScale_pos hj hp).le)
  have hv := hn.2.2.2
  have hv' : V n ≤ atomSize D V n :=
    le_mul_of_one_le_left hv.le (Real.one_le_sqrt.mpr ht₁)
  refine (mul_le_mul_of_nonneg_right hv' (pow_nonneg ht₀.le 3)).trans ?_
  have hu := zero_lt_one.trans hn.1
  refine (le_mul_of_one_le_left (by positivity) h₂).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((le_div_iff₀ ht₀).mpr ?_) (momentScale_pos hj hp).le
  refine le_trans (le_of_eq ?_) hm
  change t * t ^ ((p + 1) / 2) * (atomSize D V n * t ^ 3) * t =
    atomSize D V n * t ^ ((p + 1) / 2 + 5)
  rw [Real.rpow_add ht₀, Real.rpow_ofNat]
  ring

end Rati.SLT.DiscountProbe.Local
