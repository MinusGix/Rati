/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BranchBudget
import RatiSLT.BranchMoment
import RatiSLT.FactorFloor
import RatiSLT.SignalEnvelope

/-! # The direct component between two simpler posteriors

At the adjusted odds the direct-only report is a lower bound.
A logarithmic relaxation gives an upper bound with a tail error
independent of the latent odds.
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

def branchReport (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (R S : ℕ → ℝ) (p : ℝ) (n : ℕ) (ω : Ω) :=
  branchMoment (R n) (S n) p (likelihood (D n) (fun i => Y n i ω))

def branchWeight (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (R S : ℕ → ℝ) (p : ℝ) (n : ℕ) (ω : Ω) := R n * branchReport D Y R S p n ω

private theorem branch_tail {ι : Type*} [Fintype ι] {d : ι → ℝ} {r v ρ C M : ℝ}
    (ht : 30 ≤ time d) (ha : allowance (time d) ≤ time d) (hv : 0 ≤ v)
    (hρ : 0 ≤ ρ) (he : v * (1 + ρ * allowance (time d)) = r) (hp : 0 ≤ p)
    (hc : 0 ≤ C) (hb : v * time d ^ 3 ≤ C * (Real.exp (M / 2) / time d))
    {a : ι → Bool} (hz : M ≤ tilt d a ^ 2 / 4) :
    r * branchMoment r ρ p (likelihood d a) ≤ C * (Real.exp (tilt d a ^ 2 / 4) / time d) := by
  have ht₀ := time_pos d
  have hr : 0 ≤ r := he ▸ mul_nonneg hv (add_nonneg zero_le_one
    (mul_nonneg hρ (allowance_pos _).le))
  let w := v * time d ^ 3 * Real.exp (tilt d a ^ 2 / 8)
  have hw : 0 ≤ w := by unfold w; positivity
  have hh : r ≤ w * (1 + ρ * factor (likelihood d a)) := by
    rw [← he]
    simpa only [w, mul_assoc] using
      mul_le_mul_of_nonneg_left (factor_exp_floor ht ha a hρ) hv
  have hi := continuous_likelihood d a
  have hj := likelihood_pos d a
  refine (branch_upper hi hj hr hρ hp hw hh).trans ((scaled_le hi hj hp hw).trans ?_)
  refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, div_mul_eq_mul_div, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith only [hz])) ht₀.le) hc

omit [MeasurableSpace Ω] in
theorem branch_envelope (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 ≤ p)
    (he : ∀ᶠ n in atTop, V n * (1 + S n * allowance (time (D n))) = R n)
    (Y : (n : ℕ) → Fin n → Ω → Bool) :
    ∀ᶠ n in atTop, ∀ ω,
      directWeight D Y V p n ω ≤ branchWeight D Y R S p n ω ∧
      branchWeight D Y R S p n ω ≤ directWeight D Y (relaxedOdds D V) p n ω +
        outsideWeight D Y V p n ω := by
  have ht' := time_top (n := id) ht
  filter_upwards [he, (h.window ht).basic, hs, ht.eventually (eventually_ge_atTop 1),
    branch_budget ht h hp, middle_factor hd ht h, ht'.eventually (eventually_ge_atTop 30),
    (allowance_zero.comp ht').eventually (gt_mem_nhds zero_lt_one),
    (Real.tendsto_log_atTop.comp h.grows).eventually (eventually_ge_atTop 1)]
    with n hn hb hi ht₁ hm hk ht₂ ha hl ω
  let a := fun i => Y n i ω
  have hv := hb.2.2.2
  have hr : 0 ≤ R n := hn ▸ mul_nonneg hv.le
    (add_nonneg zero_le_one (mul_nonneg hi (allowance_pos _).le))
  have hw : 0 ≤ relaxedOdds D V n := mul_nonneg hv.le (zero_le_one.trans hl)
  have hc := continuous_likelihood (D n) a
  have hf := likelihood_pos (D n) a
  have ht₀ := time_pos (D n)
  have hp' : 0 < directEstimate D V p n := momentScale_pos (zero_lt_one.trans hb.2.1) hp
  constructor
  · refine branch_lower hc hf hr hi hp hv.le (le_trans ?_ hn.le)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (factor_upper (hd n) ht₁ a) hi)) hv.le
  rcases le_total (tilt (D n) a ^ 2 / 4) (middleLimit D V n) with hz | hz
  · exact le_add_of_le_of_nonneg (branch_upper hc hf hr hi hp hw
      (hn.symm.trans_le (relaxed_bound hv.le hi hl (hk a hz))))
      (mul_nonneg hp'.le (div_nonneg (Real.exp_pos _).le ht₀.le))
  have ha' : allowance (time (D n)) ≤ time (D n) := by
    change (1 + 2 * allowance (time (D n))) / time (D n) < 1 at ha
    linarith only [(div_lt_one ht₀).mp ha, ht₀]
  exact le_add_of_nonneg_of_le (scaledMoment_nonneg _ _ hw _)
    (branch_tail ht₂ ha' hv.le hi hn hp hp'.le hm hz)

end Rati.SLT.DiscountProbe.Local
