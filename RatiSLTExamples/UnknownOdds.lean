/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.GuardEquality
import RatiSLTExamples.LeastFavorable

/-! # Equal null and direct weights, unknown latent odds

A single randomized rule gives the optimal guarantee throughout
the adjusted dominant regime, even when the latent odds approach
the boundary of that regime arbitrarily slowly.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set Local ProductModel
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design} {p b : ℝ}
variable {S : ℕ → ℝ} {c : ℝ}

theorem adjusted_growth_iff (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n) :
    Tendsto (atomSize D (adjustedAtom D (fun _ => 1) S)) atTop atTop ↔
      Tendsto (fun n => S n * Real.log (time (D n)) / root (D n)) atTop (𝓝 0) := by
  let U := atomSize D (adjustedAtom D (fun _ => 1) S)
  have hr : Tendsto (fun n => root (D n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (time_top (n := id) ht)
  have hl : Tendsto (fun n => Real.log (time (D n))) atTop atTop :=
    Real.tendsto_log_atTop.comp (time_top (n := id) ht)
  have he (n : ℕ) : (U n)⁻¹ = adjustment D S n / root (D n) := by
    unfold U atomSize adjustedAtom adjustment
    rw [← mul_div_assoc, mul_one, inv_div]
  constructor
  · intro hu
    have hh : Tendsto (fun n => adjustment D S n / root (D n)) atTop (𝓝 0) :=
      hu.inv_tendsto_atTop.congr fun n => he n
    have hv := hh.const_mul 2
    rw [mul_zero] at hv
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    · filter_upwards [hs, hl.eventually (eventually_ge_atTop 0)] with n hn hi
      exact div_nonneg (mul_nonneg hn hi) (root_pos _).le
    filter_upwards [hs] with n hi
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (root_pos _).le
    unfold adjustment allowance
    linarith only [mul_nonneg hi (Real.exp_pos (1 / 2)).le]
  intro hu
  have hh := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hr).add hu
  rw [zero_add] at hh
  have hv : Tendsto (fun n => (U n)⁻¹) atTop (𝓝[>] 0) := by
    have hp : ∀ᶠ n in atTop, 0 < (U n)⁻¹ := hs.mono fun n hn =>
      (he n).symm ▸ div_pos (adjustment_pos hn D) (root_pos _)
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hp⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (hp.mono fun _ hn => hn.le) ?_
    filter_upwards [hs, hl.eventually (eventually_ge_atTop (2 * Real.exp (1 / 2)))] with n hi hn
    rw [he, ← add_div]
    apply div_le_div_of_nonneg_right _ (root_pos _).le
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (show allowance (time (D n)) ≤ Real.log (time (D n)) by
        unfold allowance
        linarith only [hn]) hi)
  simpa only [Function.comp_def, inv_inv] using tendsto_inv_nhdsGT_zero.comp hv

theorem one_log_bound (D : Design) :
    ∀ᶠ n in atTop, Real.log (atomSize D (fun _ => 1) n) ≤ 1 * Real.log (time (D n)) := by
  refine Eventually.of_forall fun n => ?_
  have ht : 1 ≤ time (D n) := by unfold time; linarith only [strength_nonneg (D n)]
  rw [atomSize, mul_one, root, Real.log_sqrt (time_pos _).le, one_mul]
  linarith only [Real.log_nonneg ht]

theorem all_odds_guarantee (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hp : 0 < p) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hl : Tendsto (fun n => S n * Real.log (time (D n)) / root (D n)) atTop (𝓝 0))
    (hc : c < leastGap p) :
    let Y := fun (n : ℕ) (i : Fin n) => Xs i
    let E := fun _ : ℕ => (1 : ℝ)
    let H := guardedCut D Y E p
    ∀ᶠ n in atTop, Retention (H n) ∧
      c < decisionGap P D Y E S p n (H n) / probePrice D p n ∧
      decisionGap P D Y E S p n (H n) ≤ rewardDistance P D Y E S p n := by
  have hg := (adjusted_growth_iff ht hs).mpr hl
  have hx := fair_sample hiid D
  filter_upwards [guarded_guarantee hx hd ht hg hs zero_lt_one (one_log_bound D) hp hc]
    with n hn
  exact ⟨guardedCut_valid (hx n) _ _, hn⟩

theorem all_odds_sharp (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hp : 0 < p) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hl : Tendsto (fun n => S n * Real.log (time (D n)) / root (D n)) atTop (𝓝 0)) :
    let Y := fun (n : ℕ) (i : Fin n) => Xs i
    let E := fun _ : ℕ => (1 : ℝ)
    let H := guardedCut D Y E p
    (Tendsto (fun n => decisionGap P D Y E S p n (H n) / probePrice D p n)
      atTop (𝓝 (leastGap p)) ↔
      Tendsto (fun n => S n / probePrice D p n) atTop (𝓝 (leastPrice p))) ∧
    (Tendsto (fun n => rewardDistance P D Y E S p n / probePrice D p n)
      atTop (𝓝 (leastGap p)) ↔
      Tendsto (fun n => S n / probePrice D p n) atTop (𝓝 (leastPrice p))) := by
  have hg := (adjusted_growth_iff ht hs).mpr hl
  have hx := fair_sample hiid D
  exact ⟨guarded_sharp_iff hx hd ht hg hs zero_lt_one (one_log_bound D) hp,
    distance_sharp_iff hx hd ht hg hs zero_lt_one (one_log_bound D) hp⟩

theorem all_odds_attain (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hp : 0 < p) :
    let Y := fun (n : ℕ) (i : Fin n) => Xs i
    let E := fun _ : ℕ => (1 : ℝ)
    let H := guardedCut D Y E p
    let S := leastOdds D p
    Tendsto (fun n => decisionGap P D Y E S p n (H n) / probePrice D p n)
      atTop (𝓝 (leastGap p)) ∧
    Tendsto (fun n => rewardDistance P D Y E S p n / probePrice D p n)
      atTop (𝓝 (leastGap p)) := by
  obtain ⟨hs, hl, hk⟩ := leastOdds_valid ht hp
  have hg := (subpolynomial_adjusted ht hs hl).1.grows
  have hh := all_odds_sharp hiid hd ht hp hs ((adjusted_growth_iff ht hs).mp hg)
  exact ⟨hh.1.mpr hk, hh.2.mpr hk⟩

end Rati.SLT.DiscountProbe.Atom
