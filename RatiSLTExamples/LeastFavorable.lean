/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RewardSaddle
import RatiSLTExamples.RareRecords

/-! # A cutoff for unknown latent odds

Take null and direct prior odds equal. One rule attains a sharp lower
bound simultaneously for every deterministic sequence of latent odds
with subpolynomial growth, including zero, constants and moving odds.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set Local ProductModel
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design} {p b : ℝ}
variable {S : ℕ → ℝ} {c : ℝ}

def probePrice (D : Design) (p : ℝ) := priceUnit D (fun _ => 1) p

def leastOdds (D : Design) (p : ℝ) (n : ℕ) := leastPrice p * probePrice D p n

theorem probePrice_eq (hp : 0 < p) (D : Design) (n : ℕ) :
    probePrice D p n =
      Real.sqrt (p / (p + 1)) * (Real.log (time (D n)) / time (D n)) ^ (p / 4) := by
  have ht : 1 < time (D n) := by
    unfold time
    linarith only [strength_nonneg (D n)]
  have hl := Real.log_pos ht
  have hn := time_pos (D n)
  have he : cutoffWidth D (fun _ => 1) n = Real.sqrt (Real.log (time (D n)) / time (D n)) := by
    rw [cutoffWidth, rewardRadius, atomPrecision, atomSize, mul_one, root,
      Real.log_sqrt hn.le, div_div_eq_mul_div, mul_div_cancel₀ _ two_ne_zero]
  unfold probePrice priceUnit
  rw [he, rootOdds_eq (by positivity) hp, Real.sqrt_eq_rpow (Real.log _ / _),
    ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (p / 2) = p / 4 by ring]

theorem subpolynomial_adjusted (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hl : Tendsto (fun n => Real.log (1 + S n) / Real.log (time (D n))) atTop (𝓝 0)) :
    let V := adjustedAtom D (fun _ => 1) S
    DominantAtom D V ∧
    Tendsto (fun n => Real.log (atomSize D V n) / Real.log (atomSize D (fun _ => 1) n))
      atTop (𝓝 1) := by
  apply (equal_odds ht).adjusted hs
  have hh := (hl.const_mul 2).add (log_adjustment ht)
  rw [mul_zero, zero_add] at hh
  simp only [atomSize, mul_one]
  have hu : ∀ᶠ n in atTop, 1 < root (D n) := by
    simpa only [atomSize, mul_one] using
      (equal_odds ht).grows.eventually (eventually_gt_atTop 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [hs, hu] with n hi hn
    exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_right
      (mul_nonneg hi (allowance_pos _).le))) (Real.log_pos hn).le
  filter_upwards [hs, hu] with n hi hn
  have he : adjustment D S n ≤ (1 + S n) * adjustment D (fun _ => 1) n := by
    simp only [adjustment, one_mul]
    linarith only [allowance_pos (D n), hi]
  have hg := Real.log_le_log (adjustment_pos hi D) he
  rw [Real.log_mul (by positivity) (adjustment_pos zero_le_one D).ne'] at hg
  have ha := div_le_div_of_nonneg_right hg (Real.log_pos hn).le
  rw [add_div] at ha
  refine ha.trans_eq ?_
  rw [root, Real.log_sqrt (time_pos _).le, div_div_eq_mul_div, mul_comm _ (2 : ℝ),
    mul_div_assoc]

theorem leastOdds_valid (ht : Tendsto (fun n => strength (D n)) atTop atTop) (hp : 0 < p) :
    (∀ᶠ n in atTop, 0 ≤ leastOdds D p n) ∧
      Tendsto (fun n => Real.log (1 + leastOdds D p n) / Real.log (time (D n))) atTop (𝓝 0) ∧
      Tendsto (fun n => leastOdds D p n / probePrice D p n) atTop (𝓝 (leastPrice p)) := by
  have h := equal_odds ht
  have hh := priceUnit_pos ht h hp
  have hv : Tendsto (leastOdds D p) atTop (𝓝 0) := by
    have hh' := (rootOdds_zero ht h hp).const_mul (leastPrice p)
    rw [mul_zero] at hh'
    exact hh'
  refine ⟨hh.mono fun _ hi => (mul_pos (leastPrice_pos hp) hi).le, ?_, ?_⟩
  · exact ((hv.const_add 1).log (by norm_num)).div_atTop
      (Real.tendsto_log_atTop.comp (time_top (n := id) ht))
  exact tendsto_const_nhds.congr' (hh.mono fun _ hi => (mul_div_cancel_right₀ _ hi.ne').symm)

theorem unknown_odds_guarantee (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hp : 0 < p) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hl : Tendsto (fun n => Real.log (1 + S n) / Real.log (time (D n))) atTop (𝓝 0))
    (hc : c < leastGap p) :
    let Y := fun (n : ℕ) (i : Fin n) => Xs i
    let E := fun _ : ℕ => (1 : ℝ)
    let H := referenceCut D Y E (robustShare p)
    Tendsto (fun n => weightedMean P (H n) (signalReport D Y E S 0 n)) atTop
      (𝓝 (robustShare p)) ∧
    ∀ᶠ n in atTop, c < decisionGap P D Y E S p n (H n) / probePrice D p n := by
  obtain ⟨h, hr⟩ := subpolynomial_adjusted ht hs hl
  have hx := fair_sample hiid D
  exact ⟨(reference_gain hx hd ht h hs (equal_odds ht) hr hp (robustShare_mem hp)).1,
    (robust_guarantee hx hd ht h hs (equal_odds ht) hr hp hc).mono fun _ hh => hh.1⟩

theorem leastOdds_iff (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hp : 0 < p) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hl : Tendsto (fun n => Real.log (1 + S n) / Real.log (time (D n))) atTop (𝓝 0)) :
    let Y := fun (n : ℕ) (i : Fin n) => Xs i
    let E := fun _ : ℕ => (1 : ℝ)
    let H := referenceCut D Y E (robustShare p)
    (Tendsto (fun n => decisionGap P D Y E S p n (H n) / probePrice D p n)
      atTop (𝓝 (leastGap p)) ↔
      Tendsto (fun n => S n / probePrice D p n) atTop (𝓝 (leastPrice p))) ∧
    (Tendsto (fun n => rewardDistance P D Y E S p n / probePrice D p n)
      atTop (𝓝 (leastGap p)) ↔
      Tendsto (fun n => S n / probePrice D p n) atTop (𝓝 (leastPrice p))) := by
  obtain ⟨h, hr⟩ := subpolynomial_adjusted ht hs hl
  have hx := fair_sample hiid D
  exact ⟨robust_sharp_iff hx hd ht h hs (equal_odds ht) hr hp,
    tv_sharp_iff hx hd ht h hs (equal_odds ht) hr hp⟩

theorem leastOdds_attains (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hp : 0 < p) :
    let Y := fun (n : ℕ) (i : Fin n) => Xs i
    let E := fun _ : ℕ => (1 : ℝ)
    let H := referenceCut D Y E (robustShare p)
    let S := leastOdds D p
    Tendsto (fun n => decisionGap P D Y E S p n (H n) / probePrice D p n)
      atTop (𝓝 (leastGap p)) ∧
    Tendsto (fun n => rewardDistance P D Y E S p n / probePrice D p n)
      atTop (𝓝 (leastGap p)) := by
  obtain ⟨hs, hl, hk⟩ := leastOdds_valid ht hp
  have hh := leastOdds_iff hiid hd ht hp hs hl
  exact ⟨hh.1.mpr hk, hh.2.mpr hk⟩

end Rati.SLT.DiscountProbe.Atom
