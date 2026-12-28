/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ReportCrossing
import RatiSLT.BranchContrast
import RatiSLTExamples.RareRecords

/-! # Crossing of the absolute and squared reward shares

Prior weights are 1 : 1 : 1 - √(log t / t). For the same design
and odds, the ordering of the two shares changes between two fixed
cutoffs of normalized score. Both differences have order log t / t.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set Local ProductModel
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design}

def nearOdds (D : Design) (n : ℕ) := 1 - √(Real.log (time (D n)) / time (D n))

theorem nearOdds_mem (D : Design) (n : ℕ) : nearOdds D n ∈ Ioc (0 : ℝ) 1 := by
  have ht := time_pos (D n)
  have hh : Real.log (time (D n)) / time (D n) < 1 :=
    (div_lt_one ht).mpr (by linarith only [Real.log_le_sub_one_of_pos ht])
  exact ⟨sub_pos.mpr ((Real.sqrt_lt' zero_lt_one).mpr (by simpa only [one_pow] using hh)),
    sub_le_self _ (Real.sqrt_nonneg _)⟩

theorem nearOdds_limit (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    Tendsto (nearOdds D) atTop (𝓝 1) := by
  have hh := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (time_top (n := id) ht)).sqrt.const_sub 1
  rw [Real.sqrt_zero, sub_zero] at hh
  exact hh

theorem nearOdds_adjusted (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    let V := adjustedAtom D (fun _ => 1) (nearOdds D)
    DominantAtom D V ∧
    Tendsto (fun n => (1 - nearOdds D n) / cutoffWidth D V n) atTop (𝓝 1) := by
  intro V
  have h := equal_odds ht
  have hv : Tendsto (fun n => Real.log (adjustment D (nearOdds D) n) /
      Real.log (atomSize D (fun _ => 1) n)) atTop (𝓝 0) := by
    simp only [atomSize, mul_one]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (log_adjustment ht) ?_ ?_
    · filter_upwards [h.grows.eventually (eventually_gt_atTop 1)] with n hn
      simp only [atomSize, mul_one] at hn
      exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_right
        (mul_nonneg (nearOdds_mem D n).1.le (allowance_pos _).le))) (Real.log_pos hn).le
    filter_upwards [h.grows.eventually (eventually_gt_atTop 1)] with n hn
    simp only [atomSize, mul_one] at hn
    exact div_le_div_of_nonneg_right (Real.log_le_log
      (adjustment_pos (nearOdds_mem D n).1.le D)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (nearOdds_mem D n).2
        (allowance_pos _).le))) (Real.log_pos hn).le
  obtain ⟨hm, hl⟩ := h.adjusted (Eventually.of_forall fun n => (nearOdds_mem D n).1.le) hv
  refine ⟨hm, ?_⟩
  have hh := (hl.inv₀ one_ne_zero).sqrt
  rw [inv_one, Real.sqrt_one] at hh
  refine hh.congr' ?_
  filter_upwards [hm.grows.eventually (eventually_gt_atTop 1)] with n hn
  have h₀ := time_pos (D n)
  have hj : 0 < Real.log (atomSize D V n) := Real.log_pos hn
  change √(Real.log (atomSize D V n) / Real.log (root (D n) * 1))⁻¹ =
    (1 - (1 - √(Real.log (time (D n)) / time (D n)))) / √(2 / (time (D n) /
      Real.log (atomSize D V n)))
  rw [mul_one, root, Real.log_sqrt h₀.le, inv_div, sub_sub_cancel,
    ← Real.sqrt_div (div_nonneg (Real.log_nonneg (by
      have := strength_nonneg (D n); unfold time; linarith)) h₀.le)]
  congr 1
  field_simp

def powerShare (P : Measure Ω) (D : Design) (Xs : ℕ → Ω → Bool) (n : ℕ) (p b : ℝ) :=
  let Y := fun (n : ℕ) (i : Fin n) => Xs i
  let V := adjustedAtom D (fun _ => 1) (nearOdds D)
  massShare P (fullReport D Y (fun _ => 1) (nearOdds D) p n) (eventScore D Y V n (b ^ 2))

theorem power_crossing_limit (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    let V := adjustedAtom D (fun _ => 1) (nearOdds D)
    Tendsto (fun n => (powerShare P D Xs n 2 b - powerShare P D Xs n 1 b) /
      cutoffWidth D V n ^ 2) atTop (𝓝 (b * (1 - b) * (1 - 2 * b) / 6)) := by
  intro V
  obtain ⟨hm, hl⟩ := nearOdds_adjusted ht
  have hs := Eventually.of_forall (f := atTop) fun n => (nearOdds_mem D n).1.le
  have hv : Tendsto (fun n => (1 - nearOdds D n) / cutoffWidth D V n ^ ((2 : ℝ) - 1))
      atTop (𝓝 1) := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using hl
  have hh := reward_power_boundary (fair_sample hiid D) hd ht hm hs zero_lt_one
    (show (1 : ℝ) < 2 by norm_num) (nearOdds_limit ht) hv hb
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num, Real.rpow_two,
    Real.rpow_ofNat, show (1 : ℝ) / (2 * 1) * (b - b ^ 2) - (2 - 1) / (3 * 1) * (b - b ^ 3) =
      b * (1 - b) * (1 - 2 * b) / 6 by ring] at hh
  simpa only [Real.rpow_two, powerShare, V] using hh

theorem power_crossing (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    ∀ᶠ n in atTop,
      powerShare P D Xs n 1 (1 / 4) < powerShare P D Xs n 2 (1 / 4) ∧
      powerShare P D Xs n 2 (3 / 4) < powerShare P D Xs n 1 (3 / 4) := by
  have h₁ := power_crossing_limit hiid hd ht
    (show (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
  have h₂ := power_crossing_limit hiid hd ht
    (show (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
  filter_upwards [h₁.eventually (lt_mem_nhds (a := 0) (by norm_num)),
    h₂.eventually (gt_mem_nhds (a := 0) (by norm_num))] with n hl hh
  exact ⟨lt_of_not_ge fun he => hl.not_ge
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (sq_nonneg _)),
    lt_of_not_ge fun he => hh.not_ge (div_nonneg (sub_nonneg.mpr he) (sq_nonneg _))⟩

/-- In increasing score order, the ratio is above its reference value,
below, then above again on three regions of positive probability. -/
theorem power_ratio_dip (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    let Y := fun (n : ℕ) (i : Fin n) => Xs i
    let V := adjustedAtom D (fun _ => 1) (nearOdds D)
    ∀ᶠ n in atTop,
      let Z := scorePosition D Y (atomSize D V) n
      let f := fullReport D Y (fun _ => 1) (nearOdds D) 1 n
      let g := fullReport D Y (fun _ => 1) (nearOdds D) 2 n
      let m := (∫ x, g x ∂P) / (∫ x, f x ∂P)
      0 < P {x | Z x ≤ 1 / 16 ∧ m < g x / f x} ∧
      0 < P {x | Z x ∈ Ioc (1 / 16) (9 / 16) ∧ g x / f x < m} ∧
      0 < P {x | 9 / 16 < Z x ∧ m < g x / f x} := by
  intro Y V
  have hx := fair_sample hiid D
  have hz := (score_tracks hx hd ((nearOdds_adjusted ht).1.window ht)
    id (Set.univ : Set ℝ)).measurable
  filter_upwards [power_crossing hiid hd ht] with n hn
  have hs := (nearOdds_mem D n).1.le
  have hf := reward_weight (D := D) (Y := Y) (R := fun _ => 1) (S := nearOdds D)
    (hx n) zero_le_one hs zero_le_one
  have hg := reward_weight (D := D) (Y := Y) (R := fun _ => 1) (S := nearOdds D)
    (hx n) zero_le_one hs zero_le_two
  have h₁ := hf.crossing hg
    (fun x => (fullMoment_mem (continuous_likelihood _ _) (likelihood_pos _ _)
      hs zero_lt_one zero_le_one).1)
    (fun x => (fullMoment_mem (continuous_likelihood _ _) (likelihood_pos _ _)
      hs zero_lt_two zero_le_one).1)
    (hz n) (a := (1 / 4) ^ 2) (b := (3 / 4) ^ 2) (by norm_num) hn.1 hn.2
  rw [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num, show (3 / 4 : ℝ) ^ 2 = 9 / 16 by norm_num] at h₁
  exact h₁

end Rati.SLT.DiscountProbe.Atom
