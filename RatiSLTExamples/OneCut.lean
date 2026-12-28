/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ThresholdCriterion
import RatiSLTExamples.UnknownOdds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # When does a single cutoff protect against all latent odds?

Equal prior weights on the null and direct branches give a condition
on the power alone. All powers at least one pass. Powers up to and
including one quarter fail, even allowing randomized tie breaking.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set Local ProductModel
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design} {p b : ℝ}
variable {S : ℕ → ℝ} {c : ℝ}

theorem large_power_cut (hp : 1 ≤ p) : 2 * robustShare p ^ 2 < p := by
  have hp₀ := zero_lt_one.trans_le hp
  have hb := robustShare_mem hp₀
  rcases le_total 2 p with h | h
  · have hh := pow_lt_pow_left₀ hb.2 hb.1.le (by decide : 2 ≠ 0)
    linarith only [hh, h]
  have hm := (balancedWeight_spec hp₀).1
  have ht : robustShare p < bestShare (gainCurve p 0) :=
    bestShare_anti hp₀ (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hm) hm.1
  rw [best_power hp₀, separatingShare, add_sub_cancel_right] at ht
  have hi : (p + 1)⁻¹ ≤ (2 : ℝ)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by norm_num)).mpr (by linarith)
  have he := Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < (p + 1)⁻¹)
    (hi.trans (by norm_num)) (show (2 : ℝ)⁻¹ ≤ p⁻¹ from
      (inv_le_inv₀ zero_lt_two hp₀).mpr h)
  have hq := pow_lt_pow_left₀ (ht.trans_le he) hb.1.le (by decide : 2 ≠ 0)
  rw [← Real.rpow_two (_ ^ (_ : ℝ)), ← Real.rpow_mul (by positivity),
    inv_mul_cancel₀ two_ne_zero, Real.rpow_one] at hq
  linarith only [hq, hp, hi]

theorem small_power_cut (hp : 0 < p) (hl : p ≤ 1 / 4) : p < 2 * robustShare p ^ 2 := by
  have hm := (balancedWeight_spec hp).1
  have ht : Real.exp (-1) < robustShare p := best_gt_entropy hp ⟨hm.1.le, hm.2⟩
  have he : (4 : ℝ) / 11 < Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ (by norm_num) (Real.exp_pos _)]
    linarith only [Real.exp_one_lt_d9]
  have hh := pow_lt_pow_left₀ (he.trans ht) (by norm_num) (by decide : 2 ≠ 0)
  linarith only [hl, hh]

theorem equal_size (D : Design) (n : ℕ) :
    Real.log (atomSize D (fun _ => 1) n) = 1 / 2 * Real.log (time (D n)) := by
  rw [atomSize, mul_one, root, Real.log_sqrt (time_pos _).le]
  ring

theorem one_cut_iff (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hp : 0 < p) :
    let Y := fun (n : ℕ) (i : Fin n) => Xs i
    let E := fun _ : ℕ => (1 : ℝ)
    (∃ U, ThresholdGuarantee P D Y E p U) ↔ 2 * robustShare p ^ 2 ≤ p := by
  have he : Tendsto (fun n => Real.log (atomSize D (fun _ => 1) n) /
      Real.log (time (D n))) atTop (𝓝 (1 / 2)) := by
    refine tendsto_const_nhds.congr fun n => ?_
    have ht' : 1 < time (D n) := by unfold time; linarith only [strength_nonneg (D n)]
    rw [equal_size, mul_div_cancel_right₀ _ (Real.log_pos ht').ne']
  apply (single_threshold_iff_limit (fair_sample hiid D) hd ht (equal_odds ht) hp he).trans
  constructor <;> intro h <;> linarith only [h]

theorem one_cut_large (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hp : 1 ≤ p) :
    let Y := fun (n : ℕ) (i : Fin n) => Xs i
    let E := fun _ : ℕ => (1 : ℝ)
    ThresholdGuarantee P D Y E p (referenceCut D Y E (robustShare p)) := by
  apply fixed_threshold (fair_sample hiid D) hd ht (equal_odds ht) (zero_lt_one.trans_le hp)
    (K := 1 / 2) (Eventually.of_forall fun n => (equal_size D n).le)
  linarith only [large_power_cut hp]

theorem one_cut_small (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hp : 0 < p) (hl : p ≤ 1 / 4) :
    let Y := fun (n : ℕ) (i : Fin n) => Xs i
    let E := fun _ : ℕ => (1 : ℝ)
    ¬ ∃ U, ThresholdGuarantee P D Y E p U :=
  fun he => (small_power_cut hp hl).not_ge ((one_cut_iff hiid hd ht hp).mp he)

theorem one_cut_sharp (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hp : 0 < p) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hl : Tendsto (fun n => S n * Real.log (time (D n)) / root (D n)) atTop (𝓝 0))
    (hw : 2 * robustShare p ^ 2 ≤ p) (hc : c < leastGap p) :
    let Y := fun (n : ℕ) (i : Fin n) => Xs i
    let E := fun _ : ℕ => (1 : ℝ)
    let H := safeCut D Y E p
    (∀ᶠ n in atTop, c < decisionGap P D Y E S p n (H n) / probePrice D p n) ∧
    (Tendsto (fun n => decisionGap P D Y E S p n (H n) / probePrice D p n)
      atTop (𝓝 (leastGap p)) ↔
      Tendsto (fun n => S n / probePrice D p n) atTop (𝓝 (leastPrice p))) := by
  have hg := (adjusted_growth_iff ht hs).mpr hl
  have hx := fair_sample hiid D
  have hh := fits_of_bound hp (K := 1 / 2)
    (Eventually.of_forall fun n => (equal_size D n).le) (by linarith only [hw])
  exact ⟨(safe_guarantee hx hd ht hg hs hp hh hc).mono fun _ hi => hi.1,
    safe_sharp_iff hx hd ht hg hs hp hh⟩

end Rati.SLT.DiscountProbe.Atom
