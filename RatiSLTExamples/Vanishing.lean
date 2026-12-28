/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeDesign
import RatiSLTExamples.Irrationality

/-!
# When a vanishing discount mismatch still identifies the reward

At reward x = 0 all observed actions are fair. A design d specifies a
known multiplier for each action. The discount can be fully specified
by d, or it can be 1/2 - dᵢ y/4 for one additional latent scalar y.
The learner observes the multipliers in both cases.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe

open Rati.Learning SingularLearningTheory MeasureTheory Filter ProbeRates
open scoped ENNReal Topology

/-- A deterministic triangular array. The learner knows the entire row. -/
abbrev Design := (n : ℕ) → Fin n → ℝ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design}

/-- Known mismatch. The second coordinate of the prior integrates out. -/
def knownCost (D : Design) (Xs : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :=
  designCost volume box (fun w => w 0 ^ 2) (fun w => w 0)
    (D n) (fun i => Xs i ω)

/-- There is one unknown amplitude y shared by all mismatch levels. -/
def latentCost (D : Design) (Xs : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :=
  designCost volume box (fun w => w 0 ^ 2) (fun w => w 0 * w 1)
    (D n) (fun i => Xs i ω)

/-- The latent-signal likelihood is the policy of the original shaped
MDP, with the discount mismatch attenuated by d. -/
theorem attenuated_policy (w : W) (hw : w ∈ box) {d : ℝ} (hd : |d| ≤ 1)
    (s : Bool) :
    ∃ h : |d * w 1| ≤ 1, (planner (d * w 1)).fixedPointPolicy (planner_lipschitz h)
      (valid_discount h).2 (world.pbrs (potential (w 0))) s = choice (d * (w 0 * w 1)) := by
  have h : |d * w 1| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_coord_le hw 1)).trans hd
  exact ⟨h, (fixedPointPolicy_eq_choice _ h s).trans (by rw [mul_left_comm])⟩

omit [IsProbabilityMeasure P] in
theorem fair_sample (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P) (D : Design) (n : ℕ) :
    IsProbeSample P (D n) 0 (fun i => Xs i) := by
  refine ⟨fun i => ?_, hiid.indep.precomp Fin.val_injective⟩
  rw [mul_zero]
  exact hiid.measurePreserving i

private theorem square_rate (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (f : W → ℝ) (hf : Measurable f) (hb : ∀ w ∈ box, |f w| ≤ 1)
    {l m l' m' : ℝ} (h : HasLLCExponentsOn (prior 0) box (fun w => f w ^ 2) l m)
    (h' : HasLLCExponentsOn (prior 2) box (fun w => f w ^ 2) l' m') :
    HasRateInProbability P (fun n ω =>
      designCost volume box (fun w => w 0 ^ 2) f (D n) (fun i => Xs i ω))
      (fun n => (2 + strength (D n)) ^ (l - l') *
        Real.log (2 + strength (D n)) ^ (m' - m)) := by
  rw [prior_zero] at h
  rw [prior_two] at h'
  refine designCost_rate (u := 0) (f := f) (by simp) ?_ ?_
    box_measurable (by fun_prop) (fun _ _ => sq_nonneg _) hf hb
    (prior_zero ▸ prior_finite (a := 0) le_rfl)
    (prior_two ▸ prior_finite (a := 2) (by norm_num)) hd (fair_sample hiid D)
  · simpa only [sub_zero] using h
  · simpa only [sub_zero] using h'

theorem knownCost_rate (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) :
    HasRateInProbability P (knownCost D Xs) (fun n => (2 + strength (D n))⁻¹) := by
  have h := square_rate hiid hd (fun w => w 0) (by fun_prop) (fun _ hw => abs_coord_le hw 0)
    (xSq_exponents (a := 0) le_rfl) (xSq_exponents (a := 2) (by norm_num))
  norm_num [Real.rpow_neg_one] at h
  exact h

theorem latentCost_rate (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) :
    HasRateInProbability P (latentCost D Xs)
      (fun n => (Real.log (2 + strength (D n)))⁻¹) := by
  have h := square_rate hiid hd (fun w => w 0 * w 1) (by fun_prop) (fun _ hw => abs_prod_le hw)
    (l := 1/2) (m := 2) (l' := 1/2) (m' := 1)
    (by simp only [mul_pow]; exact base_plain)
    (by simp only [mul_pow]; exact base_weighted)
  norm_num [Real.rpow_neg_one] at h
  exact h

private theorem inv_tendsto_iff {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) :
    Tendsto (fun n => (r n)⁻¹) atTop (𝓝 0) ↔ Tendsto r atTop atTop := by
  refine ⟨fun h => ?_, fun h => h.inv_tendsto_atTop⟩
  have h' : Tendsto (fun n => (r n)⁻¹) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall fun n => inv_pos.mpr (hr n)⟩
  simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp h'

private theorem scale_tendsto_iff (D : Design) :
    Tendsto (fun n => 2 + strength (D n)) atTop atTop ↔
      Tendsto (fun n => strength (D n)) atTop atTop := by
  constructor
  · intro h
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [h.eventually (eventually_ge_atTop (2 + b))] with n hn
    exact le_of_add_le_add_left hn
  · exact tendsto_atTop_mono (fun n => le_add_of_nonneg_left (by norm_num))

/-- Necessary and sufficient condition for learning a reward at zero
when the sequence of discount mismatches is known. -/
theorem knownCost_consistent_iff (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) :
    TendstoInMeasure P (knownCost D Xs) atTop (fun _ => 0) ↔
      Tendsto (fun n => strength (D n)) atTop atTop := by
  have hp (n : ℕ) : 0 < 2 + strength (D n) := add_pos_of_pos_of_nonneg (by norm_num)
    (strength_nonneg _)
  rw [(knownCost_rate hiid hd).tendstoInMeasure_zero_iff
    (Eventually.of_forall fun n => (inv_pos.mpr (hp n)).le),
    inv_tendsto_iff hp, scale_tendsto_iff]

/-- The unknown amplitude slows contraction but leaves the threshold
unchanged at the crossing of the two optimal axes. -/
theorem latentCost_consistent_iff (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) :
    TendstoInMeasure P (latentCost D Xs) atTop (fun _ => 0) ↔
      Tendsto (fun n => strength (D n)) atTop atTop := by
  have ht (n : ℕ) : 1 < 2 + strength (D n) :=
    lt_of_lt_of_le (by norm_num) (le_add_of_nonneg_right (strength_nonneg _))
  have hp (n : ℕ) := Real.log_pos (ht n)
  rw [(latentCost_rate hiid hd).tendstoInMeasure_zero_iff
    (Eventually.of_forall fun n => (inv_pos.mpr (hp n)).le),
    inv_tendsto_iff hp, ← scale_tendsto_iff]
  exact ⟨tendsto_atTop_mono (fun n => Real.log_le_self (zero_le_one.trans (ht n).le)),
    fun h => Real.tendsto_log_atTop.comp h⟩

end Rati.SLT.DiscountProbe
