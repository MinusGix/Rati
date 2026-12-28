/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PairedProbes

/-!
# Keeping adjustment size fixed while changing its sign

Compare two experiments using the same magnitudes, the same number of
demonstrations and the same sequence of fair actions at zero reward.
For aligned schedules the posterior can learn at zero while the minimax
risk stays at one. With reversal, reward recovery for every bias depends
only on the strength of the known adjustments.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Intervention

open Rati.Learning SingularLearningTheory MeasureTheory Filter
open scoped Topology

variable {A B D : Design}

/-- Under sign reversal, consistency averaged over all truths is
independent of the strength and shape of the loading schedule. -/
theorem reversed_posterior_iff (ha : ∀ n i, |A n i| ≤ 1) (hb : ∀ n i, |B n i| ≤ 1) :
    Tendsto (fun n => (paired true (ha n) (hb n)).posteriorError) atTop (𝓝 0) ↔
    Tendsto (fun n => strength (B n)) atTop atTop := by
  rw [posteriorError_tendsto_iff]
  simp_rw [reversed_scale]
  constructor
  · intro h
    have ht := (tendsto_atTop_add_const_left _ (-2) h).const_mul_atTop
      (by norm_num : (0 : ℝ) < 2)
    simpa only [neg_add_cancel_left, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using ht
  · exact fun h => tendsto_atTop_add_const_left _ 2
      (h.atTop_div_const (by norm_num : (0 : ℝ) < 2))

theorem reversed_estimator_iff (ha : ∀ n i, |A n i| ≤ 1) (hb : ∀ n i, |B n i| ≤ 1) :
    (∃ est : (n : ℕ) → (Fin n × Bool → Bool) → ℝ, ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
      Tendsto (fun n => (paired true (ha n) (hb n)).risk (est n) x y) atTop (𝓝 0)) ↔
    Tendsto (fun n => strength (B n)) atTop atTop := by
  rw [consistent_iff, ← posteriorError_tendsto_iff]
  exact reversed_posterior_iff ha hb

/-- In the equal-magnitude comparison both signs have the same
consistency threshold at zero. -/
theorem paired_expectedCost_iff (rev : Bool) (hd : ∀ n i, |D n i| ≤ 1) :
    Tendsto (fun n => (paired rev (hd n) (hd n)).expectedCost) atTop (𝓝 0) ↔
    Tendsto (fun n => strength (D n)) atTop atTop := by
  rw [expectedCost_iff]
  simp_rw [paired_total, add_self_div_two]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xs : ℕ → Ω → Bool}

/-- Both arms are indexed by the same stream in consecutive pairs. -/
def pairIndex {n : ℕ} (i : Fin n × Bool) := 2 * i.1.val + if i.2 then 1 else 0

theorem pairIndex_injective (n : ℕ) : Function.Injective (pairIndex (n := n)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  cases a <;> cases b <;> simp [pairIndex] at * <;> omega

omit [IsProbabilityMeasure P] in
theorem paired_sample (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P) (n : ℕ) :
    IsProbeSample P 0 0 (fun i : Fin n × Bool => Xs (pairIndex i)) := by
  refine ⟨fun i => ?_, hiid.indep.precomp (pairIndex_injective n)⟩
  rw [mul_zero]
  exact hiid.measurePreserving _

def pairedCost (rev : Bool) (hd : ∀ n i, |D n i| ≤ 1) (Xs : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :=
  (paired rev (hd n) (hd n)).cost fun i => Xs (pairIndex i) ω

theorem paired_rates (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) :
    HasRateInProbability P (pairedCost false hd Xs)
      (fun n => (Real.log (4 + strength (D n)))⁻¹) ∧
    HasRateInProbability P (pairedCost true hd Xs) (fun n => (4 + strength (D n))⁻¹) := by
  have h (rev) := cost_rate (fun n => paired rev (hd n) (hd n)) (paired_sample hiid)
  constructor
  · refine (h false).of_comparable
      (inv_pos.mpr (by norm_num : (0 : ℝ) < 4))
      (inv_pos.mpr (by norm_num : (0 : ℝ) < 1 / 7)) ?_
    refine Eventually.of_forall fun n => ?_
    have hm := repeated_zeroRate (hd n)
    have hp := (paired false (hd n) (hd n)).zeroRate_pos
    have ht := Real.log_pos (show 1 < 4 + strength (D n) by linarith [strength_nonneg (D n)])
    rw [← mul_inv, ← mul_inv]
    exact ⟨(inv_anti₀ (inv_pos.mpr hp) hm.2).trans_eq (inv_inv _),
      (inv_inv _).symm.le.trans (inv_anti₀ (by positivity) hm.1)⟩
  · have hp : 0 < 2 / Real.log 3 :=
      div_pos (by norm_num) (Real.log_pos (by norm_num))
    refine (h true).of_comparable hp hp (Eventually.of_forall fun n => ?_)
    have hb := strength_nonneg (D n)
    have he : (paired true (hd n) (hd n)).zeroRate =
        2 / Real.log 3 * (4 + strength (D n))⁻¹ := by
      rw [reversed_zeroRate, div_self (by positivity), show (2 : ℝ) + 1 = 3 by norm_num,
        show 2 + strength (D n) / 2 = (4 + strength (D n)) / 2 by ring]
      simp only [div_eq_mul_inv, mul_inv, inv_inv]
      ring
    exact ⟨he.ge, he.le⟩

/-- In fresh batches with any positive decay exponent, every actual
discount tends to the correct one uniformly over all admissible biases. -/
theorem paired_vanishes (rev : Bool) {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y : ℝ, |y| ≤ 1 → ∀ j,
      |(paired rev (batch_bounded hα.le n) (batch_bounded hα.le n)).mismatch y j| ≤ ε := by
  have ht : Tendsto (decay α) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < ε by simpa using hε))]
    with n hn y hy j
  refine (paired_mismatch rev _ _ hy j).trans ?_
  simpa only [batch, add_self_div_two] using hn.le

/-- An invisible bias at the latest discount still allows general
reward recovery when the alternating interventions accumulate. -/
theorem fresh_reversal (ha : ∀ n i, |A n i| ≤ 1) {β : ℝ} (hb : 0 ≤ β) :
    Tendsto (fun n => (paired true (ha n) (batch_bounded hb n)).posteriorError)
      atTop (𝓝 0) ↔ β < 1 / 2 :=
  (reversed_posterior_iff ha (batch_bounded hb)).trans (batch_diverges_iff β)

theorem retained_reversal (ha : ∀ n i, |A n i| ≤ 1) {β : ℝ} (hb : 0 ≤ β) :
    Tendsto (fun n => (paired true (ha n) (cumulative_bounded hb n)).posteriorError)
      atTop (𝓝 0) ↔ β ≤ 1 / 2 :=
  (reversed_posterior_iff ha (cumulative_bounded hb)).trans (cumulative_decay_diverges_iff β)

end Rati.SLT.DiscountProbe.Intervention
