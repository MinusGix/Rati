/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EmpiricalAlignment
import RatiSLTExamples.DecisionCounts

/-! # Two prices for one decision

At a matched pair of prices, count every tie and every disagreement.
Their total share vanishes uniformly in the choice of cutoff, by
information under feedback and by count for subcritical powers.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
open Rati.Learning.Occupation ProbabilityTheory Local Real
variable {f g : ℝ → ℝ} {w Z A R : ℕ → ℝ} {a b : ℝ}
open NormalBand
variable {α : ℝ}

/-- Either the two strict decisions differ or at least one price breaks even. -/
def splitPrice (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (a : ℝ) (i : ℕ) :=
  let t := H.timePath X i ω
  let x := (1 + a ^ 2) / t
  let y := latentPrice t (logShift a)
  (H.directPath X i ω ≤ x ∧ y ≤ H.latentPath X i ω) ∨
    (H.latentPath X i ω ≤ y ∧ x ≤ H.directPath X i ω)

theorem splitPrice_iff (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (a : ℝ) (i : ℕ) :
    H.splitPrice X ω a i ↔
      (H.directLevel X ω i ≤ 1 + a ^ 2 ∧ logShift a ≤ H.latentLevel X ω i) ∨
      (H.latentLevel X ω i ≤ logShift a ∧ 1 + a ^ 2 ≤ H.directLevel X ω i) := by
  simp only [splitPrice, ← not_lt, lt_direct_level, latent_lt_level, lt_latent_level,
    direct_lt_level]

theorem matched_prices (hw : Weights w) (he : UniformRare w (H.misaligned X ω)) :
    UniformRare w (H.splitPrice X ω) := by
  apply he.eventually_mono hw
  exact Eventually.of_forall fun i a hi => by
    rw [splitPrice_iff] at hi
    simp only [misaligned, Aligned, sq_abs, logShift_report.abs]
    rcases hi with hi | hi <;> rintro (h | h)
    · exact hi.2.not_gt h.2.2
    · exact hi.1.not_gt h.2.1
    · exact hi.2.not_gt h.2.1
    exact hi.1.not_gt h.2.2

theorem power_dominates (ha : α ∈ Ico (0 : ℝ) (1 / 2)) (X : ℕ → Ω → Bool) (ω : Ω)
    (i n : ℕ) (hi : i < n) :
    Occupation.count i * mass ((powerPlan α).infoStep X ω) n ≤
      1 / (1 - 2 * α) * ((powerPlan α).infoStep X ω i * mass Occupation.count n) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Occupation.count, one_mul, mass_count, info_mass, power_time, add_sub_cancel_left]
  refine (cumulative_le_power ha.1 ha.2 (Nat.succ_pos j)).trans ?_
  rw [← strength_batch_decay _ (Nat.succ_pos j), strength_batch, mul_comm,
    div_eq_inv_mul, one_div]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (power_decreasing ha.1 X ω (Nat.le_of_lt_succ hi)) (Nat.cast_nonneg _))
    (inv_nonneg.mpr (by linarith only [ha.2]))

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.ae_matched (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω → UniformRare (H.infoStep X ω) (H.splitPrice X ω) := by
  filter_upwards [hx.ae_supported hb, hx.ae_aligned hb] with ω hh he ht
  exact matched_prices (hh ht).info_weights.toWeights (he ht)

theorem power_aligned (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P)
    (ha : α ∈ Ico (0 : ℝ) (1 / 2)) :
    ∀ᵐ ω ∂P, UniformRare Occupation.count ((powerPlan α).misaligned X ω) := by
  filter_upwards [power_supported hiid (Ico_subset_Icc_self ha),
    (follows_fair hiid _).ae_aligned (power_bounded ha.1)] with ω h he
  exact (he (power_grows ha.2.le X ω)).transfer h.info_weights.toWeights
    (h.counts (power_decreasing ha.1 X ω)).toWeights
    (one_div_pos.mpr (by linarith only [ha.2]))
    (Eventually.of_forall fun n i hi => power_dominates ha X ω i n hi)

theorem power_matched (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P)
    (ha : α ∈ Ico (0 : ℝ) (1 / 2)) :
    ∀ᵐ ω ∂P, UniformRare Occupation.count ((powerPlan α).splitPrice X ω) := by
  filter_upwards [power_supported hiid (Ico_subset_Icc_self ha), power_aligned hiid ha] with ω h he
  exact matched_prices (h.counts (power_decreasing ha.1 X ω)).toWeights he

theorem power_empirical (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P)
    (ha : α ∈ Ico (0 : ℝ) (1 / 2)) :
    ∀ᵐ ω ∂P,
      let H := powerPlan α
      EmpiricalComparison Occupation.count (H.directLevel X ω) (H.latentLevel X ω) ∧
      EmpiricalComparison Occupation.count (H.latentLevel X ω) (H.directLevel X ω) := by
  filter_upwards [power_supported hiid (Ico_subset_Icc_self ha), power_aligned hiid ha] with ω h he
  exact empirical_alignment (h.counts (power_decreasing ha.1 X ω)).toWeights he

end Rati.SLT.DiscountProbe.ProbePlan
