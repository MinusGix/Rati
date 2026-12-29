/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MovingEndpoints
import RatiSLT.FairGrowth
import RatiSLT.StagedStream
import RatiSLT.TailTargets

/-! # Near-stationary schedules that explore both prior tail extremes

Choose the signal before any data are drawn. Only the requirement of
infinite information under fair actions is imposed on the bounded
probing rule, which may depend on the observed record.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open ProductModel ProductModel.Edge ScaleIdentity SignRule Tail
open scoped ENNReal Topology

variable {H : ProbePlan} {μ : Measure ℝ} {a b r p u σ ε : ℝ}
  {U V : ℕ → ℝ} {g : ℝ → ℝ} {j : ℕ} {s : Stream}

/-- Positive magnitudes increasing to a boundary within a given tolerance. -/
structure FromBelow (U : ℕ → ℝ) (r ε : ℝ) : Prop where
  mono : Monotone U
  within : ∀ i, U i ∈ Ioo (max 0 (r - ε)) r
  limit : Tendsto U atTop (𝓝 r)

theorem FromBelow.variation (h : FromBelow U r ε) (hσ : |σ| = 1) :
    ∃ c < ε, HasSum (fun i => |σ * U (i + 1) - σ * U i|) c := by
  refine ⟨r - U 0, sub_lt_comm.mp ((le_max_right _ _).trans_lt (h.within 0).1), ?_⟩
  have he (i : ℕ) : |σ * U (i + 1) - σ * U i| = U (i + 1) - U i := by
    rw [← mul_sub, abs_mul, hσ, one_mul, abs_of_nonneg (sub_nonneg.mpr (h.mono (Nat.le_succ _)))]
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => abs_nonneg _) _).mpr
  simp_rw [he, Finset.sum_range_sub]
  exact h.limit.sub_const _

def driftLaw (H : ProbePlan) (V : ℕ → ℝ) :=
  (H.varying (fixed V)).actionLaw 1

instance (H : ProbePlan) (V : ℕ → ℝ) : IsProbabilityMeasure (H.driftLaw V) := by
  unfold driftLaw
  infer_instance

theorem follows_drift (H : ProbePlan) (V : ℕ → ℝ) :
    Follows (H.driftLaw V) (H.varying (fixed V)) 1 coord :=
  follows_actionLaw _ _

theorem fixed_driftLaw (d V : ℕ → ℝ) :
    (fixed d).driftLaw V = streamLaw (fun i => d i * V i) := by
  change (fixed (fun i => d i * V i)).actionLaw 1 = _
  simp only [fixed_actionLaw, mul_one]

def nearTail (H : ProbePlan) (μ : Measure ℝ) (U : ℕ → ℝ) (j : ℕ) : Events :=
  fun _ a => |probability μ (likelihood (H.probes a) a) -
    report μ (U j) positiveReward.chance 0| < bandError j

variable [IsFiniteMeasure μ] (hμ : μ ProductModel.unitInterval ≠ 0)
  (hb : H.Bounded) (ht : H.FairGrowth) (hσ : |σ| = 1)
include hμ hb ht hσ

theorem tail_recurs (hu : ∀ j, U j ∈ Ioo 0 (priorRadius μ)) :
    H.StageRecurrence (fun j => σ * U j) (H.nearTail μ U) := by
  intro j
  have he : |σ * U j| = U j := by rw [abs_mul, hσ, one_mul, abs_of_pos (hu j).1]
  have h₁ : |σ * U j| < 1 := he.trans_lt ((hu j).2.trans_le (priorRadius_mem hμ).2)
  have hn : σ * U j ≠ 0 := abs_pos.mp (he.symm ▸ (hu j).1)
  have ho : 0 < outerMass μ |σ * U j| := by
    rw [he]
    exact (outer_radius_iff hμ (hu j).1).mpr (hu j).2
  filter_upwards [(follows_actionLaw H (σ * U j)).ae_normal_signal hb h₁.le,
    (stationary_growth H (σ * U j)).mpr ht] with s hs hg
  have hh := (hs hg).reward_response h₁ hn ho positiveReward.measurable.aestronglyMeasurable
    (ae_of_all _ fun x => (abs_of_nonneg (positiveReward.unit x).1).le.trans
      (positiveReward.unit x).2)
  have hc := (hh.cluster (report μ (U j) positiveReward.chance 0)).mpr
    ⟨0, left_mem_Icc.mpr zero_le_one, by rw [he]⟩
  have hx := hc.frequently (Metric.ball_mem_nhds _ (bandError_pos j))
  simp only [Real.dist_eq] at hx
  exact hx

/-- A single deterministic drift makes both tail extremes recur. -/
theorem tail_schedule (hp : 0 < priorRadius μ) (he : 0 < ε) :
    ∃ U : ℕ → ℝ, FromBelow U (priorRadius μ) ε ∧
      ∀ᵐ s ∂H.driftLaw (fun i => σ * U i), ∀ᶠ j in atTop, ∃ n ≥ j,
        |probability μ (H.signalLikelihood coord n s) - alternating μ j| < 2 * bandError j := by
  obtain ⟨T, hT, hw, hl, ha⟩ := targets hμ hp (sub_lt_self _ he) (alternating_cluster hp)
  have hr := tail_recurs hμ hb ht hσ (U := T) fun j =>
    ⟨(le_max_left _ _).trans_lt (hw j).1, (hw j).2⟩
  obtain ⟨φ, hm, hφ, hs⟩ := hr.schedule
  refine ⟨T ∘ φ, ⟨hT.monotone.comp hm, fun _ => hw _, hl.comp hφ⟩, ?_⟩
  filter_upwards [hs] with s hh
  filter_upwards [hh] with j hj
  obtain ⟨n, hn, hx⟩ := hj
  exact ⟨n, hn, (abs_sub_le _ (report μ (T j) positiveReward.chance 0) _).trans_lt
    ((add_lt_add hx (ha j)).trans_eq (two_mul _).symm)⟩

omit hb ht [IsFiniteMeasure μ] in
theorem FromBelow.bounded (h : FromBelow U (priorRadius μ) ε) :
    (fixed (fun i => σ * U i)).Bounded := by
  intro i _
  have hp := (le_max_left _ _).trans_lt (h.within i).1
  rw [fixed, abs_mul, hσ, one_mul, abs_of_pos hp]
  exact (h.within i).2.le.trans (priorRadius_mem hμ).2

/-- One history realizes every weak limit permitted by the prior,
almost surely. The deterministic signal can have either sign and
total variation smaller than any prescribed positive tolerance. -/
theorem sharp_tail_range (hp : 0 < priorRadius μ) (he : 0 < ε) :
    ∃ U : ℕ → ℝ, FromBelow U (priorRadius μ) ε ∧
      ∀ᵐ s ∂H.driftLaw (fun i => σ * U i),
        EndpointRange μ (fun n => H.signalLikelihood coord n s) (lower μ) (upper μ) := by
  obtain ⟨U, hU, hs⟩ := tail_schedule hμ hb ht hσ hp he
  refine ⟨U, hU, ?_⟩
  have hx := follows_drift H (fun i => σ * U i)
  filter_upwards [hs, hx.grows (hU.bounded hμ hσ) ht, hx.ae_moving_radial hb] with s hh hg hr
  have hl : |σ * priorRadius μ| = priorRadius μ := by
    rw [abs_mul, hσ, one_mul, abs_of_pos hp]
  have hv := hr hg _ (hl.le.trans (priorRadius_mem hμ).2)
    (hg.approaches (hU.limit.const_mul σ))
  obtain ⟨h₁, h₂⟩ := alternating_limits hh
  exact (hv.atRadius hμ hp hl.ge).full_range (hb.sign_steps hμ _ _) h₁ h₂

end Rati.SLT.DiscountProbe.ProbePlan
