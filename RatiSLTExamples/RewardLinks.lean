/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.MeanLinks
import RatiSLT.PopulationLinks
import RatiSLTExamples.MeanReward

/-!
# How reliable must reports of rewards be?

For a whole distribution both the number of distinct binary questions
and the sum of link strengths must grow. One common randomized question
suffices for the mean at the same threshold of total signal.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Saturating
open Rati.Learning MeasureTheory Set Filter BinaryEvidence ProbePlan
open ProbeResponse BinaryEvidence.HistoryModel ProbabilityTheory Panel.OneBit
open scoped Topology

open LawFamily Panel BinaryLink

variable {K : Set (ℝ × ℝ)} [CompactSpace K] {α y : ℝ} {n N : ℕ → ℕ}
    {Y : ℕ → Type*} [∀ i, Fintype (Y i)] {L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}

/-- Everyone answers the same randomized question at each stage. -/
theorem mean_link_iff (ha : 0 < α) (hy : ∀ w : K, 0 < w.val.2)
    (hi : {x | (x, y) ∈ K}.Infinite) :
    Common (restricted α K) (rewardOn K) n L ↔
      Tendsto n atTop atTop ∧ Tendsto (fun i => total (L i)) atTop atTop := by
  obtain ⟨x, hx, z, hz, ne⟩ := hi.nontrivial
  have hg : Continuous (rewardOn K) := continuous_fst.comp continuous_subtype_val
  have he : rewardOn K ⟨(x, y), hx⟩ ≠ rewardOn K ⟨(z, y), hz⟩ := ne
  have h0 := fun w => (hy w).le
  constructor
  · intro h
    have hc := h.sent.central
    exact ⟨((mean_reward_iff ha hy hi).mp hc.raw).1, hc.grows (infinite_means hg he)⟩
  rintro ⟨hn, hs⟩
  refine common_uniform (continuous_records α h0) hg
    (((panel_mean_iff ha h0 hg).mpr ?_).along hn) hs
  intro w v hw hv
  exact ((mul_eq_zero.mp hw).resolve_right (hy w).ne').trans
    ((mul_eq_zero.mp hv).resolve_right (hy v).ne').symm

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.SeparableSpace X] {f : K → X}

theorem reward_central_iff (ha : 0 < α) (hy : ∀ w : K, 0 ≤ w.val.2)
    (hf : Continuous f) (hi : (range f).Infinite) :
    Central L ((restricted α K).panel.experiments n N) (featureLaw f) ↔
      RespectsZero f ∧ Tendsto n atTop atTop ∧
        Tendsto (fun i => total (L i)) atTop atTop := by
  rw [feature_central_iff (continuous_records α hy) hf hi, panel_feature_iff ha hy hf]

variable {Q : ℕ → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]

theorem reward_sent_iff (ha : 0 < α) (hy : ∀ w : K, 0 ≤ w.val.2)
    (hf : Continuous f) (hi : (range f).Infinite) :
    Survey.Sent (restricted α K).panel (featureLaw f) n Q L ↔
      RespectsZero f ∧ Tendsto n atTop atTop ∧
        Tendsto (fun i => total (L i)) atTop atTop ∧
        Tendsto (fun i => Fintype.card (Q i)) atTop atTop := by
  rw [feature_sent_iff (continuous_records α hy) hf hi, panel_feature_iff ha hy hf]

theorem reward_local_iff (ha : 0 < α) (hy : ∀ w : K, 0 ≤ w.val.2)
    (hf : Continuous f) (hi : (range f).Infinite) :
    Survey.Local (restricted α K).panel (featureLaw f) n Q L ↔
      RespectsZero f ∧ Tendsto n atTop atTop ∧
        Tendsto (fun i => total (L i)) atTop atTop ∧
        Tendsto (fun i => Fintype.card (Q i)) atTop atTop := by
  rw [feature_local_iff (continuous_records α hy) hf hi, panel_feature_iff ha hy hf]

end Rati.SLT.DiscountProbe.Saturating
