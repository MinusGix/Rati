/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.OneBitPopulation
import RatiSLTExamples.RewardPanel

/-!
# Estimating a population of rewards from predetermined yes-or-no questions

Give B people one prefix test each. They can be any distinct panel
members selected before seeing the data. For positive decay exponent
this matches the consistency threshold for all B-bit reports by an
observer with joint access to the panel.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Saturating
open Rati.Learning MeasureTheory Set Filter BinaryEvidence ProbePlan
open ProbeResponse BinaryEvidence.HistoryModel ProbabilityTheory Panel.OneBit
open scoped Topology

variable {K : Set (ℝ × ℝ)} [CompactSpace K] {α : ℝ} {n N B : ℕ → ℕ}
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.SeparableSpace X] {f : K → X}

theorem reward_bits_iff (ha : 0 < α) (hy : ∀ w : K, 0 ≤ w.val.2)
    (hf : Continuous f) (hi : (range f).Infinite) (u : ∀ i, B i ≤ N i) :
    Possible (restricted α K).panel (featureLaw f) n N B ↔
      RespectsZero f ∧ Tendsto n atTop atTop ∧ Tendsto B atTop atTop := by
  rw [feature_bits_iff (continuous_records α hy) hf hi u, panel_feature_iff ha hy hf]

theorem reward_schedule_iff (ha : 0 < α) (hy : ∀ w : K, 0 ≤ w.val.2)
    (hf : Continuous f) (hi : (range f).Infinite) (g : ∀ i, Fin (B i) ↪ Fin (N i)) :
    Scheduled (restricted α K).panel (featureLaw f) n g ↔
      RespectsZero f ∧ Tendsto n atTop atTop ∧ Tendsto B atTop atTop := by
  rw [feature_schedule_iff (continuous_records α hy) hf hi g, panel_feature_iff ha hy hf]

/-- A growing, arbitrarily sparse subpanel suffices even in the regime
where one person cannot reveal the sign of their own reward. -/
theorem reward_bits [Nonempty K] (ha : 0 < α) (hy : ∀ w : K, 0 < w.val.2)
    (hn : Tendsto n atTop atTop) (hb : Tendsto B atTop atTop)
    (g : ∀ i, Fin (B i) ↪ Fin (N i)) :
    Scheduled (restricted α K).panel (featureLaw fun w : K => w.val.1) n g := by
  let _ : Nonempty (ProbabilityMeasure K) :=
    ⟨⟨Measure.dirac (Classical.arbitrary K), inferInstance⟩⟩
  have e := reward_uniform ha hy hn (tendsto_atTop_mono
    (show ∀ i, B i ≤ N i from fun i => by
      simpa using Fintype.card_le_of_injective (g i) (g i).injective) hb)
  obtain ⟨R, h⟩ := e
  exact sufficient g (continuous_records α (fun w => (hy w).le)).regular
    (continuous_featureLaw (continuous_fst.comp continuous_subtype_val)) ⟨R, h.consistent⟩ hb

end Rati.SLT.DiscountProbe.Saturating
