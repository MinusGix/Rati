/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SaturatingPosterior

/-! # Exact reward thresholds for diffuse priors

A two-dimensional component cannot be supported on a graph of reward
as a function of the leading coefficient. The obstruction persists
after mixing in atoms or a singular component.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Saturating
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence ProbePlan
open BinaryEvidence.HistoryModel
open scoped ENNReal Topology

variable {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν] {α : ℝ}
    {u : ℝ × ℝ → ℝ}

def productReward (w : ℝ × ℝ) := (leading w, w.1)

theorem measurable_productReward : Measurable productReward :=
  measurable_leading.prodMk measurable_fst

/-- The change of coordinates (x,y) ↦ (xy,x) preserves null sets by
preimage. The exceptional line x = 0 has zero area. -/
theorem productReward_ac : volume.map productReward ≪ volume := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  refine Measure.AbsolutelyContinuous.mk ?_
  intro A hA hz
  have he : ∀ᵐ p ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure ℝ), (p, x) ∉ A := by
    refine Measure.ae_ae_of_ae_prod (p := fun t => t ∉ A) ?_
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hz
  have hm : MeasurableSet {t : ℝ × ℝ | (t.1, t.2) ∉ A} := hA.compl
  have hs := (Measure.ae_ae_comm (p := fun p x => (p, x) ∉ A) hm).mp he
  rw [Measure.map_apply measurable_productReward hA]
  have h : ∀ᵐ w ∂(volume : Measure ℝ).prod volume, productReward w ∉ A := by
    refine (Measure.ae_prod_iff_ae_ae (measurable_productReward hA).compl).mpr ?_
    filter_upwards [hs, Measure.ae_ne volume 0] with x hx h₀
    have hz' : volume {p : ℝ | (p, x) ∈ A} = 0 := by
      simpa only [ae_iff, not_not] using hx
    have he' := Real.volume_preimage_mul_left h₀ {p : ℝ | (p, x) ∈ A}
    rw [hz', mul_zero] at he'
    simp only [ae_iff, not_not]
    exact he'
  simp only [ae_iff, not_not] at h
  exact h

omit [IsProbabilityMeasure ν] in
theorem productReward_density (h : ν ≪ volume) : ν.map productReward ≪ volume :=
  (h.map measurable_productReward).trans productReward_ac

theorem graph_null {b : ℝ → ℝ} (hb : Measurable b) :
    ∀ᵐ w ∂(volume : Measure (ℝ × ℝ)), w.1 ≠ b (leading w) := by
  have he : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.2 ≠ b p.1 := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun measurable_snd (hb.comp measurable_fst)).compl).mpr
      (.of_forall fun p => Measure.ae_ne _ (b p))
  exact ae_of_ae_map (p := fun p => p.2 ≠ b p.1) measurable_productReward.aemeasurable
    (productReward_ac.ae_le he)

omit [IsProbabilityMeasure ν] in
theorem singular_of_reward_factor (h : Factors ν leading Prod.fst) : ν ⟂ₘ volume := by
  obtain ⟨b, hb, he⟩ := h
  refine Measure.MutuallySingular.mk (ae_iff.mp he) (ae_iff.mp (graph_null hb)) ?_
  intro w _
  by_cases h : w.1 = b (leading w)
  · exact Or.inr fun he' => he' h
  · exact Or.inl h

theorem reward_threshold_of_component (ha : 0 < α) (hy : ∀ᵐ w ∂ν, w.2 ≠ 0)
    (hd : ¬ ν ⟂ₘ volume) :
    (model α).Concentrates ν Prod.fst ↔ α ≤ 1 / 4 := by
  rw [reward_concentrates_iff ha hy]
  refine ⟨?_, Or.inl⟩
  rintro (h | ⟨_, hf⟩ | ⟨x, hx⟩)
  · exact h
  · exact (hd (singular_of_reward_factor hf)).elim
  · exact (hd (singular_of_reward_factor ⟨fun _ => x, measurable_const, hx⟩)).elim


omit [IsProbabilityMeasure ν] in
theorem nonzero_of_density (hd : ν ≪ volume) :
    ∀ᵐ w ∂ν, w.1 ≠ 0 ∧ w.2 ≠ 0 := by
  apply hd.ae_le
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact (Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume 0)).and
    (Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0))

theorem diffuse_nonsingular (hd : ν ≪ volume) : ¬ν ⟂ₘ volume := fun hs =>
  NeZero.ne ν (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hd hs)

theorem diffuse_reward (ha : 0 < α) (hd : ν ≪ volume) :
    (model α).Concentrates ν Prod.fst ↔ α ≤ 1 / 4 :=
  reward_threshold_of_component ha ((nonzero_of_density hd).mono fun _ h => h.2)
    (diffuse_nonsingular hd)

theorem diffuse_pair (ha : 0 < α) (hd : ν ≪ volume) :
    (model α).Concentrates ν id ↔ α ≤ 1 / 4 := by
  rw [(model α).concentrates_iff_reveals measurable_id]
  refine ⟨fun h => (diffuse_reward ha hd).mp ((h.comp measurable_fst).concentrates
    measurable_fst), fun h => reveals_pair ⟨ha, h⟩ ?_⟩
  exact (nonzero_of_density hd).mono fun _ hw => mul_ne_zero hw.1 hw.2

theorem diffuse_amplitude (ha : 0 < α) (hd : ν ≪ volume) :
    (model α).Concentrates ν Prod.snd ↔ α ≤ 1 / 4 := by
  rw [(model α).concentrates_iff_reveals measurable_snd]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hl
    have hf : Factors ν leading Prod.snd := by
      by_cases hu : α ≤ 1 / 2
      · exact (identifies_leading ⟨lt_of_not_ge hl, hu⟩).2 _ h
      · exact Factors.trans (L := leading) ⟨fun _ => (0 : ℝ), measurable_const,
          EventuallyEq.rfl⟩ ((identifies_constant (lt_of_not_ge hu)).2 _ h)
    obtain ⟨f, hm, he⟩ := hf
    apply diffuse_nonsingular hd
    apply singular_of_reward_factor
    refine ⟨fun t => t / f t, measurable_id.div hm, ?_⟩
    filter_upwards [he, nonzero_of_density hd] with w hw hw'
    change w.1 = leading w / f (leading w)
    change w.2 = f (leading w) at hw
    rw [← hw, leading, mul_div_cancel_right₀ _ hw'.2]
  · have hp := (diffuse_pair ha hd).mpr h
    exact (((model α).concentrates_iff_reveals measurable_id).mp hp).comp measurable_snd

end Rati.SLT.DiscountProbe.Saturating
