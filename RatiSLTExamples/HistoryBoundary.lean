/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.HistorySelection

/-!
# Exact speed-prior boundary at zero reward

Keep one observation at each age. Allow any distribution on nonnegative
exponents independent of uniform reward and, in the latent model,
uniform amplitude. Posterior reward cost converges almost surely in
both models. Its limit is positive precisely when the exponent prior
puts positive mass above 1 / 2. In that case the posterior probability
of the whole interval through 1 / 2 tends to zero.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open Rati.Learning BinaryEvidence MeasureTheory SingularLearningTheory ProbeRates Set Filter
open scoped Topology ENNReal

def fullDirect := jointCost volume (Icc (-1 : ℝ) 1) (fun x => x ^ 2) id

def fullLatent := jointCost volume box (fun w => w 0 ^ 2) (fun w => w 0 * w 1)

def directMass := learnableMass volume (Icc (-1 : ℝ) 1) id

def latentMass := learnableMass volume box (fun w => w 0 * w 1)

private theorem square_integrable : IntegrableOn (fun x : ℝ => x ^ 2) (Icc (-1 : ℝ) 1) :=
  (continuous_id.pow 2).continuousOn.integrableOn_compact isCompact_Icc

private theorem box_integrable : IntegrableOn (fun w : W => w 0 ^ 2) box :=
  ((continuous_apply 0).pow 2).continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_Icc)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Bool} {ν : Measure ℝ} [IsProbabilityMeasure ν]
  (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) (ha : ∀ᵐ α ∂ν, 0 ≤ α)

include hiid ha

theorem above_boundary (hs : 0 < ν (Ioi (1 / 2))) :
    ∀ᵐ ω ∂P, (∃ c > (0 : ℝ), ∃ d > (0 : ℝ),
      Tendsto (fun n => fullDirect ν n (history X n ω)) atTop (𝓝 c) ∧
      Tendsto (fun n => fullLatent ν n (history X n ω)) atTop (𝓝 d)) ∧
      Tendsto (fun n => directMass ν n (history X n ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => latentMass ν n (history X n ω)) atTop (𝓝 0) := by
  have h₁ : ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 1), x ≠ 0 :=
    ae_restrict_of_ae (by simp [ae_iff])
  have h₂ (i : Fin 2) : ∀ᵐ w : W ∂volume.restrict box, w i ≠ 0 :=
    ae_restrict_of_ae (Measure.ae_eval_ne (fun _ => (volume : Measure ℝ)) i 0)
  have hd := selection hiid ha hs (f := id) isCompact_Icc.measure_lt_top.ne
    (by norm_num [Real.volume_Icc]) measurable_id
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hw => abs_le.mpr hw) h₁
    square_integrable (fun _ => sq_nonneg _) (h₁.mono fun _ hw => sq_pos_of_ne_zero hw)
  have hl := selection hiid ha hs (f := fun w : W => w 0 * w 1)
    (by simp [box_volume]) (by simp [box_volume]) (by fun_prop)
    ((ae_restrict_mem box_measurable).mono fun _ hw => abs_prod_le hw)
    (((h₂ 0).and (h₂ 1)).mono fun _ hw => mul_ne_zero hw.1 hw.2)
    box_integrable (fun _ => sq_nonneg _) ((h₂ 0).mono fun _ hw => sq_pos_of_ne_zero hw)
  filter_upwards [hd, hl] with ω h h'
  obtain ⟨⟨c, hc, ht⟩, he⟩ := h
  obtain ⟨⟨d, hd, ht'⟩, he'⟩ := h'
  exact ⟨⟨c, hc, d, hd, ht, ht'⟩, he, he'⟩

theorem through_boundary (hs : ν (Ioi (1 / 2)) = 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => fullDirect ν n (history X n ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => fullLatent ν n (history X n ω)) atTop (𝓝 0) := by
  have hν : ∀ᵐ α ∂ν, α ∈ speeds := by
    filter_upwards [ha, measure_eq_zero_iff_ae_notMem.mp hs] with α h h'
    exact ⟨h, le_of_not_gt h'⟩
  have hd (n : ℕ) (a : Row n) : fullDirect ν n a = direct ν a :=
    jointCost_eq hν isCompact_Icc.measure_lt_top.ne measurable_id square_integrable a
  have hl (n : ℕ) (a : Row n) : fullLatent ν n a = latent ν a :=
    jointCost_eq hν (by simp [box_volume]) (by fun_prop) box_integrable a
  simp_rw [hd, hl]
  filter_upwards [ae_zero hiid] with ω hω using hω (fun _ => ν) (fun _ => inferInstance)

/-- Both equivalences hold pointwise on one probability-one event. -/
theorem boundary_iff :
    ∀ᵐ ω ∂P,
    (Tendsto (fun n => fullDirect ν n (history X n ω)) atTop (𝓝 0) ↔
      ν (Ioi (1 / 2)) = 0) ∧
    (Tendsto (fun n => fullLatent ν n (history X n ω)) atTop (𝓝 0) ↔
      ν (Ioi (1 / 2)) = 0) := by
  rcases eq_zero_or_pos (ν (Ioi (1 / 2))) with he | he
  · filter_upwards [through_boundary hiid ha he] with ω hw
    exact ⟨iff_of_true hw.1 he, iff_of_true hw.2 he⟩
  filter_upwards [above_boundary hiid ha he] with ω hw
  obtain ⟨c, hc, d, hd, ht, ht'⟩ := hw.1
  exact ⟨iff_of_false (fun h => hc.ne' (tendsto_nhds_unique ht h)) he.ne',
    iff_of_false (fun h => hd.ne' (tendsto_nhds_unique ht' h)) he.ne'⟩

end Rati.SLT.DiscountProbe.Ages
