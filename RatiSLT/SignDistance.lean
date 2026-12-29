/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RewardSigns

/-! # Altering signs only in a small outer tail

If each original sign has some chance of being kept, no part of
the support disappears. Keeping all signs up to a threshold bounds
the change of the probability of every event by the tail mass.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity Edge
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {g F : ℝ → ℝ} {x r a b : ℝ}
namespace SignRule
variable {P : SignRule} {s : Set ℝ}

def Retains (P : SignRule) :=
  ∀ x, (0 ≤ x → 0 < P.chance x) ∧ (x < 0 → P.chance x < 1)

def Unchanged (P : SignRule) (a : ℝ) :=
  ∀ x, |x| ≤ a → P.chance x = (if 0 ≤ x then 1 else 0)

theorem Retains.absolutelyContinuous (h : P.Retains) (μ : Measure ℝ) :
    μ ≪ P.prior μ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hn => ?_
  have hm : Measurable (fun x : ℝ => -|x|) := by fun_prop
  rw [prior, add_apply, Measure.map_apply measurable_id'.abs hs,
    Measure.map_apply hm hs, add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    weightedPrior, weightedPrior, withDensity_apply_eq_zero P.measurable.ennreal_ofReal,
    withDensity_apply_eq_zero P.complement.measurable.ennreal_ofReal] at hn
  refine measure_mono_null ?_ (measure_union_null hn.1 hn.2)
  intro x hx
  rcases le_or_gt 0 x with he | he
  · exact Or.inl ⟨ENNReal.ofReal_ne_zero_iff.mpr ((h x).1 he),
      (show |x| ∈ s by rwa [abs_of_nonneg he])⟩
  exact Or.inr ⟨ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr ((h x).2 he)),
    (show -|x| ∈ s by rwa [abs_of_neg he, neg_neg])⟩

theorem mass_outside (P : SignRule) (μ : Measure ℝ) (a : ℝ) :
    P.prior μ (outside a) = μ (outside a) := by
  have h := congrArg (fun ρ : Measure ℝ => ρ (Ioi a)) (P.abs_map μ)
  simp only [Measure.map_apply measurable_id'.abs measurableSet_Ioi] at h
  exact h

private theorem part_eq (μ : Measure ℝ) (w f : ℝ → ℝ) (hf : Measurable f)
    (he : ∀ x, w x = 0 ∨ (f x ∈ s ↔ x ∈ s)) (hs : MeasurableSet s) :
    weightedPrior μ w (f ⁻¹' s) = weightedPrior μ w s := by
  rw [weightedPrior, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    ← lintegral_indicator (hf hs), ← lintegral_indicator hs]
  refine lintegral_congr fun x => ?_
  rcases he x with hx | hx
  · simp [Set.indicator, hx]
  by_cases ht : x ∈ s
  · rw [indicator_of_mem (mem_preimage.mpr (hx.mpr ht)), indicator_of_mem ht]
  rw [indicator_of_notMem (mt (fun h => hx.mp (mem_preimage.mp h)) ht), indicator_of_notMem ht]

theorem Unchanged.inside (h : P.Unchanged a) (μ : Measure ℝ) (hs : MeasurableSet s)
    (ha : ∀ x ∈ s, |x| ≤ a) : P.prior μ s = μ s := by
  have hm : Measurable (fun x : ℝ => -|x|) := by fun_prop
  have ht (x : ℝ) (hx : a < |x|) : x ∉ s := fun hs => hx.not_ge (ha _ hs)
  rw [prior, add_apply, Measure.map_apply measurable_id'.abs hs, Measure.map_apply hm hs,
    part_eq μ _ _ measurable_id'.abs _ hs, part_eq μ _ _ hm _ hs, ← add_apply, split]
  · intro x
    by_cases hx : |x| ≤ a
    · rcases le_or_gt 0 x with hl | hl
      · left
        simp [complement, h x hx, hl]
      right
      rw [abs_of_neg hl, neg_neg]
    exact Or.inr (iff_of_false (ht _ (by simpa using lt_of_not_ge hx)) (ht x (lt_of_not_ge hx)))
  intro x
  by_cases hx : |x| ≤ a
  · rcases le_or_gt 0 x with hl | hl
    · right
      rw [abs_of_nonneg hl]
    exact Or.inl ((h x hx).trans (ite_eq_right hl.not_ge))
  exact Or.inr (iff_of_false (ht _ (by simpa using lt_of_not_ge hx)) (ht x (lt_of_not_ge hx)))

theorem Unchanged.distance (h : P.Unchanged a) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hs : MeasurableSet s) :
    |(P.prior μ).real s - μ.real s| ≤ μ.real (outside a) := by
  have hh := outside_measurable a
  have he : (P.prior μ).real (s \ outside a) = μ.real (s \ outside a) :=
    congrArg ENNReal.toReal (h.inside μ (hs.diff hh) (fun _ hx => le_of_not_gt hx.2))
  have hu : (P.prior μ).real (s ∩ outside a) ≤ μ.real (outside a) := by
    rw [measureReal_def, measureReal_def, ← P.mass_outside μ a]
    exact measureReal_mono inter_subset_right
  have hv : μ.real (s ∩ outside a) ≤ μ.real (outside a) := measureReal_mono inter_subset_right
  rw [← measureReal_inter_add_sdiff hh, ← measureReal_inter_add_sdiff (μ := μ) (s := s) hh,
    he, add_sub_add_right_eq_sub, abs_le]
  exact ⟨by linarith only [hv, measureReal_nonneg (μ := P.prior μ) (s := s ∩ outside a)],
    (sub_le_self _ measureReal_nonneg).trans hu⟩

end SignRule
end Rati.SLT.ProductModel
