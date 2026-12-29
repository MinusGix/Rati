/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ObservableOrder
import RatiSLT.FeedbackSeparation

/-! # Analytic responses to vanishing predictable probes

The input is chosen before seeing the current action. Under a
hypothesis f the conditional half log odds at that step equal f of
the input. On a history where the inputs vanish, the laws overlap
exactly when every derivative of infinite squared strength agrees.
The initial probes and responses can be arbitrarily large.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {ω : Ω}
    {H J : ProbePlan} {f g : ℝ → ℝ} {k : ℕ} {s : Stream} {u v : ℝ}

def inputs (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :=
  H.pick n (history X n ω)

/-- Use signal 1 with this plan. -/
def readout (H : ProbePlan) (f : ℝ → ℝ) : ProbePlan where
  pick n a := f (H.pick n a)

theorem inputs_readout (H : ProbePlan) (f : ℝ → ℝ) (X : ℕ → Ω → Bool) (ω : Ω) :
    (H.readout f).inputs X ω = f ∘ H.inputs X ω := rfl

theorem inputs_fixed (d : ℕ → ℝ) (X : ℕ → Ω → Bool) (ω : Ω) :
    (fixed d).inputs X ω = d := rfl

theorem summable_hellinger_of_convergence (h : Tendsto (H.inputs X ω) atTop (𝓝 u))
    (h' : Tendsto (J.inputs X ω) atTop (𝓝 v)) :
    Summable (H.hellinger 1 J 1 X ω) ↔
      Summable (fun n => (J.inputs X ω n - H.inputs X ω n) ^ 2) := by
  obtain ⟨a, ha⟩ := h.abs.bddAbove_range
  obtain ⟨b, hb⟩ := h'.abs.bddAbove_range
  have hl (n : ℕ) : |H.pick n (history X n ω) * 1| ≤ max a b := by
    rw [mul_one]
    exact (ha (mem_range_self n)).trans (le_max_left _ _)
  have hr (n : ℕ) : |J.pick n (history X n ω) * 1| ≤ max a b := by
    rw [mul_one]
    exact (hb (mem_range_self n)).trans (le_max_right _ _)
  rw [summable_hellinger_iff hl hr, finite_iff, ← summable_nat_add_iff 1]
  simp only [realized, difference, mul_one, inputs]

theorem readout_overlap (hd : Tendsto (H.inputs coord s) atTop (𝓝 0))
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    s ∈ (H.readout f).overlapSet 1 (H.readout g) 1 ↔ agrees (H.inputs coord s) f g := by
  rw [overlapSet, mem_ofPred_eq, summable_hellinger_of_convergence
    (H := H.readout f) (J := H.readout g) (hf.continuousAt.tendsto.comp hd)
    (hg.continuousAt.tendsto.comp hd)]
  exact ProbeResponse.difference_iff hd hf hg

/-- A local factorization is enough for the order test. This
version also applies to nonanalytic response functions. -/
theorem readout_factored (hd : Tendsto (H.inputs coord s) atTop (𝓝 0))
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    {a : ℝ → ℝ} (ha : ContinuousAt a 0) (ha₀ : a 0 ≠ 0)
    (he : ∀ᶠ z in 𝓝 (0 : ℝ), g z - f z = z ^ k * a z) :
    s ∈ (H.readout f).overlapSet 1 (H.readout g) 1 ↔ ¬ visible (H.inputs coord s) k := by
  rw [overlapSet, mem_ofPred_eq, summable_hellinger_of_convergence
    (H := H.readout f) (J := H.readout g) (hf.tendsto.comp hd) (hg.tendsto.comp hd)]
  exact factored_iff (ha.tendsto.comp hd) ha₀ (hd.eventually he)

theorem readout_ac_iff
    (hd : ∀ᵐ s ∂(H.readout f).actionLaw 1, Tendsto (H.inputs coord s) atTop (𝓝 0))
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    (H.readout f).actionLaw 1 ≪ (H.readout g).actionLaw 1 ↔
      ∀ᵐ s ∂(H.readout f).actionLaw 1, agrees (H.inputs coord s) f g := by
  rw [actionLaw_ac_iff]
  exact eventually_congr (hd.mono fun _ hs => readout_overlap hs hf hg)

theorem readout_singular_iff
    (hd : ∀ᵐ s ∂(H.readout f).actionLaw 1, Tendsto (H.inputs coord s) atTop (𝓝 0))
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    (H.readout f).actionLaw 1 ⟂ₘ (H.readout g).actionLaw 1 ↔
      ∀ᵐ s ∂(H.readout f).actionLaw 1, ¬ agrees (H.inputs coord s) f g := by
  rw [actionLaw_singular_iff]
  exact eventually_congr (hd.mono fun _ hs => not_congr (readout_overlap hs hf hg))

end Rati.SLT.DiscountProbe.ProbePlan
