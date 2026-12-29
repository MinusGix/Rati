/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SaturatingIdentification
import RatiSLT.StrictTesting
import RatiSLTExamples.PowerResponse

/-! # A quarter-power threshold for learning the latent reward

All action probabilities remain strictly positive. Input i^(-α)
separates the leading coefficient through α = 1/2 and the reward
from its unknown amplitude through α = 1/4.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Saturating
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence ProbePlan
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {ω : Ω} {H : ProbePlan} {s : Stream}
    {p q x y w z : ℝ} {d : ℕ → ℝ}
variable {α : ℝ}

theorem first_visible (α : ℝ) (s : Stream) :
    visible ((powerPlan α).inputs coord s) 1 ↔ α ≤ 1 / 2 := by
  simp [power_visible]

theorem second_visible (α : ℝ) (s : Stream) :
    visible ((powerPlan α).inputs coord s) 2 ↔ α ≤ 1 / 4 := by
  rw [power_visible]
  push_cast
  constructor <;> intro h <;> linarith

theorem reward_threshold (ha : 0 < α) :
    (∃ e, learnsReward (powerPlan α) e) ↔ α ≤ 1 / 4 := by
  rw [learnsReward_iff]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := (h 1 1 (by norm_num) zero_lt_one one_ne_zero).exists
    exact (second_visible _ _).mp (hs (power_inputs ha coord s))
  intro h _ _ _ _ _
  exact ae_of_all _ fun s _ => (second_visible _ _).mpr h

theorem reward_recovery (ha : α ∈ Ioc (0 : ℝ) (1 / 4)) (hy : y ≠ 0) (x : ℝ) :
    ∀ᵐ s ∂(plan (powerPlan α) x y).actionLaw 1, Tendsto
      (fun n => rewardFit (powerPlan α) n (history coord n s)) atTop (𝓝 x) := by
  filter_upwards [reward_limit ((plan (powerPlan α) x y).follows_actionLaw 1) hy] with s hs
  exact hs (power_inputs ha.1 coord s) ((second_visible _ _).mpr ha.2)

theorem amplitude_recovery (ha : α ∈ Ioc (0 : ℝ) (1 / 4)) (hp : x * y ≠ 0) :
    ∀ᵐ s ∂(plan (powerPlan α) x y).actionLaw 1, Tendsto
      (fun n => amplitudeFit (powerPlan α) n (history coord n s)) atTop (𝓝 y) := by
  filter_upwards [amplitude_limit ((plan (powerPlan α) x y).follows_actionLaw 1) hp]
    with s hs
  exact hs (power_inputs ha.1 coord s) ((second_visible _ _).mpr ha.2)

theorem product_recovery (ha : α ∈ Ioc (0 : ℝ) (1 / 2)) (x y : ℝ) :
    ∀ᵐ s ∂(plan (powerPlan α) x y).actionLaw 1, Tendsto
      (fun n => (powerPlan α).logitEstimate 1 n (history coord n s)) atTop (𝓝 (x * y)) := by
  filter_upwards [product_limit ((plan (powerPlan α) x y).follows_actionLaw 1)] with s hs
  exact hs (power_inputs ha.1 coord s) ((first_visible _ _).mpr ha.2)

def sameObservables (α x y z w : ℝ) :=
  (α ≤ 1 / 2 → x * y = z * w) ∧ (α ≤ 1 / 4 → x * y * y = z * w * w)

theorem power_overlap (ha : 0 < α) (s : Stream) :
    let H := powerPlan α
    s ∈ (plan H x y).overlapSet 1 (plan H z w) 1 ↔ sameObservables α x y z w := by
  intro H
  rw [plan, plan, curve_overlap (power_inputs ha coord s), first_visible, second_visible]
  rfl

theorem power_ac (ha : 0 < α) :
    let H := powerPlan α
    (plan H x y).actionLaw 1 ≪ (plan H z w).actionLaw 1 ↔ sameObservables α x y z w := by
  intro H
  rw [actionLaw_ac_iff]
  refine ⟨fun h => ?_, fun h => ae_of_all _ fun s => (power_overlap ha s).mpr h⟩
  obtain ⟨s, hs⟩ := h.exists
  exact (power_overlap ha s).mp hs

theorem power_singular (ha : 0 < α) :
    let H := powerPlan α
    (plan H x y).actionLaw 1 ⟂ₘ (plan H z w).actionLaw 1 ↔ ¬ sameObservables α x y z w := by
  intro H
  rw [actionLaw_singular_iff]
  refine ⟨fun h => ?_, fun h => ae_of_all _ fun s => mt (power_overlap ha s).mp h⟩
  obtain ⟨s, hs⟩ := h.exists
  exact mt (power_overlap ha s).mpr hs

end Rati.SLT.DiscountProbe.Saturating
