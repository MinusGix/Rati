/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.InformationLimits

/-!
# Comparisons to an approximate randomized readout

An experiment that can almost be simulated is close in both
directions to an actual readout, with the same observation
alphabet. Use this also for varying alphabets in the limit.
-/

noncomputable section
namespace Rati.Learning.Channel
open Set Filter Rati.Math
open scoped Topology

variable {Θ Y Z : Type*} [Fintype Θ] [Nonempty Θ] [Fintype Y] [Fintype Z] [Nonempty Z]
    {B : Channel Θ Y ℝ} {K : Channel Θ Z ℝ} {ε : ℝ}

omit [Fintype Θ] [Nonempty Θ] [Nonempty Z] in
theorem Simulates.readout (h : B.Simulates K ε) :
    ∃ G : Channel Y Z ℝ, (G.comp B).Simulates K ε ∧ K.Simulates (G.comp B) ε := by
  obtain ⟨G,g⟩ := h
  exact ⟨G,simulates_of_rows g,simulates_of_rows fun i => by rw [tvDist_symm]; exact g i⟩

theorem best_readout (B : Channel Θ Y ℝ) (K : Channel Θ Z ℝ) :
    ∃ G : Channel Y Z ℝ, (G.comp B).deficiency K ≤ B.deficiency K ∧
      K.deficiency (G.comp B) ≤ B.deficiency K := by
  obtain ⟨G,l,r⟩ := Simulates.readout (best_simulation B K).1
  exact ⟨G,simulates_iff_deficiency.mp l,simulates_iff_deficiency.mp r⟩

theorem bayes_le_deficiency (B : Channel Θ Y ℝ) (K : Channel Θ Z ℝ) (π : ProbDist Θ ℝ)
    {A : Type*} [Fintype A] [Nonempty A] {u : Θ → A → ℝ} (h : UnitPayoff u) :
    K.bayesValue π u - B.bayesValue π u ≤ B.deficiency K :=
  sub_le_iff_le_add'.mpr ((best_simulation B K).1.bayes deficiency_nonneg π h)

variable [Nonempty Y] {I : ℕ → Type*} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
  {F : ∀ i, Channel Θ (I i) ℝ}

theorem limit_iff_info_of_approx
    (h : Tendsto (fun i => B.deficiency (F i)) atTop (𝓝 0))
    {π : ProbDist Θ ℝ} (hp : ∀ θ, 0 < π θ) :
    LimitExperiment F B ↔
      Tendsto (fun i => mutualInfo π (F i)) atTop (𝓝 (mutualInfo π B)) := by
  refine ⟨fun ha => ha.info π,fun hi => ?_⟩
  refine ⟨(reverse_iff_info (K := fun _ => B) (I := fun _ => Y) h hp).mpr ?_,h⟩
  simpa only [sub_self] using hi.const_sub (mutualInfo π B)

theorem LimitExperiment.bayes (h : LimitExperiment F B) (π : ProbDist Θ ℝ)
    {A : Type*} [Fintype A] [Nonempty A] {u : Θ → A → ℝ} (b : UnitPayoff u) :
    Tendsto (fun i => (F i).bayesValue π u) atTop (𝓝 (B.bayesValue π u)) := by
  have l := h.to_limit.const_sub (B.bayesValue π u)
  have r := h.from_limit.const_add (B.bayesValue π u)
  rw [sub_zero] at l
  rw [add_zero] at r
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le l r
    (fun i => sub_le_comm.mp (bayes_le_deficiency (F i) B π b))
    (fun i => sub_le_iff_le_add'.mp (bayes_le_deficiency B (F i) π b))

end Rati.Learning.Channel
