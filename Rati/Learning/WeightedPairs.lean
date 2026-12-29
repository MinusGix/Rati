/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BoundaryCriterion
import Rati.Math.PositiveExtension

/-!
# A second two-population test for rare outcomes

At stakes a and b, take the largest attainable gain from
accepting on selected input symbols. A bounded table for a
target cell exists exactly when its weighted probability
difference never exceeds this gain times the proposed rate.
-/

noncomputable section
namespace Rati.Learning.SampleConversion
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist

open Rati.Math.PositiveExtension

variable {Θ A B : Type*} [Fintype A] [Fintype B]
    {K : Channel Θ A ℝ} {L : Channel Θ B ℝ} {U : Channel Θ Bool ℝ}
    {r : ℝ} {M N : ℕ → ℕ}

def advantage (P Q : ProbDist A ℝ) (a b : ℝ) :=
  ∑ i, max (a * P i - b * Q i) 0

/-- The optimal gain from deciding when to accept, allowing
randomized acceptance on each input symbol. -/
theorem advantage_value (P Q : ProbDist A ℝ) (a b : ℝ) :
    IsGreatest {v | ∃ f : A → ℝ, (∀ i, f i ∈ Icc (0:ℝ) 1) ∧
      v = a * P.expect f - b * Q.expect f} (advantage P Q a b) := by
  classical
  constructor
  · let f (i : A) : ℝ := if b * Q i ≤ a * P i then 1 else 0
    refine ⟨f,fun i => by unfold f; split <;> norm_num,?_⟩
    rw [advantage,expect,expect,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    split
    · rename_i hi
      simp [max_eq_left (sub_nonneg.mpr hi)]
    rename_i hi
    simp [max_eq_right (sub_nonpos.mpr (le_of_not_ge hi))]
  rintro v ⟨f,hf,rfl⟩
  have h := gain_test (a • P.prob - b • Q.prob) f hf
  simp only [one_mul,gain,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,
    mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum] at h
  exact h

def Weighted (K : Channel Θ A ℝ) (L : Channel Θ B ℝ) (j : B) (r : ℝ) :=
  ∀ x y, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    a * L x j - b * L y j ≤ r * advantage (K x) (K y) a b

theorem Table.weighted {j : B} (h : Table K L j r) : Weighted K L j r := by
  obtain ⟨f,hf,he⟩ := h
  intro x y a b _ _
  rw [← he x,← he y]
  have h := gain_test (a • (K x).prob - b • (K y).prob) f hf
  simp only [gain,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,
    mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum] at h
  exact h

theorem Weighted.table [Nonempty Θ] {j : B} (h : Weighted K L j r)
    (ha : JointlyAffine K L) (hr : 0 ≤ r) : Table K L j r := by
  let g (x : Θ) := ((K x).prob,L x j)
  have hg : Convex ℝ (range g) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ a b ha' hb he
    obtain ⟨z,hz,hz'⟩ := ha x y b ⟨hb, by linarith⟩
    simp only [show 1 - b = a by linarith] at hz hz'
    exact ⟨z,Prod.ext (funext hz) (hz' j)⟩
  obtain ⟨f,hf,he⟩ := positive hr hg (range_nonempty g) (by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ a b h₁ h₂
    exact h x y a b h₁ h₂)
  exact ⟨f,hf,fun x => he _ (mem_range_self x)⟩

/-- Complete test in terms of the two laws on each pair, with no
simulator, score or other auxiliary channel in the criterion. -/
theorem pair_iff [Nonempty Θ] (ha : JointlyAffine K U) (hr : 0 ≤ r)
    (hn : Tendsto N atTop atTop) (hs : AtLeast M N r)
    (hm : ∀ c > r, ∃ᶠ i in atTop, (M i : ℝ) / N i ≤ c) :
    Vanishing K U M N ↔ Comparison K U r ∧
      ∀ j, (∀ d > 0, ∃ x, U x j < d) → Weighted K U j r := by
  rw [binary_iff ha hr hn hs hm]
  refine and_congr_right fun _ => ⟨fun hb j hj => ?_,fun hw j => ?_⟩
  · rcases hb j with ⟨d,hd,h⟩|h
    · obtain ⟨x,hx⟩ := hj d hd
      exact False.elim (hx.not_ge (h x))
    exact h.weighted
  by_cases he : ∃ d > 0, ∀ x, d ≤ U x j
  · exact Or.inl he
  push Not at he
  exact Or.inr ((hw j he).table ha hr)

end Rati.Learning.SampleConversion
