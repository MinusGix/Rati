/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelTransition
import Rati.Condensation.ParityParallelExact

/-!
# Exact subset tests for given private laws

The same event on both sides solves the common-budget problem.
On the rest of the interior boundary each side must be able to
mark with the probability determined by the opposite budget.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader

variable {U V : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V}
  {n : Noise} {q r : ℝ}

theorem Tests.events {A B : Type} {f : Bool × U → A} {g : Bool × V → B}
    (h : Tests (Axis.ofMask μ) (Axis.ofMask ν) f g q r) :
    Weak.HasEvent μ q ∧ Weak.HasEvent ν r := by
  obtain ⟨u,v,h,_⟩ := h
  simp only [rate_ofMask] at h
  rcases h with ⟨_,a,_,b⟩|⟨_,a,_,b⟩
  · exact ⟨⟨fun i => u (true,i),a⟩,⟨fun j => v (true,j),b⟩⟩
  exact ⟨⟨fun i => u (false,i),a⟩,⟨fun j => v (false,j),b⟩⟩

/-- The two mask laws must supply the two exact probabilities. This
also covers zero rates, when the corresponding message is constant. -/
theorem fixed_region (hq : q ∈ Ico (0 : ℝ) 1) (hr : r ∈ Ico (0 : ℝ) 1)
    (l : side n.p q < binEntropy n.p) (k : side n.p r < binEntropy n.p) :
    (∃ z ∈ available n μ ν, z ≤ markCosts n q r) ↔
      Weak.HasEvent μ q ∧ Weak.HasEvent ν r := by
  refine ⟨?_,fun h => ⟨_,marks n h.1 h.2,le_rfl⟩⟩
  rintro ⟨_,⟨_,_,ρ,_,_,_,push,dec,sep,rfl⟩,bound⟩
  obtain ⟨A,B,_,_,f,g,h⟩ := sep
  have c := (sharedCosts_le ρ dec).trans bound
  rw [sharedCosts_eq push h] at c
  exact ((tests_iff n _ _ hq hr l k).mp c).events

theorem available_lower {z : ℝ × ℝ × ℝ} (h : z ∈ available n μ ν) :
    value n ≤ maxExcess z := lower n (of_available n h)

theorem balanced_costs (n : Noise) :
    markCosts n (balanced n) (balanced n) = (balancedCost n, balancedCost n, balancedCost n) := by
  rw [markCosts,balanced_joint]
  rfl

/-- Exact fixed-law test for the minimax problem with separate messages. -/
theorem optimal_iff (n : Noise) (μ : Law U) (ν : Law V) :
    (∃ z ∈ available n μ ν, maxExcess z = value n) ↔
      n.p ≤ threshold.p ∨
        (Weak.HasEvent μ (balanced n) ∧ Weak.HasEvent ν (balanced n)) := by
  rcases le_or_gt n.p threshold.p with low|high
  · refine iff_of_true ?_ (Or.inl low)
    refine ⟨_,marks n (Weak.HasEvent.full μ) (Weak.HasEvent.empty ν),?_⟩
    simp [maxExcess,markCosts,side_one,joint_one,before low,
      show side n.p 0 = 0 by simp [side],(Diagonal.entropy_pos n).le]
  rw [or_iff_right high.not_ge]
  have a : balanced n ∈ Ico (0 : ℝ) 1 := ⟨(balanced_mem n).1.le,balanced_lt_one n⟩
  have b := (comparison n).1.mpr high
  constructor
  · rintro ⟨z,h,e⟩
    apply (fixed_region a a b b).mp
    rw [balanced_costs]
    exact ⟨z,h,maxExcess_le.mp (e.trans (after high.le)).le⟩
  rintro ⟨u,v⟩
  exact ⟨_,marks n u v,by rw [balanced_costs,after high.le]; simp [maxExcess]⟩

end Rati.Condensation.NoisyParity.Masks.Parallel
