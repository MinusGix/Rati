/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelModel

/-!
# The full region of separate-message budgets

Two numbers suffice even if each observation block has a different
budget. The two laws can be binary, or both copies of one ternary law.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority TwoReader

variable (n : Noise) {z t : ℝ × ℝ × ℝ}

/-- Actual excesses when both laws may be chosen. -/
def attainable : Set (ℝ × ℝ × ℝ) :=
  {z | ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V) (μ : Law U) (ν : Law V),
    z ∈ available n μ ν}

theorem of_available {U V : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V}
    (h : z ∈ available n μ ν) : z ∈ attainable n :=
  ⟨U,V,inferInstance,inferInstance,μ,ν,h⟩

theorem binary {q r : ℝ} (a : q ∈ Icc (0 : ℝ) 1) (b : r ∈ Icc (0 : ℝ) 1) :
    ∃ μ ν : Law Bool, markCosts n q r ∈ available n μ ν := by
  obtain ⟨μ,u⟩ := Weak.HasEvent.binary a
  obtain ⟨ν,v⟩ := Weak.HasEvent.binary b
  exact ⟨μ,ν,marks n u v⟩

theorem common {q r : ℝ} (a : q ∈ Icc (0 : ℝ) 1) (b : r ∈ Icc (0 : ℝ) 1) :
    ∃ μ : Law (Option Bool), markCosts n q r ∈ available n μ μ := by
  obtain ⟨μ,u,v⟩ := Weak.HasEvent.common a b
  exact ⟨μ,marks n u v⟩

theorem attainable_marks {q r : ℝ} (a : q ∈ Icc (0 : ℝ) 1) (b : r ∈ Icc (0 : ℝ) 1) :
    markCosts n q r ∈ attainable n := by
  obtain ⟨_,_,h⟩ := binary n a b
  exact of_available n h

/-- Simultaneous feasibility of the three possibly unequal budgets. -/
def feasible (t : ℝ × ℝ × ℝ) : Prop := ∃ z ∈ attainable n, z ≤ t

theorem budget_iff :
    feasible n t ↔
      ∃ q ∈ Icc (0 : ℝ) 1, ∃ r ∈ Icc (0 : ℝ) 1, markCosts n q r ≤ t := by
  constructor
  · rintro ⟨_,⟨_,_,_,_,_,_,_,_,_,_,_,_,push,dec,sep,rfl⟩,bound⟩
    obtain ⟨q,hq,r,hr,c⟩ := compress push dec sep
    exact ⟨q,hq,r,hr,c.trans bound⟩
  rintro ⟨q,hq,r,hr,c⟩
  exact ⟨_,attainable_marks n hq hr,c⟩

/-- A different binary law for each reader suffices for the entire region. -/
theorem binary_iff : feasible n t ↔ ∃ (μ ν : Law Bool), ∃ z ∈ available n μ ν, z ≤ t := by
  constructor
  · intro h
    obtain ⟨q,hq,r,hr,c⟩ := (budget_iff n).mp h
    obtain ⟨μ,ν,k⟩ := binary n hq hr
    exact ⟨μ,ν,_,k,c⟩
  rintro ⟨μ,ν,z,h,le⟩
  exact ⟨z,of_available n h,le⟩

/-- The same ternary law works on both sides for any feasible triple. -/
theorem common_iff :
    feasible n t ↔ ∃ (μ : Law (Option Bool)), ∃ z ∈ available n μ μ, z ≤ t := by
  constructor
  · intro h
    obtain ⟨q,hq,r,hr,c⟩ := (budget_iff n).mp h
    obtain ⟨μ,k⟩ := common n hq hr
    exact ⟨μ,_,k,c⟩
  rintro ⟨μ,z,h,le⟩
  exact ⟨z,of_available n h,le⟩

end Rati.Condensation.NoisyParity.Masks.Parallel
