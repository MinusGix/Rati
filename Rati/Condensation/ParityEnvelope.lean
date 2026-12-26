/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySolution

/-!
# Two exact bounds from a single priority trial

Evaluate the three costs at arbitrary mark probabilities. Cap both
their minimum and their maximum at the gate cost. The result contains
the unrestricted optimum. One and the same pair makes both bounds
sharp, even when the gate wins.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Set

/-- The least of the same three costs whose maximum is `cost`. -/
def minCost (p x y : ℝ) := min (min (left p x y) (side p x)) (joint p x y)

variable (n : Noise) {x y t : ℝ}

/-- A lower bound certified by an arbitrary pair of marks. -/
def lowerEnd (x y : ℝ) := min (binEntropy n.p / 2) (minCost n.p x y)

/-- The better of the gate and the proposed priority rule. -/
def upperEnd (x y : ℝ) := min (binEntropy n.p / 2) (cost n.p x y)

/-- The endpoints use only entropy evaluations at the trial probabilities. -/
theorem trial_bracket (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    optimum n ∈ Icc (lowerEnd n x y) (upperEnd n x y) := by
  rw [optimum_eq_pinScore]
  refine ⟨?_,le_min (pinScore_budget n).2
    ((pinScore_minimum n).2 (Or.inr ⟨x,hx,y,hy,rfl⟩))⟩
  rcases le_total n.p star.p with low|high
  · rw [pinScore_before n low]
    exact min_le_left _ _
  exact (min_le_right _ _).trans (((pinScore_pinned n high).sandwich hx hy).1)

/-- Spending both singleton budgets at the optimum makes the trial exact.
Below the crossing it is the gate that realizes the upper endpoint. -/
theorem trial_exact :
    let x := firstMark n (optimum n)
    let y := secondMark n (optimum n)
    x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1 ∧
      lowerEnd n x y = optimum n ∧ upperEnd n x y = optimum n := by
  rw [optimum_eq_pinScore]
  have h := pinScore_budget n
  obtain ⟨a,b⟩ := first_spec n h
  obtain ⟨c,d⟩ := second_spec n h
  have j : pinScore n ≤ remaining n (pinScore n) := by
    rw [remaining_eq n h]
    linarith only [(le_pinScore_iff n h).mp le_rfl]
  unfold remaining at j
  refine ⟨Ico_subset_Icc_self a,Ico_subset_Icc_self c,?_,?_⟩
  · dsimp only [lowerEnd,minCost]
    rw [b,d,min_self,min_eq_left j,min_eq_right h.2]
  · dsimp only [upperEnd]
    rcases le_total n.p star.p with low|high
    · have e := (pinScore_minimum n).2
        (Or.inr ⟨_,Ico_subset_Icc_self a,_,Ico_subset_Icc_self c,rfl⟩)
      rw [← pinScore_before n low,min_eq_left e]
    rw [(pinScore_pinned n high).value,min_eq_right h.2]

/-- The max-min and min-max formulas, with the common gate cap.
The two sets range over the whole unit square, including the boundary. -/
theorem trial_duality :
    IsGreatest {t | ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, lowerEnd n x y = t}
      (optimum n) ∧
    IsLeast {t | ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, upperEnd n x y = t}
      (optimum n) := by
  obtain ⟨hx,hy,l,u⟩ := trial_exact n
  refine ⟨⟨⟨_,hx,_,hy,l⟩,?_⟩,⟨⟨_,hx,_,hy,u⟩,?_⟩⟩
  · rintro _ ⟨_,a,_,b,rfl⟩
    exact (trial_bracket n a b).1
  rintro _ ⟨_,a,_,b,rfl⟩
  exact (trial_bracket n a b).2

variable {n : Noise}

/-- The maximizing pair for the lower bound is unique from the crossing
onward. This is the reverse of `Pinned.optimal` for the upper bound. -/
theorem Pinned.minCost_optimal (root : Pinned n t)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    t ≤ minCost n.p x y ↔ x = firstMark n t ∧ y = secondMark n t := by
  rw [minCost,le_min_iff,le_min_iff]
  constructor
  · rintro ⟨⟨a,b⟩,j⟩
    have lt : x < 1 := hx.2.lt_of_ne (fun e =>
      root.pos.not_ge (j.trans_eq (by rw [e,joint_one])))
    have q := (first_spec n root.1).1.2
    have r := (second_spec n root.1).1.2
    have u : firstMark n t ≤ x :=
      (fill_le_iff n root.1 zero_lt_one hx).mpr (by rwa [left_zero])
    have v : secondMark n t ≤ y := (fill_le_iff n root.1 q hy).mpr
      (a.trans (left_anti n u hy))
    have l := (joint_strict_left n r).antitoneOn q.le hx.2 u
    have k := (joint_strict_right n lt).antitoneOn r.le hy.2 v
    have hi := root.costs.2.2.trans_le j
    exact ⟨(u.eq_or_lt.resolve_right fun h =>
      hi.not_gt (k.trans_lt (joint_strict_left n r q.le hx.2 h))).symm,
      (v.eq_or_lt.resolve_right fun h =>
        hi.not_gt ((joint_strict_right n lt r.le hy.2 h).trans_le l)).symm⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨⟨root.costs.1.ge,root.costs.2.1.ge⟩,root.costs.2.2.ge⟩

/-- Even at the crossing, where the upper bound is constant, the lower
bound alone singles out the two optimal priority marks. -/
theorem lowerEnd_eq_iff (high : star.p ≤ n.p)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    lowerEnd n x y = optimum n ↔ x = firstMark n (optimum n) ∧ y = secondMark n (optimum n) := by
  rw [le_antisymm_iff, and_iff_right (trial_bracket n hx hy).1]
  rw [lowerEnd,le_min_iff,optimum_eq_pinScore,and_iff_right (pinScore_budget n).2]
  exact (pinScore_pinned n high).minCost_optimal hx hy

end Rati.Condensation.NoisyParity.Masks.Priority
