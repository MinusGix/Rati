/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelEnvelope
import Rati.Condensation.ParitySymmetricMotion

/-!
# Minimum for separate local messages

The two singleton budgets are independent. The common information
pin is the unique interior optimum. Sending one complete bit supplies
the only competing cost.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal TwoReader

variable (n : Noise) {q r u v : ℝ}

/-- A whole bit, or the two tests with equal information. -/
def value := min (binEntropy n.p) (balancedCost n)

theorem bit_cap : value n ≤ binEntropy n.p := min_le_left _ _
theorem test_cap : value n ≤ balancedCost n := min_le_right _ _

theorem before_end (hu : 0 ≤ u) (hq : q < 1)
    (below : side n.p q ≤ min (side n.p u) (binEntropy n.p)) :
    q ≤ u := by
  by_contra! h
  have e := left_between n zero_le_one hu h hq
  rw [left_zero,left_zero,left_zero,side_one] at e
  exact e.not_ge below

/-- Below full disclosure, meeting all three costs of a mark pair
forces the widths. This includes the tie with full disclosure. -/
theorem widths (hu : u ∈ Ico (0 : ℝ) 1) (hv : v ∈ Ico (0 : ℝ) 1)
    (hq : q < 1) (hr : r < 1)
    (left : side n.p q ≤ min (side n.p u) (binEntropy n.p))
    (right : side n.p r ≤ min (side n.p v) (binEntropy n.p))
    (rest : joint n.p q r ≤ joint n.p u v) :
    q = u ∧ r = v := by
  have a := before_end n hu.1 hq left
  have b := before_end n hv.1 hr right
  constructor
  · exact a.eq_or_lt.resolve_right fun h =>
      rest.not_gt ((joint_anti n le_rfl hu.2.le b hv.2.le).trans_lt
        (joint_strict_left n hr hq.le hu.2.le h))
  exact b.eq_or_lt.resolve_right fun h =>
    rest.not_gt ((joint_strict_right n hu.2 hr.le hv.2.le h).trans_le
      (joint_anti n a hu.2.le le_rfl hr.le))

theorem balanced_widths (hq : q < 1) (hr : r < 1)
    (cheap : markCosts n q r ≤ (value n, value n, value n)) :
    q = balanced n ∧ r = balanced n ∧ value n = balancedCost n := by
  have a : balanced n ∈ Ico (0 : ℝ) 1 := ⟨(balanced_mem n).1.le,balanced_lt_one n⟩
  have e : joint n.p (balanced n) (balanced n) = balancedCost n := balanced_joint n
  obtain ⟨k,t⟩ := widths n a a hq hr
    (le_min (cheap.2.1.trans (test_cap n)) (cheap.2.1.trans (bit_cap n)))
    (le_min (cheap.1.trans (test_cap n)) (cheap.1.trans (bit_cap n)))
    (cheap.2.2.trans ((test_cap n).trans_eq e.symm))
  exact ⟨k,t,(test_cap n).antisymm ((congrArg (side n.p) k).symm.trans_le cheap.2.1)⟩

theorem lower_marks (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    value n ≤ maxExcess (markCosts n q r) := by
  by_contra! lt
  have m := lt
  rw [maxExcess,markCosts,max_lt_iff,max_lt_iff] at m
  have a : q < 1 := hq.2.lt_of_ne fun e =>
    (m.1.2.trans_le (bit_cap n)).ne (e.symm ▸ side_one _)
  have b : r < 1 := hr.2.lt_of_ne fun e =>
    (m.1.1.trans_le (bit_cap n)).ne (e.symm ▸ side_one _)
  obtain ⟨x,_,e⟩ := balanced_widths n a b (maxExcess_le.mp lt.le)
  exact m.1.2.ne (x.symm ▸ e.symm)

/-- A common binary law suffices, even though all independent finite
laws and separate message alphabets were allowed. -/
theorem realize :
    ∃ (μ : Law Bool), ∃ z ∈ available n μ μ, maxExcess z = value n := by
  rcases le_total (binEntropy n.p) (balancedCost n) with l|h
  · let μ := uniform Bool
    refine ⟨μ,_,marks n (Weak.HasEvent.full μ) (Weak.HasEvent.empty μ),?_⟩
    simp [maxExcess,markCosts,side_one,joint_one,value,min_eq_left l,
      show side n.p 0 = 0 by simp [side],(Diagonal.entropy_pos n).le]
  obtain ⟨μ,a⟩ := Weak.HasEvent.binary (balanced_unit n)
  refine ⟨μ,_,marks n a a,?_⟩
  rw [value,min_eq_right h]
  simp [markCosts,maxExcess,balanced_joint,balancedCost]

theorem lower {z : ℝ × ℝ × ℝ} (h : z ∈ attainable n) : value n ≤ maxExcess z := by
  obtain ⟨q,hq,r,hr,le⟩ := (budget_iff n).mp (show feasible n z from ⟨z,h,le_rfl⟩)
  exact (lower_marks n hq hr).trans (maxExcess_mono le)

theorem minimum : IsLeast (maxExcess '' attainable n) (value n) := by
  obtain ⟨_,z,h,e⟩ := realize n
  exact ⟨⟨z,of_available n h,e⟩,by rintro _ ⟨_,k,rfl⟩; exact lower n k⟩

end Rati.Condensation.NoisyParity.Masks.Parallel
