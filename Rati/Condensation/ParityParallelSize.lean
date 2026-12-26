/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelLaws
import Rati.Condensation.ParityEventSize

/-!
# Alphabet size for the full boundary
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader

variable {U V : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V}
  {n : Noise} {l r : ℝ}

/-- Equality for fixed laws expressed in budgets alone. -/
theorem floor_iff (hl : l ∈ Ico (0 : ℝ) (binEntropy n.p))
    (hr : r ∈ Ico (0 : ℝ) (binEntropy n.p)) :
    (∃ z ∈ available n μ ν, z ≤ (l, r, jointFloor n l r)) ↔
      Weak.HasEvent μ (firstMark n r) ∧ Weak.HasEvent ν (firstMark n l) := by
  obtain ⟨a,u⟩ := first_below n hr.1 hr.2
  obtain ⟨b,v⟩ := first_below n hl.1 hl.2
  have h := fixed_region (μ := μ) (ν := ν) a b (u.trans_lt hr.2) (v.trans_lt hl.2)
  rwa [markCosts,u,v] at h

private theorem interior_mark (h : l ∈ Ioo (0 : ℝ) (binEntropy n.p)) :
    firstMark n l ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨a,u⟩ := first_below n h.1.le h.2
  refine ⟨a.1.lt_of_ne fun e => ?_,a.2⟩
  simp [← e,side,h.1.ne] at u

/-- At positive interior budgets one common coin attains the floor
only at equal prices or complementary optimal rates. -/
theorem binary_floor_iff (hl : l ∈ Ioo (0 : ℝ) (binEntropy n.p))
    (hr : r ∈ Ioo (0 : ℝ) (binEntropy n.p)) :
    (∃ μ : Law Bool, ∃ z ∈ available n μ μ, z ≤ (l, r, jointFloor n l r)) ↔
      r = l ∨ firstMark n r + firstMark n l = 1 := by
  simp_rw [floor_iff (Ioo_subset_Ico_self hl) (Ioo_subset_Ico_self hr)]
  rw [Weak.common_binary (interior_mark hr) (interior_mark hl)]
  apply or_congr _ Iff.rfl
  exact ⟨fun e => (first_below n hr.1.le hr.2).2.symm.trans
    ((congrArg _ e).trans (first_below n hl.1.le hl.2).2),congrArg _⟩

/-- For example, every two distinct positive budgets at most half
the bit price require at least three outcomes of any common law. -/
theorem three_needed (hl : l ∈ Ioc (0 : ℝ) (binEntropy n.p / 2))
    (hr : r ∈ Ioc (0 : ℝ) (binEntropy n.p / 2)) (ne : l ≠ r)
    (h : ∃ z ∈ available n μ μ, z ≤ (l, r, jointFloor n l r)) : 3 ≤ Fintype.card U := by
  have cap := half_lt_self (entropy_pos n)
  have a : l ∈ budgets n := Ioc_subset_Icc_self hl
  have b : r ∈ budgets n := Ioc_subset_Icc_self hr
  have k := (floor_iff ⟨hl.1.le,hl.2.trans_lt cap⟩ ⟨hr.1.le,hr.2.trans_lt cap⟩).mp h
  apply Weak.three_of_distinct k.1 k.2 (interior_mark ⟨hr.1,hr.2.trans_lt cap⟩)
    (interior_mark ⟨hl.1,hl.2.trans_lt cap⟩) ((first_strict n).injOn.ne b a ne.symm)
  linarith only [first_cap n a,first_cap n b]

end Rati.Condensation.NoisyParity.Masks.Parallel
