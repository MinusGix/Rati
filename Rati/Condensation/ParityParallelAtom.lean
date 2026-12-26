/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelInterval

/-!
# Which fixed private laws help at any noise?
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader Words.Silence

variable {U V : Type} [Fintype U] [Fintype V] {n m : Noise}
  {μ : Law U} {ν : Law V} {q : ℝ}

private theorem cut_exists :
    ∃ q ∈ Icc (0 : ℝ) (1/2), side pivot.p q = log 2 / 2 := by
  have c : Continuous (side pivot.p) := by unfold side; fun_prop
  have a : side pivot.p 0 ≤ log 2 / 2 := by
    rw [show side pivot.p 0 = 0 by simp [side]]
    exact (half_pos (log_pos (by norm_num : (1 : ℝ) < 2))).le
  have b := side_half pivot (q := 1/2) (by norm_num)
  rw [one_div,binEntropy_two_inv,← one_div] at b
  exact intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2) c.continuousOn ⟨a,b⟩

/-- The critical atom probability. -/
def atomCut := cut_exists.choose

theorem atomCut_mem : atomCut ∈ Icc (0 : ℝ) (1/2) := cut_exists.choose_spec.1
theorem atomCut_eq : side pivot.p atomCut = log 2 / 2 := cut_exists.choose_spec.2

theorem atom_test (h : q ∈ Icc (0 : ℝ) 1) :
    side pivot.p q < log 2 / 2 ↔ q < atomCut := by
  rw [← atomCut_eq]
  refine ⟨fun lt => lt_of_not_ge fun le => ?_,fun lt =>
    side_rises pivot ⟨h.1,lt.le.trans atomCut_mem.2⟩ atomCut_mem lt⟩
  rcases le.eq_or_lt with e|u
  · exact lt.ne (congrArg _ e.symm)
  rcases h.2.eq_or_lt with e|v
  · rw [e,side_one,pivot_eq,atomCut_eq] at lt
    exact lt_irrefl _ lt
  have k := left_between pivot zero_le_one atomCut_mem.1 u v
  rw [left_zero,left_zero,left_zero,side_one,pivot_eq,atomCut_eq,min_self] at k
  exact k.not_ge (lt.trans_eq atomCut_eq).le

/-- At least one of the two private laws needs an atom below a
universal cutoff. Its presence anywhere suffices. -/
theorem nonempty_iff :
    (∃ n, Wins n μ ν) ↔ leastAtom μ ν < atomCut :=
  ever_iff.trans (atom_test (Ioc_subset_Icc_self (least_range μ ν)))

theorem atom_iff :
    (∃ n, Wins n μ ν) ↔ (∃ i, μ.p i < atomCut) ∨ (∃ j, ν.p j < atomCut) := by
  rw [nonempty_iff]
  constructor
  · intro h
    rcases min_lt_iff.mp h with l|r
    · exact .inl ⟨_,l⟩
    exact .inr ⟨_,r⟩
  rintro (⟨i,h⟩|⟨j,h⟩)
  · exact (least_left μ ν i).trans_lt h
  exact (least_right μ ν j).trans_lt h

end Rati.Condensation.NoisyParity.Masks.Parallel
