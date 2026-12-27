/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueGain

/-!
# Minimum worst excess for two successive messages
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Local TwoReader

variable (n : Noise) {t q r : ℝ}

def value := sInf (maxExcess '' attainable n)

/-- The square of two mark probabilities is compact. In particular the
infimum over unconstrained finite alphabets and mask laws is attained. -/
theorem minimum : IsLeast (maxExcess '' attainable n) (value n) := by
  let k := Icc (0 : ℝ) 1
  let f := fun a : ℝ × ℝ => Priority.cost n.p a.1 a.2
  have c : Continuous f := by
    unfold f Priority.cost joint side Priority.left entropy second
    fun_prop
  have h : IsCompact (k ×ˢ k) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,lo⟩ := h.exists_isMinOn ⟨(0,0),by simp [k]⟩ c.continuousOn
  have m : IsLeast (maxExcess '' attainable n) (f (x,y)) := by
    refine ⟨⟨_,attainable_marks n hx hy,rfl⟩,?_⟩
    rintro _ ⟨z,ok,rfl⟩
    obtain ⟨q,hq,r,hr,p⟩ := (budget_iff n).mp (show feasible n z from ⟨z,ok,le_rfl⟩)
    exact (lo (show (q,r) ∈ k ×ˢ k from ⟨hq,hr⟩)).trans (maxExcess_mono p)
  unfold value
  rwa [m.csInf_eq]

theorem lower_marks (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    value n ≤ Priority.cost n.p q r :=
  (minimum n).2 ⟨_,attainable_marks n hq hr,rfl⟩

theorem le_iff : value n ≤ t ↔ feasible n (t,t,t) := by
  constructor
  · intro h
    obtain ⟨z,k,e⟩ := (minimum n).1
    exact ⟨z,k,maxExcess_le.mp (e.trans_le h)⟩
  rintro ⟨z,k,le⟩
  exact ((minimum n).2 (show maxExcess z ∈ _ from ⟨z,k,rfl⟩)).trans (maxExcess_le.mpr le)

/-- One scalar comparison works even beyond the AND budget. -/
theorem test : value n ≤ t ↔ 0 ≤ t ∧ remaining n t ≤ t := by
  rw [le_iff,diagonal]

theorem positive : 0 < value n := by
  rw [← not_le,test,remaining_zero]
  have h : binEntropy n.p < log 2 := binEntropy_lt_log_two.mpr (by linarith only [n.small])
  exact fun e => (sub_pos.mpr h).not_ge e.2

/-- Disclose the entire second bit on a miss. Even a small first
mark gives a strict discount on the bit price. -/
theorem below_bit : value n < binEntropy n.p := by
  have h := budget_pos n
  obtain ⟨q,e⟩ := first_spec n (end_mem n)
  have x := first_pos n h
  refine (lower_marks n (Ico_subset_Icc_self q) (right_mem_Icc.mpr zero_le_one)).trans_lt ?_
  rw [Priority.cost,e,joint_swap,joint_one,max_lt_iff,max_lt_iff]
  refine ⟨⟨?_,by linarith only [h]⟩,by linarith only [h]⟩
  exact (discount n x (right_mem_Ioc.mpr zero_lt_one)).trans_eq (side_one _)

end Rati.Condensation.NoisyParity.Masks.Dialogue
