/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueComparison
import Rati.Condensation.ParityTrialMove

/-!
# The best full reply
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Priority.Diagonal TwoReader

variable (n : Noise) {q : ℝ}

/-- Even at independence a half mark costs more than three quarters
of a bit. Transporting that margin bounds the first rate uniformly. -/
theorem half_expensive : Priority.left n.p (1/2) 1 < side n.p (1/2) := by
  have quarter : 3 * log 2 < 4 * binEntropy (1 / 4) := by
    have h := log_neg (by positivity) (show (2 : ℝ)^3 * (1 / 4) * (3/4)^3 < 1 by norm_num)
    simp (disch := positivity) only [log_mul,log_pow] at h
    norm_num [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog] at h ⊢
    linarith
  have le := carried_le (a := 0) (v := 1 / 2) (r := 1 / 2) (by norm_num)
    n.pos le_rfl (by linarith only [n.small]) (by norm_num)
  have half : binEntropy (1 / 2) = log 2 := binEntropy_eq_log_two.mpr (by norm_num)
  rw [left_zero,left_zero] at le
  have e : side (1/2) (carried 0 ((1-(1-n.p)*0)*(1/2)) (1/2)) = binEntropy (1/4) := by
    norm_num [carried,side]
  rw [half,e] at le
  rw [bit_reply]
  linarith only [quarter,le,binEntropy_le_log_two (p := n.p)]

private theorem full_exists :
    ∃ q ∈ Ioo (0 : ℝ) (1/2), side n.p q = Priority.left n.p q 1 := by
  let f := fun q => side n.p q - Priority.left n.p q 1
  have c : Continuous f := by unfold f side Priority.left; fun_prop
  have low : f 0 < 0 := by
    rw [show f 0 = -binEntropy n.p by simp [f,left_zero,side]]
    exact neg_neg_of_pos (entropy_pos n)
  obtain ⟨x,hx,k⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1/2)
    c.continuousOn (show (0 : ℝ) ∈ Ioo _ _ from ⟨low,sub_pos.mpr (half_expensive n)⟩)
  exact ⟨x,hx,sub_eq_zero.mp k⟩

/-- Balance the first mark against a complete reply after a miss. -/
def fullRate := (full_exists n).choose

def fullPrice := side n.p (fullRate n)

theorem full_mem : fullRate n ∈ Ioo (0 : ℝ) (1/2) := (full_exists n).choose_spec.1

theorem full_unit : fullRate n ∈ Ioo (0 : ℝ) 1 :=
  ⟨(full_mem n).1,(full_mem n).2.trans (by norm_num)⟩

theorem full_eq : fullPrice n = Priority.left n.p (fullRate n) 1 :=
  (full_exists n).choose_spec.2

theorem full_below : fullPrice n < binEntropy n.p := by
  rw [full_eq,bit_reply]
  linarith only [mul_pos (full_mem n).1 (entropy_pos n)]

theorem full_first : firstMark n (fullPrice n) = fullRate n :=
  first_unique n (Ioo_subset_Icc_self (full_unit n)) (full_below n)

theorem full_cost : Priority.cost n.p (fullRate n) 1 = fullPrice n := by
  have h : 0 ≤ fullPrice n :=
    Parallel.side_nn n (Ioo_subset_Icc_self (full_unit n))
  rw [Priority.cost,joint_swap,joint_one,← full_eq]
  change max (max (fullPrice n) (fullPrice n)) 0 = _
  rw [max_self,max_eq_left h]

theorem full_cap : value n ≤ fullPrice n :=
  (lower_marks n (Ioo_subset_Icc_self (full_unit n)) (right_mem_Icc.mpr zero_le_one)).trans_eq
    (full_cost n)

theorem full_pos : 0 < fullPrice n := (positive n).trans_le (full_cap n)

/-- Positive first marks larger than the crossing cost more than
the full-reply balance, including marks on the far side of the
entropy maximum. -/
theorem full_forces (hq : q ∈ Icc (0 : ℝ) 1) (le : side n.p q ≤ fullPrice n) :
    q ≤ fullRate n :=
  ((first_greatest n (full_pos n).le).2 (show q ∈ _ from ⟨hq,le⟩)).trans_eq (full_first n)

theorem full_strict {x y : ℝ} (h : x < y) :
    Priority.left n.p y 1 < Priority.left n.p x 1 := by
  rw [bit_reply,bit_reply]
  exact mul_lt_mul_of_pos_right (by linarith only [h]) (entropy_pos n)

theorem full_le (h : q ≤ fullRate n) : fullPrice n ≤ Priority.left n.p q 1 :=
  (full_eq n).trans_le (left_anti n h (right_mem_Icc.mpr zero_le_one))

theorem full_necessary (hq : q ∈ Icc (0 : ℝ) 1)
    (h : Priority.cost n.p q 1 ≤ fullPrice n) : q = fullRate n := by
  rw [Priority.cost,max_le_iff,max_le_iff] at h
  exact (full_forces n hq h.1.2).eq_or_lt.resolve_right fun l =>
    h.1.1.not_gt ((full_eq n).trans_lt (full_strict n l))

/-- Signs on the entire unit interval, including the descending
part of the side entropy. -/
theorem full_sign (hq : q ∈ Icc (0 : ℝ) 1) :
    (side n.p q < Priority.left n.p q 1 ↔ q < fullRate n) ∧
    (Priority.left n.p q 1 < side n.p q ↔ fullRate n < q) := by
  rcases lt_trichotomy q (fullRate n) with l|e|r
  · have a := side_rises n ⟨hq.1,l.le.trans (full_mem n).2.le⟩
      (Ioo_subset_Icc_self (full_mem n)) l
    have c := a.trans_le (full_le n l.le)
    exact ⟨iff_of_true c l,iff_of_false c.not_gt l.not_gt⟩
  · rw [e,← full_eq]
    simp [fullPrice]
  have b : fullPrice n < side n.p q := lt_of_not_ge fun h => r.not_ge (full_forces n hq h)
  have c := (full_strict n r).trans ((full_eq n).symm.trans_lt b)
  exact ⟨iff_of_false c.not_gt r.not_gt,iff_of_true c r⟩

theorem full_unique (hq : q ∈ Icc (0 : ℝ) 1)
    (e : side n.p q = Priority.left n.p q 1) : q = fullRate n := by
  exact le_antisymm (le_of_not_gt fun l => e.not_gt ((full_sign n hq).2.mpr l))
    (le_of_not_gt fun l => e.not_lt ((full_sign n hq).1.mpr l))

end Rati.Condensation.NoisyParity.Masks.Dialogue
