/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDiagonalBound
import Rati.Condensation.ParityBudget
import Rati.Learning.BinaryEntropy
import Rati.Condensation.BinaryBounds

/-!
# A single symmetric information equation without a budget cutoff

For two identical local tests let the shared message be the pair of
answers. Its information about either report minus the information
between the reports is exactly the singleton cost minus the joint
cost. This difference changes sign once on the entire unit interval.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Diagonal
open Real Set

/-- Geometric mean bound on the information left after both tests miss. -/
theorem silent_bound (n : Noise) {q r : ℝ} (h : q < 1) (k : r < 1) :
    joint n.p q r ≤ (1 - n.p) * log 2 * √((1 - q) * (1 - r)) := by
  have a := (Rati.Learning.binary_mass_entropy zero_le_one
    (mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr k.le))).1
  rw [one_mul] at a
  have v := mul_le_mul_of_nonneg_left a (by linarith [n.small] : 0 ≤ 1 - n.p)
  have e := joint_diagonal_bound n h k
  rw [pairEntropy] at e
  linarith only [e,v]

variable (n : Noise) {q r : ℝ}

/-- The singleton cost dominates half the entropy of the local
coin. The two possible bit values divide the mark mass. -/
theorem side_half (h : q ∈ Icc (0 : ℝ) 1) :
    binEntropy q / 2 ≤ side n.p q := by
  have a := Converse.concentrate strictConcave_binEntropy.concaveOn le_rfl h.2
    (mul_nonneg n.pos.le h.1) (mul_le_of_le_one_left h.1 (by linarith [n.small] : n.p ≤ 1))
    (y := (1-n.p)*q) (by ring)
  rw [binEntropy_zero,zero_add] at a
  exact div_le_div_of_nonneg_right a zero_le_two

/-- Large marks cannot balance the joint and singleton costs even
when the gate budget is ignored. -/
theorem large_mark (h : q ∈ Icc (1 / 2 : ℝ) 1) : joint n.p q q < side n.p q := by
  rcases h.2.eq_or_lt with eq|lt
  · rw [eq,joint_one,side,mul_one,mul_one,binEntropy_one_sub]
    linarith only [budget_pos n]
  have k := silent_bound n lt lt
  rw [sqrt_mul_self (sub_nonneg.mpr lt.le)] at k
  have a := binary_chord (sub_nonneg.mpr lt.le) (by linarith only [h.1])
  rw [binEntropy_one_sub] at a
  have e := mul_pos (mul_pos n.pos (log_pos (by norm_num : (1 : ℝ) < 2))) (sub_pos.mpr lt)
  linarith only [a,k,e,side_half n (Icc_subset_Icc_left (by norm_num) h)]

theorem side_rises : StrictMonoOn (side n.p) (Icc (0 : ℝ) (1 / 2)) := by
  intro x hx y hy h
  have k {a : ℝ} (p : 0 < a) (u : a < 1) :
      binEntropy (a * x) < binEntropy (a * y) := by
    have pos := mul_nonneg p.le hx.1
    have up := mul_lt_mul_of_pos_left h p
    have b : a * y ≤ 2⁻¹ := by
      linarith only [hy.2,mul_le_of_le_one_left (show 0 ≤ y from hy.1) u.le]
    exact binEntropy_strictMonoOn ⟨pos,up.le.trans b⟩ ⟨pos.trans up.le,b⟩ up
  exact div_lt_div_of_pos_right (add_lt_add (k n.pos (by linarith [n.small]))
    (k (a := 1 - n.p) (by linarith [n.small]) (by linarith [n.pos]))) (by norm_num)

/-- Equal to I(S;X) - I(X;Y) for the separate local tests. -/
def imbalance (q : ℝ) := side n.p q - joint n.p q q

theorem imbalance_rises : StrictMonoOn (imbalance n) (Icc (0 : ℝ) (1 / 2)) := by
  intro x hx y hy lt
  have a : x < 1 := by linarith only [hx.2]
  have b : y < 1 := by linarith only [hy.2]
  exact sub_lt_sub (side_rises n hx hy lt)
    ((joint_strict_right n b a.le b.le lt).trans (joint_strict_left n a a.le b.le lt))

theorem imbalance_start : imbalance n 0 < 0 := by
  have a := binEntropy_lt_log_two.mpr (show n.p ≠ 2⁻¹ by linarith [n.small])
  simp [imbalance,joint,entropy,second,left,side]
  linarith only [a]

theorem imbalance_end (h : q ∈ Icc (1 / 2 : ℝ) 1) : 0 < imbalance n q :=
  sub_pos.mpr (large_mark n h)

theorem exists_balance : ∃ q ∈ Ioo (0 : ℝ) (1 / 2), imbalance n q = 0 := by
  have c : Continuous (imbalance n) := by
    unfold imbalance joint side entropy second left
    fun_prop
  have l := imbalance_start n
  have u := imbalance_end n (q := 1 / 2) (by norm_num)
  obtain ⟨q,h,e⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    c.continuousOn ⟨l.le,u.le⟩
  exact ⟨q,⟨lt_of_le_of_ne h.1 (fun eq => l.ne (eq.symm ▸ e)),
    lt_of_le_of_ne h.2 (fun eq => u.ne' (eq ▸ e))⟩,e⟩

/-- The unique bias at which the two local tests pin both reports. -/
def balanced := (exists_balance n).choose

theorem balanced_mem : balanced n ∈ Ioo (0 : ℝ) (1 / 2) :=
  (exists_balance n).choose_spec.1

theorem balanced_zero : imbalance n (balanced n) = 0 :=
  (exists_balance n).choose_spec.2

theorem balance_sign (h : q ∈ Icc (0 : ℝ) 1) :
    (imbalance n q < 0 ↔ q < balanced n) ∧ (imbalance n q = 0 ↔ q = balanced n) ∧
      (0 < imbalance n q ↔ balanced n < q) := by
  have m := balanced_mem n
  rcases le_total q (1 / 2) with small|large
  · have a : q ∈ Icc (0 : ℝ) (1 / 2) := ⟨h.1,small⟩
    have b := Ioo_subset_Icc_self m
    have f := imbalance_rises n
    exact ⟨by rw [← balanced_zero n,f.lt_iff_lt a b],by rw [← balanced_zero n,f.eq_iff_eq a b],
      by rw [← balanced_zero n,f.lt_iff_lt b a]⟩
  have a := imbalance_end n ⟨large,h.2⟩
  have b := m.2.trans_le large
  simp [a,a.ne',a.not_gt,b,b.ne',b.not_gt]

theorem balanced_joint : joint n.p (balanced n) (balanced n) = side n.p (balanced n) :=
  (sub_eq_zero.mp (balanced_zero n)).symm

theorem unique_balance :
    ∃! q, q ∈ Icc (0 : ℝ) 1 ∧ joint n.p q q = side n.p q := by
  have h := balanced_mem n
  exact ⟨balanced n,⟨⟨h.1.le,by linarith only [h.2]⟩,balanced_joint n⟩,fun _ b =>
    (balance_sign n b.1).2.1.mp (sub_eq_zero.mpr b.2.symm)⟩

end Rati.Condensation.NoisyParity.Masks.Priority.Diagonal
