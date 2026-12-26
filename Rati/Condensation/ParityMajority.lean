/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRareEvent

/-!
# Approximating a rare event by a union of rows and columns

Mark a report when at least half its row or column is rare. If the rare
mass is small, the error of the union rule is controlled by the product
mass of the holes in the frequent label.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning

namespace RareEvent
variable {n : Noise} {I J : Type} [Fintype I] [Fintype J] (E : RareEvent n I J)

def majority (i : I) : ℝ := if 1 / 2 ≤ E.freq i then 1 else 0

def size := E.x.marginal.p.expect E.majority

def union (w : I × J) :=
  E.majority w.1 + E.swap.majority w.2 - E.majority w.1 * E.swap.majority w.2

def error := E.P.expect (fun w => |E.d w - E.union w|)

def hole (w : I × J) := E.d w * (1 - E.freq w.1) * (1 - E.swap.freq w.2)

def holes := E.P.expect E.hole

theorem majority_binary (i : I) : E.majority i = 0 ∨ E.majority i = 1 := by
  unfold majority
  split <;> simp

theorem majority_mem (i : I) : E.majority i ∈ Icc (0 : ℝ) 1 := by
  rcases E.majority_binary i with h | h <;> simp [h]

theorem size_nonneg : 0 ≤ E.size := mean_nonneg _ (fun i => (E.majority_mem i).1)

theorem size_le : E.size ≤ 2 * E.mass := by
  rw [← mean_freq, ← ProbDist.expect_const_mul]
  apply ProbDist.expect_mono
  intro i
  rw [majority]
  split <;> linarith [(E.freq_mem i).1]

theorem union_swap (w : I × J) : E.swap.union w.swap = E.union w := by
  change E.swap.majority w.2 + E.majority w.1 - E.swap.majority w.2 * E.majority w.1 = _
  rw [union]
  ring

theorem error_swap : E.swap.error = E.error := by
  rw [error, mean_swap]
  simp only [union_swap]
  rfl

theorem error_nonneg : 0 ≤ E.error := mean_nonneg _ (fun _ => abs_nonneg _)

theorem mass_le : E.mass ≤ E.size + E.swap.size + E.error := by
  unfold mass size error
  rw [← E.mean_fst E.majority, show E.swap.x.marginal.p.expect E.swap.majority =
    E.P.expect (fun w => E.swap.majority w.2) from (E.mean_snd _).symm,
    ← ProbDist.expect_add, ← ProbDist.expect_add]
  apply ProbDist.expect_mono
  intro w
  have h := le_abs_self (E.d w - E.union w)
  rw [union] at h ⊢
  linarith only [h, mul_nonneg (E.majority_mem w.1).1 (E.swap.majority_mem w.2).1]

theorem hole_nonneg (w : I × J) : 0 ≤ E.hole w :=
  mul_nonneg (mul_nonneg (E.d_mem w).1 (sub_nonneg.mpr (E.freq_mem w.1).2))
    (sub_nonneg.mpr (E.swap.freq_mem w.2).2)

theorem hole_swap (w : I × J) : E.swap.hole w.swap = E.hole w := by
  change E.d w * (1 - E.swap.freq w.2) * (1 - E.freq w.1) = _
  rw [hole]
  ring

/-- In a marked row, rare cells have total conditional mass at least
one half. Weighting by the column's chance of the frequent label leaves
at least a third, since the average rare frequency is at most twice m. -/
private theorem row_holes (small : E.mass ≤ 1 / 12) (i : I) :
    (E.cond i).expect (fun j => (1 - E.d (i,j)) * E.majority i) ≤
      3 * (E.cond i).expect (fun j => E.hole (i,j) * E.majority i) := by
  have fold : (E.cond i).expect (fun j => E.d (i,j)) = E.freq i := rfl
  by_cases h : 1 / 2 ≤ E.freq i
  · have avg := E.cond_upper i (f := E.swap.freq) (fun j => (E.swap.freq_mem j).1)
    have eq : E.y.marginal.p.expect E.swap.freq = E.mass :=
      E.swap.mean_freq.trans E.mass_swap
    rw [eq] at avg
    have a : (E.cond i).expect (fun j => E.d (i,j) * E.swap.freq j) ≤
        (E.cond i).expect E.swap.freq := (E.cond i).expect_mono (fun j =>
      mul_le_of_le_one_left (E.swap.freq_mem j).1 (E.d_mem (i,j)).2)
    have b : (1 : ℝ) / 3 ≤ (E.cond i).expect (fun j => E.d (i,j) * (1 - E.swap.freq j)) := by
      simp only [mul_sub, mul_one, ProbDist.expect_sub, fold]
      linarith
    simp only [majority, ite_eq_left h, mul_one, hole, mul_right_comm (E.d (i,_)) (1 - E.freq i),
      ProbDist.expect_mul_const, ProbDist.expect_sub, ProbDist.expect_const, fold]
    linarith only [mul_le_mul_of_nonneg_right b (sub_nonneg.mpr (E.freq_mem i).2)]
  · simp [show E.majority i = 0 from ite_eq_right h]

private theorem missed (small : E.mass ≤ 1 / 12) :
    E.P.expect (fun w => (1 - E.d w) * E.majority w.1) ≤
      3 * E.P.expect (fun w => E.hole w * E.majority w.1) := by
  rw [mean_row, mean_row, ← ProbDist.expect_const_mul]
  exact ProbDist.expect_mono _ (E.row_holes small)

private theorem cell_error (w : I × J) :
    |E.d w - E.union w| + 3 * (E.hole w * E.majority w.1) +
      3 * (E.hole w * E.swap.majority w.2) ≤
      6 * E.hole w + (1 - E.d w) * E.majority w.1 + (1 - E.d w) * E.swap.majority w.2 := by
  have nonneg := E.hole_nonneg w
  rw [union]
  rcases E.binary w with h | h
  · have zero : E.hole w = 0 := by simp [hole, h]
    rcases E.majority_binary w.1 with a | a <;> rcases E.swap.majority_binary w.2 with b | b <;>
      norm_num [a,b,h,zero]
  · by_cases a : 1 / 2 ≤ E.freq w.1
    · rw [show E.majority w.1 = 1 from ite_eq_left a]
      rcases E.swap.majority_binary w.2 with b | b <;> norm_num [b,h] <;> linarith
    rw [show E.majority w.1 = 0 from ite_eq_right a]
    by_cases b : 1 / 2 ≤ E.swap.freq w.2
    · rw [show E.swap.majority w.2 = 1 from ite_eq_left b]
      norm_num [h]
      linarith
    rw [show E.swap.majority w.2 = 0 from ite_eq_right b]
    norm_num [h, hole]
    nlinarith [mul_nonneg (show 0 ≤ 1/2 - E.freq w.1 by linarith)
      (show 0 ≤ 1/2 - E.swap.freq w.2 by linarith)]

/-- This bound does not need a support bound on either axis. -/
theorem error_le_holes (small : E.mass ≤ 1 / 12) : E.error ≤ 6 * E.holes := by
  have a := E.missed small
  have b := E.swap.missed (E.mass_swap.trans_le small)
  rw [mean_swap, mean_swap] at b
  simp only [hole_swap, show ∀ w, E.swap.d w.swap = E.d w from fun _ => rfl,
    Prod.fst_swap] at b
  have c := E.P.expect_mono E.cell_error
  simp only [ProbDist.expect_add, ProbDist.expect_const_mul] at c
  unfold error holes
  linarith only [a,b,c]

end RareEvent
end Rati.Condensation.NoisyParity.Masks.Weak
