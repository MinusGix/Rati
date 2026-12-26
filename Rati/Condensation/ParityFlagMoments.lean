/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityHoles

/-!
# Moments of the two majority flags

Inclusion-exclusion subtracts the intersection of the flags. Its signed
term cancels the leading correction from the changed marginals in the
information bound. Retaining this term makes the error quadratic in
the correlation as well as in the flag probability.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning

namespace RareEvent
variable {n : Noise} {I J : Type} [Fintype I] [Fintype J] (E : RareEvent n I J)

/-- Signed mass of the marked rows. -/
def bias := E.x.marginal.p.expect (fun i => E.majority i * E.spin i)

theorem bias_le : |E.bias| ≤ E.size := by
  apply mean_abs
  intro i
  rw [abs_mul, unit_spin, mul_one, abs_of_nonneg (E.majority_mem i).1]

theorem imbalance_le : |E.imbalance| ≤ E.mass := by
  apply mean_abs
  intro w
  rw [abs_mul, unit_spin, mul_one, abs_of_nonneg (E.d_mem w).1]

theorem marked_chance (i : I) :
    (E.cond i).expect E.swap.majority = E.swap.size + corr n * E.spin i * E.swap.bias := by
  rw [cond_eq_mean, bias]
  simp only [mul_comm (E.swap.spin _)]
  rfl

theorem intersection :
    E.P.expect (fun w => E.majority w.1 * E.swap.majority w.2) =
      E.size * E.swap.size + corr n * E.bias * E.swap.bias := by
  rw [mean_row]
  simp only [ProbDist.expect_const_mul, marked_chance]
  unfold size bias
  rw [← E.x.marginal.p.expect_mul_const,
    ← E.x.marginal.p.expect_const_mul, ← E.x.marginal.p.expect_mul_const, ← ProbDist.expect_add]
  exact ProbDist.expect_congr _ (fun i => by ring)

private theorem mixed :
    E.P.expect (fun w => E.swap.majority w.2 * E.spin w.1) = corr n * E.swap.bias := by
  refine (E.mean_swap (fun w => E.swap.majority w.1 * E.spin w.2)).symm.trans ?_
  rw [mean_row]
  have h (j : J) : (E.swap.cond j).expect E.spin = corr n * E.swap.spin j := by
    rw [cond_eq_mean]
    change E.x.marginal.p.expect E.spin + _ *
      E.x.marginal.p.expect (fun i => E.spin i * E.spin i) = _
    simp only [spin_sq, spin_mean, ProbDist.expect_const, mul_one, zero_add]
  simp only [ProbDist.expect_const_mul, h]
  rw [bias, ← ProbDist.expect_const_mul]
  apply ProbDist.expect_congr
  intro j
  ring

/-- Missing and extra cells cost their mass. The other flag contributes
only a correlation times its mass, apart from the intersection. -/
theorem imbalance_close :
    |E.imbalance - E.bias| ≤ E.error + corr n * E.swap.size + 2 * E.size * E.swap.size := by
  have err : |E.imbalance - E.P.expect (fun w => E.union w * E.spin w.1)| ≤ E.error := by
    rw [imbalance, ← ProbDist.expect_sub]
    apply mean_abs
    intro w
    rw [← sub_mul, abs_mul, unit_spin, mul_one]
  have a : |E.P.expect (fun w => E.majority w.1 * E.swap.majority w.2 * E.spin w.1)| ≤
      2 * E.size * E.swap.size := by
    apply le_trans (mean_abs E.P (g := fun w => E.majority w.1 * E.swap.majority w.2)
      (fun w => by rw [abs_mul, unit_spin, mul_one, abs_of_nonneg
        (mul_nonneg (E.majority_mem w.1).1 (E.swap.majority_mem w.2).1)]))
    rw [intersection]
    have h : corr n * E.bias * E.swap.bias ≤ E.size * E.swap.size := by
      apply (le_abs_self _).trans
      rw [abs_mul, abs_mul, abs_of_pos (corr_pos n)]
      exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (corr_lt n).le).trans E.bias_le)
        E.swap.bias_le (abs_nonneg _) E.size_nonneg
    linarith
  have b : |corr n * E.swap.bias| ≤ corr n * E.swap.size := by
    rw [abs_mul, abs_of_pos (corr_pos n)]
    exact mul_le_mul_of_nonneg_left E.swap.bias_le (corr_pos n).le
  have c : E.P.expect (fun w => E.majority w.1 * E.spin w.1) = E.bias :=
    E.mean_fst (fun i => E.majority i * E.spin i)
  simp only [union, sub_mul, add_mul, ProbDist.expect_sub, ProbDist.expect_add, c, mixed] at err
  rw [abs_le] at a b err ⊢
  constructor <;> linarith only [a,b,err]

private theorem log_bound (weak : corr n ≤ 1 / 2) (w : I × J) :
    |log (E.ratio w)| ≤ 2 * corr n := by
  have p := E.ratio_pos w
  have a := E.ratio_mem w
  rw [abs_le]
  refine ⟨?_,by linarith [a.2, log_le_sub_one_of_pos p,corr_pos n]⟩
  apply le_trans _ (one_sub_inv_le_log_of_pos p)
  rw [le_sub_comm, inv_le_iff_one_le_mul₀ p]
  nlinarith [a.1, corr_pos n]

private theorem flag_info :
    E.P.expect (fun w => E.majority w.1 * log (E.ratio w)) = E.size * information n := by
  rw [mean_row]
  simp only [ProbDist.expect_const_mul, cond_info, ProbDist.expect_mul_const, size]

private theorem intersection_info :
    corr n * E.bias * E.swap.bias ≤
      E.P.expect (fun w => E.majority w.1 * E.swap.majority w.2 * log (E.ratio w)) := by
  have h : E.P.expect (fun w => E.majority w.1 * E.swap.majority w.2 * (E.ratio w)⁻¹) =
      E.size * E.swap.size := by
    unfold size
    rw [ProbDist.expect, Fintype.sum_prod_type, ProbDist.expect, ProbDist.expect,
      Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [P_eq]
    have pos := (E.ratio_pos (i,j)).ne'
    change _ * E.ratio (i,j) * (_ * _ * (E.ratio (i,j))⁻¹) = _
    field_simp
    rw [show E.swap.x = E.y from rfl]
    ring
  have eq := E.intersection
  rw [← h, ← sub_eq_iff_eq_add', ← ProbDist.expect_sub] at eq
  rw [← eq]
  apply ProbDist.expect_mono
  intro w
  have k := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (E.ratio_pos w))
    (mul_nonneg (E.majority_mem w.1).1 (E.swap.majority_mem w.2).1)
  rwa [mul_sub, mul_one] at k

theorem removed_upper (weak : corr n ≤ 1 / 2) :
    E.removed ≤ information n * (E.size + E.swap.size) -
      corr n * E.bias * E.swap.bias + 2 * corr n * E.error := by
  have e : E.removed - E.P.expect (fun w => E.union w * log (E.ratio w)) ≤
      2 * corr n * E.error := by
    rw [removed, error, ← ProbDist.expect_sub, ← ProbDist.expect_const_mul]
    apply ProbDist.expect_mono
    intro w
    rw [← sub_mul, mul_comm (2 * corr n)]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (E.log_bound weak w) (abs_nonneg _)
  have b := E.swap.flag_info
  rw [mean_swap] at b
  simp only [Prod.fst_swap, ratio_swap] at b
  simp only [union, sub_mul, add_mul, ProbDist.expect_sub, ProbDist.expect_add,
    flag_info, b] at e
  linarith only [e,E.intersection_info]

end RareEvent
end Rati.Condensation.NoisyParity.Masks.Weak
