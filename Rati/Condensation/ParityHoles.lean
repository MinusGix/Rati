/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityMajority
import Rati.Condensation.ParityCells

/-!
# A lower bound for information in the frequent label

Test the conditional mutual information against the original likelihood
ratio. Keeping the zero cells in the relative entropy inequality recovers
the hole weight from the majority approximation. The correction for the
two changed marginals is a single product of signed masses.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning

namespace RareEvent
variable {n : Noise} {I J : Type} [Fintype I] [Fintype J] (E : RareEvent n I J)
open Cells

/-- The unnormalized law retained by the frequent label. -/
def retained (w : I × J) := E.P w * (1 - E.d w)

/-- Signed left bit mass in the rare event. -/
def imbalance := E.P.expect (fun w => E.d w * E.spin w.1)

/-- Contribution of the rare cells to the original information. -/
def removed := E.P.expect (fun w => E.d w * log (E.ratio w))

theorem retained_nonneg (w : I × J) : 0 ≤ E.retained w :=
  mul_nonneg (E.P.nonneg _) (sub_nonneg.mpr (E.d_mem w).2)

theorem retained_total : ∑ w, E.retained w = 1 - E.mass := by
  simp only [retained, mass, ProbDist.expect, mul_sub, mul_one, Finset.sum_sub_distrib,
    E.P.sum_eq_one]

theorem retained_row (i : I) :
    row E.retained i = E.x.marginal.p i * (1 - E.freq i) := by
  change _ = E.x.marginal.p i * (1 - (E.cond i).expect (fun j => E.d (i,j)))
  rw [← (E.cond i).expect_const 1, ← ProbDist.expect_sub]
  simp only [row, retained, P_eq, ProbDist.expect, cond_eq, Finset.mul_sum, mul_assoc]

theorem retained_col (j : J) :
    col E.retained j = E.y.marginal.p j * (1 - E.swap.freq j) := by
  refine Eq.trans ?_ (E.swap.retained_row j)
  apply Finset.sum_congr rfl
  intro i _
  have a : E.swap.P (j,i) = E.P (i,j) := by
    rw [P_eq, P_eq, show E.swap.ratio (j,i) = E.ratio (i,j) from E.ratio_swap (i,j)]
    exact congrArg (· * E.ratio (i,j)) (mul_comm _ _)
  rw [retained, retained, a]
  rfl

private theorem signed_row :
    (∑ i, row E.retained i * E.spin i) = -E.imbalance := by
  rw [imbalance, mean_d, ← zero_sub, ← E.spin_mean]
  simp only [ProbDist.expect, retained_row, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

private theorem signed_col :
    (∑ j, col E.retained j * E.swap.spin j) = -E.swap.imbalance := by
  rw [← signed_row]
  apply Finset.sum_congr rfl
  intro j _
  rw [retained_col, retained_row]
  rfl

private theorem product_sum :
    (∑ w : I × J, row E.retained w.1 * col E.retained w.2 * E.ratio w) =
      (1 - E.mass)^2 + corr n * E.imbalance * E.swap.imbalance := by
  have r : ∑ i, row E.retained i = 1 - E.mass := by
    rw [← E.retained_total, Fintype.sum_prod_type]
    rfl
  have c : ∑ j, col E.retained j = 1 - E.mass := by
    rw [← E.retained_total, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  calc
    _ = (∑ i, row E.retained i) * (∑ j, col E.retained j) +
        corr n * ((∑ i, row E.retained i * E.spin i) *
          (∑ j, col E.retained j * E.swap.spin j)) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_mul_sum]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ratio_eq]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl (fun j _ => by ring)
    _ = _ := by rw [r,c,signed_row,signed_col]; ring

private theorem cell_bound (pos : 0 < 1 - E.mass) (w : I × J) :
    (1 - E.mass) * (E.retained w * log (E.ratio w) + E.retained w) + E.P w * E.hole w ≤
      (1 - E.mass) * (E.retained w * log (E.retained w / reference E.retained w)) +
        row E.retained w.1 * col E.retained w.2 * E.ratio w := by
  rcases E.binary w with h | h
  · have p : 0 < E.retained w := by
      simpa only [retained,h,sub_zero,mul_one] using (Axis.table n E.x E.y).pos w
    have a : 0 < row E.retained w.1 := p.trans_le
      (Finset.single_le_sum (f := fun j => E.retained (w.1,j))
        (fun _ _ => E.retained_nonneg _) (Finset.mem_univ w.2))
    have b : 0 < col E.retained w.2 := p.trans_le
      (Finset.single_le_sum (f := fun i => E.retained (i,w.2))
        (fun _ _ => E.retained_nonneg _) (Finset.mem_univ w.1))
    have c : 0 < reference E.retained w := by
      rw [reference, retained_total]
      exact div_pos (mul_pos a b) pos
    have d := E.ratio_pos w
    have f := sub_le_mul_log_div p.le (mul_pos c d).le (fun _ => (mul_pos c d).ne')
    rw [log_div p.ne' (mul_pos c d).ne',log_mul c.ne' d.ne'] at f
    have eq : (1 - E.mass) * reference E.retained w =
        row E.retained w.1 * col E.retained w.2 := by
      rw [reference, retained_total, mul_div_cancel₀ _ pos.ne']
    rw [log_div p.ne' c.ne', show E.hole w = 0 by simp [hole,h], ← eq]
    linarith only [mul_le_mul_of_nonneg_left f pos.le]
  · simp only [retained, h, sub_self, mul_zero, zero_mul, add_zero, zero_add, retained_row,
      retained_col, hole, P_eq]
    exact le_of_eq (by ring)

/-- The hole penalty survives even if the rare labels contribute no
conditional mutual information of their own. -/
theorem retained_bound (pos : 0 < 1 - E.mass) :
    (1 - E.mass) * (information n - contribution E.retained) + E.holes ≤
      (1 - E.mass) * E.removed + corr n * E.imbalance * E.swap.imbalance := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun w _ => E.cell_bound pos w)
  have k : ∑ w, E.retained w * log (E.ratio w) = information n - E.removed := by
    rw [← E.mean_info, removed, ← ProbDist.expect_sub]
    apply Finset.sum_congr rfl
    intro w _
    rw [retained]
    ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, k, retained_total, product_sum] at h
  unfold contribution holes ProbDist.expect
  linarith only [h]

end RareEvent
end Rati.Condensation.NoisyParity.Masks.Weak
