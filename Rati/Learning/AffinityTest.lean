/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.AffinityBound

/-! # Testing by a contrast of expectations

A difference in the mean of a statistic, together with a bound on
its second moment, gives a lower bound on squared Hellinger distance.
This provides an exponential testing guarantee for iid replicates.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Filter Real
open scoped Topology

variable {A : Type*} [Fintype A] (p q : ProbDist A ℝ)

/-- Squared Hellinger distance with range [0,2]. -/
def hellingerSq := 2 - 2 * bhattacharyya p q

theorem hellingerSq_eq :
    hellingerSq p q = ∑ a, (√(p a) - √(q a)) ^ 2 :=
  (sum_sq_sqrt_sub_eq p q).symm

theorem hellingerSq_nonneg : 0 ≤ hellingerSq p q := by
  rw [hellingerSq_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem contrast_le (t : A → ℝ) :
    (p.expect t - q.expect t) ^ 2 ≤
      hellingerSq p q * (2 * (p.expect (fun a => t a ^ 2) + q.expect (fun a => t a ^ 2))) := by
  have hid : p.expect t - q.expect t =
      ∑ a, (√(p a) - √(q a)) * ((√(p a) + √(q a)) * t a) := by
    rw [expect, expect, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by
      rw [← mul_assoc, mul_comm (_ - _) (_ + _), ← sq_sub_sq,
        Real.sq_sqrt (p.nonneg _), Real.sq_sqrt (q.nonneg _), sub_mul]
  rw [hid, hellingerSq_eq]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [expect, expect, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mul_pow, ← add_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith [sq_nonneg (√(p a) - √(q a)), Real.sq_sqrt (p.nonneg a),
    Real.sq_sqrt (q.nonneg a)]

theorem overlap_le_affinity : 1 - tvDist p q ≤ bhattacharyya p q := by
  rw [← sum_min_eq_one_sub_tvDist]
  refine Finset.sum_le_sum fun a _ => ?_
  have hn := le_min (p.nonneg a) (q.nonneg a)
  exact (Real.sqrt_sq hn).symm.trans_le (sqrt_le_sqrt (by
    rw [sq]; exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hn (p.nonneg _)))

theorem panel_test (N : ℕ) :
    1 - tvDist (p.iid N) (q.iid N) ≤ exp (-(N * hellingerSq p q) / 2) := by
  refine (overlap_le_affinity _ _).trans ?_
  rw [bhattacharyya_iid, show -(N * hellingerSq p q) / 2 =
    N * (bhattacharyya p q - 1) by unfold hellingerSq; ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (bhattacharyya_nonneg p q)
    (by simpa using Real.add_one_le_exp (bhattacharyya p q - 1)) _

theorem panel_sufficient {E : ℕ → Type*} [∀ i, Fintype (E i)] {N : ℕ → ℕ}
    {P Q : (i : ℕ) → ProbDist (E i) ℝ}
    (h : Tendsto (fun i => N i * hellingerSq (P i) (Q i)) atTop atTop) :
    Tendsto (fun i => 1 - tvDist ((P i).iid (N i)) ((Q i).iid (N i))) atTop (𝓝 0) := by
  refine squeeze_zero (fun i => sub_nonneg.mpr (tvDist_le_one _ _))
    (fun i => panel_test _ _ _) ?_
  refine tendsto_exp_atBot.comp (tendsto_atBot.mpr fun b => ?_)
  filter_upwards [h.eventually (eventually_ge_atTop (-2*b))] with i hi
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)

end Rati.Learning.ProbDist
