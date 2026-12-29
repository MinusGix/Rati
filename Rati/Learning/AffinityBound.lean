/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Experiments

/-! # Necessary separation of replicated finite experiments

Compare both laws to a common reference distribution. A lower
density bound controls the Hellinger distance by a quadratic
discrepancy and prevents one record from separating the laws.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Filter Set Real
open scoped Topology

variable {A : Type*} [Fintype A] {p q r : ProbDist A ℝ} {η : ℝ}

/-- Squared distance between the two densities in L² of r.
Use a strictly positive reference. -/
def referenceDistance (r p q : ProbDist A ℝ) : ℝ :=
  ∑ a, (p a - q a) ^ 2 / r a

theorem affinity_overlap (p q : ProbDist A ℝ) :
    bhattacharyya p q ≤ √(1 - tvDist p q) * √2 := by
  have h (a) : √(p a * q a) = √(min (p a) (q a)) * √(max (p a) (q a)) := by
    rw [← Real.sqrt_mul (le_min (p.nonneg _) (q.nonneg _)), min_mul_max]
  simp_rw [bhattacharyya, h]
  rw [← sum_min_eq_one_sub_tvDist]
  refine (Real.sum_sqrt_mul_sqrt_le _ (fun a => le_min (p.nonneg a) (q.nonneg a))
    (fun a => (p.nonneg a).trans (le_max_left _ (q a)))).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (sqrt_nonneg _)
  calc
    _ ≤ ∑ a, (p a + q a) := Finset.sum_le_sum fun a _ =>
      max_le (le_add_of_nonneg_right (q.nonneg _)) (le_add_of_nonneg_left (p.nonneg _))
    _ = 2 := by rw [Finset.sum_add_distrib, p.sum_eq_one, q.sum_eq_one]; norm_num

theorem affinity_lower (hp : ∀ a, η * r a ≤ p a) (hq : ∀ a, η * r a ≤ q a)
    (hη : 0 < η) : η ≤ bhattacharyya p q := by
  have he : ∑ a, η * r a = η := by rw [← Finset.mul_sum, r.sum_eq_one, mul_one]
  rw [← he]
  refine Finset.sum_le_sum fun a _ => ?_
  have hh := mul_nonneg hη.le (r.nonneg a)
  exact (sqrt_sq hh).symm.trans_le
    (sqrt_le_sqrt (by rw [sq]; exact mul_le_mul (hp a) (hq a) hh (p.nonneg a)))

theorem affinity_deficit (hr : ∀ a, 0 < r a) (hp : ∀ a, η * r a ≤ p a) :
    η * (2 - 2 * bhattacharyya p q) ≤ referenceDistance r p q := by
  rw [← sum_sq_sqrt_sub_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => (le_div_iff₀ (hr a)).mpr ?_
  have hb : η * r a ≤ (√(p a) + √(q a)) ^ 2 :=
    (hp a).trans ((Real.sq_sqrt (p.nonneg _)).symm.le.trans
      (pow_le_pow_left₀ (sqrt_nonneg _) (le_add_of_nonneg_right (sqrt_nonneg _)) 2))
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans_eq ?_
  rw [← mul_pow, ← sq_sub_sq, Real.sq_sqrt (p.nonneg _), Real.sq_sqrt (q.nonneg _)]

theorem affinity_log_gap (hη : 0 < η) (hl : η ≤ bhattacharyya p q) :
    η * (-Real.log (bhattacharyya p q)) ≤ 1 - bhattacharyya p q := by
  have hc := hη.trans_le hl
  have ht := log_le_sub_one_of_pos (inv_pos.mpr hc)
  rw [Real.log_inv] at ht
  refine (mul_le_mul_of_nonneg_right hl (neg_nonneg.mpr
    (Real.log_nonpos hc.le (bhattacharyya_le_one p q)))).trans ?_
  refine (mul_le_mul_of_nonneg_left ht hc.le).trans ?_
  rw [mul_sub, mul_inv_cancel₀ hc.ne', mul_one]

theorem log_affinity (hr : ∀ a, 0 < r a) (hp : ∀ a, η * r a ≤ p a)
    (hq : ∀ a, η * r a ≤ q a) (hη : 0 < η) :
    η ^ 2 * (-Real.log (bhattacharyya p q)) ≤ referenceDistance r p q := by
  have hl := affinity_lower hp hq hη
  have hs := affinity_log_gap hη hl
  refine le_trans ?_ (affinity_deficit (q := q) hr hp)
  rw [sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs.trans (by linarith [bhattacharyya_le_one p q])) hη.le

/-- Quantitative obstruction to testing the pair on a panel. -/
theorem panel_overlap_bound (N : ℕ) (hr : ∀ a, 0 < r a)
    (hp : ∀ a, η * r a ≤ p a) (hq : ∀ a, η * r a ≤ q a) (hη : 0 < η) :
    exp (-(N * referenceDistance r p q) / η ^ 2) ≤
      √(1 - tvDist (p.iid N) (q.iid N)) * √2 := by
  refine le_trans ?_ (affinity_overlap _ _)
  rw [bhattacharyya_iid]
  have hc := hη.trans_le (affinity_lower hp hq hη)
  rw [← Real.exp_log (pow_pos hc N), Real.log_pow, Real.exp_le_exp, div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (log_affinity hr hp hq hη) (Nat.cast_nonneg (α := ℝ) N)]

/-- If overlap vanishes, panel size times the one-record quadratic
discrepancy must diverge. -/
theorem panel_necessary {E : ℕ → Type*} [∀ i, Fintype (E i)] {N : ℕ → ℕ}
    {R P Q : (i : ℕ) → ProbDist (E i) ℝ}
    (hr : ∀ i a, 0 < R i a) (hp : ∀ i a, η * R i a ≤ P i a)
    (hq : ∀ i a, η * R i a ≤ Q i a) (hη : 0 < η)
    (ho : Tendsto (fun i => 1 - tvDist ((P i).iid (N i)) ((Q i).iid (N i))) atTop (𝓝 0)) :
    Tendsto (fun i => N i * referenceDistance (R i) (P i) (Q i)) atTop atTop := by
  have hh := ho.sqrt.mul_const (√2)
  rw [Real.sqrt_zero, zero_mul] at hh
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hh.eventually (gt_mem_nhds (exp_pos (-b / η ^ 2)))] with i hi
  have ht := (panel_overlap_bound (N i) (hr i) (hp i) (hq i) hη).trans_lt hi
  rw [Real.exp_lt_exp, div_lt_div_iff_of_pos_right (by positivity), neg_lt_neg_iff] at ht
  exact ht.le

end Rati.Learning.ProbDist
