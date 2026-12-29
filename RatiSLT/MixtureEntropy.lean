/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CellLogMoment
import Rati.Learning.AffinityBound

/-! # Tangent inequalities for relative entropy

For one observation along a positive affine family, control
the increment of KL divergence between any two mixture weights
in the first half of the segment, including the reference.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Rati.Learning Rati.Math

variable {A : Type*} [Fintype A] {p q r z : ProbDist A ℝ} {t u : ℝ}

def logRatio (p q : ProbDist A ℝ) (a : A) := log (q a / p a)

theorem entropy_tangent (hp : ∀ a, 0 < p a) (hr : ∀ a, 0 < r a) (hz : ∀ a, 0 < z a) :
    (∑ a, (r a - z a) * logRatio p z a) ≤ klDiv r p - klDiv z p := by
  have hh := klDiv_nonneg (p := r) (q := z) fun a _ => (hz a).ne'
  refine le_trans (le_add_of_nonneg_left hh) (le_of_eq ?_)
  rw [klDiv, klDiv, klDiv, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [logRatio, log_div (hr a).ne' (hz a).ne', log_div (hr a).ne' (hp a).ne',
    log_div (hz a).ne' (hp a).ne']
  ring

theorem mixture_kl (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a)
    (ht : 0 ≤ t) (htu : t ≤ u) (hu : u ≤ 1 / 2)
    (hr : ∀ a, r a = cell (p a) (q a) t)
    (hz : ∀ a, z a = cell (p a) (q a) u) :
    (u - t) * t * p.triangular q ≤ klDiv z p - klDiv r p ∧
    klDiv z p - klDiv r p ≤ (u - t) * (2 * u) * p.referenceDistance p q := by
  have hr' (a) : 0 < r a := (hr a).symm ▸ cell_pos (hp a) (hq a) ⟨ht, by linarith⟩
  have hz' (a) : 0 < z a := (hz a).symm ▸ cell_pos (hp a) (hq a)
    ⟨ht.trans htu, by linarith⟩
  have h (a) : z a - r a = (u - t) * (q a - p a) := by
    rw [hr, hz, cell, cell]
    ring
  constructor
  · refine le_trans ?_ (entropy_tangent hp hz' hr')
    rw [ProbDist.triangular, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [h, logRatio, hr, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (log_slope (hp a) (hq a) ⟨ht, htu.trans hu⟩).1 (sub_nonneg.mpr htu)
  have hh := entropy_tangent hp hr' hz'
  rw [← neg_sub (klDiv z p), le_neg, ← Finset.sum_neg_distrib] at hh
  refine hh.trans ?_
  rw [ProbDist.referenceDistance, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← neg_mul, neg_sub, h, logRatio, hz, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (log_slope (hp a) (hq a) ⟨ht.trans htu, hu⟩).2 (sub_nonneg.mpr htu)

end Rati.SLT.Switch
