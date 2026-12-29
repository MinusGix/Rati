/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.DataProcessing

/-! # Bayes reversal and the loss in data processing

A channel can be run backwards under a reference input law. The
reversed kernel exactly recovers the reference. Under any other
input law supported there, its KL recovery error is bounded by the
drop in divergence through the channel.
-/

noncomputable section
namespace Rati.Learning.Channel
open Real (log)

variable {Θ X Y Z A : Type*} [Fintype Θ] [Fintype X] [Fintype Y] [Fintype Z] [Fintype A]
  {K : Channel Θ Y ℝ} {L : Channel Θ Z ℝ} {G : Channel Y Z ℝ}
  {p q : ProbDist Y ℝ} {π : ProbDist Θ ℝ}

/-- A total posterior kernel. Off the support we return the prior. -/
def reversal (G : Channel Y Z ℝ) (p : ProbDist Y ℝ) : Channel Z Y ℝ where
  kernel z := if h : 0 < G.marginal p z then G.posterior p z h else p

theorem reversal_of_pos {z : Z} (h : 0 < G.marginal p z) :
    G.reversal p z = G.posterior p z h := dite_eq_left h

theorem reversal_bayes (G : Channel Y Z ℝ) (p : ProbDist Y ℝ) (z : Z) (y : Y) :
    G.marginal p z * G.reversal p z y = p y * G y z := by
  rcases (G.marginal p).nonneg z |>.eq_or_lt with h|h
  · rw [← h, zero_mul]
    exact (not_ne_iff.mp fun h' => joint_absCont_marginal p G y z h' h.symm).symm
  rw [reversal_of_pos h, bayes_rule]

theorem reversal_marginal (G : Channel Y Z ℝ) (p : ProbDist Y ℝ) :
    (G.reversal p).marginal (G.marginal p) = p := by
  ext y
  rw [marginal_apply]
  simp only [reversal_bayes, ← Finset.mul_sum, ProbDist.sum_eq_one, mul_one]

theorem marginal_comp (G : Channel Y Z ℝ) (K : Channel Θ Y ℝ) (π : ProbDist Θ ℝ) :
    (G.comp K).marginal π = G.marginal (K.marginal π) :=
  (ProbDist.bind_assoc π K.kernel G.kernel).symm

theorem reversal_absCont (G : Channel Y Z ℝ) (ha : AbsCont p q)
    {z : Z} (hz : G.marginal p z ≠ 0) :
    AbsCont (G.reversal p z) (G.reversal q z) := by
  intro y hy
  have h := mul_ne_zero hz hy
  rw [reversal_bayes] at h
  exact right_ne_zero_of_mul (by
    rw [reversal_bayes]
    exact mul_ne_zero (ha y (left_ne_zero_of_mul h)) (right_ne_zero_of_mul h) :
      G.marginal q z * G.reversal q z y ≠ 0)

theorem marginal_absCont_of_rows {F H : Channel Y Z ℝ}
    (h : ∀ y, p y ≠ 0 → AbsCont (F y) (H y)) :
    AbsCont (F.marginal p) (H.marginal p) := by
  intro z hz hv
  apply hz
  rw [marginal_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_contra he
  exact joint_absCont_marginal p H y z (mul_ne_zero (left_ne_zero_of_mul he)
    (h y (left_ne_zero_of_mul he) z (right_ne_zero_of_mul he))) hv

theorem klDiv_marginal_le_rows {F H : Channel Y Z ℝ}
    (h : ∀ y, p y ≠ 0 → AbsCont (F y) (H y)) :
    klDiv (F.marginal p) (H.marginal p) ≤ ∑ y, p y * klDiv (F y) (H y) := by
  simp only [klDiv, marginal_apply, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Y))]
  refine Finset.sum_le_sum fun z _ => ?_
  refine (log_sum_ineq Finset.univ (fun y => p y * F y z) (fun y => p y * H y z)
    (fun y _ => mul_nonneg (p.nonneg _) ((F y).nonneg _))
    (fun y _ => mul_nonneg (p.nonneg _) ((H y).nonneg _))
    (fun y _ he => mul_ne_zero (left_ne_zero_of_mul he)
      (h y (left_ne_zero_of_mul he) z (right_ne_zero_of_mul he)))).trans_eq ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hp : p y = 0
  · simp [hp]
  rw [mul_div_mul_left _ _ hp, mul_assoc]

/-- The divergence lost by processing a sample is exactly the
mean divergence between the two reverse kernels. -/
theorem klDiv_drop_eq (G : Channel Y Z ℝ) (ha : AbsCont p q) :
    klDiv p q - klDiv (G.marginal p) (G.marginal q) =
      ∑ z, G.marginal p z * klDiv (G.reversal p z) (G.reversal q z) := by
  have he (z : Z) (y : Y) :
      G.marginal p z * (G.reversal p z y * log (G.reversal p z y / G.reversal q z y)) =
        G y z * (p y * log (p y / q y)) -
          p y * G y z * log (G.marginal p z / G.marginal q z) := by
    rw [← mul_assoc, reversal_bayes, mul_left_comm (G y z), ← mul_assoc]
    by_cases h : p y * G y z = 0
    · rw [h, zero_mul, zero_mul, zero_mul, sub_zero]
    have hp := joint_absCont_marginal p G y z h
    have hq : G.marginal q z ≠ 0 := ha.bind G z hp
    have hp' := lt_of_le_of_ne (G.marginal p |>.nonneg z) (Ne.symm hp)
    have hq' := lt_of_le_of_ne (G.marginal q |>.nonneg z) (Ne.symm hq)
    rw [reversal_of_pos hp', reversal_of_pos hq', posterior_apply, posterior_apply,
      div_div_div_comm, mul_div_mul_right _ _ (right_ne_zero_of_mul h),
      Real.log_div (div_ne_zero (left_ne_zero_of_mul h) (ha y (left_ne_zero_of_mul h)))
        (div_ne_zero hp hq), mul_sub]
  simp only [klDiv, Finset.mul_sum, he, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm (s := Finset.univ (α := Z))]
    simp only [← Finset.sum_mul, ProbDist.sum_eq_one, one_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_mul]
  rfl

theorem recovery_absCont (G : Channel Y Z ℝ) (ha : AbsCont p q) :
    AbsCont p ((G.reversal q).marginal (G.marginal p)) := by
  conv_lhs => rw [← G.reversal_marginal p]
  exact marginal_absCont_of_rows fun _ => G.reversal_absCont ha

theorem recovery_klDiv (G : Channel Y Z ℝ) (ha : AbsCont p q) :
    klDiv p ((G.reversal q).marginal (G.marginal p)) ≤
      klDiv p q - klDiv (G.marginal p) (G.marginal q) := by
  rw [klDiv_drop_eq G ha]
  have h := klDiv_marginal_le_rows (fun _ => G.reversal_absCont ha)
  rwa [G.reversal_marginal p] at h

theorem klDiv_preserved_iff (G : Channel Y Z ℝ) (ha : AbsCont p q) :
    klDiv (G.marginal p) (G.marginal q) = klDiv p q ↔
      (G.reversal q).marginal (G.marginal p) = p := by
  constructor
  · intro h
    apply Eq.symm
    apply (klDiv_eq_zero_iff (G.recovery_absCont ha)).mp
    exact le_antisymm ((G.recovery_klDiv ha).trans_eq (sub_eq_zero.mpr h.symm))
      (klDiv_nonneg (G.recovery_absCont ha))
  intro h
  refine (G.klDiv_bind_le _ _ ha).antisymm ?_
  have he : klDiv ((G.reversal q).marginal (G.marginal p))
      ((G.reversal q).marginal (G.marginal q)) ≤ klDiv (G.marginal p) (G.marginal q) :=
    (G.reversal q).klDiv_bind_le _ _ (ha.bind G)
  rwa [h, reversal_marginal] at he

/-- Sufficiency on the support of the input law. -/
theorem klDiv_preserved_iff_posteriors (G : Channel Y Z ℝ) (ha : AbsCont p q) :
    klDiv (G.marginal p) (G.marginal q) = klDiv p q ↔
      ∀ z, G.marginal p z ≠ 0 → G.reversal p z = G.reversal q z := by
  have h (z : Z) :
      0 ≤ G.marginal p z * klDiv (G.reversal p z) (G.reversal q z) := by
    by_cases hz : G.marginal p z = 0
    · rw [hz, zero_mul]
    exact mul_nonneg ((G.marginal p).nonneg _) (klDiv_nonneg (G.reversal_absCont ha hz))
  rw [eq_comm, ← sub_eq_zero, klDiv_drop_eq G ha, Finset.sum_eq_zero_iff_of_nonneg
    (fun z _ => h z)]
  constructor
  · intro he z hz
    exact (klDiv_eq_zero_iff (G.reversal_absCont ha hz)).mp
      ((mul_eq_zero.mp (he z (Finset.mem_univ z))).resolve_left hz)
  intro he z _
  by_cases hz : G.marginal p z = 0
  · rw [hz, zero_mul]
  rw [(klDiv_eq_zero_iff (G.reversal_absCont ha hz)).mpr (he z hz), mul_zero]

end Rati.Learning.Channel
