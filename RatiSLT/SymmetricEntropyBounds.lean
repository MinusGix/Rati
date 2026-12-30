/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EntropyRadiusRegimes

/-! # Simultaneous KL constraints on a prior mass

Two feasible masses for the sum of both divergences have
the same effective rates as the outer bounds obtained
using only the center-first divergence.
-/

noncomputable section
namespace Rati.SLT.BinaryEntropy
open Real Set Filter MeasureTheory
open scoped ENNReal Topology
variable {p q x y a t r : ℝ}
open Switch
variable {T X R : ℕ → ℝ} {u v z b : ℝ}

def symmetric (p r : ℝ) := {q ∈ Ioo (0 : ℝ) 1 | divergence q p + divergence p q ≤ r}

theorem symmetric_subset (hp : p ∈ Ioo (0 : ℝ) 1) (r : ℝ) :
    symmetric p r ⊆ reverse p r :=
  fun _ h => ⟨h.1, (le_add_of_nonneg_left (nonneg hp (Ioo_subset_Icc_self h.1))).trans h.2⟩

def jointLow (p r : ℝ) := reduced p (max (r - 2 * p) 0)

def jointHigh (p r : ℝ) := max p (r / (2 + -log p))

theorem jointLow_bounds (hp : 0 < p) (hr : 0 ≤ r) :
    reduced p r ≤ jointLow p r ∧ jointLow p r ≤ exp 2 * reduced p r := by
  unfold jointLow reduced
  constructor
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
      (div_le_div_of_nonneg_right (max_le (by linarith) hr) hp.le))) hp.le
  rw [mul_left_comm, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [exp_le_exp, ← sub_eq_add_neg, le_sub_iff_add_le, ← neg_div, ← add_div, div_le_iff₀ hp]
  linarith only [le_max_left (r - 2 * p) 0]

theorem jointLow_mem (hp : p ∈ Ioo (0 : ℝ) 1) (hh : p ≤ 1 / 2) (hr : 0 ≤ r) :
    jointLow p r ∈ symmetric p r ∧ jointLow p r ≤ p := by
  have he : jointLow p r ≤ p := mul_le_of_le_one_right hp.1.le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (le_max_right _ _) hp.1.le)))
  have ha : 0 < jointLow p r := mul_pos hp.1 (exp_pos _)
  refine ⟨⟨⟨ha, he.trans_lt hp.2⟩, ?_⟩, he⟩
  rcases le_total r (2 * p) with h|h
  · rw [jointLow, max_eq_right (sub_nonpos.mpr h), reduced, zero_div, neg_zero,
      exp_zero, mul_one, at_center, add_zero]
    exact hr
  have hb := reverse_reduce hp (sub_nonneg.mpr h)
  have hc := deletion_saving hp ⟨ha.le, he⟩
  unfold jointLow reduced at ha hc ⊢
  rw [max_eq_left (sub_nonneg.mpr h)] at ha hc ⊢
  linarith only [ha, hc, hb, (zero_cost hp hh).2]

theorem jointHigh_mem (hp : p ∈ Ioo (0 : ℝ) 1) (hr : 0 ≤ r)
    (hh : r / (2 + -log p) ≤ 1 / 2) :
    jointHigh p r ∈ symmetric p r ∧ p ≤ jointHigh p r := by
  refine ⟨?_, le_max_left _ _⟩
  unfold jointHigh
  rcases le_total (r / (2 + -log p)) p with h|h
  · rw [max_eq_left h]
    exact ⟨hp, by rw [at_center, add_zero]; exact hr⟩
  rw [max_eq_right h]
  let q := r / (2 + -log p)
  have hq : q ∈ Ioo (0 : ℝ) 1 := ⟨hp.1.trans_le h, by unfold q; linarith⟩
  have hv := reverse_raise hp (mul_nonneg zero_le_two hq.1.le) (by unfold q; linarith)
  rw [mul_div_cancel_left₀ _ two_ne_zero, max_eq_right h] at hv
  have hn := neg_pos.mpr (log_neg hp.1 hp.2)
  refine ⟨hq, (add_le_add (forward_large hp ⟨h, hq.2.le⟩) hv).trans_eq ?_⟩
  change q * -log p + 2 * q = r
  rw [mul_comm 2, ← mul_add, add_comm, div_mul_cancel₀ _ (by positivity)]

end Rati.SLT.BinaryEntropy
