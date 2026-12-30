/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryEntropyBounds

/-! # How much mass can be added at bounded KL from the candidate to the center

A budget r permits an increase to at least r / log(1/p)
when this lies above p and below one. The resulting mass
cannot exceed the larger of r and a fixed multiple of p.
-/

noncomputable section
namespace Rati.SLT.BinaryEntropy
open Real Set Filter MeasureTheory
open scoped ENNReal Topology
variable {p q x y a t r : ℝ}

theorem forward_upper (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (h : divergence q p ≤ r) : q ≤ max (exp 2 * p) r := by
  rcases le_or_gt q (exp 2 * p) with he|he
  · exact le_max_of_le_left he
  have hz := (mul_pos (exp_pos _) hp.1).trans he
  have hl := (lt_log_iff_exp_lt (div_pos hz hp.1)).mpr ((lt_div_iff₀ hp.1).mpr he)
  refine le_max_of_le_right ?_
  linarith only [mul_lt_mul_of_pos_left hl hz, log_lower hp hq, hp.1, h]

theorem forward_large (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Icc p 1) :
    divergence q p ≤ q * -log p := by
  have hn := hp.1.trans_le hq.1
  have h₁ : log (q / p) ≤ -log p := by
    rw [log_div hn.ne' hp.1.ne']
    linarith only [log_nonpos hn.le hq.2]
  have h₂ : log ((1 - q) / (1 - p)) ≤ 0 :=
    log_nonpos (div_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr hp.2.le))
      ((div_le_one (sub_pos.mpr hp.2)).mpr (sub_le_sub_left hq.1 1))
  exact (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq.2) h₂)).trans
      (mul_le_mul_of_nonneg_left h₁ hn.le)

theorem forward_raise (hp : p ∈ Ioo (0 : ℝ) 1) (hr : 0 ≤ r)
    (he : r / -log p ≤ 1) :
    divergence (max p (r / -log p)) p ≤ r := by
  rcases le_total p (r / -log p) with h|h
  · rw [max_eq_right h]
    exact (forward_large hp ⟨h, he⟩).trans_eq (div_mul_cancel₀ _
      (neg_pos.mpr (log_neg hp.1 hp.2)).ne')
  rwa [max_eq_left h, at_center]

end Rati.SLT.BinaryEntropy
