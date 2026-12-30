/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryEntropyBounds

/-! # The attainable masses when measuring KL from center to candidate

The lower edge is p exp(−r/p) up to a universal factor.
The upper edge is of order p + r for small p and r.
-/

noncomputable section
namespace Rati.SLT.BinaryEntropy
open Real Set Filter MeasureTheory
open scoped ENNReal Topology
variable {p q x y a t r : ℝ}

theorem reverse_lower (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1)
    (h : divergence p q ≤ r) : p * exp (-(r / p) - 1) ≤ q := by
  have h₁ := log_lower hq (Ioo_subset_Icc_self hp)
  have he : log (p / q) ≤ r / p + 1 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hp.1]
    linarith only [h₁, h, hq.1]
  rw [mul_comm, ← le_div_iff₀ hp.1, ← le_log_iff_exp_le (div_pos hq.1 hp.1),
    ← inv_div p q, log_inv]
  linarith only [he]

theorem reverse_reduce (hp : p ∈ Ioo (0 : ℝ) 1) (hr : 0 ≤ r) :
    divergence p (p * exp (-(r / p))) ≤ r := by
  let q := p * exp (-(r / p))
  have ha : 0 < q := mul_pos hp.1 (exp_pos _)
  have hb : q ≤ p := mul_le_of_le_one_right hp.1.le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hr hp.1.le)))
  have hh : log ((1 - p) / (1 - q)) ≤ 0 :=
    log_nonpos (div_nonneg (sub_nonneg.mpr hp.2.le) (sub_nonneg.mpr (hb.trans hp.2.le)))
      ((div_le_one (sub_pos.mpr (hb.trans_lt hp.2))).mpr (sub_le_sub_left hb 1))
  have he : p * log (p / q) = r := by
    rw [log_div hp.1.ne' ha.ne', show q = p * exp (-(r / p)) from rfl,
      log_mul hp.1.ne' (exp_pos _).ne', log_exp, sub_add_cancel_left, neg_neg,
      mul_div_cancel₀ _ hp.1.ne']
  exact (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.2.le) hh)).trans_eq he

theorem reverse_upper (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1)
    (h : divergence p q ≤ r) : q ≤ 2 * (p + r) := by
  have hu := mass_log_lower hp.1.le (half_pos hq.1)
  rw [div_div_eq_mul_div, mul_div_right_comm, log_mul (div_pos hp.1 hq.1).ne'
    (by norm_num)] at hu
  have h₂ := log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
  linarith only [hu, log_lower hq (Ioo_subset_Icc_self hp), h, mul_le_mul_of_nonneg_left h₂ hp.1.le]

theorem reverse_raise (hp : p ∈ Ioo (0 : ℝ) 1) (hr : 0 ≤ r) (he : r ≤ 1) :
    divergence p (max p (r / 2)) ≤ r := by
  rcases le_total (r / 2) p with h|h
  · rwa [max_eq_left h, at_center]
  rw [max_eq_right h]
  have ht := hp.1.trans_le h
  have hh : r / 2 < 1 := by linarith
  have ha := mul_nonpos_of_nonneg_of_nonpos hp.1.le
    (log_nonpos (div_nonneg hp.1.le ht.le) ((div_le_one ht).mpr h))
  have hb := log_nonpos (sub_nonneg.mpr hp.2.le) (sub_le_self 1 hp.1.le)
  have hc := (zero_cost ⟨ht, hh⟩ (by linarith)).2
  rw [divergence, log_div (sub_pos.mpr hp.2).ne' (sub_pos.mpr hh).ne']
  nlinarith only [ha, hb, hc, hp.1, hp.2, hr]

end Rati.SLT.BinaryEntropy
