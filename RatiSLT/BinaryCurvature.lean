/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryWaiting

/-!
# Fair-to-signal KL divergence for vanishing binary predictors
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.Waiting

open Rati.Learning BinaryRegression DiscountProbe MeasureTheory Filter Set
open scoped Topology

theorem cost_term (x : ℝ) :
    (1 - x^2) / 2 * x^2 ≤ Real.log (Real.cosh x) := by
  obtain ⟨z,hz,he⟩ := kl_choice_taylor 0 x
  rw [kl_choice, sub_zero, ← tanh_sech] at he
  have ht : |z| ≤ |x| := by
    exact abs_le.mpr ⟨(le_min (neg_nonpos.mpr (abs_nonneg x))
      (neg_le.mp (neg_le_abs x))).trans hz.1,
      hz.2.trans (max_le (abs_nonneg _) (le_abs_self _))⟩
  have hh : Real.tanh z ^ 2 ≤ x ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ((tanh_abs_le z).trans ht) 2
  rw [he, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hh _) (sq_nonneg _)) (by norm_num)

variable {u : ℕ → ℝ}

/-- Eventually small predictors suffice. The first observations can
be arbitrarily informative. -/
theorem cost_limit (hu : Tendsto u atTop (𝓝 0)) (hi : Tendsto (info u) atTop atTop) :
    Tendsto (fun n => cost u n / info u n) atTop (𝓝 (1 / 2)) := by
  have hp := hi.eventually (eventually_gt_atTop 0)
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨c,hc,hc'⟩ := exists_between ha
    have ht : Tendsto (fun i => (1 - u i ^ 2) / 2) atTop (𝓝 (1 / 2)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hu.pow 2)).div_const 2
    obtain ⟨k,hk⟩ := eventually_atTop.1 (ht.eventually (lt_mem_nhds hc'))
    let C := cost u k - c * info u k
    have hl (n : ℕ) (hn : k ≤ n) : C ≤ cost u n - c * info u n := by
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih =>
        have he := (mul_le_mul_of_nonneg_right (hk n hn).le (sq_nonneg _)).trans (cost_term (u n))
        rw [cost,info,Finset.sum_range_succ, Finset.sum_range_succ]
        unfold cost info at ih
        linarith only [he,ih]
    have hd := (tendsto_const_nhds (x := C)).div_atTop hi
    filter_upwards [eventually_ge_atTop k, hp, hd.eventually (lt_mem_nhds
      (sub_neg.mpr hc))] with n hn hp' h
    rw [lt_div_iff₀ hp'] at h ⊢
    linarith only [h,hl n hn]
  filter_upwards [hp] with n hn
  rw [div_lt_iff₀ hn]
  exact (cost_le u n).trans_lt (by linarith only [mul_lt_mul_of_pos_right hb hn])

end Rati.SLT.BinaryEvidence.Waiting
