/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ConfidenceOrders

/-! # Testing a constant-factor bound with every diverging allowance

On the natural numbers a failed big-O estimate can be witnessed
on a sequence of horizons. A sufficiently slowly increasing
allowance still fails to absorb that excess.
-/

noncomputable section
namespace Rati.SLT.ConfidenceRadius
open MeasureTheory Set Filter SingularLearningTheory Asymptotics Real
open scoped Topology

variable {l m c : ℝ} {T U C : ℕ → ℝ}
variable {V F G : ℕ → ℝ}
variable {H E : ℕ → ℝ}

theorem order_of_all_allowances
    (h : ∀ E : ℕ → ℝ, Tendsto E atTop atTop → F =o[atTop] (fun n => E n * G n)) :
    F =O[atTop] G := by
  by_contra hn
  have he (k : ℕ) : ∃ n ≥ k, k * ‖G n‖ < ‖F n‖ := by
    by_contra! hh
    exact hn (IsBigO.of_bound k (eventually_atTop.mpr ⟨k, hh⟩))
  choose f hf hg using he
  have ha (n : ℕ) : ∃ k, n ≤ f k := ⟨n, hf n⟩
  let u := fun n => Nat.find (ha n)
  have hu : Tendsto u atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    obtain ⟨m, hm⟩ := ((Set.finite_Iic k).image f).bddAbove
    filter_upwards [eventually_gt_atTop m] with n hmn
    by_contra! h'
    exact hmn.not_ge (le_trans (Nat.find_spec (ha n))
      (hm (Set.mem_image_of_mem f h'.le)))
  have ht := h (fun n => (u n : ℝ)) (tendsto_natCast_atTop_atTop.comp hu)
  obtain ⟨k, hk⟩ := eventually_atTop.mp (ht.def one_pos)
  have h₁ := hk (f k) (hf k)
  have h₂ : u (f k) ≤ k := Nat.find_min' (ha (f k)) le_rfl
  rw [one_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at h₁
  exact (hg k).not_ge (h₁.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr h₂) (norm_nonneg _)))

theorem smaller_allowance (he : Tendsto E atTop atTop) (hu : Tendsto U atTop atTop) :
    Tendsto (fun n => min (E n) (U n)) atTop atTop := by
  refine tendsto_atTop.2 fun x => ?_
  filter_upwards [he.eventually (eventually_ge_atTop x),
    hu.eventually (eventually_ge_atTop x)] with n hn hm
  exact le_min hn hm

theorem allowance_order (h : E ≤ᶠ[atTop] H) (he : Tendsto E atTop atTop) :
    E =O[atTop] H := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [h, he.eventually (eventually_ge_atTop 0)] with n hn hm
  rw [one_mul, Real.norm_of_nonneg hm, Real.norm_of_nonneg (hm.trans hn)]
  exact hn

end Rati.SLT.ConfidenceRadius
