/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BiasInterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An exact correction with small pointwise magnitude

The phase of a product mass supplies an unbiased estimator at
a single conjugate. Its maximum size goes to zero at every
exterior node.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open scoped ComplexConjugate
open Filter Topology

def phase (u : ℂ) : ℂ := conj u / ↑‖u‖

theorem phase_mul (u : ℂ) : u * phase u = ↑‖u‖ := by
  by_cases a : u = 0
  · simp [a]
  rw [phase,← mul_div_assoc,Complex.mul_conj,← Complex.sq_norm,Complex.ofReal_pow,
    sq,mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr a)]

theorem phase_norm (u : ℂ) : ‖phase u‖ ≤ 1 := by
  rw [phase,norm_div,Complex.norm_conj,Complex.norm_of_nonneg (norm_nonneg _)]
  exact div_self_le_one ‖u‖

theorem gain_pos (z : ℂ) : 0 < gain z := by
  by_cases h : z = 0
  · simp [h,gain]
  exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr h) (norm_nonneg _)

def damp (z : ℂ) {n : ℕ} (x : Input n) : ℂ := phase (mass z x) / (gain z : ℂ) ^ n

theorem damp_avg (z : ℂ) (n : ℕ) : avg z (damp z (n := n)) = 1 := by
  simp only [avg,damp,← mul_div_assoc,phase_mul,← sum_div,← Complex.ofReal_sum,mass_norm,
    Complex.ofReal_pow]
  exact div_self (pow_ne_zero _ (by exact_mod_cast (gain_pos z).ne'))

theorem damp_norm (z : ℂ) {n : ℕ} (x : Input n) : ‖damp z x‖ ≤ (gain z)⁻¹ ^ n := by
  rw [damp,norm_div,norm_pow,Complex.norm_of_nonneg (gain_pos z).le,inv_pow,← one_div]
  exact div_le_div_of_nonneg_right (phase_norm _) (pow_nonneg (gain_pos z).le _)

theorem damp_small {z : ℂ} (l : 1 < gain z) (c : ℂ) {ε : ℝ} (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Input n, ‖damp z x * c‖ < ε := by
  have d := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr (gain_pos z).le) (inv_lt_one_of_one_lt₀ l)).mul_const ‖c‖
  rw [zero_mul] at d
  filter_upwards [d.eventually (gt_mem_nhds u)] with n g x
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (damp_norm z x) (norm_nonneg _)) g

end Rati.Condensation.Law.Marginal.Consensus
