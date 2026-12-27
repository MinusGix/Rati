/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.ProtectedTerms
public import Rati.Condensation.GridResponse
import Mathlib.Tactic.Positivity

/-!
# The precision needed for all the coefficients together

The number of terms and the response to a single term are both
at most exponential in t. A fixed number of digits per slot pays
for both.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial
variable {Q : ℤ[X]} {A p : ℝ} {t r K N b : ℕ}

theorem Bounds.index (s : Bounds Q A) (h : Bias Q p) (t : ℕ) :
    (Fintype.card (Index Q t) : ℝ) ≤ A^(16*t) := by
  have a : (Fintype.card (Fin Q.natDegree) : ℝ) ≤ A := by
    rw [Fintype.card_fin,← h.count]
    exact s.nodes
  rw [Fintype.card_prod,Nat.cast_mul,show 16*t = 8*t + 8*t by omega,pow_add]
  exact mul_le_mul (count_slots s.nodes) (count_slots a) (Nat.cast_nonneg _)
    (pow_nonneg s.toScale.pos.le _)

theorem Protected.bound (s : Bounds Q A) (B : Block Q K N (accuracy A))
    {f : Config Q t → ℂ} (u : Protected r A f) (w : Slot t → Input B.size) :
    ‖response (B.u ∘ w) f‖ ≤ A^(26*t) := by
  have a := s.toScale.pos
  have m := tensor_bound (B.u ∘ w) (fun v i => s.toScale.local_bound B (w v) i)
  unfold response
  rw [show 26*t = 8*t + (8*t + 10*t) by omega,pow_add,pow_add]
  refine sum_bound (by positivity) (fun x => ?_) (count_slots s.nodes)
  rw [norm_mul]
  exact mul_le_mul (m _) (u.size _) (norm_nonneg _) (pow_nonneg a.le _)

theorem digit_budget (a : 0 < A) (l : 1 < N) :
    ∃ b : ℕ, ∀ t : ℕ,
      A ^ (16 * t) * (((N ^ (b * t) : ℕ) : ℝ)⁻¹ * A ^ (26 * t)) ≤ (1 / 4 : ℝ) ^ t := by
  have z : 1 < (N : ℝ) := by exact_mod_cast l
  obtain ⟨b,d⟩ := pow_unbounded_of_one_lt (4 * A^42) z
  refine ⟨b,fun t => ?_⟩
  rw [Nat.cast_pow,pow_mul,pow_mul,pow_mul,← inv_pow,← mul_pow,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have e : 0 < (N:ℝ)^b := pow_pos (zero_lt_one.trans z) _
  rw [← mul_assoc,mul_right_comm,← pow_add,← div_eq_mul_inv]
  rw [div_le_div_iff₀ e (by norm_num)]
  rw [mul_comm,one_mul]
  exact d.le

theorem Bounds.snap_error_sum (s : Bounds Q A) (h : Bias Q p)
    (B : Block Q K N (accuracy A)) (g : 0 < N)
    (l : A ^ (16 * t) * (((N ^ (b * t) : ℕ) : ℝ)⁻¹ * A ^ (26 * t)) ≤ (1 / 4 : ℝ) ^ t)
    (c : Index Q t → ℂ) {f : Index Q t → Config Q t → ℂ}
    (u : ∀ i, Protected r A (f i)) (w : Slot t → Input B.size) :
    ‖∑ i, (snap (N^(b*t)) (c i) - ↑(c i).re) * response (B.u ∘ w) (f i)‖ ≤ (1/4 : ℝ)^t := by
  have a := s.toScale.pos
  refine le_trans (sum_bound (by positivity) (fun i => ?_) (s.index h _)) l
  rw [norm_mul]
  exact mul_le_mul (snap_error (pow_pos g _) _) ((u i).bound s B w) (norm_nonneg _)
    (by positivity)

end Rati.Condensation.Law.Marginal.Consensus
