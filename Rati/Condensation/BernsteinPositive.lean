/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BernsteinError
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Positive polynomials give nonnegative word counts
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial Finset

variable {P : ℤ[X]}

/-- At all sufficiently large lengths, each nonempty layer of P
specifies a strictly positive number of words. -/
def Admissible (P : ℤ[X]) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 0 ≤ layer n k P

/-- Strict positivity on the closed interval suffices, since the
normalized counts approach the values of P uniformly in the layer. -/
theorem positive_layers (pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < aeval x P) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k ≤ n, 0 < layer n k P := by
  have c : Continuous (fun x : ℝ => aeval x P) := P.continuous_aeval
  obtain ⟨x,l,b⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    c.continuousOn
  obtain ⟨N,w⟩ := exists_nat_gt (budget P / aeval x P)
  refine ⟨N + P.natDegree + 1, fun n v k d => ?_⟩
  have a : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let y := ((n:ℝ) - k) / n
  have m : y ∈ Set.Icc (0 : ℝ) 1 := by
    exact ⟨div_nonneg (sub_nonneg.mpr (by exact_mod_cast d)) a.le,
      (div_le_one a).mpr (sub_le_self _ (by positivity))⟩
  have e : (n:ℝ) * y = n - k := mul_div_cancel₀ _ a.ne'
  have z := (abs_le.mp (layer_error (P := P) (by omega) m e)).1
  have g : budget P < n * aeval y P :=
    ((div_lt_iff₀ (pos x l)).mp w).trans_le (mul_le_mul
      (Nat.cast_le.mpr (by omega)) (b m) (pos x l).le a.le)
  have o := mul_lt_mul_of_pos_right g (Nat.cast_pos.mpr (Nat.choose_pos d))
  have u : 0 < (layer n k P : ℝ) :=
    pos_of_mul_pos_right (by linarith only [o,z] : 0 < (n:ℝ) * layer n k P) a.le
  exact_mod_cast u

theorem of_positive (pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < aeval x P) : Admissible P := by
  obtain ⟨N,b⟩ := positive_layers pos
  refine ⟨N, fun n h k => ?_⟩
  rcases le_or_gt k n with v|v
  · exact (b n h k v).le
  rw [layer_top v]

theorem Admissible.left (h : Admissible P) : Admissible (X * P) := by
  obtain ⟨N,v⟩ := h
  refine ⟨N+1, fun n b k => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [layer_X_mul]
  exact v _ (by omega) _

theorem Admissible.right (h : Admissible P) : Admissible ((1 - X) * P) := by
  obtain ⟨N,v⟩ := h
  refine ⟨N + P.natDegree + 1, fun n b k => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [layer_complement (by omega)]
  split
  · exact le_rfl
  exact v _ (by omega) _

end Rati.Condensation.Law.BitPoly
