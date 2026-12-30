/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveLoad

/-!
# Finite mixtures of dated worlds

Use a dated world for all trades through its date, then remove it.
On a nonnegative function the sum over the remaining worlds cannot
increase just because one more date has passed. This is how several
overlapping requirements can be met for the price of one.
-/

namespace Rati.LogicalInduction.Universal.Effective.Load

open Finset

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {Y X : Market Φ ℚ} {T : Trader Φ ℚ} {a : ℕ → ℚ} {pay : World → ℕ → ℚ}

/-- A finite list of worlds with a common nonnegative coefficient.
Rows need only be possible through their own dates. -/
structure Mixture (W : WorldStream World) where
  size : ℕ
  rows : Fin size → ℕ × World
  live : ∀ j, (rows j).2 ∈ W.atDay (rows j).1
  weight : ℚ
  nn : 0 ≤ weight

def Cover.mixture {S : Finset ℕ} (z : Cover W pay S a) : Mixture W :=
  ⟨z.size, z.rows, z.live, z.weight, z.nn⟩

namespace Mixture

variable (z : Mixture W) {n : ℕ} {f g : World → ℚ} {b c : ℚ}

def empty (W : WorldStream World) : Mixture W :=
  ⟨0, Fin.elim0, fun i => Fin.elim0 i, 0, le_rfl⟩

def total : ℚ := z.size * z.weight

def coeff (n : ℕ) (i : Fin z.size) : ℚ := if n ≤ (z.rows i).1 then z.weight else 0

def sum (n : ℕ) (f : World → ℚ) : ℚ :=
  ∑ i, z.coeff n i * f (z.rows i).2

def mass (n : ℕ) : ℚ := z.sum n (fun _ => 1)

def valueAt (eval : World → Φ → ℚ) (n : ℕ) (j : Φ) : ℚ :=
  z.sum n (fun w => eval w j)

theorem available {i : Fin z.size} (h : n ≤ (z.rows i).1) :
    (z.rows i).2 ∈ W.atDay n := W.anti h (z.live i)

theorem total_nn : 0 ≤ z.total := mul_nonneg (Nat.cast_nonneg _) z.nn

theorem mono (le : ∀ w ∈ W.atDay n, f w ≤ g w) : z.sum n f ≤ z.sum n g := by
  apply sum_le_sum
  intro i _
  unfold coeff
  split
  · next h => exact mul_le_mul_of_nonneg_left (le _ (z.available h)) z.nn
  simp

theorem sum_zero (n : ℕ) : z.sum n (fun _ => 0) = 0 := by simp [sum]

theorem nonneg (nn : ∀ w ∈ W.atDay n, 0 ≤ f w) : 0 ≤ z.sum n f :=
  (z.sum_zero n).symm.trans_le (z.mono nn)

theorem next (nn : ∀ w ∈ W.atDay n, 0 ≤ f w) :
    z.sum (n + 1) f ≤ z.sum n f := by
  apply sum_le_sum
  intro i _
  by_cases le : n ≤ (z.rows i).1
  · exact mul_le_mul_of_nonneg_right (by
      unfold coeff
      rw [ite_eq_left le]
      split
      · exact le_rfl
      exact z.nn) (nn _ (z.available le))
  have late : ¬ n + 1 ≤ (z.rows i).1 := fun gt => le (Nat.le_of_succ_le gt)
  simp [coeff, le, late]

theorem sum_add (n : ℕ) (f g : World → ℚ) :
    z.sum n (fun w => f w + g w) = z.sum n f + z.sum n g := by
  simp [sum, mul_add, sum_add_distrib]

theorem sum_sub (n : ℕ) (f g : World → ℚ) :
    z.sum n (fun w => f w - g w) = z.sum n f - z.sum n g := by
  simp [sum, mul_sub, sum_sub_distrib]

theorem sum_mul (n : ℕ) (b : ℚ) (f : World → ℚ) :
    z.sum n (fun w => b * f w) = b * z.sum n f := by
  simp [sum, Finset.mul_sum, mul_left_comm b]

theorem sum_const (n : ℕ) (b : ℚ) :
    z.sum n (fun _ => b) = b * z.mass n := by
  simpa only [mul_one, mass] using z.sum_mul n b (fun _ => 1)

theorem mass_nn (n) : 0 ≤ z.mass n := z.nonneg (fun _ _ => zero_le_one)

theorem mass_le (n) : z.mass n ≤ z.total := by
  unfold mass sum
  refine le_trans (sum_le_sum (g := fun _ => z.weight) ?_) (by simp [total])
  intro i _
  rw [mul_one, coeff]
  split
  · exact le_rfl
  exact z.nn

theorem bound (small : z.total ≤ c) (nonneg : ∀ w ∈ W.atDay n, 0 ≤ f w)
    (upper : ∀ w ∈ W.atDay n, c * f w ≤ b) :
    z.sum n f ≤ max 0 b := by
  have le := (z.mass_le n).trans small
  rcases (z.mass_nn n).eq_or_lt with zero | pos
  · have each (i : Fin z.size) : z.coeff n i = 0 := by
      have nn (j : Fin z.size) : 0 ≤ z.coeff n j := by
        unfold coeff
        split
        · exact z.nn
        exact le_rfl
      have eq : ∑ j, z.coeff n j = 0 := by simpa [mass, sum] using zero.symm
      exact le_antisymm ((single_le_sum (f := z.coeff n) (fun j _ => nn j)
        (mem_univ i)).trans_eq eq) (nn i)
    simp [sum, each]
  apply le_trans (z.mono (g := fun _ => b / z.mass n) ?_)
  · rw [z.sum_const, div_mul_cancel₀ _ pos.ne']
    exact le_max_right _ _
  intro w hw
  exact (le_div_iff₀' pos).mpr
    ((mul_le_mul_of_nonneg_right le (nonneg w hw)).trans (upper w hw))

theorem value_eq (eval : World → Φ → ℚ) (n : ℕ) (q : Portfolio Φ ℚ) :
    value (z.valueAt eval n) q = z.sum n (fun w => value (eval w) q) := by
  simp only [value, valueAt, sum, Finsupp.sum, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end Mixture

end Rati.LogicalInduction.Universal.Effective.Load
