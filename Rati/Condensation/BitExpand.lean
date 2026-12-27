/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitPolar
import Mathlib.Tactic.Ring

/-!
# A block expansion in shifted powers
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

open Finset
variable {n m k : ℕ} {F : ℝ[X]} {p : ℝ}

/-- Remove the highest shifted power, preserving the lower zeros. -/
def lower (F : ℝ[X]) (p : ℝ) (n : ℕ) :=
  F - C (F.coeff n) * (X - C p) ^ n

theorem lower_degree (b : F.natDegree ≤ m + 1) (p : ℝ) :
    (lower F p (m + 1)).natDegree ≤ m := by
  have y : ((X - C p) ^ (m + 1)).natDegree = m + 1 := by simp [natDegree_pow]
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i l
  rw [lower,coeff_sub,coeff_C_mul]
  rcases (Nat.succ_le_of_lt l).eq_or_lt with rfl|h
  · have c := ((monic_X_sub_C p).pow (m + 1)).coeff_natDegree
    rw [y] at c
    rw [c,mul_one]
    exact sub_self _
  rw [coeff_eq_zero_of_natDegree_lt (b.trans_lt h),
    coeff_eq_zero_of_natDegree_lt (y.trans_lt h),mul_zero,sub_zero]

def contrast (p : ℝ) (s : Finset (Fin n)) (w : Fin n → Bool) :=
  ∏ i ∈ s, (p - if w i then 1 else 0)

def nonemptySets (n : ℕ) :=
  (univ : Finset (Fin n)).powerset.erase ∅

theorem roots_expand (w : Fin n → Bool) (p : ℝ) :
    rootsAt ℝ w = (X - C p) ^ n +
      ∑ s ∈ nonemptySets n, C (contrast p s w) * (X - C p) ^ (n - s.card) := by
  let f (i : Fin n) := C (p - if w i then 1 else 0)
  have e (i : Fin n) : (X - C (if w i then 1 else 0 : ℝ)) = f i + (X - C p) := by
    unfold f
    rw [map_sub]
    ring
  simp only [rootsAt, e, prod_add]
  rw [nonemptySets, sum_erase_eq_sub (by simp)]
  simp only [contrast, prod_empty, map_one, one_mul, card_empty, Nat.sub_zero]
  rw [add_comm _ (_ - _), sub_add_cancel]
  refine sum_congr rfl fun s h => ?_
  rw [prod_const, card_sdiff_of_subset (mem_powerset.mp h), card_univ, Fintype.card_fin, map_prod]

theorem polar_step (F : ℝ[X]) (p : ℝ) (w : Fin (width (m + 1)) → Bool) :
    polar (m + 1) F w =
      polar m (lower F p (m + 1)) (w ∘ firstBlock (width m) (m + 1)) -
      F.coeff (m + 1) * ∑ s ∈ nonemptySets (m + 1),
        contrast p s (w ∘ lastBlock (width m) (m + 1)) *
          polar m ((X - C p) ^ (m + 1 - s.card)) (w ∘ firstBlock (width m) (m + 1)) := by
  rw [polar, roots_expand _ p, mul_add, ← sub_sub, polar_sub, polar_C_mul, polar_sum]
  simp only [lower, polar_C_mul]

end Rati.Condensation.Law.BitPoly
