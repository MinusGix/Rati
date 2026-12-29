/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskQuotes

/-!
# Recovering hidden prices on a finite set

The table entry for a single price gives an exact identity.
Replacing this entry by a common witness changes the recovered
price by at most the error on the mass plus the error on the
payoff. This estimate holds for every unit price.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}

open AdaptiveGraded GradedClaims
open Load (Schedule)
open Uniform (Recode Described Supplies)

variable {a : ℕ → ℚ} {C V : Type*} {i k : ℕ}
  {X Y : Market (ℕ × Φ) ℚ} {e : (C → V) → ℕ → Policy Φ}

namespace Table

variable (T : Table W eval D c a)

theorem cancel (h : Cube W eval) (X : Market (ℕ × Φ) ℚ) (n : ℕ) (j : ℕ × Φ) :
    undo (T.entry n j) (copy eval) (T.compiler.market X) n j = X n j := by
  let z := (T.entry n j).book n
  rw [undo, lookup, change, anchor, weight, sub_sub_cancel]
  change (1 + z.mass n) * (z.fraction n * z.average eval n j.2 + (1 - z.fraction n) * X n j) -
    z.valueAt eval n j.2 = X n j
  rw [mul_add, ← mul_assoc, Load.Mixture.fraction_eq, Load.Mixture.average_eq _ h.unit,
    ← mul_assoc, mul_sub, mul_one, Load.Mixture.fraction_eq]
  ring

private theorem undo_lip (z z' : Schedule W) (unit : Reader.UnitPrices Y)
    (n : ℕ) (j : ℕ × Φ) :
    |undo z (copy eval) Y n j - undo z' (copy eval) Y n j| ≤
      |(z.book n).mass n - (z'.book n).mass n| +
        |(z.book n).valueAt eval n j.2 - (z'.book n).valueAt eval n j.2| := by
  rw [undo, undo, sub_sub_sub_comm, ← sub_mul, add_sub_add_left_eq_sub]
  refine (abs_sub ..).trans (add_le_add_left ?_ _)
  rw [abs_mul, abs_of_nonneg (unit n j).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (unit n j).2

theorem compare (h : Cube W eval) (le : c ≤ 1) (prices : Reader.UnitPrices X)
    (F : Finset (ℕ × ℕ × Φ)) :
    ∃ z : Schedule W, (∀ n, z.fee n ≤ a n) ∧
      ∀ ni ∈ F, |undo z (copy eval) (T.compiler.market X) ni.1 ni.2 - X ni.1 ni.2| ≤
        1 / ((ni.2.1 : ℚ) + 1) := by
  obtain ⟨S, matchAll⟩ := T.agree F
  refine ⟨T.row S, T.fee S, ?_⟩
  intro ni mem
  have near := undo_lip (eval := eval) (T.row S) (T.entry ni.1 ni.2)
    (T.unit h le prices) ni.1 ni.2
  rw [T.cancel h] at near
  exact near.trans (matchAll ni mem)

end Table

end Risk

end Rati.LogicalInduction.Compact
