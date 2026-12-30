/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalDecode

/-!
# Controlling the total size of coordinate updates

A common bound on the sum of absolute payoffs controls the value of
any finite simultaneous choice of signs. Consequently the variation
budget of a safe market controls the sum of all individual changes of
prices on every finite set of coordinates, with the same bound for
all such sets.
-/

namespace Rati.LogicalInduction.Universal

open Finset

variable {World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → ℕ → R} {P Q : Market ℕ R}
  {K V : R} {m n i : ℕ} {y z g : ℕ → R}

/-- One bound for all finite sets of claims that can pay together.
No finite bound on the size of the claim language is required. -/
structure ActivityBound (W : WorldStream World) (eval : World → ℕ → R) (K : R) : Prop where
  pos : 0 < K
  total : ∀ i, ∀ w ∈ W.atDay i, ∀ F : Finset ℕ, ∑ j ∈ F, |eval w j| ≤ K

namespace ActivityBound

omit [IsStrictOrderedRing R] in
theorem bounded (h : ActivityBound W eval K) (i : ℕ) {w : World} (hw : w ∈ W.atDay i)
    (j : ℕ) : |eval w j| ≤ K := by
  simpa using h.total i w hw {j}

theorem position (h : ActivityBound W eval K) (j : ℕ) :
    BoundedPayoff W eval (Finsupp.single j 1) := by
  have pos := h.pos
  refine ⟨0, 2 * K, by positivity, fun w hw z hz => ?_⟩
  rw [value_single, value_single, one_mul, one_mul]
  linarith [(abs_le.mp (h.bounded 0 hw j)).2, (abs_le.mp (h.bounded 0 hz j)).1]

private noncomputable def signs (F : Finset ℕ) (p : ℕ → R) : Portfolio ℕ R :=
  ∑ j ∈ F, Finsupp.single j (if 0 ≤ p j then (1 : R) else -1)

private theorem signed_value (F : Finset ℕ) (p : ℕ → R) :
    value p (signs F p) = ∑ j ∈ F, |p j| := by
  rw [signs, value_finset_sum]
  apply sum_congr rfl
  intro j _
  rw [value_single]
  split
  · rw [one_mul, abs_of_nonneg ‹_›]
  rw [neg_one_mul, abs_of_neg (lt_of_not_ge ‹_›)]

private theorem signed_bound (h : ActivityBound W eval K) (i : ℕ)
    (w : World) (hw : w ∈ W.atDay i) (F : Finset ℕ) (p : ℕ → R) :
    |value (eval w) (signs F p)| ≤ K := by
  rw [signs, value_finset_sum]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (h.total i w hw F))
  apply sum_le_sum
  intro j _
  rw [value_single]
  split <;> simp

theorem prices (h : ActivityBound W eval K) (live : (W.atDay i).Nonempty)
    (ok : Respects (W.atDay i) eval (P i)) (F : Finset ℕ) :
    ∑ j ∈ F, |P i j| ≤ K := by
  have bound := ok (-(signs F (P i))) (-K) (fun w hw => by
    rw [value_neg, neg_le_neg_iff]
    exact (abs_le.mp (h.signed_bound i w hw _ _)).2) live
  rwa [value_neg, neg_le_neg_iff, signed_value] at bound

/-- Uniform control over finite sets permits charging a different
coordinate on each date even when its last observation was long ago. -/
theorem changes (h : ActivityBound W eval K) (live : (W.atDay n).Nonempty)
    (var : VariationAt W eval P m V) (le : m ≤ n) (F : Finset ℕ) :
    ∑ i ∈ Ico m n, ∑ j ∈ F, |P (i + 1) j - P i j| ≤ 2 * K * V := by
  have pos := h.pos
  let T (i : ℕ) := signs F (P (i + 1) - P i)
  have width (i : ℕ) : Spread (W.atDay i) eval (T i) (2 * K) := by
    intro w hw z hz
    unfold T
    linarith [(abs_le.mp (h.signed_bound i w hw F (P (i + 1) - P i))).2,
      (abs_le.mp (h.signed_bound i z hz F (P (i + 1) - P i))).1]
  refine le_trans (sum_le_sum ?_) (var.scaled le live T (by positivity : 0 < 2 * K)
    (fun i _ => width i))
  intro i _
  unfold T
  rw [tick, ← value_sub_left, signed_value]
  exact le_abs_self _

end ActivityBound
end Rati.LogicalInduction.Universal
