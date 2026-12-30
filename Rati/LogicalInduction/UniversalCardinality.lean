/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalCardinalityField
import Rati.LogicalInduction.Complete

/-!
# Every countable sublanguage can be safe while the full language is not

With dyadic payoffs on a static, countable world space, every finite
ticket test passes with constant two. Every countable selection of
claims even has a safe constant quote. Yet over the rationals no market
protects against all trading schedules on the full language.

A center of depth K must order all streams obtained by repeating each
bit d+1 times whenever 2^d > K+1. At the first disagreement the value
of the leading bit outweighs the entire remaining tail on the other side.
This gives an injection of Cantor space into the price field.

The companion `UniversalCardinalityField` goes further. Existence for
this one language is equivalent to order completeness, even for price
fields large enough to allow such an injection.
-/

namespace Rati.LogicalInduction.Universal.Dyadic

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {p : Claim → R} {K : R}

/-- Use one copy of Cantor space and a single fixed sequence of weights.
The spacing is chosen in the proof, after the putative depth is known. -/
def stretch (d : ℕ) (x : Claim) : Claim := fun i => x (i / (d + 1))

private theorem outweighs (c : Centered Set.univ (eval R) p K)
    {d : ℕ} (large : K + 1 < (2 : R) ^ d) (n : ℕ) :
    radius R ((n + 1) * (d + 1)) < p (atom (n * (d + 1))) := by
  have nn := BooleanFrontier.centered_nonneg c Set.univ_nonempty
  have small : (K + 1) * (1 / 2 : R) ^ d < 1 := by
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
    exact (div_lt_iff₀ (by positivity)).mpr (by simpa using large)
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ K + 1)
  apply lt_of_lt_of_le _ (atom_lower c _)
  rw [show (n + 1) * (d + 1) = n * (d + 1) + 1 + d by rw [Nat.succ_mul]; omega]
  unfold radius
  rw [pow_add, mul_left_comm]
  exact mul_lt_of_lt_one_right (by positivity) small

theorem lex_price (c : Centered Set.univ (eval R) p K) {d : ℕ}
    (large : K + 1 < (2 : R) ^ d) (x y : Claim) (n : ℕ)
    (prior : ∀ i < n, x i = y i) (hx : x n = true) (hy : y n = false) :
    p (stretch d y) < p (stretch d x) := by
  let start := n * (d + 1)
  let stop := (n + 1) * (d + 1)
  have common : partialPrice p (stretch d x) start = partialPrice p (stretch d y) start := by
    apply sum_congr rfl
    intro i hi
    have lt : i / (d + 1) < n :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos d)).mpr (show i < start from mem_range.mp hi)
    exact congrArg (fun b : Bool => if b then p (atom i) else 0) (prior _ lt)
  have zeros : partialPrice p (stretch d y) start = partialPrice p (stretch d y) stop := by
    apply sum_subset (range_mono (Nat.mul_le_mul_right _ (Nat.le_succ n)))
    intro i hi miss
    have lo : start ≤ i := le_of_not_gt fun h => miss (mem_range.mpr h)
    have hi' : i < stop := mem_range.mp hi
    simp [stretch, Nat.div_eq_of_lt_le lo hi', hy]
  have more : partialPrice p (stretch d x) (start + 1) =
      partialPrice p (stretch d x) start + p (atom start) := by
    rw [partialPrice, sum_range_succ]
    have hit : stretch d x start = true := by
      unfold stretch start
      rw [Nat.mul_div_cancel _ (Nat.succ_pos d), hx]
    rw [ite_eq_left hit]
    rfl
  calc
    _ ≤ partialPrice p (stretch d y) stop + radius R stop := (price_bounds c _ _).2
    _ < partialPrice p (stretch d x) start + p (atom start) := by
      rw [common, zeros]
      exact add_lt_add_right (outweighs c large n) _
    _ ≤ p (stretch d x) := more ▸ (price_bounds c _ (start + 1)).1

theorem price_injective (c : Centered Set.univ (eval R) p K) {d : ℕ}
    (large : K + 1 < (2 : R) ^ d) : Function.Injective (p ∘ stretch d) := by
  intro x y eq
  change p (stretch d x) = p (stretch d y) at eq
  by_contra ne
  obtain ⟨n, diff, first⟩ : ∃ n, x n ≠ y n ∧ ∀ i < n, x i = y i := by
    have h : ∃ n, x n ≠ y n := by
      by_contra! e
      exact ne (funext e)
    exact ⟨Nat.find h, Nat.find_spec h, fun _ hi => not_not.mp (Nat.find_min h hi)⟩
  cases hx : x n <;> cases hy : y n
  · exact diff (hx.trans hy.symm)
  · exact (lex_price c large y x n (fun i hi => (first i hi).symm) hy hx).ne eq
  · exact (lex_price c large x y n first hx hy).ne eq.symm
  · exact diff (hx.trans hy.symm)

theorem not_countable_claims : ¬ Countable Claim := by
  intro count
  obtain ⟨f, surj⟩ := exists_surjective_nat Claim
  obtain ⟨n, eq⟩ := surj (fun i => !(f i i))
  exact (Bool.not_eq_self _).mp (congrFun eq n).symm

theorem no_centered [Archimedean R] [Countable R] (p : Claim → R) (K : R) :
    ¬ Centered Set.univ (eval R) p K := by
  intro c
  obtain ⟨d, hd⟩ := exists_nat_gt (K + 1)
  have large : K + 1 < (2 : R) ^ d := hd.trans
    (by exact_mod_cast (Nat.lt_two_pow_self (n := d)))
  exact not_countable_claims (price_injective c large).countable

theorem no_market [Archimedean R] [Countable R] :
    ¬ ∃ P, IsLogicalInductorStream worlds (eval R) Set.univ P := by
  intro existsP
  obtain ⟨p, K, c⟩ := (static_exists_iff Set.univ (eval R)).mp existsP
  exact no_centered p K c

/-- A failure of the converse of the finite-ticket theorem when the
restriction on the number of claims is removed. -/
theorem rational_separation :
    Countable World ∧ ¬ Countable Claim ∧
    (∀ F x, 0 ≤ eval ℚ F x ∧ eval ℚ F x ≤ 1) ∧
    (∀ m, Balanced worlds (eval ℚ) m 2) ∧
    (∀ (Φ : Type) [Countable Φ] (f : Φ → Claim),
      ∃ p, IsLogicalInductorStream worlds (fun w i => eval ℚ w (f i)) Set.univ (fun _ => p)) ∧
    ¬ ∃ P, IsLogicalInductorStream worlds (eval ℚ) Set.univ P :=
  ⟨inferInstance, not_countable_claims, unit, balanced, fun _ _ f => countable_safe f, no_market⟩

end Rati.LogicalInduction.Universal.Dyadic
