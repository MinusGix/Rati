/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalDelayModel
import Rati.LogicalInduction.UniversalSubseries

/-!
# No finite depth on the full delayed language

The exact subseries claims force every rational price respecting payoff
floors to have eventually zero signals. Thus both primary rows stabilize.
If the second stabilized value were nonzero, the ratio of the two would
track every comparison to within a fixed multiple of the dyadic radius.
The missing cut rules this out. But each entry in the second row can
pay one above its zero floor, precluding zero prices at finite depth.
-/

namespace Rati.LogicalInduction.Universal.Delayed

open Finset
open Rati.LogicalInduction.Universal.Dyadic (Claim)

noncomputable section

variable {i : ℕ} {p : Full → ℚ}

private def quoteTable (p : Full → ℚ) : Table := fun a j => p (.inl (.inl (a, j)))

private def entry (a j : ℕ) : Portfolio Full ℚ := Finsupp.single (.inl (.inl (a, j))) 1

private def signalBet (s j : ℕ) : Portfolio Full ℚ :=
  match s with
  | 0 => entry 0 (j + 1) - entry 0 j
  | 1 => entry 1 (j + 1) - entry 1 j
  | k + 2 => entry 0 j - c k • entry 1 j - r k • entry (k + 2) j

private theorem value_signalBet (p : Full → ℚ) (s j : ℕ) :
    value p (signalBet s j) = signal (quoteTable p) s j := by
  match s with
  | 0 | 1 | _+2 =>
    simp only [signalBet, signal, sub_eq_add_neg, value_add, value_neg, value_smul,
      entry, value_single, one_mul, quoteTable]

/-- Buy a true subseries and sell its first `n` terms using the entry claims. -/
private def diff (s : ℕ) (x : Claim) (n : ℕ) : Portfolio Full ℚ :=
  Finsupp.single (.inr (s, x)) 1 -
    ∑ j ∈ range n, if x j then r (j + 1) • signalBet s j else 0

private theorem value_diff (p : Full → ℚ) (s : ℕ) (x : Claim) (n : ℕ) :
    value p (diff s x n) = p (.inr (s, x)) - raw (quoteTable p) s x n := by
  rw [diff, sub_eq_add_neg, value_add, value_neg, value_single, one_mul, ← sub_eq_add_neg,
    value_finset_sum, raw]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  split
  · rw [value_smul, value_signalBet, mul_comm]
  exact value_zero p

private theorem bound_price (ok : Respects (stream.atDay i) payoff p)
    (q : Portfolio Full ℚ) (b : ℚ) (bound : ∀ w, |value (payoff w) q| ≤ b) :
    |value p q| ≤ b := by
  refine abs_le.mpr ⟨ok _ _ (fun w _ => (abs_le.mp (bound w)).1) (live i), ?_⟩
  have high := ok (-q) (-b) (fun w _ => by
    rw [value_neg]
    exact neg_le_neg (abs_le.mp (bound w)).2) (live i)
  rwa [value_neg, neg_le_neg_iff] at high

private theorem signals_stop
    (ok : ∀ q b, (∀ w, |value (payoff w) q| ≤ b) → |value p q| ≤ b) (s : ℕ) :
    ∃ N, ∀ j ≥ N, signal (quoteTable p) s j = 0 := by
  have tail (x : Claim) (n : ℕ) :
      |p (.inr (s, x)) - raw (quoteTable p) s x n| ≤ 3 * r n := by
    rw [← value_diff]
    apply ok
    intro w
    rw [value_diff]
    exact truth_tail w (s, x) n
  obtain ⟨N, stop⟩ := Dyadic.eventually_zero (p := fun x => p (.inr (s, x))) (M := 3)
    (a := fun j => signal (quoteTable p) s j * r (j + 1)) tail
  exact ⟨N, fun j hj => (mul_eq_zero.mp (stop j hj)).resolve_right (r_pos _).ne'⟩

private theorem stable {f : ℕ → ℚ} (stop : ∃ N, ∀ j ≥ N, f (j + 1) - f j = 0) :
    ∃ N, ∀ j ≥ N, f j = f N := by
  obtain ⟨N, h⟩ := stop
  refine ⟨N, fun j hj => ?_⟩
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih => exact (sub_eq_zero.mp (h j hj)).trans ih

/-- Uniform absolute payoff bounds suffice to force the second row to
be eventually free. Each comparison signal can have its own stopping index. -/
theorem second_row_zero_of_bounds
    (ok : ∀ q b, (∀ w, |value (payoff w) q| ≤ b) → |value p q| ≤ b) :
    ∃ N, ∀ j ≥ N, p (.inl (.inl (1, j))) = 0 := by
  let y := quoteTable p
  obtain ⟨m, first⟩ := stable (f := y 0) (signals_stop ok 0)
  obtain ⟨n, second⟩ := stable (f := y 1) (signals_stop ok 1)
  suffices zero : y 1 n = 0 from ⟨n, fun j hj => (second j hj).trans zero⟩
  by_contra nz
  obtain ⟨k, miss⟩ := c_missing (y 0 m / y 1 n) (1 / |y 1 n|)
    (one_div_pos.mpr (abs_pos.mpr nz))
  obtain ⟨l, stop⟩ := signals_stop ok (k + 2)
  let j := m + n + l
  have match' : y 0 j - c k * y 1 j - r k * y (k + 2) j = 0 :=
    stop j (by unfold j; omega)
  rw [first j (by unfold j; omega), second j (by unfold j; omega)] at match'
  have small : |y (k + 2) j| ≤ 1 := by
    have h := ok (entry (k + 2) j) 1 (fun w => by
      rw [entry, value_single, one_mul]
      exact (w.bounded.cut _).bound _ _)
    rwa [entry, value_single, one_mul] at h
  have ratio : y 0 m / y 1 n - c k = (y 0 m - c k * y 1 n) / y 1 n := by
    rw [sub_div, mul_div_cancel_right₀ _ nz]
  rw [ratio, abs_div, sub_eq_zero.mp match', abs_mul, abs_of_pos (r_pos k), mul_one_div] at miss
  exact miss.not_ge (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (r_pos k).le small) (abs_nonneg _))

/-- Respecting floors alone forces the second row to be eventually free. -/
theorem second_row_zero (ok : Respects (stream.atDay i) payoff p) :
    ∃ N, ∀ j ≥ N, p (.inl (.inl (1, j))) = 0 :=
  second_row_zero_of_bounds (bound_price ok)

theorem no_center (i : ℕ) (p : Full → ℚ) (K : ℚ) :
    ¬ Centered (stream.atDay i) payoff p K := by
  intro center
  have nn := BooleanFrontier.centered_nonneg center (live i)
  obtain ⟨j, free⟩ := second_row_zero (center.respects nn (Within.refl _ _ _ (by positivity)))
  let y : Table := fun _ _ => 1
  have box : Box y := ⟨by simp [y], by simp [y]⟩
  have low (w) (_ : w ∈ stream.atDay i) : 0 ≤ value (payoff w) (entry 1 j) := by
    rw [entry, value_single, one_mul]
    exact (w.bounded.cut _).nonneg _
  have lim := centered_floor_iff.mp center _ _ low _ (possible y box (j + 1) i)
  norm_num [entry, free j le_rfl, payoff, report, exactWorld, Scenario.entries, cut, y] at lim

theorem no_market : ¬ ∃ P, IsLogicalInductorStream stream payoff Set.univ P := by
  rintro ⟨P, safe⟩
  obtain ⟨i, K, _, deep⟩ := depth_of_li safe
  exact no_center i (P i) K (deep i le_rfl)

end
end Rati.LogicalInduction.Universal.Delayed
