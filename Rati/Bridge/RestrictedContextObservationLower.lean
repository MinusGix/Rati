/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.RestrictedContextObservationShift

/-!
# How many simultaneous observations?

Both normalized parity teachers use 2^(m−1) + r worlds and agree on
every panel of size below m. If 2 ≤ m ≤ 2^(r+1) and r is positive,
at least one of the two comparison schemes separates feasibility.
This gives exact values on most budgets and a gap of at most one
claim for every positive budget.
-/

namespace Rati.Bridge.RestrictedContext.Observation

open Finset
namespace Parity

variable {m r : ℕ}

/-- Two normalized teachers with the same observable law below order m
give opposite verdicts for the same one-state record. -/
theorem lower {h d : ℕ} (bits : 2 ≤ m) (extra : 0 < r) (width : m ≤ 2 ^ (r + 1))
    (size : 2 ^ (m - 1) + r ≤ h) (short : d < m) : ¬ Determines h d := by
  intro ok
  let a : Fin m := ⟨0, by omega⟩
  have fits (b : Bool) (high : Option (Fin m)) : (survey a r b high).support.card ≤ h := by
    simp only [survey, card_univ, rows_card r b (show 0 < m by omega)]
    exact size
  have same (high : Option (Fin m)) := ok (survey a r false high) (survey a r true high)
    eraseInput (fits _ _) (fits _ _) (normalized _ _ _ _) (normalized _ _ _ _)
    (hidden a r high short)
  by_cases small : m ≤ 2 ^ r + 1
  · exact odd_fails extra a small ((same none).mp (even_works bits a r))
  let c : Fin m := ⟨1, by omega⟩
  have ne : c ≠ a := by simp [a, c, Fin.ext_iff]
  have many : 3 ≤ m := by have := Nat.one_le_two_pow (n := r); omega
  exact shifted_odd a c many width ((same (some c)).mp (shifted_even a c ne (lt_of_not_ge small)))

end Parity

/-- The upper bound is exact in each interval from the parity
construction up to and including the next power of two. -/
theorem sharp {m h d : ℕ} (bits : 2 ≤ m)
    (lo : 2 ^ (m - 1) + max 1 (m - 1).log2 ≤ h) (hi : h ≤ 2 ^ m) :
    Determines h d ↔ m ≤ d := by
  constructor
  · intro ok
    have width : m ≤ 2 ^ (max 1 (m - 1).log2 + 1) := by
      have := (Nat.log2_lt (show m - 1 ≠ 0 by omega)).mp
        (show (m - 1).log2 < max 1 (m - 1).log2 + 1 by omega)
      omega
    exact le_of_not_gt fun short => Parity.lower bits (by omega) width lo short ok
  intro enough
  exact determines (by omega) (hi.trans (Nat.pow_le_pow_right (by decide) enough))

theorem Determines.mono {h k d e : ℕ} (yes : Determines h d)
    (size : k ≤ h) (order : d ≤ e) : Determines k e :=
  fun s t store a b hs ht law =>
    yes s t store (a.trans size) (b.trans size) hs ht (law.mono order)

private def oneRow (visible : Bool) : Sample Unit (Bool × Unit) where
  support := univ
  table _ q := visible && q.1
  weight _ := 1
  pos _ _ := zero_lt_one

/-- With no observed claims even two deterministic tables can differ. -/
theorem no_zero {h : ℕ} (pos : 0 < h) : ¬ Determines h 0 := by
  intro yes
  have fit (b) : (oneRow b).support.card ≤ h := by
    simpa only [oneRow, card_univ, Fintype.card_unit] using (show 1 ≤ h from pos)
  have same : Agree (oneRow false) (oneRow true) 0 := by
    intro l hl
    have nil : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [nil, mass, oneRow, Matches]
  have possible : Feasible (oneRow false) Parity.eraseInput :=
    ⟨fun _ => 1, fun _ _ => zero_lt_one, fun _ _ _ _ => rfl⟩
  obtain ⟨μ, p, read⟩ := (yes _ _ Parity.eraseInput (fit _) (fit _)
    (by simp [oneRow]) (by simp [oneRow]) same).mp possible
  have eq : total (oneRow true) μ (true, ()) = total (oneRow true) μ (false, ()) := read () rfl
  exact (p () (mem_univ _)).ne' (by simpa [total, oneRow, bit] using eq)

/-- With at least one possible row, the necessary and sufficient
bounds on the observation order differ by at most one claim. -/
theorem log_bounds {h : ℕ} (pos : 0 < h) :
    Determines h ((h - 1).log2 + 1) ∧
      ∀ d, Determines h d → max 1 h.log2 ≤ d := by
  constructor
  · apply determines (by omega)
    by_cases e : h - 1 = 0
    · exact le_trans (by omega : h ≤ 1) Nat.one_le_two_pow
    have := (Nat.log2_lt e).mp (Nat.lt_succ_self _)
    omega
  intro d good
  have one : 1 ≤ d := by
    by_contra! lt
    obtain rfl : d = 0 := by omega
    exact no_zero pos good
  apply max_le one
  by_contra! short
  have bits : 2 ≤ h.log2 := by omega
  have fewer := Nat.lt_two_pow_self (n := h.log2 - 1)
  have width : h.log2 ≤ 2 ^ (h.log2 - 1 + 1) := by rw [pow_succ]; omega
  have size : 2 ^ (h.log2 - 1) + (h.log2 - 1) ≤ h := by
    have cap := Nat.log2_self_le pos.ne'
    have eq : 2 ^ h.log2 = 2 ^ (h.log2 - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    omega
  exact Parity.lower bits (by omega) width size short good

end Rati.Bridge.RestrictedContext.Observation
