/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpreadConstraints
import Rati.LogicalInduction.EffectiveSpreadFeedAttack
import Rati.LogicalInduction.EffectiveSpreadDigit

/-!
# One binary digit of each price

A joint reader can defeat every market precisely when both digit
positions are simultaneously unbounded. They may increase arbitrarily
slowly, with no bound on the distance between useful observations.
In the opposite case the market can keep the shallower answer fixed
and pin the other price, switching roles as needed.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread

open Adaptive

variable {σ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {s : ℕ → ℚ → σ} {claim : ℕ → Φ} {pin : ℕ → Bool}

open Reader

namespace Feed

variable {τ : Type*} {h : ℕ → ℚ → ℚ → σ} {v : World} {t : ℕ → ℕ}
  {f : ℕ → ℚ → σ} {g : ℕ → ℚ → τ}

/-- A fixed reference level and either direction of the spread may
serve to realize today's prescribed signal value. -/
theorem protects_of_line (cap : BoundedLoss W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : v ∈ W.limit) (top : ∀ j, eval v j = 1)
    {z c : ℚ} (low : 0 ≤ z) (high : z ≤ 1) (pos : 0 < c) (le : c ≤ 1)
    (pin : ℕ → Bool) (a : ℕ → σ)
    (hit : ∀ n l u, 0 < l → l < u → u < c / 8 → ∃ d, l < d ∧ d < u ∧
      let y := pair (refPrice z c) (pin n) d
      h n y.1 y.2 = a n) : Protects W eval h claim := by
  intro C count
  let compile (r : σ → Policy (Option Φ)) : Policy (Option Φ) :=
    ⟨fun n p => (r (a n)).day n p, fun n p => (r (a n)).causal n p⟩
  let condition (n : ℕ) (d : ℚ) :=
    let y := pair (refPrice z c) (pin n) d
    h n y.1 y.2 = a n
  obtain ⟨P, prices, matchDay, safe⟩ := pin_at cap unit live top pin low high pos le
    (fun n _ => condition n) (fun n _ => hit n) (count.image compile)
  refine ⟨P, prices, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  apply safe
  refine ⟨_, ⟨r, hr, rfl⟩, ?_⟩
  funext n
  obtain ⟨d, _, _, ok, eq⟩ := matchDay n
  have same : label h claim P n = a n := by
    unfold condition at ok
    rw [← eq] at ok
    exact ok
  simp only [run, same]
  rfl

end Feed

namespace Digit

def observe (i j : ℕ → ℕ) := Feed.both (fun n => digit (i n)) (fun n => digit (j n))

variable {i j : ℕ → ℕ}

theorem wins (cap : BoundedLoss W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0)
    (high : ¬ BddAbove (Set.range fun n => min (i n) (j n))) :
    Feed.Wins W eval (observe i j) claim := by
  apply Feed.sparse_attack cap unit zero
  intro N pos
  obtain ⟨t, inc, fine⟩ := calendar high N
  exact ⟨t, inc, fun n => ⟨holes (pos n) (fine n).1, holes (pos n) (fine n).2⟩⟩

theorem protects (cap : BoundedLoss W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : v ∈ W.limit) (top : ∀ j, eval v j = 1)
    (bound : BddAbove (Set.range fun n => min (i n) (j n))) :
    Feed.Protects W eval (observe i j) claim := by
  obtain ⟨M, limit⟩ := bound
  let c : ℚ := 1 / 2 ^ (M + 1)
  have pos : 0 < c := by unfold c; positivity
  have le : c ≤ 1 := one_div_le_one_div_of_le (one_pos (α := ℚ))
    (one_le_pow₀ one_le_two) |>.trans_eq (one_div_one)
  let pin (n : ℕ) := decide (i n ≤ M)
  let x := refPrice 0 c
  let a (n) := if pin n then (false, digit (j n) x) else (digit (i n) x, false)
  apply Feed.protects_of_line cap unit live top (z := 0) le_rfl zero_le_one pos le pin a
  intro n l u lo lt hi
  obtain ⟨d, ld, du⟩ := exists_between lt
  refine ⟨d, ld, du, ?_⟩
  have mid : x = c / 2 := by simp [x, refPrice]
  have cap : min (i n) (j n) ≤ M := limit (Set.mem_range_self n)
  change Feed.both _ _ n (pair x (pin n) d).1 (pair x (pin n) d).2 = a n
  by_cases first : i n ≤ M
  · have off := small first (x := x + d) (by linarith) (show x + d < c by linarith)
    simp [a, pair, Feed.both, pin, first, off]
  have off := small (k := j n) (M := M) (by omega) (x := x - d) (by linarith)
    (show x - d < c by linarith)
  simp [a, pair, Feed.both, pin, first, off]

theorem protects_iff (cap : BoundedLoss W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0)
    (live : v ∈ W.limit) (top : ∀ j, eval v j = 1) :
    Feed.Protects W eval (observe i j) claim ↔ BddAbove (Set.range fun n => min (i n) (j n)) :=
  ⟨fun can => Classical.byContradiction fun high => (wins cap unit zero high).not_protects can,
    protects cap unit live top⟩

end Digit

end Rati.LogicalInduction.Universal.Effective.Spread
