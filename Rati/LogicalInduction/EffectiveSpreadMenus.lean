/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpreadDisplay
import Rati.LogicalInduction.EffectiveSpreadDenominator
import Rati.LogicalInduction.EffectiveSpreadClock

/-!
# When can the display restrict both prices?

On each day each of the two quotes has its own permitted values.
If both menus are finite infinitely often, a single ordinary policy
exploits every permitted path. Conversely, suppose each menu is either
finite containing one half, or permits all unit prices. If the two
finite restrictions eventually cease to overlap, every countable
family of ordinary policies can be protected subject to the menus.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread

open Adaptive

variable {σ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {s : ℕ → ℚ → σ} {claim : ℕ → Φ} {pin : ℕ → Bool}

open Reader

namespace Display

/-- False selects the common claim, true selects the current copy. -/
abbrev Menu := ℕ → Bool → Set ℚ

def Fits (A : Menu) (claim : ℕ → Φ) (P : Market (Option Φ) ℚ) : Prop :=
  ∀ n b, P n (if b then some (claim n) else none) ∈ A n b

def Permits (W : WorldStream World) (eval : World → Φ → ℚ) (claim : ℕ → Φ)
    (A : Menu) : Prop :=
  ∀ C : Set (Policy (Option Φ)), C.Countable →
    ∃ P : Market (Option Φ) ℚ, UnitPrices P ∧ Fits A claim P ∧
      IsLogicalInductorStream (worlds W) (pay eval) ((fun r => r.toTrader P) '' C) P

/-- At least one menu is infinite on each sufficiently late date. -/
def Apart (A : Menu) : Prop :=
  ∃ m, ∀ n ≥ m, ¬ ((A n false).Finite ∧ (A n true).Finite)

variable {A : Menu} {v : World}

theorem overlaps (often : ¬ Apart A) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ k, (A (t k) false).Finite ∧ (A (t k) true).Finite := by
  unfold Apart at often
  push Not at often
  choose next le both using often
  let t : ℕ → ℕ := Nat.rec (next 0) fun _ i => next (i + 1)
  refine ⟨t, strictMono_nat_of_lt_succ (fun i => le (t i + 1)), ?_⟩
  rintro (_ | i)
  · exact both 0
  exact both (t i + 1)

variable (cap : BoundedLoss W eval claim)
  (unit : ∀ w ∈ W.atDay 0, ∀ i, 0 ≤ eval w i ∧ eval w i ≤ 1)
  (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0)

include cap unit zero

/-- The menus and clock can be noncomputable. Neither is chosen after
prices arrive. No price bounds are needed on the intervening dates. -/
theorem attack (often : ¬ Apart A) :
    ∃ r : Policy (Option Φ), ∀ P, Fits A claim P →
      ExploitsStream (worlds W) (pay eval) P (r.toTrader P) := by
  obtain ⟨t, inc, both⟩ := overlaps often
  have finite (k : ℕ) :
      BddAbove (Rat.den '' (A (t k) false ∪ A (t k) true)) :=
    (((both k).1.union (both k).2).image Rat.den).bddAbove
  choose m bound using finite
  obtain ⟨r, win⟩ := on_clock (W := W) (eval := eval) inc (Ramp.ordinary (claim ∘ t) m)
  refine ⟨r, fun P fits => win P ?_⟩
  have clockUnit : ∀ w ∈ (Clock.stream W inc).atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1 :=
    fun w hw => unit w (W.anti (Nat.zero_le (t 0)) hw)
  apply Ramp.ordinary_exploits (cap.subseq unit inc) clockUnit (fun n => zero (t n))
  · exact fun n => bound n ⟨_, Or.inl (fits (t n) false), rfl⟩
  exact fun n => bound n ⟨_, Or.inr (fits (t n) true), rfl⟩

theorem necessary (can : Permits W eval claim A) : Apart A := by
  by_contra often
  obtain ⟨r, wins⟩ := attack cap unit zero often
  obtain ⟨P, _, fits, safe⟩ := can _ (Set.countable_singleton r)
  exact safe _ ⟨r, rfl, rfl⟩ (wins P fits)

theorem permits_iff (live : v ∈ W.limit) (top : ∀ j, eval v j = 1)
    (center : ∀ n b, 1 / 2 ∈ A n b)
    (menus : ∀ n b, (A n b).Finite ∨ Set.Icc 0 1 ⊆ A n b) :
    Permits W eval claim A ↔ Apart A := by
  classical
  refine ⟨necessary cap unit zero, ?_⟩
  rintro ⟨m, free⟩ C count
  let pin := fun n => decide (A n true).Finite
  obtain ⟨P, prices, fixed, early, safe⟩ :=
    pin_after_prefix cap unit zero live top pin m count
  refine ⟨P, prices, ?_, safe⟩
  intro n b
  rcases menus n b with finite | all
  · rcases lt_or_ge n m with before | late
    · rw [early n before]
      exact center n b
    have eq : pin n = b := by
      cases b with
      | false => exact decide_eq_false fun h => free n late ⟨finite, h⟩
      | true => exact decide_eq_true finite
    subst b
    rw [← leg, fixed n]
    exact center n _
  exact all (prices n _)

end Display

end Rati.LogicalInduction.Universal.Effective.Spread
