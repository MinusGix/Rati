/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpreadRamp
import Rati.LogicalInduction.EffectiveSpreadPair

/-!
# Observing the denominators separately

The pair of orders in this example uses explicit rational arithmetic.
One reads the denominator of the reference price, the other reads
that of the current claim. Whichever has the larger denominator can
resolve the transition. With a common advance bound on both denominators,
one ordinary adaptive policy can place the same order without either signal.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread

open Adaptive

variable {σ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {s : ℕ → ℚ → σ} {claim : ℕ → Φ} {pin : ℕ → Bool}

open Finset Reader

variable {τ : Type*} {f : ℚ → σ} {g : ℚ → τ}
  {P Q : Market (Option Φ) ℚ} {v : World} {j : ℕ → Option Φ}

namespace Ramp

theorem paired (k m l : ℕ) (d : ℚ)
    (either : d < Signal.limit k → order k m d = -((k : ℚ) + 1) ∨
      order k l d = -((k : ℚ) + 1)) :
    Match k d (order k m d) (order k l d) := by
  refine ⟨bounds .., bounds .., fun lt => ⟨neg k m lt, neg k l lt⟩, ?_⟩
  rcases lt_or_ge d (Signal.limit k) with lt | le
  · exact .inl ⟨lt.le, either lt⟩
  exact .inr ⟨(half_lt_self (Moving.Gate.limit_unit _).1).le.trans le, high k m le, high k l le⟩

/-- Both readers use the same rule, with a different input. -/
def orders (claim : ℕ → Φ) : Orders ℕ Φ :=
  ⟨fun n k m => feature n (claim n) k m, fun n k m => rank n (claim n) k m⟩

def policy (claim : ℕ → Φ) : ℕ → Policy (Option Φ) :=
  (orders claim).policy claim (Team.hit claim Rat.den Rat.den (orders claim) (orders claim))

theorem compatible (claim : ℕ → Φ) (P : Market (Option Φ) ℚ) :
    Team.Compatible claim Rat.den Rat.den (orders claim) (orders claim) P := by
  intro n k
  simp only [Orders.atPrice, orders, value, priceGap]
  exact paired _ _ _ _ (separated _ _ _)

variable (cap : BoundedLoss W eval claim)
  (unit : ∀ w ∈ W.atDay 0, ∀ i, 0 ≤ eval w i ∧ eval w i ≤ 1)
  (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0)

include cap unit zero

theorem denominators :
    Defeats W eval Rat.den Rat.den claim (policy claim) (policy claim) :=
  Team.defeats cap unit zero (fun _ _ => compatible claim _)

/-- The same two readers even cover quotes outside the unit interval. -/
theorem unbounded_prices (P : Market (Option Φ) ℚ) :
    ExploitsStream (worlds W) (pay eval) P
      (read Rat.den (fun _ => none) (policy claim) P) ∨
    ExploitsStream (worlds W) (pay eval) P
      (read Rat.den (fun i => some (claim i)) (policy claim) P) :=
  Team.either (compatible claim P) cap unit zero

def fixed (claim : ℕ → Φ) (m : ℕ → ℕ) : Orders Unit Φ :=
  ⟨fun n k _ => feature n (claim n) k (m n), fun n k _ => rank n (claim n) k (m n)⟩

def ordinary (claim : ℕ → Φ) (m : ℕ → ℕ) : Policy (Option Φ) :=
  let a := fixed claim m
  a.policy claim (Team.hit claim (fun _ => ()) (fun _ => ()) a a) ()

/-- If the market must keep both denominators within the announced bound,
an ordinary policy suffices. -/
theorem ordinary_exploits (m : ℕ → ℕ) (P : Market (Option Φ) ℚ)
    (base : ∀ n, (P n none).den ≤ m n)
    (copy : ∀ n, (P n (some (claim n))).den ≤ m n) :
    ExploitsStream (worlds W) (pay eval) P ((ordinary claim m).toTrader P) := by
  have ok : Team.Compatible claim (fun _ => ()) (fun _ => ()) (fixed claim m)
      (fixed claim m) P := by
    intro n k
    simp only [Orders.atPrice, fixed, value, priceGap]
    exact paired _ _ _ _ fun lt => .inl (low_of_den _ _ _ _ lt (base n) (copy n))
  exact (Team.either ok cap unit zero).elim id id

end Ramp

end Rati.LogicalInduction.Universal.Effective.Spread
