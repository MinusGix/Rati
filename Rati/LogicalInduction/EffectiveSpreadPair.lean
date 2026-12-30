/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpreadLocal
import Rati.LogicalInduction.EffectiveSpreadThreshold

/-!
# Two private signals have the same threshold as their full pair

For stationary functions of the two quotes there is a common price
path against every countable family of joint readers exactly when
one of the functions has a dense answer somewhere inside the unit
interval. If both fail, two separate readers suffice to defeat all
unit-price markets. Each alone could be protected even if allowed to
see its own quote in full.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread

open Adaptive

variable {σ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {s : ℕ → ℚ → σ} {claim : ℕ → Φ} {pin : ℕ → Bool}

open Finset Reader

variable {τ : Type*} {f : ℚ → σ} {g : ℚ → τ}
  {P Q : Market (Option Φ) ℚ} {v : World} {j : ℕ → Option Φ}

/-- One unit-price market has to protect the two separate policies. -/
def Separate (W : WorldStream World) (eval : World → Φ → ℚ)
    (f : ℚ → σ) (g : ℚ → τ) (claim : ℕ → Φ) : Prop :=
  ∀ (l : σ → Policy (Option Φ)) (r : τ → Policy (Option Φ)),
    ∃ P : Market (Option Φ) ℚ, UnitPrices P ∧
      ¬ ExploitsStream (worlds W) (pay eval) P (read f (fun _ => none) l P) ∧
      ¬ ExploitsStream (worlds W) (pay eval) P (read g (fun i => some (claim i)) r P)

/-- The same two policies are used for every market. -/
def Defeats (W : WorldStream World) (eval : World → Φ → ℚ)
    (f : ℚ → σ) (g : ℚ → τ) (claim : ℕ → Φ)
    (l : σ → Policy (Option Φ)) (r : τ → Policy (Option Φ)) : Prop :=
  ∀ P : Market (Option Φ) ℚ, UnitPrices P →
    let A := read f (fun _ => none) l P
    let B := read g (fun i => some (claim i)) r P
    BoundedBelowStream (worlds W) (pay eval) P A ∧
    BoundedBelowStream (worlds W) (pay eval) P B ∧
    (ExploitsStream (worlds W) (pay eval) P A ∨ ExploitsStream (worlds W) (pay eval) P B)

theorem Joint.separate (can : Joint W eval f g claim) : Separate W eval f g claim := by
  intro l r
  let a := fun p : σ × τ => l p.1
  let b := fun p : σ × τ => r p.2
  obtain ⟨P, unit, safe⟩ := can {a, b} ((Set.countable_singleton b).insert a)
  exact ⟨P, unit, safe _ ⟨a, .inl rfl, rfl⟩, safe _ ⟨b, .inr rfl, rfl⟩⟩

variable {l : σ → Policy (Option Φ)} {r : τ → Policy (Option Φ)}

theorem Defeats.impossible (win : Defeats W eval f g claim l r) :
    ¬ Separate W eval f g claim := by
  intro safe
  obtain ⟨P, unit, left, right⟩ := safe l r
  exact (win P unit).2.2.elim left right

/-- A joint reader can place both lists at once. -/
def together (l : σ → Policy (Option Φ)) (r : τ → Policy (Option Φ)) :
    σ × τ → Policy (Option Φ) := fun z => {
  day n h := ((l z.1).day n h).add ((r z.2).day n h)
  causal n h := by
    rw [DayStrategy.rank_add]
    exact max_le ((l z.1).causal n h) ((r z.2).causal n h) }

theorem Defeats.combined (win : Defeats W eval f g claim l r)
    (P : Market (Option Φ) ℚ) (unit : UnitPrices P) :
    ExploitsStream (worlds W) (pay eval) P (joint f g claim (together l r) P) := by
  let A := read f (fun _ => none) l P
  let B := read g (fun i => some (claim i)) r P
  have eq : joint f g claim (together l r) P = fun n => A n + B n :=
    funext fun _ => DayStrategy.toPortfolio_add ..
  rw [eq]
  obtain ⟨⟨X, lx⟩, ⟨Y, ly⟩, high⟩ := win P unit
  refine ⟨⟨X + Y, fun n w hw => ?_⟩, fun M => ?_⟩
  · rw [worldProfit_add, neg_add]
    exact add_le_add (lx n w hw) (ly n w hw)
  rcases high with high | high
  · obtain ⟨n, w, hw, large⟩ := high.2 (M + Y)
    refine ⟨n, w, hw, ?_⟩
    rw [worldProfit_add]
    change M < worldProfit P (pay eval) A w n + worldProfit P (pay eval) B w n
    exact (lt_sub_iff_add_lt.mpr large).trans_le (by
      rw [sub_eq_add_neg]
      exact add_le_add_right (ly n w hw) _)
  obtain ⟨n, w, hw, large⟩ := high.2 (M + X)
  refine ⟨n, w, hw, ?_⟩
  rw [worldProfit_add, add_comm]
  exact (lt_sub_iff_add_lt.mpr large).trans_le (by
    rw [sub_eq_add_neg]
    exact add_le_add_right (lx n w hw) _)

/-- The order templates and shared counter become two fixed policies. -/
theorem Team.defeats {A : Orders σ Φ} {B : Orders τ Φ}
    (cap : BoundedLoss W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ i, 0 ≤ eval w i ∧ eval w i ≤ 1)
    (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0)
    (ok : ∀ P, UnitPrices P → Team.Compatible claim f g A B P) :
    Defeats W eval f g claim (A.policy claim (hit claim f g A B))
      (B.policy claim (hit claim f g A B)) := by
  intro P prices
  obtain ⟨left, right⟩ := plays (ok P prices)
  have past := prior claim f g A B
  exact ⟨Orders.risk past left cap unit, Orders.risk past right cap unit,
    either (ok P prices) cap unit zero⟩

variable (cap : BoundedLoss W eval claim)
  (unit : ∀ w ∈ W.atDay 0, ∀ i, 0 ≤ eval w i ∧ eval w i ≤ 1)
  (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0)
  (live : v ∈ W.limit) (top : ∀ j, eval v j = 1)

include cap unit zero

theorem defeat_of_nowhere (thin : ¬ Somewhere f) (other : ¬ Somewhere g) :
    ∃ l r, Defeats W eval f g claim l r :=
  ⟨_, _, Team.defeats cap unit zero fun _ p => Threshold.compatible claim thin other p⟩

theorem Separate.somewhere (can : Separate W eval f g claim) : Somewhere f ∨ Somewhere g := by
  by_contra! neither
  obtain ⟨_, _, win⟩ := defeat_of_nowhere cap unit zero neither.1 neither.2
  exact win.impossible can

include live top

theorem separate_iff : Separate W eval f g claim ↔ Somewhere f ∨ Somewhere g :=
  ⟨Separate.somewhere cap unit zero,
    fun room => (joint_of_local cap unit zero live top room).separate⟩

theorem joint_iff : Joint W eval f g claim ↔ Somewhere f ∨ Somewhere g :=
  ⟨fun can => can.separate.somewhere cap unit zero, joint_of_local cap unit zero live top⟩

theorem joint_iff_separate : Joint W eval f g claim ↔ Separate W eval f g claim :=
  (joint_iff cap unit zero live top).trans (separate_iff cap unit zero live top).symm

end Rati.LogicalInduction.Universal.Effective.Spread
