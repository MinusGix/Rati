/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpreadMatch
import Rati.LogicalInduction.EffectiveSpreadClock
import Rati.LogicalInduction.EffectiveSignalCriterion

/-!
# A changing observation of two prices

A daily signal may depend on both prices. A stage-based reader only
needs a decisive expression for stages it can reach. The same test
can be run on any increasing calendar, with no orders between tests.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread

open Adaptive

variable {σ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {s : ℕ → ℚ → σ} {claim : ℕ → Φ} {pin : ℕ → Bool}

open Reader

namespace Feed

variable {τ : Type*} {h : ℕ → ℚ → ℚ → σ} {v : World} {t : ℕ → ℕ}
  {f : ℕ → ℚ → σ} {g : ℕ → ℚ → τ}

def both (f : ℕ → ℚ → σ) (g : ℕ → ℚ → τ) (n : ℕ) (p q : ℚ) : σ × τ :=
  (f n p, g n q)

def label (h : ℕ → ℚ → ℚ → σ) (claim : ℕ → Φ) (P : Market (Option Φ) ℚ) (n : ℕ) : σ :=
  h n (P n none) (P n (some (claim n)))

noncomputable def run (h : ℕ → ℚ → ℚ → σ) (claim : ℕ → Φ)
    (r : σ → Policy (Option Φ)) (P : Market (Option Φ) ℚ) : Trader (Option Φ) ℚ :=
  fun n => (r (label h claim P n)).toTrader P n

def Protects (W : WorldStream World) (eval : World → Φ → ℚ)
    (h : ℕ → ℚ → ℚ → σ) (claim : ℕ → Φ) : Prop :=
  ∀ C : Set (σ → Policy (Option Φ)), C.Countable →
    ∃ P : Market (Option Φ) ℚ, UnitPrices P ∧
      IsLogicalInductorStream (worlds W) (pay eval) ((fun r => run h claim r P) '' C) P

/-- Even the syntax of the orders refers only to the two assets as outputs. -/
def Two (claim : ℕ → Φ) (r : σ → Policy (Option Φ)) : Prop :=
  ∀ n h b, ∀ u ∈ ((r b).day n h).orders, u.1 = none ∨ u.1 = some (claim n)

def Wins (W : WorldStream World) (eval : World → Φ → ℚ)
    (h : ℕ → ℚ → ℚ → σ) (claim : ℕ → Φ) : Prop :=
  ∃ r : σ → Policy (Option Φ), Two claim r ∧
    ∀ P : Market (Option Φ) ℚ, UnitPrices P →
      ExploitsStream (worlds W) (pay eval) P (run h claim r P)

theorem Wins.not_protects (win : Wins W eval h claim) : ¬ Protects W eval h claim := by
  obtain ⟨r, _, beats⟩ := win
  intro safe
  obtain ⟨P, unit, low⟩ := safe {r} (Set.countable_singleton r)
  exact low _ ⟨r, rfl, rfl⟩ (beats P unit)

theorem Two.delay {r : σ → Policy (Option Φ)} (inc : StrictMono t)
    (two : Two (claim ∘ t) r) : Two claim (Signal.delayed inc r) := by
  intro n h b u hu
  let k := Function.invFun t n
  change u ∈ (if t k = n then Clock.shift t ((r b).day k (Clock.past t h k))
    else (⟨[]⟩ : DayStrategy (Option Φ) ℚ)).orders at hu
  split at hu
  · next eq =>
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
      simpa only [Function.comp_apply, eq] using two k _ b p hp
  simp at hu

theorem Wins.delay (inc : StrictMono t)
    (win : Wins (Clock.stream W inc) eval (h ∘ t) (claim ∘ t)) : Wins W eval h claim := by
  obtain ⟨r, two, beats⟩ := win
  refine ⟨Signal.delayed inc r, two.delay inc, fun P unit => ?_⟩
  have result : ExploitsStream (Clock.stream (worlds W) inc) (pay eval) (P ∘ t)
      (run (h ∘ t) (claim ∘ t) r (P ∘ t)) := beats (P ∘ t) (fun n => unit (t n))
  refine (Clock.exploits_on_clock inc ?_ ?_ P (worlds W) (pay eval)).mpr result
  · intro k
    rw [run, Signal.delayed_trade (claim := fun _ => none), Clock.at_tick, ofPolicy_trade]
    rfl
  intro n miss
  rw [run, Signal.delayed_trade (claim := fun _ => none), Clock.between inc _ _ _ _ miss]

theorem rounds (cap : BoundedLoss W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0)
    (orders : Orders σ Φ)
    (decide : ∀ P, UnitPrices P → ∀ n k, k ≤ n →
      let z := (orders.size n k (label h claim P n)).eval P
      Match k (priceGap claim P n) z z) :
    ∃ hit, Two claim (orders.policy claim hit) ∧
      ∀ P, UnitPrices P → ExploitsStream (worlds W) (pay eval) P
        (run h claim (orders.policy claim hit) P) := by
  let record (P : Market (Option Φ) ℚ) : Orders Unit Φ :=
    ⟨fun n k _ => orders.size n k (label h claim P n), fun n k _ => orders.rank n k _⟩
  let blank : ℚ → Unit := fun _ => ()
  let replay (P) := Team.hit claim blank blank (record P) (record P)
  let hit (P) := replay P P
  have past : Orders.Prior hit := by
    intro P Q n same
    have eq : label h claim P n = label h claim Q n := by
      rw [label, label, same n le_rfl]
    funext k
    have size := (orders.size n k (label h claim Q n)).eval_causal
      (P := P) (Q := Q) (fun i hi => same i (hi.trans (orders.rank ..)))
    apply decide_eq_decide.mpr
    simp only [Orders.atPrice, record, eq, size]
  refine ⟨hit, ?_, fun P prices => ?_⟩
  · intro n x b
    obtain ⟨k, day⟩ := orders.policy_day claim hit n x
    rw [day]
    simp
  have ok : Team.Reachable claim blank blank (record P) (record P) P := decide P prices
  have recorded : Orders.Prior (replay P) := Team.prior claim blank blank (record P) (record P)
  have same : read blank (fun _ => none) ((record P).policy claim (replay P)) P =
      run h claim (orders.policy claim hit) P := by
    funext n
    simp only [read, run, Policy.toTrader, Orders.policy_eq _ _ _ recorded,
      Orders.policy_eq _ _ _ past]
    rfl
  rw [← same]
  exact (Team.either_of_reachable ok cap unit zero).elim id id

end Feed

end Rati.LogicalInduction.Universal.Effective.Spread
