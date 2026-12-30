/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactUniform

/-!
# Replacing price observations by expressions

A public price is itself a causal expression in a hidden market.
Substitution preserves causal ranks. When both markets use the same
claims this compiles arbitrary adaptive policies, with exact orders
at the transformed prices.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Uniform

open Adaptive
open Rati.LogicalInduction.Existence

variable {C V Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {e : (C → V) → ℕ → Policy Φ} {r : (C → V) → Rule Φ}
variable {n : ℕ}

structure Recode (Φ Ψ : Type*) where
  cell : ℕ → Φ → ExpressibleFeature Ψ ℚ
  legal : ∀ n j, (cell n j).rank ≤ n

namespace Recode

variable {Ψ : Type*} (g : Recode Φ Ψ)

def market (X : Market Ψ ℚ) (n : ℕ) (j : Φ) := (g.cell n j).eval X

def subst : ExpressibleFeature Φ ℚ → ExpressibleFeature Ψ ℚ
  | .const x => .const x
  | .price i j => g.cell i j
  | .add x y => .add (subst x) (subst y)
  | .mul x y => .mul (subst x) (subst y)
  | .max x y => .max (subst x) (subst y)
  | .safeInv x => .safeInv (subst x)

theorem rank (x : ExpressibleFeature Φ ℚ) : (g.subst x).rank ≤ x.rank := by
  induction x with
  | const => exact le_rfl
  | price => exact g.legal _ _
  | add _ _ l r | mul _ _ l r | max _ _ l r => exact max_le_max l r
  | safeInv _ h => exact h

theorem evaluate (X : Market Ψ ℚ) (x : ExpressibleFeature Φ ℚ) :
    (g.subst x).eval X = x.eval (g.market X) := by
  induction x <;> simp only [subst, ExpressibleFeature.eval, *]
  rfl

theorem past {X Y : Market Ψ ℚ} (eq : ∀ d < n, X d = Y d) (i : ℕ) (lt : i < n) :
    g.market X i = g.market Y i :=
  funext fun j => (g.cell i j).eval_causal fun d le => eq d ((le.trans (g.legal i j)).trans_lt lt)

variable (f : Recode Φ Φ)

def orders (day : DayStrategy Φ ℚ) : DayStrategy Φ ℚ :=
  ⟨day.orders.map fun z => (z.1, f.subst z.2)⟩

theorem orders_rank (day : DayStrategy Φ ℚ) : (f.orders day).rank ≤ day.rank := by
  obtain ⟨l⟩ := day
  unfold DayStrategy.rank orders
  induction l with
  | nil => exact le_rfl
  | cons _ _ ih => exact max_le_max (f.rank _) ih

theorem exact_orders (day : DayStrategy Φ ℚ) (P : Market Φ ℚ) :
    (f.orders day).toPortfolio P = day.toPortfolio (f.market P) := by
  obtain ⟨l⟩ := day
  unfold orders DayStrategy.toPortfolio
  induction l <;>
    simp_all only [List.map_nil, List.map_cons, List.foldr_nil, List.foldr_cons, evaluate]

def pad (h : Fin n → Φ → ℚ) : Market Φ ℚ :=
  fun t => if ht : t < n then h ⟨t, ht⟩ else 0

def policy (q : Policy Φ) : Policy Φ where
  day _ h := f.orders (q.day _ (fun i => f.market (pad h) i.val))
  causal _ _ := (f.orders_rank _).trans (q.causal ..)

theorem replay (q : Policy Φ) (P : Market Φ ℚ) :
    (f.policy q).toTrader P = q.toTrader (f.market P) := by
  funext n
  let H := pad (fun i : Fin n => P i.val)
  have same : ∀ d < n, f.market H d = f.market P d :=
    f.past (fun _ lt => dite_eq_left lt)
  change (f.orders ((q.freeze (f.market H)).day n)).toPortfolio P = _
  rw [exact_orders, q.freeze_agree same n le_rfl]
  rfl

theorem described (h : Described e) :
    Described fun u k => f.policy (e u k) := fun k n P =>
  (h k n (f.market (pad fun i : Fin n => P i.val))).map f.orders

end Recode

def affine (p b : Market Φ ℚ) : Recode Φ Φ where
  cell n j := .add (.const ((1 - b n j) * p n j)) (.mul (.const (b n j)) (.price n j))
  legal _ _ := max_le (Nat.zero_le _) (max_le (Nat.zero_le _) le_rfl)

end Uniform

end Rati.LogicalInduction.Compact
