/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactUniformBlend
import Rati.LogicalInduction.EffectiveMovingExistence
import Rati.LogicalInduction.CompactMarket

/-!
# Public prices for settled claims

Arbitrarily close quotes suffice on settled claims. Those prices
may appear inside the expressions for trades on unsettled claims.
Publish the substituted prices to the policy at every occurrence,
then suppress only the trades on the known claims. The profit lost
is controlled by the size bound on the original list of orders.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Uniform

open Adaptive
open Rati.LogicalInduction.Existence

variable {C V Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {e : (C → V) → ℕ → Policy Φ} {r : (C → V) → Rule Φ}
variable {D : ℕ → Φ → Set ℚ} {A : Set ℚ} {x y ε : ℚ}
open AdaptiveGraded GradedClaims
open Universal Universal.Effective

variable {P Q : Market Φ ℚ} {i k n m : ℕ}

/-- A solver produces one entire public row from finitely many
observations of the parameter. The finite set may depend on the input. -/
def Supplies (C V : Type*) (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Φ → Set ℚ) :=
  ∀ e : (C → V) → ℕ → Policy Φ, Described e →
    ∃ P : (C → V) → Market Φ ℚ, (∀ n, Reads fun u => P u n) ∧
      (∀ u n j, 0 ≤ P u n j ∧ P u n j ≤ 1) ∧ (∀ u n j, P u n j ∈ D n j) ∧
      ∀ u, Protects W eval (fun k => (e u k).toTrader) (P u)

/-- Reprice selected claims by an outside quote. Its precision is
chosen from the first n+1 policies before today's prices appear. -/
structure Screen (Φ : Type*) where
  replace : ℕ → Φ → Bool
  price : ℕ → Φ → ℕ → ℚ

namespace Screen

variable (s : Screen Φ)

def board (n : ℕ) (p : Φ → ℚ) (x : ℕ × Φ) : ℚ :=
  if s.replace n x.2 then s.price n x.2 x.1 else p x.2

def view (P : Market Φ ℚ) : Market (ℕ × Φ) ℚ := fun n => s.board n (P n)

def replacePrices (Q : Market Φ ℚ) (n k : ℕ) :
    ExpressibleFeature Φ ℚ → ExpressibleFeature Φ ℚ
  | .const x => .const x
  | .price d j =>
      if d < n then .const (Q d j)
      else if s.replace n j then .const (s.price n j k) else .price d j
  | .add f g => .add (replacePrices Q n k f) (replacePrices Q n k g)
  | .mul f g => .mul (replacePrices Q n k f) (replacePrices Q n k g)
  | .max f g => .max (replacePrices Q n k f) (replacePrices Q n k g)
  | .safeInv f => .safeInv (replacePrices Q n k f)

theorem rank (Q : Market Φ ℚ) (n k : ℕ) (x : ExpressibleFeature Φ ℚ) :
    (s.replacePrices Q n k x).rank ≤ x.rank := by
  induction x with
  | const => exact le_rfl
  | price =>
    rw [replacePrices]
    split
    · exact Nat.zero_le _
    split <;> simp [ExpressibleFeature.rank]
  | add _ _ h g | mul _ _ h g | max _ _ h g => exact max_le_max h g
  | safeInv _ h => exact h

variable {s} {H : Market Φ ℚ}

theorem eval_eq (past : ∀ d < n, H d = Q d)
    (today : ∀ j, Q n j = s.board n (P n) (k, j))
    (x : ExpressibleFeature Φ ℚ) (valid : x.rank ≤ n) :
    (s.replacePrices H n k x).eval P = x.eval Q := by
  induction x with
  | const => rfl
  | price d j =>
    rw [replacePrices]
    rcases Nat.eq_or_lt_of_le (show d ≤ n from valid) with rfl | lt
    · rw [ite_eq_right (Nat.lt_irrefl _)]
      simp only [ExpressibleFeature.eval, today, board]
      split <;> rfl
    rw [ite_eq_left lt, past _ lt]
    rfl
  | add _ _ a b | mul _ _ a b | max _ _ a b =>
    obtain ⟨l, r⟩ := max_le_iff.mp valid
    simp only [replacePrices, ExpressibleFeature.eval, a l, b r]
  | safeInv _ h => simp only [replacePrices, ExpressibleFeature.eval, h valid]

variable (s)

def orders (H : Market Φ ℚ) (n k : ℕ) (d : DayStrategy Φ ℚ) : DayStrategy Φ ℚ :=
  ⟨d.orders.map fun o => (o.1,
    if s.replace n o.1 then .const 0 else s.replacePrices H n k o.2)⟩

theorem orders_rank (H : Market Φ ℚ) (n k : ℕ) (d : DayStrategy Φ ℚ) :
    (s.orders H n k d).rank ≤ d.rank := by
  obtain ⟨l⟩ := d
  unfold orders DayStrategy.rank
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    apply max_le_max _ ih
    split
    · exact Nat.zero_le _
    exact s.rank ..

variable {s}

theorem error (past : ∀ d < n, H d = Q d)
    (today : ∀ j, Q n j = s.board n (P n) (k, j))
    (prices : ∀ d j, 0 ≤ Q d j ∧ Q d j ≤ 1) (nn : 0 ≤ ε)
    {w : World} (near : ∀ j, s.replace n j → |eval w j - s.price n j k| ≤ ε)
    (d : DayStrategy Φ ℚ) (valid : d.rank ≤ n) :
    |portfolioProfit Q eval (d.toPortfolio Q) w n -
      portfolioProfit P eval ((s.orders H n k d).toPortfolio P) w n| ≤ d.l1Bound * ε := by
  obtain ⟨l⟩ := d
  induction l with
  | nil => simp [DayStrategy.toPortfolio, DayStrategy.l1Bound, orders]
  | cons a l ih =>
    obtain ⟨left, right⟩ := max_le_iff.mp valid
    simp only [DayStrategy.toPortfolio, DayStrategy.l1Bound, orders, List.map_cons,
      List.foldr_cons, portfolioProfit_add, portfolioProfit_single] at ih ⊢
    rw [add_sub_add_comm, add_mul]
    refine (abs_add_le ..).trans (add_le_add ?_ (ih right))
    by_cases off : s.replace n a.1
    · simp only [ite_eq_left off, ExpressibleFeature.eval, zero_mul, sub_zero, today a.1,
        board, abs_mul]
      exact mul_le_mul (a.2.abs_eval_le_bound prices) (near a.1 off)
        (abs_nonneg _) a.2.bound_nonneg
    have eq : Q n a.1 = P n a.1 := by rw [today]; simp [board, off]
    rw [ite_eq_right off, eval_eq past today _ left, eq, sub_self, abs_zero]
    exact mul_nonneg a.2.bound_nonneg nn

end Screen

end Uniform

end Rati.LogicalInduction.Compact
