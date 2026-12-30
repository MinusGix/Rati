/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactUniformRecode
import Rati.LogicalInduction.UniversalDictionaryRead

/-!
# Trading in a language of derived claims

Each named claim can stand for cash and a finite list of signed
positions in another language. Substitute the resulting affine price
in every expression and split each order among those positions.
The recipe may change with the date. It only has to be correct on
the worlds still possible when the order is placed.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Language

open Universal Adaptive

variable {Φ Ψ World C V : Type*}
  {W : WorldStream World} {eval : World → Φ → ℚ} {v : World → Ψ → ℚ}
  {D : ℕ → Φ → Set ℚ} {E : ℕ → Ψ → Set ℚ}
  {n : ℕ} {w : World} {P : Market Φ ℚ}
  {k : ℚ}

abbrev Legs (Φ : Type*) := List (Φ × ℚ)

def amount (p : Φ → ℚ) : Legs Φ → ℚ
  | [] => 0
  | (j, a) :: l => a * p j + amount p l

/-- A public language Ψ quoted in terms of a base language Φ. -/
structure Recipe (Φ Ψ : Type*) where
  cash : ℕ → Ψ → ℚ
  legs : ℕ → Ψ → Legs Φ

def quote (n : ℕ) : Legs Φ → ExpressibleFeature Φ ℚ
  | [] => .const 0
  | (j, a) :: l => .add (.mul (.const a) (.price n j)) (quote n l)

theorem quote_rank (n : ℕ) (l : Legs Φ) : (quote n l).rank ≤ n := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons p _ ih => exact max_le (max_le (Nat.zero_le _) le_rfl) ih

theorem quote_value (P : Market Φ ℚ) (n : ℕ) (l : Legs Φ) :
    (quote n l).eval P = amount (P n) l := by
  induction l with
  | nil => rfl
  | cons p _ ih => simp only [quote, amount, ExpressibleFeature.eval, ih]

def order (x : ExpressibleFeature Φ ℚ) (d : DayStrategy Φ ℚ) : Legs Φ → DayStrategy Φ ℚ
  | [] => d
  | (j, a) :: l => ⟨(j, .mul (.const a) x) :: (order x d l).orders⟩

theorem order_rank {x : ExpressibleFeature Φ ℚ} {d : DayStrategy Φ ℚ}
    (hx : x.rank ≤ n) (hd : d.rank ≤ n) (l : Legs Φ) :
    (order x d l).rank ≤ n := by
  induction l with
  | nil => exact hd
  | cons _ _ ih => exact max_le (max_le (Nat.zero_le _) hx) ih

theorem order_profit (x : ExpressibleFeature Φ ℚ) (d : DayStrategy Φ ℚ) (l : Legs Φ)
    (P : Market Φ ℚ) (eval : World → Φ → ℚ) (w : World) (n : ℕ) :
    portfolioProfit P eval ((order x d l).toPortfolio P) w n =
      x.eval P * (amount (eval w) l - amount (P n) l) +
        portfolioProfit P eval (d.toPortfolio P) w n := by
  induction l with
  | nil => simp [order, amount]
  | cons p l ih =>
    simp only [order, DayStrategy.toPortfolio, List.foldr_cons, portfolioProfit_add,
      portfolioProfit_single, ExpressibleFeature.eval, amount] at ih ⊢
    rw [ih]
    ring

namespace Recipe

variable (r : Recipe Φ Ψ)

def row (n : ℕ) (p : Φ → ℚ) (j : Ψ) := r.cash n j + amount p (r.legs n j)

def market (P : Market Φ ℚ) : Market Ψ ℚ := fun n => r.row n (P n)

def code : Uniform.Recode Ψ Φ where
  cell n j := .add (.const (r.cash n j)) (quote n (r.legs n j))
  legal n j := max_le (Nat.zero_le _) (quote_rank n (r.legs n j))

theorem exact_market (P : Market Φ ℚ) : r.code.market P = r.market P := by
  funext n j
  exact congrArg (r.cash n j + ·) (quote_value P n _)

def emit (n : ℕ) : List (Ψ × ExpressibleFeature Ψ ℚ) → DayStrategy Φ ℚ
  | [] => ⟨[]⟩
  | (j, x) :: l => order (r.code.subst x) (emit n l) (r.legs n j)

def day (n : ℕ) (d : DayStrategy Ψ ℚ) := r.emit n d.orders

theorem day_rank (n : ℕ) (d : DayStrategy Ψ ℚ) :
    (r.day n d).rank ≤ d.rank := by
  obtain ⟨l⟩ := d
  unfold day
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    exact order_rank ((r.code.rank _).trans (le_max_left ..)) (ih.trans (le_max_right ..)) _

def Realizes (W : WorldStream World) (eval : World → Φ → ℚ) (v : World → Ψ → ℚ) :=
  ∀ n, ∀ w ∈ W.atDay n, ∀ j, v w j = r.row n (eval w) j

theorem day_profit (P : Market Φ ℚ) (n : ℕ) (d : DayStrategy Ψ ℚ)
    (same : ∀ j, v w j = r.row n (eval w) j) :
    portfolioProfit P eval ((r.day n d).toPortfolio P) w n =
      portfolioProfit (r.market P) v (d.toPortfolio (r.market P)) w n := by
  obtain ⟨l⟩ := d
  unfold day
  induction l with
  | nil => simp [emit, DayStrategy.toPortfolio]
  | cons p l ih =>
    rw [emit, order_profit, ih, Uniform.Recode.evaluate, exact_market]
    simp only [DayStrategy.toPortfolio, List.foldr_cons, portfolioProfit_add,
      portfolioProfit_single, same, market, row]
    ring

end Recipe

end Language

end Rati.LogicalInduction.Compact
