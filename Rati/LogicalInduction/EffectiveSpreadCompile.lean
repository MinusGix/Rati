/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpread

/-!
# Projecting a policy through the published spread

On each date the selected quote is exactly one half. Translate every
other input, including past lookups, using the quote rule at its date.
Only the orders in original claims survive projection, each at one
eighth of its former size. The profit identity keeps the daily offset
explicit because the selected quote may change from one date to the next.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread

open Adaptive

variable {σ Φ World : Type*} {eval : World → Φ → ℚ}

namespace Project

variable (pin : ℕ → Bool) (claim : ℕ → Φ)

private def base (i : ℕ) : ExpressibleFeature Φ ℚ :=
  if pin i then .add (.const (1/2 + 1/8)) (.mul (.const (-1/8)) (.price i (claim i)))
  else .const (1/2)

private theorem base_rank (i : ℕ) : (base pin claim i).rank ≤ i := by
  unfold base
  split <;> simp [ExpressibleFeature.rank]

private theorem base_eval (P : Market Φ ℚ) (i : ℕ) :
    (base pin claim i).eval P = 1/2 + offset pin claim i (P i) := by
  cases h : pin i <;> simp [base, offset, h, ExpressibleFeature.eval]
  ring

private def feature : ExpressibleFeature (Option Φ) ℚ → ExpressibleFeature Φ ℚ
  | .const x => .const x
  | .price i none => base pin claim i
  | .price i (some j) => .add (base pin claim i)
      (.mul (.const (1/8)) (.add (.price i j) (.const (-1))))
  | .add f g => .add (feature f) (feature g)
  | .mul f g => .mul (feature f) (feature g)
  | .max f g => .max (feature f) (feature g)
  | .safeInv f => .safeInv (feature f)

private theorem feature_rank (f : ExpressibleFeature (Option Φ) ℚ) :
    (feature pin claim f).rank ≤ f.rank := by
  induction f with
  | const => exact le_rfl
  | price i j =>
    cases j <;> simp [feature, ExpressibleFeature.rank, base_rank]
  | add _ _ ih ig | mul _ _ ih ig | max _ _ ih ig => exact max_le_max ih ig
  | safeInv _ ih => exact ih

private theorem feature_eval (P : Market Φ ℚ) (f : ExpressibleFeature (Option Φ) ℚ) :
    (feature pin claim f).eval P = f.eval (publish pin claim P) := by
  induction f with
  | price i j =>
    cases j <;> simp only [feature, ExpressibleFeature.eval, base_eval, publish, quote]
    ring
  | _ => simp only [feature, ExpressibleFeature.eval, *]

private def order : Option Φ × ExpressibleFeature (Option Φ) ℚ →
    Option (Φ × ExpressibleFeature Φ ℚ)
  | (none, _) => none
  | (some j, f) => some (j, .mul (.const (1/8)) (feature pin claim f))

def day (d : DayStrategy (Option Φ) ℚ) : DayStrategy Φ ℚ :=
  ⟨d.orders.filterMap (order pin claim)⟩

theorem day_rank (d : DayStrategy (Option Φ) ℚ) : (day pin claim d).rank ≤ d.rank := by
  obtain ⟨l⟩ := d
  unfold day DayStrategy.rank
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    rcases p with ⟨_ | j, f⟩
    · exact ih.trans (le_max_right ..)
    exact max_le_max (max_le (Nat.zero_le _) (feature_rank pin claim f)) ih

theorem day_profit {v : World} (top : ∀ j, eval v j = 1)
    (P : Market Φ ℚ) (w : World) (n : ℕ) (d : DayStrategy (Option Φ) ℚ) :
    let Y := publish pin claim P
    let g := fun z => portfolioProfit Y (pay eval) (d.toPortfolio Y) z n
    portfolioProfit P eval ((day pin claim d).toPortfolio P) w n =
      1/2 * g none + 3/8 * g (some v) + 1/8 * g (some w) +
        offset pin claim n (P n) * (g (some v) - g none) := by
  dsimp only
  obtain ⟨l⟩ := d
  unfold day DayStrategy.toPortfolio
  induction l with
  | nil => simp
  | cons p l ih =>
    rcases p with ⟨_ | j, f⟩ <;>
      simp only [List.filterMap_cons, order, List.foldr_cons, portfolioProfit_add,
        portfolioProfit_single, ExpressibleFeature.eval, feature_eval, ih, pay, top,
        publish, quote] <;>
      ring

end Project

/-- The exact component of the signal is fixed before the market is chosen. -/
def compile (pin : ℕ → Bool) (claim : ℕ → Φ) (r : Rule σ Φ) : σ → Policy Φ :=
  fun b => {
    day n h := Project.day pin claim
      ((r (1/2, b)).day n (fun i => quote pin claim i.val (h i)))
    causal n _ := (Project.day_rank pin claim _).trans ((r (1/2, b)).causal n _) }

/-- Daily profit of the compiled policy in terms of the original rule
at the failure world, a common top world, and the world being evaluated. -/
theorem compile_day {v : World} (top : ∀ j, eval v j = 1)
    (s : ℕ → ℚ → σ) (pin : ℕ → Bool) (claim : ℕ → Φ) (r : Rule σ Φ)
    (P : Market Φ ℚ) (w : World) (n : ℕ) :
    let Y := publish pin claim P
    let T := execute s pin claim r Y
    let g := fun z => dayProfit Y (pay eval) T z n
    dayProfit P eval (Moving.execute (Moving.scale s (fun _ => 1/8)) claim
      (compile pin claim r) P) w n =
      1/2 * g none + 3/8 * g (some v) + 1/8 * g (some w) +
        offset pin claim n (P n) * (g (some v) - g none) := by
  simp only [dayProfit, execute, Moving.execute, publish, quote_answer, compile, Policy.toTrader]
  exact Project.day_profit pin claim top P w n _

end Rati.LogicalInduction.Universal.Effective.Spread
