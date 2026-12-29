/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveMoving

/-!
# Trading through an affine change of discount units

Each simulated claim uses a named claim and a scale that can depend
on the day. Read a price from day `i` using that day's scale, even
inside a later order. Scale shares by the same factor as discounts
to preserve profits. Both the adaptive history and the current
expression language then see the simulated market exactly.
-/

namespace Rati.LogicalInduction.Universal.Effective.Moving

open Adaptive Reader

/-- An affine map of prices that fixes one. No injectivity condition
is needed on the chosen claim names. -/
structure QuoteMap (α β : Type*) where
  name : ℕ → α → β
  factor : ℕ → α → ℚ

namespace QuoteMap

variable {α β σ World : Type*} (e : QuoteMap α β)
  {W : WorldStream World} {eval : World → β → ℚ} {v : World → α → ℚ}
  {s t : ℕ → ℚ → σ} {a : ℕ → α} {b : ℕ → β} {P : Market β ℚ}

def quote (n : ℕ) (p : β → ℚ) (j : α) : ℚ :=
  1 - e.factor n j * (1 - p (e.name n j))

def market (P : Market β ℚ) : Market α ℚ := fun n => e.quote n (P n)

private def feature : ExpressibleFeature α ℚ → ExpressibleFeature β ℚ
  | .const x => .const x
  | .price i j => .add (.const (1 - e.factor i j))
      (.mul (.const (e.factor i j)) (.price i (e.name i j)))
  | .add f g => .add (feature f) (feature g)
  | .mul f g => .mul (feature f) (feature g)
  | .max f g => .max (feature f) (feature g)
  | .safeInv f => .safeInv (feature f)

private theorem feature_rank (f : ExpressibleFeature α ℚ) : (e.feature f).rank = f.rank := by
  induction f <;> simp [feature, ExpressibleFeature.rank, *]

private theorem feature_eval (P : Market β ℚ) (f : ExpressibleFeature α ℚ) :
    (e.feature f).eval P = f.eval (e.market P) := by
  induction f with
  | price i j =>
    simp only [feature, ExpressibleFeature.eval, market, quote]
    ring
  | _ => simp only [feature, ExpressibleFeature.eval, *]

def day (n : ℕ) (d : DayStrategy α ℚ) : DayStrategy β ℚ :=
  ⟨d.orders.map fun p => (e.name n p.1, .mul (.const (e.factor n p.1)) (e.feature p.2))⟩

private theorem day_rank (n : ℕ) (d : DayStrategy α ℚ) : (e.day n d).rank = d.rank := by
  obtain ⟨l⟩ := d
  unfold day DayStrategy.rank
  induction l <;> simp [ExpressibleFeature.rank, feature_rank, *]

theorem day_profit (P : Market β ℚ) (n : ℕ) (d : DayStrategy α ℚ) {w : World}
    (same : ∀ j, v w j = e.quote n (eval w) j) :
    portfolioProfit P eval ((e.day n d).toPortfolio P) w n =
      portfolioProfit (e.market P) v (d.toPortfolio (e.market P)) w n := by
  obtain ⟨l⟩ := d
  unfold day DayStrategy.toPortfolio
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.foldr_cons, portfolioProfit_add, portfolioProfit_single,
      ExpressibleFeature.eval, feature_eval, ih, same]
    unfold market quote
    ring

def policy (r : Policy α) : Policy β where
  day n h := e.day n (r.day n (fun i => e.quote i.val (h i)))
  causal n _ := (e.day_rank n _).trans_le (r.causal n _)

/-- Apply the same change of units to every signal response. -/
def compile (r : σ → Policy α) : σ → Policy β := fun x => e.policy (r x)

/-- The valuation identity need only hold on the date each order is placed.
Earlier worlds may assign unrelated values to later claims. -/
theorem profit (realize : ∀ i, ∀ w ∈ W.atDay i, ∀ j, v w j = e.quote i (eval w) j)
    (read : ∀ i, s i (1 - e.market P i (a i)) = t i (1 - P i (b i)))
    (r : σ → Policy α) (n : ℕ) {w : World} (hw : w ∈ W.atDay n) :
    worldProfit P eval (execute t b (e.compile r) P) w n =
      worldProfit (e.market P) v (execute s a r (e.market P)) w n := by
  apply Finset.sum_congr rfl
  intro i hi
  have live := W.anti (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hw
  rw [dayProfit, dayProfit, execute, execute, ← read i]
  exact e.day_profit P i ((r (s i (1 - e.market P i (a i)))).day i
    (fun j => e.market P j.val)) (realize i w live)

theorem exploits (realize : ∀ i, ∀ w ∈ W.atDay i, ∀ j, v w j = e.quote i (eval w) j)
    (read : ∀ i, s i (1 - e.market P i (a i)) = t i (1 - P i (b i)))
    (r : σ → Policy α)
    (bad : ExploitsStream W v (e.market P) (execute s a r (e.market P))) :
    ExploitsStream W eval P (execute t b (e.compile r) P) := by
  obtain ⟨⟨B, risk⟩, large⟩ := bad
  refine ⟨⟨B, fun n w hw => ?_⟩, fun M => ?_⟩
  · rw [e.profit realize read r n hw]
    exact risk n w hw
  obtain ⟨n, w, hw, hit⟩ := large M
  refine ⟨n, w, hw, ?_⟩
  rw [e.profit realize read r n hw]
  exact hit

/-- Register the compiled family before choosing a market, then publish
the simulated quotes to its original policies. -/
theorem protects (realize : ∀ i, ∀ w ∈ W.atDay i, ∀ j, v w j = e.quote i (eval w) j)
    (read : ∀ (P : Market β ℚ) i, s i (1 - e.market P i (a i)) = t i (1 - P i (b i)))
    (unit : ∀ P, UnitPrices P → UnitPrices (e.market P))
    (safe : Protects W eval t b) : Protects W v s a := by
  intro C count
  obtain ⟨P, prices, no⟩ := safe _ (count.image e.compile)
  refine ⟨e.market P, unit P prices, ?_⟩
  rintro _ ⟨r, mem, rfl⟩ bad
  exact no _ ⟨_, ⟨r, mem, rfl⟩, rfl⟩ (e.exploits realize (read P) r bad)

end QuoteMap

end Rati.LogicalInduction.Universal.Effective.Moving
