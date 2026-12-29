/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveReaderCompile
import Rati.LogicalInduction.UniversalRefreshLearn

/-!
# Choosing today's orders from a dense set of quotes

Each rule may inspect the entire published history and today's proposed
row. After any history the first `n + 1` rules must admit a joint choice
of order lists realizable arbitrarily close to every unit row. Quantities
in those orders can still depend on the final prices.

The market first solves the ordinary adaptive problem for those lists,
then publishes nearby rows realizing them. Replaying the published history
exactly leaves only today's price perturbation to pay for. The construction
uses choice and requires no enumeration of the claims or worlds.
-/

namespace Rati.LogicalInduction.Universal.Effective.DensePolicy

open Adaptive Reader

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}

/-- The selected policy supplies only today's orders. A new choice is made tomorrow. -/
abbrev Rule (Φ : Type*) := (n : ℕ) → (Fin n → Φ → ℚ) → (Φ → ℚ) → Policy Φ

noncomputable def execute (r : Rule Φ) (P : Market Φ ℚ) : Trader Φ ℚ :=
  fun n => (r n (fun i => P i.val) (P n)).toTrader P n

/-- Density with a single error tolerance for every claim, even on an infinite language. -/
def Everywhere (A : (Φ → ℚ) → Prop) : Prop :=
  ∀ x : Φ → ℚ, (∀ j, 0 ≤ x j ∧ x j ≤ 1) → ∀ ε : ℚ, 0 < ε →
    ∃ y : Φ → ℚ, (∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧ (∀ j, |y j - x j| ≤ ε) ∧ A y

/-- At each history a fixed tuple of orders can be induced on a dense set of rows.
Only the orders for the first `n + 1` rules have to agree. -/
def Dense (r : ℕ → Rule Φ) : Prop :=
  ∀ n (h : Fin n → Φ → ℚ), ∃ book : ℕ → DayStrategy Φ ℚ, (∀ i, (book i).rank ≤ n) ∧
    Everywhere (fun y => ∀ i ≤ n, (r i n h y).day n h = book i)

/-- A reference row can specify the tuple of orders. Only approximating rows
are required to have unit prices. -/
theorem Dense.of_row {r : ℕ → Rule Φ}
    (hit : ∀ n (h : Fin n → Φ → ℚ), ∃ p : Φ → ℚ, Everywhere (fun y =>
      ∀ i ≤ n, (r i n h y).day n h = (r i n h p).day n h)) : Dense r := by
  intro n h
  obtain ⟨p, realizes⟩ := hit n h
  exact ⟨fun i => (r i n h p).day n h, fun i => (r i n h p).causal n h, realizes⟩

private noncomputable def compiled (v : View Φ) (a : Policy Φ) : Policy Φ where
  day n h := Compile.orders 0 1 (v.decode n h) n (a.day n fun i => v.decode n h i.val)
  causal n _ := (Compile.orders_rank ..).trans (a.causal n _)

private theorem compiled_eq (v : View Φ) (a : Policy Φ) (P : Market Φ ℚ) (n : ℕ) :
    (compiled v a).toTrader P n =
      (a.day n (v.tape P n)).toPortfolio (Compile.combine (v.output P) P n) := by
  have past : (fun i : Fin n => v.past P n i.val) = v.tape P n :=
    funext fun i => v.past_eq P i.isLt
  have id : blend 0 1 P = P := by funext i j; simp [blend]
  change (Compile.orders 0 1 (v.past P n) n (a.day n fun i => v.past P n i.val)).toPortfolio P = _
  rw [past, Compile.orders_eval 0 1 P (fun _ lt => v.past_eq P lt), id]

/-- One may also require a history-dependent constraint on every published row,
provided the very same dense choices realize it. -/
theorem exists_market_on (r : ℕ → Rule Φ)
    (R : (n : ℕ) → (Fin n → Φ → ℚ) → (Φ → ℚ) → Prop)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (dense : ∀ n (h : Fin n → Φ → ℚ), ∃ book : ℕ → DayStrategy Φ ℚ, (∀ i, (book i).rank ≤ n) ∧
      Everywhere (fun y => R n h y ∧ ∀ i ≤ n, (r i n h y).day n h = book i)) :
    ∃ P : Market Φ ℚ, UnitPrices P ∧ (∀ n, R n (fun i => P i.val) (P n)) ∧
      IsLogicalInductorStream W eval (Set.range (fun i => execute (r i) P)) P := by
  classical
  choose book rank hit using dense
  let a (i : ℕ) : Policy Φ := ⟨fun n h => book n h i, fun n h => rank n h i⟩
  have choice (n : ℕ) (h : Fin n → Φ → ℚ) (x : Φ → ℚ) :
      ∃ y : Φ → ℚ, (∀ j, 0 ≤ x j ∧ x j ≤ 1) →
        (∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧ (∀ j, |y j - x j| ≤ radius n (book n h)) ∧
        R n h y ∧ ∀ i ≤ n, (r i n h y).day n h = book n h i := by
    by_cases good : ∀ j, 0 ≤ x j ∧ x j ≤ 1
    · obtain ⟨y, spec⟩ := hit n h x good _ (radius_pos n (book n h))
      exact ⟨y, fun _ => spec⟩
    exact ⟨x, fun ok => (good ok).elim⟩
  choose publish spec using choice
  let v : View Φ := ⟨publish⟩
  obtain ⟨P, prices, safe⟩ := AdaptiveGraded.exists_market (fun i => compiled v (a i)) unit
  have row (n : ℕ) :
      (∀ j, 0 ≤ v.output P n j ∧ v.output P n j ≤ 1) ∧
      (∀ j, |v.output P n j - P n j| ≤ radius n (book n (v.tape P n))) ∧
      R n (v.tape P n) (v.output P n) ∧
      ∀ i ≤ n, (r i n (v.tape P n) (v.output P n)).day n (v.tape P n) = book n (v.tape P n) i := by
    rw [v.output_eq P n]
    exact spec n (v.tape P n) (P n) (prices n)
  have published : UnitPrices (v.output P) := fun n => (row n).1
  refine ⟨v.output P, published, fun n => (row n).2.2.1, ?_⟩
  rintro _ ⟨i, rfl⟩ exploit
  have error (n : ℕ) (le : i ≤ n) (w : World) (hw : w ∈ W.atDay n) :
      |dayProfit (v.output P) eval (execute (r i) (v.output P)) w n -
        dayProfit P eval ((compiled v (a i)).toTrader P) w n| ≤ (1/2 : ℚ)^n := by
    rw [dayProfit, dayProfit, compiled_eq]
    change |portfolioProfit _ eval
      (((r i n (v.tape P n) (v.output P n)).day n (v.tape P n)).toPortfolio (v.output P)) w n -
        _| ≤ _
    rw [(row n).2.2.2 i le]
    exact Compile.portfolio_error _ le (rank n (v.tape P n) i) published prices (row n).2.1
      (unit w (W.anti (Nat.zero_le n) hw))
  have bounded (j) : ∃ b : ℚ, ∀ w ∈ W.atDay 0, |eval w j| ≤ b :=
    ⟨1, fun w hw => (abs_of_nonneg (unit w hw j).1).trans_le (unit w hw j).2⟩
  obtain ⟨M, _, gap⟩ := close_of_tail bounded (Refresh.dyadic_cost ℚ) ⟨i, error⟩
  exact safe _ ⟨i, rfl⟩ (exploits_of_gap (M := M) exploit
    (fun n w hw => (le_abs_self _).trans (gap n w hw)))

/-- A single unit market protects against the whole enumeration. -/
theorem exists_market (r : ℕ → Rule Φ)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1) (dense : Dense r) :
    ∃ P : Market Φ ℚ, UnitPrices P ∧
      IsLogicalInductorStream W eval (Set.range (fun i => execute (r i) P)) P := by
  obtain ⟨P, prices, _, safe⟩ := exists_market_on r (fun _ _ _ => True) unit (by
    intro n h
    obtain ⟨book, rank, hit⟩ := dense n h
    refine ⟨book, rank, fun x valid ε pos => ?_⟩
    obtain ⟨y, good, near, eq⟩ := hit x valid ε pos
    exact ⟨y, good, near, trivial, eq⟩)
  exact ⟨P, prices, safe⟩

/-- Ordinary adaptive policies allow any dense constraint on the next row.
The constraint holds from day zero, including on dates before a policy is registered. -/
theorem exists_with (R : (n : ℕ) → (Fin n → Φ → ℚ) → (Φ → ℚ) → Prop)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (dense : ∀ n h, Everywhere (R n h)) {C : Set (Policy Φ)} (count : C.Countable) :
    ∃ P : Market Φ ℚ, UnitPrices P ∧ (∀ n, R n (fun i => P i.val) (P n)) ∧
      IsLogicalInductorStream W eval ((fun a : Policy Φ => a.toTrader P) '' C) P := by
  let a := Set.enumerateCountable count (fixedPolicy 0)
  have cover : C ⊆ Set.range a := Set.subset_range_enumerate count _
  let r : ℕ → Rule Φ := fun i _ _ _ => a i
  obtain ⟨P, prices, ok, safe⟩ := exists_market_on r R unit (by
    intro n h
    refine ⟨fun i => (a i).day n h, fun i => (a i).causal n h, fun x valid ε pos => ?_⟩
    obtain ⟨y, good, near, ok⟩ := dense n h x valid ε pos
    exact ⟨y, good, near, ok, fun _ _ => rfl⟩)
  refine ⟨P, prices, ok, ?_⟩
  rintro _ ⟨p, mem, rfl⟩
  obtain ⟨i, rfl⟩ := cover mem
  exact safe _ ⟨i, rfl⟩

end Rati.LogicalInduction.Universal.Effective.DensePolicy
