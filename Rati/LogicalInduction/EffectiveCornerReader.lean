/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveCornerFirm
import Rati.LogicalInduction.EffectiveCornerMenu
import Rati.LogicalInduction.EffectiveCornerMarket

/-!
# A finite choice of order lists on one current price

The number of choices is finite at each history, with no advance bound.
Selection among them can depend on the current price in any way. Once
selected, an order can still use continuous expressions involving all
prices. The budgeted firm inherits uniform control in the other price.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner

open OpenFrontier Existence Finset Adaptive Reader

variable {P Q : Prices} {n : ℕ}

/-- The trade restriction concerns the output claim, not prices used as inputs. -/
structure Menu where
  choose : ℚ → Policy Claim
  finite : ∀ n h, (Set.range fun x => (choose x).day n h).Finite
  listed : ∀ x n h j, n < j → some j ∉ ((choose x).day n h).tradedClaims

/-- `false` selects the reference, `true` the day's new copy. -/
def leg (side : Bool) (n : ℕ) : Claim := if side then some n else none

namespace Menu

variable (r : Menu) (side : Bool)

def orders (P : Prices) : ExprStrategy Claim ℚ where
  day n := (r.choose (P n (leg side n))).day n fun i => P i.val
  causal n := (r.choose _).causal n _

noncomputable def run (P : Prices) := (r.orders side P).toTrader P

theorem listed_run (P : Prices) : Listed (r.run side P) := by
  intro i j lt
  exact Finsupp.notMem_support_iff.mp fun mem =>
    r.listed _ i _ j lt (((r.orders side P).day i).toPortfolio_support_subset P mem)

variable (m : ℕ → Menu)

def frozen (P : Prices) (k : ℕ) := (m k).orders side P

private theorem through (agree : ∀ d ≤ n, P d = Q d)
    (same : P n (leg side n) = Q n (leg side n)) (k : ℕ) :
    (frozen side m P k).day n = (frozen side m Q k).day n := by
  have past : (fun i : Fin n => P i.val) = fun i : Fin n => Q i.val :=
    funext fun i => agree i.val i.isLt.le
  simp only [frozen, orders, same, past]

noncomputable def desk : Desk where
  trade P := firm projection (frozen side m P) P
  causal := by
    intro P Q n same
    refine firm_causal projection ?_ same
    intro k _ i le
    exact through side m (fun d hd => same d (hd.trans le)) (congrFun (same i le) _) k
  listed := fun P n j lt => firm_support projection _ P n (some j) fun i =>
    (m i).listed _ _ _ _ lt
  funded := fun P prices => firm_low projection _ P unit prices

/-- Change the candidate prices while leaving the current observed price fixed. -/
def vary (side : Bool) (n : ℕ) (a b : ℚ) : Claim → ℚ :=
  if side then row n b a else row n a b

theorem vary_unit {a b : ℚ} (ha : Box a) (hb : Box b) (j : Claim) :
    0 ≤ vary side n a b j ∧ vary side n a b j ≤ 1 := by
  cases side
  · exact row_unit n ha hb j
  exact row_unit n hb ha j

theorem vary_change (n : ℕ) (a b c : ℚ) (j : Claim) :
    |vary side n a b j - vary side n a c j| ≤ |b - c| := by
  by_cases eq : j = some n
  · cases side <;> simp [vary, eq, row, sub_sub_sub_cancel_left, abs_sub_comm]
  cases side <;> simp [vary, eq, row]

def trial (P : Prices) (n : ℕ) (a b : ℚ) :=
  spliceMarket P n (vary side n a b)

theorem trial_replay (P : Prices) (n : ℕ) (a b : ℚ) :
    Replay (frozen side m (trial side P n a b)) (frozen side m (trial side P n a 0)) n := by
  intro k _ i le
  have past : (fun j : Fin i => trial side P n a b j.val) =
      (fun j : Fin i => trial side P n a 0 j.val) := by
    funext j
    simp only [trial, spliceMarket_eq_of_lt _ _ _ (j.isLt.trans_le le)]
  have same : trial side P n a b i (leg side i) = trial side P n a 0 i (leg side i) := by
    rcases le.eq_or_lt with eq | lt
    · subst i
      cases side <;> simp [trial, spliceMarket_self, vary, row, leg]
    simp only [trial, spliceMarket_eq_of_lt _ _ _ lt]
  simp only [frozen, orders, same, past]

theorem trial_finite (P : Prices) (n : ℕ) (i : ℕ) (d : ℕ) (hd : d ≤ n) :
    (Set.range fun a => (frozen side m (trial side P n a 0) i).day d).Finite := by
  refine ((m i).finite d (fun j => P j.val)).subset ?_
  rintro _ ⟨a, rfl⟩
  have past : (fun j : Fin d => trial side P n a 0 j.val) = fun j : Fin d => P j.val :=
    funext fun j => spliceMarket_eq_of_lt _ _ _ (j.isLt.trans_le hd)
  exact ⟨trial side P n a 0 d (leg side d), by simp only [frozen, orders, past]⟩

theorem across (P : Prices) (prices : UnitPrices P) (n : ℕ) :
    Vertical (fun a b => (desk side m).trade (trial side P n a b) n (some n)) := by
  let e := fun a => frozen side m (trial side P n a 0)
  obtain ⟨L, nn, lip⟩ := menu_lipschitz projection unit e P prices n
    (fun i _ d hd => trial_finite side m P n i d hd)
  have formula (a b : ℚ) : (desk side m).trade (trial side P n a b) n =
      tradingFirmDay projection (e a) P n (vary side n a b) := by
    change firm projection (frozen side m (trial side P n a b)) _ _ = _
    rw [firm_day projection _ (trial side P n a b) P n
        (fun _ lt => (spliceMarket_eq_of_lt P n (vary side n a b) lt).symm),
      (trial_replay side m P n a b).firm]
    simp only [trial, spliceMarket_self]
    rfl
  refine ⟨L, nn, fun a ha b hb c hc => ?_⟩
  simp only [formula]
  exact lip a _ _ (vary_unit side ha hb) (vary_unit side ha hc) _ (abs_nonneg _)
    (vary_change side n a b c) _

/-- One market for both enumerations. Any finite number of answers at a
given history is allowed, even when it depends on every earlier price. -/
theorem exists_market (left right : ℕ → Menu) :
    ∃ P : Prices, UnitPrices P ∧
      IsLogicalInductorStream stream payout (Set.range fun k => (left k).run false P) P ∧
      IsLogicalInductorStream stream payout (Set.range fun k => (right k).run true P) P := by
  have l : (desk false left).Left := across false left
  have r : (desk true right).Right := across true right
  obtain ⟨P, prices, a, b⟩ := Desk.market l r
  exact ⟨P, prices, firm_safe projection (frozen false left P) P unit prices ⟨250, a⟩,
    firm_safe projection (frozen true right P) P unit prices ⟨250, b⟩⟩

def idle : Menu where
  choose _ := { day _ _ := ⟨[]⟩, causal _ _ := Nat.zero_le _ }
  finite n h := Set.finite_range_const
  listed _ _ _ _ _ := by simp [DayStrategy.tradedClaims]

/-- Equivalently, each group can be an arbitrary countable set of readers. -/
theorem protects {L R : Set Menu} (left : L.Countable) (right : R.Countable) :
    ∃ P : Prices, UnitPrices P ∧
      IsLogicalInductorStream stream payout ((fun s => s.run false P) '' L) P ∧
      IsLogicalInductorStream stream payout ((fun s => s.run true P) '' R) P := by
  let l := Set.enumerateCountable left idle
  let r := Set.enumerateCountable right idle
  obtain ⟨P, prices, a, b⟩ := exists_market l r
  refine ⟨P, prices, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨k, rfl⟩ := Set.subset_range_enumerate left idle hs
    exact a _ ⟨k, rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨k, rfl⟩ := Set.subset_range_enumerate right idle hs
  exact b _ ⟨k, rfl⟩

end Menu

end Rati.LogicalInduction.Universal.Effective.Corner
