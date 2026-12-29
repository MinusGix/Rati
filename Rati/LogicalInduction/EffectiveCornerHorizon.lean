/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveCornerHorizonMarket
import Rati.LogicalInduction.EffectiveCornerReader

/-!
# Separate price readers with fixed finite lookahead

Both groups trade the common claim and all copies through date `n + H`.
At each history, a reader chooses one of finitely many order lists using
one current price. These choices can change with every history. The
expressions in a selected list may inspect all current prices.

A single market protects both countable families for each fixed `H`.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Horizon

open Existence Finset Adaptive Reader

variable {H n : ℕ} {a b : ℚ} {P Q : Prices}

/-- For `H = 0` this is the listed-claim menu. Only the destinations of
the trades are restricted by the horizon. -/
structure Menu (H : ℕ) where
  choose : ℚ → Policy Claim
  finite : ∀ n h, (Set.range fun x => (choose x).day n h).Finite
  listed : ∀ x n h j, n + H < j → some j ∉ ((choose x).day n h).tradedClaims

namespace Menu

variable (r : Menu H) (side : Bool)

def orders (P : Prices) : ExprStrategy Claim ℚ where
  day n := (r.choose (P n (leg side n))).day n fun i => P i.val
  causal n := (r.choose _).causal n _

noncomputable def run (P : Prices) := (r.orders side P).toTrader P

theorem listed_run (P : Prices) : Listed H (r.run side P) := by
  intro i j lt
  exact Finsupp.notMem_support_iff.mp fun mem =>
    r.listed _ i _ j lt (((r.orders side P).day i).toPortfolio_support_subset P mem)

theorem orders_eq (past : ∀ i < n, P i = Q i)
    (same : P n (leg side n) = Q n (leg side n)) :
    ((r.orders side P).day n) = (r.orders side Q).day n := by
  have eq : (fun i : Fin n => P i.val) = fun i : Fin n => Q i.val :=
    funext fun i => past _ i.isLt
  simp only [orders, same, eq]

variable (m : ℕ → Menu H)

def frozen (P : Prices) (i : ℕ) := (m i).orders side P

noncomputable def desk : Desk H where
  trade P := firm projection (frozen side m P) P
  causal := by
    intro P Q n same
    refine firm_causal projection ?_ same
    intro i _ d hd
    exact (m i).orders_eq side (fun j lt => same j (lt.le.trans hd)) (congrFun (same d hd) _)
  listed := fun P n j lt => firm_support projection _ P n (some j) fun i =>
    (m i).listed _ _ _ _ lt
  funded := fun P prices => firm_low projection _ P unit prices

/-- Keep the first parameter on the observed leg. -/
def vary (side : Bool) (H n : ℕ) (a b : ℚ) : Claim → ℚ :=
  if side then row H n b a else row H n a b

theorem observed (H n : ℕ) (a b c : ℚ) :
    vary side H n a b (leg side n) = vary side H n a c (leg side n) := by
  cases side <;> simp [vary, leg, current, reference]

theorem vary_unit (H n : ℕ) (ha : Box a) (hb : Box b) (j : Claim) :
    0 ≤ vary side H n a b j ∧ vary side H n a b j ≤ 1 := by
  cases side
  · exact row_unit H n ha hb j
  exact row_unit H n hb ha j

theorem vary_change (H n : ℕ) (a b c : ℚ) (j : Claim) :
    |vary side H n a b j - vary side H n a c j| ≤ |b - c| := by
  let t := ((if side then scale H else 0) - weight H n j) / 8
  have eq : vary side H n a b j - vary side H n a c j = t * (b - c) := by
    cases side <;> simp [vary, quote, shift, gap, t] <;> ring
  have small : |t| ≤ 1 := by
    obtain ⟨lo, hi⟩ := weight_unit H n j
    unfold t
    split <;> rw [abs_le] <;> constructor <;> linarith [scale_pos H, scale_le H]
  rw [eq, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) small

def trial (side : Bool) (H : ℕ) (P : Prices) (n : ℕ) (a b : ℚ) :=
  spliceMarket P n (vary side H n a b)

theorem trial_replay (P : Prices) (n : ℕ) (a b : ℚ) :
    Replay (frozen side m (trial side H P n a b)) (frozen side m (trial side H P n a 0)) n := by
  intro k _ d le
  apply (m k).orders_eq side
  · intro j lt
    simp only [trial, spliceMarket_eq_of_lt _ _ _ (lt.trans_le le)]
  rcases le.eq_or_lt with rfl | lt
  · simp only [trial, spliceMarket_self, observed side H d a b 0]
  simp only [trial, spliceMarket_eq_of_lt _ _ _ lt]

theorem trial_finite (P : Prices) (n i d : ℕ) (hd : d ≤ n) :
    (Set.range fun a => (frozen side m (trial side H P n a 0) i).day d).Finite := by
  refine ((m i).finite d (fun j => P j.val)).subset ?_
  rintro _ ⟨a, rfl⟩
  have past : (fun j : Fin d => trial side H P n a 0 j.val) = fun j : Fin d => P j.val :=
    funext fun j => spliceMarket_eq_of_lt _ _ _ (j.isLt.trans_le hd)
  exact ⟨trial side H P n a 0 d (leg side d), by simp only [frozen, orders, past]⟩

private def active (H n : ℕ) : Finset Claim := insert none ((range (n + H + 1)).image some)

private theorem expand {T : Trader Claim ℚ} (listed : Listed H T) (n : ℕ) :
    value (weight H n) (T n) = ∑ j ∈ active H n, T n j * weight H n j := by
  apply (T n).sum_of_support_subset _ (fun j q => q * weight H n j) (fun _ _ => zero_mul _)
  rintro (_ | i) hi
  · exact mem_insert_self ..
  have le : i ≤ n + H := le_of_not_gt fun lt => Finsupp.mem_support_iff.mp hi (listed n i lt)
  exact mem_insert_of_mem (mem_image.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le le), rfl⟩)

/-- Coordinatewise control gives control of the whole order. Only the
finitely many listed copies contribute to today's change. -/
private theorem weighted_change {T U : Trader Claim ℚ} {δ : ℚ}
    (lt : Listed H T) (lu : Listed H U) (near : ∀ j, |T n j - U n j| ≤ δ) :
    |value (weight H n) (T n) - value (weight H n) (U n)| ≤ (active H n).card * δ := by
  rw [expand lt, expand lu, ← sum_sub_distrib]
  have eq : ∑ _j ∈ active H n, δ = (active H n).card * δ := by simp
  rw [← eq]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro j _
  rw [← sub_mul, abs_mul, abs_of_nonneg (weight_unit H n j).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (weight_unit H n j).2).trans (near j)

theorem across (P : Prices) (prices : UnitPrices P) (n : ℕ) :
    Vertical (fun a b =>
      exposure H ((desk side m).trade (trial side H P n a b)) n) := by
  let e := fun a => frozen side m (trial side H P n a 0)
  obtain ⟨L, nn, lip⟩ := menu_lipschitz projection unit e P prices n
    (fun i _ d hd => trial_finite side m P n i d hd)
  let D := desk side m
  let Q := trial side H P n
  have order (a b : ℚ) :
      D.trade (Q a b) n = tradingFirmDay projection (e a) P n (vary side H n a b) := by
    change firm projection (frozen side m (Q a b)) _ _ = _
    rw [firm_day projection _ (Q a b) P n
        (fun _ lt => (spliceMarket_eq_of_lt P n (vary side H n a b) lt).symm),
      (trial_replay side m P n a b).firm]
    simp only [Q, trial, spliceMarket_self]
    rfl
  have fixed (a b : ℚ) : carry H (D.trade (Q a b)) n = carry H (D.trade P) n := by
    unfold carry
    rw [D.positions (P := Q a b) (Q := P) (fun i lt => spliceMarket_eq_of_lt P n _ lt)]
  refine ⟨(active H n).card * L, mul_nonneg (by positivity) nn, fun a ha b hb c hc => ?_⟩
  change |exposure H (D.trade (Q a b)) n - exposure H (D.trade (Q a c)) n| ≤ _
  rw [exposure_eq, exposure_eq, fixed, fixed, add_sub_add_left_eq_sub, mul_assoc]
  apply weighted_change (D.listed _) (D.listed _)
  intro j
  rw [order, order]
  exact lip a _ _ (vary_unit side H n ha hb) (vary_unit side H n ha hc) _ (abs_nonneg _)
    (vary_change side H n a b c) j

/-- Both enumerations share a single market at any fixed finite horizon. -/
theorem exists_market (left right : ℕ → Menu H) :
    ∃ P : Prices, UnitPrices P ∧
      IsLogicalInductorStream stream payout (Set.range fun k => (left k).run false P) P ∧
      IsLogicalInductorStream stream payout (Set.range fun k => (right k).run true P) P := by
  have l : (desk false left).Left := across false left
  have r : (desk true right).Right := across true right
  obtain ⟨P, prices, a, b⟩ := Desk.market l r
  exact ⟨P, prices, firm_safe projection (frozen false left P) P unit prices ⟨_, a⟩,
    firm_safe projection (frozen true right P) P unit prices ⟨_, b⟩⟩

/-- A listed-claim reader is admissible at every horizon. -/
def ofListed (H : ℕ) (r : Corner.Menu) : Menu H where
  choose := r.choose
  finite := r.finite
  listed x n h j lt := r.listed x n h j ((Nat.le_add_right n H).trans_lt lt)

theorem ofListed_run (H : ℕ) (r : Corner.Menu) (P : Prices) :
    (ofListed H r).run side P = r.run side P := rfl

/-- Both sides may use arbitrary countable sets of separate readers. -/
theorem protects {L R : Set (Menu H)} (left : L.Countable) (right : R.Countable) :
    ∃ P : Prices, UnitPrices P ∧
      IsLogicalInductorStream stream payout ((fun s => s.run false P) '' L) P ∧
      IsLogicalInductorStream stream payout ((fun s => s.run true P) '' R) P := by
  let idle := ofListed H Corner.Menu.idle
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

end Rati.LogicalInduction.Universal.Effective.Corner.Horizon
