/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveCalendarMarket
import Rati.LogicalInduction.EffectiveCornerReader

/-!
# Separate readers on a calendar of advance orders

On day `n` the market lists the common claim and the copies through
`h n`. A reader sees one of the two current prices and chooses one
of finitely many order lists. Its price expressions may inspect any
current quotes, including those of unlisted claims.

A common market protects both countable families whenever the number
of earlier dates reaching the unresolved tail is uniformly bounded.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Calendar

open Existence Finset Adaptive Reader
open Horizon (scale scale_pos scale_le shift gap)

variable {h : ℕ → ℕ} {K n : ℕ} {a b : ℚ} {P Q : Prices}

structure Menu (h : ℕ → ℕ) where
  choose : ℚ → Policy Claim
  finite : ∀ n hist, (Set.range fun x => (choose x).day n hist).Finite
  listed : ∀ x n hist j, h n < j → some j ∉ ((choose x).day n hist).tradedClaims

namespace Menu

variable (r : Menu h) (side : Bool)

/-- The argument `tape` supplies the private price history. -/
def orders (P : Prices) (tape : ℕ → ℚ) : ExprStrategy Claim ℚ where
  day i := (r.choose (tape i)).day i fun j => P j.val
  causal i := (r.choose _).causal i _

def observe (P : Prices) (i : ℕ) := P i (leg side i)

noncomputable def run (P : Prices) := (r.orders P (observe side P)).toTrader P

theorem listed_run (P : Prices) : Listed h (r.run side P) := by
  intro i j late
  exact Finsupp.notMem_support_iff.mp fun mem =>
    r.listed _ i _ j late
      (((r.orders P (observe side P)).day i).toPortfolio_support_subset P mem)

private theorem orders_eq {s t : ℕ → ℚ} (past : ∀ i < n, P i = Q i) (same : s n = t n) :
    (r.orders P s).day n = (r.orders Q t).day n := by
  have eq : (fun i : Fin n => P i.val) = fun i : Fin n => Q i.val :=
    funext fun i => past _ i.isLt
  simp only [orders, same, eq]

variable (m : ℕ → Menu h)

def frozen (P : Prices) (i : ℕ) := (m i).orders P (observe side P)

noncomputable def desk : Desk h where
  trade P := firm projection (frozen side m P) P
  causal := by
    intro P Q n same
    refine firm_causal projection ?_ same
    intro i _ d hd
    apply (m i).orders_eq (fun j lt => same j (lt.le.trans hd))
    exact congrFun (same d hd) _
  listed := fun P n j late => firm_support projection _ P n (some j) fun i =>
    (m i).listed _ _ _ _ late
  funded := fun P prices => firm_low projection _ P unit prices

/-- Supply one arbitrary reading on the current day and keep all earlier
inputs fixed. This gives a finite family of tables for the pricing step. -/
def table (P : Prices) (n : ℕ) (x : ℚ) (i : ℕ) :=
  (m i).orders P fun d => if d = n then x else observe side P d

theorem formula (P : Prices) (n : ℕ) (V : Claim → ℚ) :
    (desk side m).trade (spliceMarket P n V) n =
      tradingFirmDay projection (table side m P n (V (leg side n))) P n V := by
  let Q := spliceMarket P n V
  have past : ∀ i < n, Q i = P i := fun _ lt => spliceMarket_eq_of_lt P n V lt
  have eq : Replay (frozen side m Q) (table side m P n (V (leg side n))) n := by
    intro i _ d hd
    apply (m i).orders_eq (fun j lt => past j (lt.trans_le hd))
    rcases hd.eq_or_lt with rfl | lt
    · simp [observe, Q, spliceMarket_self]
    simp [observe, lt.ne, past d lt]
  change firm projection (frozen side m Q) Q n = _
  rw [firm_day projection _ Q P n (fun i lt => (past i lt).symm), eq.firm]
  simp [Q, spliceMarket_self]

private def active (h : ℕ → ℕ) (n : ℕ) : Finset Claim :=
  insert none ((range (h n + 1)).image some)

private theorem expand {T : Trader Claim ℚ} (listed : Listed h T) (K n : ℕ) :
    value (weight h K n) (T n) = ∑ j ∈ active h n, T n j * weight h K n j := by
  apply (T n).sum_of_support_subset _ (fun j q => q * weight h K n j) (fun _ _ => zero_mul _)
  rintro (_ | i) hi
  · exact mem_insert_self ..
  have le : i ≤ h n := le_of_not_gt fun lt => Finsupp.mem_support_iff.mp hi (listed n i lt)
  exact mem_insert_of_mem (mem_image.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le le), rfl⟩)

/-- Uniform control of the position in the other reader's price,
provided the row varies by at most the change of that parameter. -/
theorem vertical (K : ℕ) (P : Prices) (prices : UnitPrices P) (n : ℕ)
    (v : ℚ → ℚ → Claim → ℚ)
    (legal : ∀ a, Box a → ∀ b, Box b → ∀ j, 0 ≤ v a b j ∧ v a b j ≤ 1)
    (same : ∀ a b c, v a b (leg side n) = v a c (leg side n))
    (near : ∀ a b c j, |v a b j - v a c j| ≤ |b - c|) :
    Vertical (fun a b => exposure h K ((desk side m).trade (spliceMarket P n (v a b))) n) := by
  obtain ⟨L, nn, lip⟩ := menu_lipschitz projection unit (table side m P n) P prices n
    (fun i _ d _ => ((m i).finite d (fun j => P j.val)).subset (by
      rintro _ ⟨x, rfl⟩
      exact ⟨if d = n then x else observe side P d, rfl⟩))
  let D := desk side m
  let Q := fun a b => spliceMarket P n (v a b)
  have fixed (a b) : carry h K (D.trade (Q a b)) n = carry h K (D.trade P) n :=
    D.inherited (fun _ lt => spliceMarket_eq_of_lt _ _ _ lt) _
  refine ⟨(active h n).card * L, mul_nonneg (by positivity) nn, fun a ha b hb c hc => ?_⟩
  change |exposure h K (D.trade (Q a b)) n - exposure h K (D.trade (Q a c)) n| ≤ _
  rw [exposure_eq, exposure_eq, fixed, fixed, add_sub_add_left_eq_sub,
    expand (D.listed _), expand (D.listed _), ← sum_sub_distrib, mul_assoc]
  have eq : ∑ _j ∈ active h n, L * |b - c| = (active h n).card * (L * |b - c|) := by simp
  rw [← eq]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro j _
  rw [← sub_mul, abs_mul, abs_of_nonneg (weight_unit h K n j).1]
  refine (mul_le_of_le_one_right (abs_nonneg _) (weight_unit h K n j).2).trans ?_
  unfold D Q
  rw [formula, formula, same a b c]
  exact lip _ _ _ (legal a ha b hb) (legal a ha c hc) _ (abs_nonneg _) (near a b c) j

private theorem change (h : ℕ → ℕ) (K n : ℕ) (a b c : ℚ) (j : Claim) :
    let v := if side then (fun z => row h K n z a) else (fun z => row h K n a z)
    |v b j - v c j| ≤ |b - c| := by
  intro v
  let t := ((if side then scale (level h K n n) else 0) - weight h K n j) / 8
  have eq : v b j - v c j = t * (b - c) := by
    cases side <;> simp [v, quote, shift, gap, t] <;> ring
  have small : |t| ≤ 1 := by
    obtain ⟨lo, hi⟩ := weight_unit h K n j
    unfold t
    split <;> rw [abs_le] <;> constructor <;>
      linarith [scale_pos (level h K n n), scale_le (level h K n n)]
  rw [eq, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) small

theorem left (K : ℕ) : (desk false m).Left K := by
  intro P prices n
  exact vertical false m K P prices n (row h K n) (fun _ ha _ hb => row_unit h K n ha hb)
    (fun _ _ _ => by simp [leg, reference]) (change false h K n)

theorem right (K : ℕ) : (desk true m).Right K := by
  intro P prices n
  exact vertical true m K P prices n (fun b a => row h K n a b)
    (fun _ hb _ ha => row_unit h K n ha hb)
    (fun _ _ _ => by simp [leg, current]) (change true h K n)

/-- With an explicit overlap bound, no assumptions on the lower end
of the calendar are needed. -/
theorem market_of_bound (bound : Bounded h K) (l r : ℕ → Menu h) :
    ∃ P : Prices, UnitPrices P ∧
      IsLogicalInductorStream stream payout (Set.range fun k => (l k).run false P) P ∧
      IsLogicalInductorStream stream payout (Set.range fun k => (r k).run true P) P := by
  obtain ⟨P, prices, a, b⟩ := Desk.market bound (left l K) (right r K)
  exact ⟨P, prices, firm_safe projection (frozen false l P) P unit prices ⟨_, a⟩,
    firm_safe projection (frozen true r P) P unit prices ⟨_, b⟩⟩

def ofListed (today : ∀ n, n ≤ h n) (r : Corner.Menu) : Menu h where
  choose := r.choose
  finite := r.finite
  listed _ n _ _ late := r.listed _ n _ _ ((today n).trans_lt late)

theorem ofListed_run (today : ∀ n, n ≤ h n) (r : Corner.Menu) (P : Prices) :
    (ofListed today r).run side P = r.run side P := rfl

/-- A common market for two countable families. Both the finite menus
and their sizes may depend on the date and all earlier quotes. -/
theorem protects (today : ∀ n, n ≤ h n) (bounded : Overlap h)
    {L R : Set (Menu h)} (left : L.Countable) (right : R.Countable) :
    ∃ P : Prices, UnitPrices P ∧
      IsLogicalInductorStream stream payout ((fun s => s.run false P) '' L) P ∧
      IsLogicalInductorStream stream payout ((fun s => s.run true P) '' R) P := by
  obtain ⟨K, bound⟩ := bounded
  let idle := ofListed today Corner.Menu.idle
  let l := Set.enumerateCountable left idle
  let r := Set.enumerateCountable right idle
  obtain ⟨P, prices, a, b⟩ := market_of_bound (K := K) bound l r
  refine ⟨P, prices, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨k, rfl⟩ := Set.subset_range_enumerate left idle hs
    exact a _ ⟨k, rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨k, rfl⟩ := Set.subset_range_enumerate right idle hs
  exact b _ ⟨k, rfl⟩

/-- The enumeration form of `protects`. -/
theorem exists_market (today : ∀ n, n ≤ h n) (bounded : Overlap h)
    (left right : ℕ → Menu h) :
    ∃ P : Prices, UnitPrices P ∧
      IsLogicalInductorStream stream payout (Set.range fun k => (left k).run false P) P ∧
      IsLogicalInductorStream stream payout (Set.range fun k => (right k).run true P) P := by
  obtain ⟨P, prices, a, b⟩ := protects today bounded (Set.countable_range left)
    (Set.countable_range right)
  refine ⟨P, prices, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact a _ ⟨_, ⟨k, rfl⟩, rfl⟩
  rintro _ ⟨k, rfl⟩
  exact b _ ⟨_, ⟨k, rfl⟩, rfl⟩

end Menu

end Rati.LogicalInduction.Universal.Effective.Corner.Calendar
