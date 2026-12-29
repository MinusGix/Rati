/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.Exposure
import Rati.LogicalInduction.ExposureVariation

/-!
# A market with repeated two-sided exposure

Date `i` has one listing. The final payoff is `1/2`. Until the end of the
current block it can still be zero or one, always moving with *all* other
listings in that block. World `(k,b)` gives outcome `b` to block `k` and
`1/2` to every other block. Blocks eventually expire.

The exact price condition charges within-block price increments and the
premium at the close of each block. No daily volume factor appears. The
condition is the same for one share per day and unlimited daily leverage.
-/

namespace Rati.LogicalInduction.Exposure

/-- A partition into consecutive finite blocks. Empty blocks are permitted. -/
structure Blocks where
  id : ℕ → ℕ
  mono : Monotone id
  grows : ∀ k, ∃ n, k < id n

namespace Blocks

open Carry

variable (b : Blocks) {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def worlds : WorldStream (ℕ × Bool) where
  atDay n := {w | b.id n ≤ w.1}
  anti _ _ h _ hw := (b.mono h).trans hw

theorem no_limit : b.worlds.limit = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro w hw
  obtain ⟨n, hn⟩ := b.grows w.1
  exact hn.not_ge (b.worlds.limit_subset n hw)

def payoff (w : ℕ × Bool) (i : ℕ) : R :=
  if b.id i = w.1 then (if w.2 then 1 else 0) else 1/2

def carry (i : ℕ) : R := if b.id i = b.id (i+1) then 1 else 0

variable (R) in
def book : Menu ℕ R := Menu.oneShare (fun i => {i}) R

variable (R) in
def center : Market ℕ R := fun _ _ => 1/2

variable (R) in
noncomputable def lot : Trader ℕ R := fun i => Finsupp.single i 2

/-- Quotes in units of the current risk, so that `±1` corresponds to `1,0`. -/
def quote (p : ℕ → R) : Market ℕ R :=
  fun n i => if i = n then (1 + p n) / 2 else 1/2

theorem quote_unit {p : ℕ → R} (band : ∀ i, |p i| ≤ 1) :
    ∀ n i, 0 ≤ quote p n i ∧ quote p n i ≤ 1 := by
  intro n i
  have both := abs_le.mp (band n)
  unfold quote
  split <;> constructor <;> linarith

@[simp] theorem premium_quote (p : ℕ → R) :
    premium (lot R) (center R) (quote p) = p := by
  funext i
  simp [premium, lot, portfolioProfit_single, quote, center]
  ring

theorem trades : Trades (book R).full (lot R) where
  only i t ht := by
    have listed := ((book R).fits_full.upper i t ht).1
    refine ⟨t i / 2, ?_⟩
    ext x
    by_cases eq : x = i
    · subst x
      simp [lot]
    have off : x ∉ t.support := fun hx => eq (listed x hx)
    simp [lot, Finsupp.notMem_support_iff.mp off, eq]
  small := by
    refine ⟨1/2, by norm_num, fun i r hr => ?_⟩
    rw [lot, Finsupp.smul_single]
    constructor
    · intro x hx
      exact Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
    · rw [Finsupp.sum_single_index (by simp), smul_eq_mul, abs_mul]
      change |r| * |(2:R)| ≤ 1
      norm_num
      linarith

theorem chain : Chain b.worlds b.payoff (center R) (lot R) b.carry where
  within i w _ := by
    simp only [center, lot, portfolioProfit_single, payoff]
    split_ifs <;> norm_num
  high i := ⟨(b.id i, true), Nat.le_refl _, by
    norm_num [lot, portfolioProfit_single, payoff, center]⟩
  low i := ⟨(b.id i, false), Nat.le_refl _, by
    norm_num [lot, portfolioProfit_single, payoff, center]⟩
  carry i w hw := by
    simp only [center, lot, portfolioProfit_single, carry, payoff]
    rcases (b.mono (Nat.le_succ i)).eq_or_lt with eq | lt
    · simp [eq]
    · have old : b.id i ≠ w.1 := (lt.trans_le (show b.id (i+1) ≤ w.1 from hw)).ne
      simp [old, lt.ne]

theorem settles {K : Rules ℕ R} (k : Trades K (lot R)) :
    Settles b.worlds b.payoff K (center R) := by
  apply k.settles
  intro i ε pos
  obtain ⟨m, hm⟩ := b.grows (b.id i)
  refine ⟨m, fun w hw => ?_⟩
  have old : b.id i ≠ w.1 := (hm.trans_le (show b.id m ≤ w.1 from hw)).ne
  simp [lot, portfolioProfit_single, payoff, center, old, pos.le]

theorem price_iff [Archimedean R] {p : ℕ → R} {D : R} (band : ∀ n, |p n| ≤ D)
    {K : Rules ℕ R} (k : Trades K (lot R)) :
    IsLogicalInductorStream b.worlds b.payoff K.traders (quote p) ↔
      ∃ B, ∀ n, variation b.carry p n ≤ B := by
  have h := b.chain.bounded_iff k (b.settles k) (P := quote p)
    (D := D) (by rwa [premium_quote])
  rwa [premium_quote] at h

/-- The one-share and unlimited markets agree on all price paths, including
unbounded ones. Only today's claim is traded in either market. -/
theorem leverage_iff [Archimedean R] (P : Market ℕ R) :
    IsLogicalInductorStream b.worlds b.payoff (book R).full.traders P ↔
      IsLogicalInductorStream b.worlds b.payoff (unlimited (lot R)).traders P := by
  rw [b.chain.price_iff trades (b.settles trades),
    b.chain.price_iff (trades_unlimited _) (b.settles (trades_unlimited _))]

/-- Dates already traded in the current block. -/
def current (N : ℕ) : Finset ℕ := (Finset.range (N+1)).filter fun i => b.id i = b.id N

private theorem full_charge {W : WorldStream (ℕ × Bool)}
    {g : (ℕ × Bool) → ℕ → ℕ → R} :
    (book R).Limited W g ↔
      ∃ B, ∀ N, ∀ w ∈ W.atDay N, (∑ i ∈ Finset.range (N+1), |g w i i|) ≤ B := by
  constructor
  · rintro ⟨B, h⟩
    have sel : (book R).Selects some := fun _ _ eq => (Option.some.inj eq).symm
    refine ⟨B, fun N w hw => ?_⟩
    simpa [book, Menu.oneShare, Menu.charge, Menu.fee] using
      h some sel (by simp) N w hw
  · rintro ⟨B, h⟩
    refine ⟨B, fun p hp _ N w hw => le_trans ?_ (h N w hw)⟩
    apply Finset.sum_le_sum
    intro i _
    cases he : p i with
    | none => exact abs_nonneg _
    | some x =>
      have hx : x = i := hp i x he
      simp [book, Menu.oneShare, Menu.fee, hx]

/-- Even allowing the market to choose any quotes, uniformly bounding the
absolute errors of the individual trades requires bounded block lengths.
By `Chain.protects`, no such bound is needed for logical induction. -/
theorem limited_iff [Archimedean R] :
    (∃ P : Market ℕ R, (book R).Limited b.worlds (Menu.gap b.payoff P)) ↔
      ∃ D : ℕ, ∀ N, (b.current N).card ≤ D := by
  constructor
  · rintro ⟨P, hp⟩
    obtain ⟨B, h⟩ := full_charge.mp hp
    obtain ⟨D, hd⟩ := exists_nat_gt (B+B)
    refine ⟨D, fun N => Nat.cast_le (α := R) |>.mp (le_trans ?_ hd.le)⟩
    apply le_trans _ (add_le_add (h N (b.id N, true) (Nat.le_refl _))
      (h N (b.id N, false) (Nat.le_refl _)))
    rw [← Finset.sum_add_distrib, current, ← Finset.sum_boole (R := R)
      (s := Finset.range (N+1)) (p := fun i => b.id i = b.id N)]
    apply Finset.sum_le_sum
    intro i _
    split
    next eq =>
      simp only [Menu.gap, payoff, eq, ↓reduceIte, Bool.false_eq_true, zero_sub, abs_neg]
      linarith [le_abs_self (1 - P i i), le_abs_self (P i i)]
    next => positivity
  · rintro ⟨D, h⟩
    refine ⟨center R, full_charge.mpr ⟨D, fun N w hw => ?_⟩⟩
    apply le_trans _ (Nat.cast_le (α := R) |>.mpr (h N))
    rw [current, ← Finset.sum_boole (R := R) (s := Finset.range (N+1))
      (p := fun i => b.id i = b.id N)]
    apply Finset.sum_le_sum
    intro i hi
    have le := b.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    by_cases eq : b.id i = b.id N
    · simp only [Menu.gap, payoff, center, ite_eq_left eq]
      split_ifs <;> norm_num
    · have old := (le.lt_of_ne eq).trans_le (show b.id N ≤ w.1 from hw)
      simp [Menu.gap, payoff, center, old.ne, eq]

/-- Charging absolute order-by-order price changes on this menu is exactly
the absolute summability test on the premium. -/
theorem change_iff (p : ℕ → R) :
    (book R).Limited b.worlds (Menu.change (quote p) (center R)) ↔
      ∃ B, ∀ N, (∑ i ∈ Finset.range N, |p i|) ≤ B := by
  rw [full_charge]
  have eq (N : ℕ) (w : ℕ × Bool) :
      (∑ i ∈ Finset.range (N+1), |Menu.change (quote p) (center R) w i i|) =
      (∑ i ∈ Finset.range (N+1), |p i|) / 2 := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Menu.change, quote, center, ↓reduceIte]
    rw [← div_eq_mul_inv, show (1+p i)/2-1/2 = p i/2 by ring, abs_div]
    norm_num
  constructor
  · rintro ⟨B, h⟩
    refine ⟨2*B, fun N => ?_⟩
    have hi := h N (b.id N, true) (Nat.le_refl _)
    rw [eq, Finset.sum_range_succ] at hi
    linarith [abs_nonneg (p N)]
  · rintro ⟨B, h⟩
    exact ⟨B/2, fun N w _ => (eq N w).le.trans (by linarith [h (N+1)])⟩

end Rati.LogicalInduction.Exposure.Blocks
