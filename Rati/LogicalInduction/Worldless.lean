/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalMarks
import Rati.LogicalInduction.UniversalPacking

/-!
# Logical induction from bounds on finite portfolios

Each date supplies lower bounds on finite portfolios. Negating holdings
tests upper bounds. Cumulative profit at any horizon is the payoff of one
such portfolio less the cost of all past trades. Thus every exploit can
be tested with these bounds alone, even if its schedule has no effective
description or the evidence eventually has no models.

The transfer theorem for one trader needs agreement only on the two
directions of its cumulative position at each date.
-/

namespace Rati.LogicalInduction.Worldless

open Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- All lower bounds valid on a set of worlds. -/
def bounds (s : Set World) (eval : World → Φ → R) : QuoteCone Φ R :=
  {z | ∀ w ∈ s, z.2 ≤ value (eval w) z.1}

omit [IsStrictOrderedRing R] in
@[simp] theorem mem_bounds {s : Set World} {eval : World → Φ → R}
    {q : Portfolio Φ R} {b : R} :
    (q, b) ∈ bounds s eval ↔ ∀ w ∈ s, b ≤ value (eval w) q := Iff.rfl

/-- A shrinking stream gives an increasing sequence of valid lower bounds. -/
def cuts (W : WorldStream World) (eval : World → Φ → R) : ℕ → QuoteCone Φ R :=
  fun n => bounds (W.atDay n) eval

omit [IsStrictOrderedRing R] in
theorem monotone_cuts (W : WorldStream World) (eval : World → Φ → R) :
    Monotone (cuts W eval) :=
  fun _ _ h _ mem w hw => mem w (W.anti h hw)

variable (C : ℕ → QuoteCone Φ R) (P : Market Φ R) (T : Trader Φ R)

/-- Total cost of the trades, including sales at negative cost. -/
def outlay (n : ℕ) : R := ∑ i ∈ Finset.range (n+1), value (P i) (T i)

/-- Profit through date `n` is at least `b`. -/
def Lower (n : ℕ) (b : R) : Prop := (holdings T n, b + outlay P T n) ∈ C n

/-- Profit through date `n` is at most `b`. -/
def Upper (n : ℕ) (b : R) : Prop := (-holdings T n, -(b + outlay P T n)) ∈ C n

/-- A common lower bound exists and every proposed upper bound fails. -/
def Exploits : Prop :=
  (∃ B, ∀ n, Lower C P T n (-B)) ∧ ∀ B, ∃ n, ¬ Upper C P T n B

/-- No admissible schedule exploits this market under the supplied cuts. -/
def Safe (traders : Set (Trader Φ R)) : Prop := ∀ T ∈ traders, ¬ Exploits C P T

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem exploits_iff_of_agree {D : ℕ → QuoteCone Φ R}
    (long : ∀ n b, (holdings T n, b) ∈ C n ↔ (holdings T n, b) ∈ D n)
    (short : ∀ n b, (-holdings T n, b) ∈ C n ↔ (-holdings T n, b) ∈ D n) :
    Exploits C P T ↔ Exploits D P T := by
  simp only [Exploits, Lower, Upper, long, short]

variable (W : WorldStream World) (eval : World → Φ → R)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem profit (n : ℕ) (w : World) :
    worldProfit P eval T w n = value (eval w) (holdings T n) - outlay P T n := by
  simp only [worldProfit,dayProfit,profit_value,holdings,value_finset_sum,outlay,
    Finset.sum_sub_distrib]

theorem lower_iff (n : ℕ) (b : R) :
    Lower (cuts W eval) P T n b ↔ ∀ w ∈ W.atDay n, b ≤ worldProfit P eval T w n := by
  simp only [Lower,cuts,mem_bounds,profit,le_sub_iff_add_le]

theorem upper_iff (n : ℕ) (b : R) :
    Upper (cuts W eval) P T n b ↔ ∀ w ∈ W.atDay n, worldProfit P eval T w n ≤ b := by
  simp only [Upper,cuts,mem_bounds,profit,sub_le_iff_le_add,value_neg,neg_le_neg_iff]

/-- Neither world compactness nor any restriction on the trader is needed. -/
theorem exploits_iff :
    Exploits (cuts W eval) P T ↔ ExploitsStream W eval P T := by
  simp only [Exploits,lower_iff,upper_iff,ExploitsStream,BoundedBelowStream,UnboundedAboveStream]
  push Not
  rfl

theorem safe_iff (traders : Set (Trader Φ R)) :
    Safe (cuts W eval) P traders ↔ IsLogicalInductorStream W eval traders P := by
  simp only [Safe,IsLogicalInductorStream,exploits_iff]

variable {Other : Type*} (U : WorldStream Other) (test : Other → Φ → R)

/-- Equality of all portfolio cuts is precisely equality of the lower
profit bounds at all horizons. Zero prices and a single trade suffice
to recover each original cut. -/
theorem cuts_eq_iff :
    cuts W eval = cuts U test ↔
    ∀ (P : Market Φ R) (T : Trader Φ R) n b,
      (∀ w ∈ W.atDay n, b ≤ worldProfit P eval T w n) ↔
      (∀ u ∈ U.atDay n, b ≤ worldProfit P test T u n) := by
  constructor
  · intro h P T n b
    rw [← lower_iff,← lower_iff,h]
  intro h
  funext n
  ext ⟨q, b⟩
  let buy : Trader Φ R := fun i => if i = 0 then q else 0
  have amount : holdings buy n = q := by simp [holdings,buy]
  have free : outlay (fun _ _ => 0) buy n = 0 := by simp [outlay,value]
  have cmp := h (fun _ _ => 0) buy n b
  rwa [← lower_iff,← lower_iff,Lower,Lower,amount,free,add_zero] at cmp

theorem transfer (same : cuts W eval = cuts U test) :
    ExploitsStream W eval P T ↔ ExploitsStream U test P T := by
  rw [← exploits_iff,← exploits_iff,same]

theorem transfer_class (same : cuts W eval = cuts U test)
    (traders : Set (Trader Φ R)) :
    IsLogicalInductorStream W eval traders P ↔ IsLogicalInductorStream U test traders P := by
  rw [← safe_iff,← safe_iff,same]

end Rati.LogicalInduction.Worldless
