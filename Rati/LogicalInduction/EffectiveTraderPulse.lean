/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderReach
import Rati.LogicalInduction.EffectiveBarrier
import Rati.LogicalInduction.UniversalDepth

/-!
# Fixed evidence with a moving price beyond every computable schedule

Each world pays a single signed unit. A half-unit quote moves through
fresh names. Selling one share at each of those names earns half a unit
per day except for a possible single unit liability. Computable schedules
eventually miss every active quote, even counting their entire history.
-/

namespace Rati.LogicalInduction.Universal.Effective

open Finset
open scoped Groups.Program

namespace Pulse

abbrev World := ℕ × Bool

def worlds : WorldStream World := .const Set.univ

/-- A world names its one nonzero claim and its sign. -/
def payoff (w : World) (j : ℕ) : ℚ :=
  if j = w.1 then if w.2 then 1 else -1 else 0

open Primrec in
theorem payoff_prim : Primrec₂ payoff :=
  Primrec.ite (Primrec.eq.comp snd (fst.comp fst))
    ((dom_bool fun b => if b then (1 : ℚ) else -1).comp (snd.comp fst)) (const 0)

/-- The first m claims can be checked on just the worlds with names
at most m. The name m represents all remaining worlds. -/
theorem projection (m : ℕ) (w : World) :
    ∃ v : World, v.1 ≤ m ∧ ∀ j < m, payoff w j = payoff v j := by
  refine ⟨(min m w.1, w.2), min_le_left .., fun j hj => ?_⟩
  have eq : j = w.1 ↔ j = min m w.1 := by omega
  simp only [payoff, eq]

def quote (active j : ℕ) : ℚ := if j = active then 1 / 2 else 0

def market (g : ℕ → ℕ) : Market ℕ ℚ := fun n => quote (g n)

open Primrec in
theorem quote_prim : Primrec₂ quote :=
  Primrec.ite (Primrec.eq.comp snd fst) (const (1 / 2)) (const 0)

private def flip (w : World) : World := (w.1, !w.2)

private theorem opposite (w : World) (q : Portfolio ℕ ℚ) :
    value (payoff (flip w)) q = -value (payoff w) q := by
  simp only [value, Finsupp.sum, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨k, b⟩ := w
  by_cases eq : j = k <;> cases b <;> simp [payoff, flip, eq]

private theorem doubled (k : ℕ) (q : Portfolio ℕ ℚ) :
    value (payoff (k, true)) q = 2 * value (quote k) q := by
  simp only [value, Finsupp.sum, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases eq : j = k
  · simp [eq, payoff, quote]
    ring
  simp [eq, payoff, quote]

private theorem unit (w : World) (j : ℕ) : payoff w j ≤ 1 := by
  unfold payoff
  split
  · split <;> norm_num
  norm_num

/-- The one-day depth bound is uniform and exact. Shorting two shares
loses one on the positive world and earns three on its opposite. -/
theorem centered_iff (k : ℕ) (K : ℚ) :
    Centered Set.univ payoff (quote k) K ↔ 3 ≤ K := by
  constructor
  · intro deep
    let q : Portfolio ℕ ℚ := Finsupp.single k (-2)
    have low (w : World) (_ : w ∈ Set.univ) :
        -1 ≤ portfolioProfit (fun _ => quote k) payoff q w 0 := by
      simp only [profit_value, q, value_single, quote, ite_true]
      linarith [unit w k]
    have high := deep q low (k, false) trivial
    norm_num [profit_value, q, payoff, quote] at high
    exact high
  intro le q low w _
  have pos := low (k, true) trivial
  have neg := low (flip w) trivial
  simp only [profit_value, opposite, doubled] at pos neg ⊢
  linarith

/-- Sell a single share of the active name and never buy it back. -/
noncomputable def short (g : ℕ → ℕ) : Trader ℕ ℚ :=
  fun n => Finsupp.single (g n) (-1)

variable {g : ℕ → ℕ}

private theorem liability (fresh : Function.Injective g) (w : World) (n : ℕ) :
    (∑ i ∈ range (n + 1), payoff w (g i)) ≤ 1 := by
  by_cases h : ∃ i ∈ range (n + 1), g i = w.1
  · obtain ⟨i, hi, eq⟩ := h
    rw [sum_eq_single_of_mem i hi]
    · exact unit ..
    intro j _ ne
    exact ite_eq_right fun same => ne (fresh (same.trans eq.symm))
  rw [sum_eq_zero fun j hj => show payoff w (g j) = 0 from
    ite_eq_right fun eq => h ⟨j, hj, eq⟩]
  norm_num

/-- The same linear lower bound holds in every possible world. -/
theorem short_gain (fresh : Function.Injective g) (w : World) (n : ℕ) :
    ((n : ℚ) + 1) / 2 - 1 ≤ worldProfit (market g) payoff (short g) w n := by
  have one (i : ℕ) : dayProfit (market g) payoff (short g) w i = 1 / 2 - payoff w (g i) := by
    simp only [dayProfit, profit_value, short, value_single, market, quote, ite_true]
    ring
  simp only [worldProfit, one, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  linarith [liability fresh w n]

theorem exploits (fresh : Function.Injective g) :
    ExploitsStream worlds payoff (market g) (short g) := by
  constructor
  · refine ⟨1 / 2, fun n w _ => ?_⟩
    exact le_trans (by linarith [Nat.cast_nonneg (α := ℚ) n]) (short_gain fresh w n)
  intro M
  obtain ⟨n, big⟩ := exists_nat_gt (2 * M + 1)
  exact ⟨n, (0, true), trivial, lt_of_lt_of_le (by linarith) (short_gain fresh _ _)⟩

/-- If orders eventually cost zero, only the finite opening account can
add a common offset to the profits in two opposite worlds. -/
theorem no_exploit {P : Market ℕ ℚ} {T : Trader ℕ ℚ}
    (free : ∃ N, ∀ n ≥ N, value (P n) (T n) = 0) :
    ¬ ExploitsStream worlds payoff P T := by
  obtain ⟨N, away⟩ := free
  let C := ∑ i ∈ range N, |value (P i) (T i)|
  have cap (k : ℕ) : -(∑ i ∈ range k, value (P i) (T i)) ≤ C := by
    refine (neg_le_abs _).trans ((abs_sum_le_sum_abs ..).trans ?_)
    rcases le_total k N with hk | hk
    · exact sum_le_sum_of_subset_of_nonneg (range_mono hk) fun _ _ _ => abs_nonneg _
    exact (sum_subset (range_mono hk) (fun i _ hi => by
      rw [away i (le_of_not_gt (mt mem_range.mpr hi)), abs_zero])).ge
  rintro ⟨⟨B, risk⟩, big⟩
  obtain ⟨n, w, _, high⟩ := big (B + 2 * C)
  have low := risk n (flip w) trivial
  simp only [worldProfit, dayProfit, profit_value, opposite, sum_sub_distrib,
    sum_neg_distrib] at high low
  linarith only [low, high, cap (n + 1)]

/-- Eventually today's quote vanishes on every order to date, including
the trades that opened positions on previous days. -/
theorem misses (dom : ∀ f : ℕ → ℕ, Computable f → ∃ N, ∀ n ≥ N, f n < g n)
    {T : Trader ℕ ℚ} (ht : T ∈ schedules ℕ) :
    ∃ N, ∀ n ≥ N, ∀ i ≤ n, value (market g n) (T i) = 0 := by
  obtain ⟨f, comp, reach⟩ := bounded_names ht
  obtain ⟨N, after⟩ := dom f comp
  refine ⟨N, fun n hn i hi => sum_eq_zero fun j hj => ?_⟩
  have ne := ((reach n i hi j hj).trans (after n hn)).ne
  simp [market, quote, ne]

theorem safe (dom : ∀ f : ℕ → ℕ, Computable f → ∃ N, ∀ n ≥ N, f n < g n) :
    IsLogicalInductorStream worlds payoff (schedules ℕ) (market g) := by
  intro T ht
  obtain ⟨N, away⟩ := misses dom ht
  exact no_exploit ⟨N, fun n hn => away n hn n le_rfl⟩

/-- Computing the whole table of prices would compute the position of
its unique nonzero entry by unbounded search. -/
theorem not_computable (dom : ∀ f : ℕ → ℕ, Computable f → ∃ N, ∀ n ≥ N, f n < g n) :
    ¬ Computable₂ (market g) := by
  intro comp
  have yes (n) : ∃ j, market g n j = 1 / 2 := ⟨g n, by simp [market, quote]⟩
  have test : ComputablePred (fun v : ℕ × ℕ => market g v.1 v.2 = 1 / 2) := by
    have eq : Computable (fun q : ℚ => decide (q = 1 / 2)) :=
      (Primrec.eq.comp Primrec.id (Primrec.const (1 / 2))).decide.to_comp
    exact (eq.comp comp).computablePred
  have found := Computable.find (P := fun n j => market g n j = 1 / 2) test yes
  obtain ⟨N, late⟩ := dom _ found
  have ne : Nat.find (yes N) ≠ g N := (late N le_rfl).ne
  have result := Nat.find_spec (yes N)
  change (if Nat.find (yes N) = g N then (1/2 : ℚ) else 0) = 1/2 at result
  rw [ite_eq_right ne] at result
  norm_num at result

/-- Every fixed quote eventually vanishes. -/
theorem settles (inc : StrictMono g) (j : ℕ) :
    ∀ n > j, market g n j = 0 := fun n hn => ite_eq_right (hn.trans_le (inc.id_le n)).ne

/-- Each entire quote row is the limit of a primitive recursive
sequence of rows which stabilizes after finitely many stages. -/
theorem approximate :
    ∃ h : (ℕ × ℕ) → ℕ → ℚ, Primrec₂ h ∧
      ∀ n, ∃ S, ∀ s ≥ S, h (n, s) = market barrier n := by
  have computes : Primrec₂ (fun v : ℕ × ℕ => quote (approx v.1 v.2)) :=
    quote_prim.comp (approx_prim.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst)) Primrec.snd
  refine ⟨_, computes, fun n => ?_⟩
  obtain ⟨S, done⟩ := approx_stable n
  exact ⟨S, fun s hs => congrArg quote (done s hs)⟩

/-- Strict separation on a fixed, computably presented evidence set.
Depth is uniformly bounded on every date. -/
theorem separation :
    ¬ Computable₂ (market barrier) ∧
    (∀ n, Centered (worlds.atDay n) payoff (market barrier n) 3) ∧
    IsLogicalInductorStream worlds payoff (schedules ℕ) (market barrier) ∧
    ¬ IsLogicalInductorStream worlds payoff Set.univ (market barrier) :=
  ⟨not_computable barrier_dominates, fun n => (centered_iff (barrier n) 3).mpr le_rfl,
    safe barrier_dominates, fun h => h _ trivial (exploits barrier_strict.injective)⟩

end Pulse

end Rati.LogicalInduction.Universal.Effective
