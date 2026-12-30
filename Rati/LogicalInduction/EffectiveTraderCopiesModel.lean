/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderWitness
import Rati.LogicalInduction.EffectiveBarrier

/-!
# A Boolean market with large returns hidden in groups of claims

Every claim costs one half. In group `(k, x)` the first `k + 2`
claims can flip away from a common background bit. Either background
allows one flip. From a zero background the entire group may flip.
From a one background this requires a stage witnessing `x < barrier k`.
An out-of-range claim always equals the background bit.

All worlds are available on every date. The simulation stage is a
component of the world, independent of the market date.
-/

namespace Rati.LogicalInduction.Universal.Effective.Copies

open Finset
open scoped Groups.Program

abbrev Group := ℕ × ℕ
abbrev Claim := Group × ℕ

/-- Group, background bit, whole-group switch and index or simulation stage. -/
abbrev Outcome := Group × Bool × Bool × ℕ

def worlds : WorldStream Outcome := .const Set.univ

def price : Market Claim ℚ := fun _ _ => 1 / 2

theorem price_prim : Primrec₂ price := Primrec₂.const _

def flips (w : Outcome) : Finset ℕ :=
  if w.2.2.1 then
    if w.2.1 = false ∨ w.1.2 < approx w.1.1 w.2.2.2 then range (w.1.1 + 2) else ∅
  else if w.2.2.2 < w.1.1 + 2 then {w.2.2.2} else ∅

theorem valid (w : Outcome) : flips w ⊆ range (w.1.1 + 2) := by
  unfold flips
  split
  · split <;> simp
  split
  · exact singleton_subset_iff.mpr (mem_range.mpr ‹_›)
  exact empty_subset _

def pattern (g : Group) (S : Finset ℕ) (j : Claim) : ℚ :=
  if j.1 = g ∧ j.2 ∈ S then 1 else 0

def payoff (w : Outcome) (j : Claim) : ℚ :=
  if w.2.1 then 1 - pattern w.1 (flips w) j else pattern w.1 (flips w) j

theorem binary (w : Outcome) (j : Claim) : payoff w j = 0 ∨ payoff w j = 1 := by
  unfold payoff pattern
  split <;> split <;> norm_num

open Primrec in
private theorem flips_prim : PrimrecPred fun p : Outcome × Claim => p.2.2 ∈ flips p.1 := by
  have full : PrimrecPred fun p : Outcome × Claim => p.1.2.2.1 = true :=
    Primrec.eq.comp (fst.comp (snd.comp (snd.comp fst))) (const true)
  have low : PrimrecPred fun p : Outcome × Claim => p.1.2.1 = false :=
    Primrec.eq.comp (fst.comp (snd.comp fst)) (const false)
  have stage : Primrec fun p : Outcome × Claim => p.1.2.2.2 := snd.comp (snd.comp (snd.comp fst))
  have k : Primrec fun p : Outcome × Claim => p.1.1.1 := fst.comp (fst.comp fst)
  have loss := nat_lt.comp (snd.comp (fst.comp fst)) (approx_prim.comp k stage)
  have here := nat_lt.comp (snd.comp snd) (nat_add.comp k (const 2))
  have hit := Primrec.eq.comp (snd.comp snd) stage
  refine (here.and ((full.and (low.or loss)).or (full.not.and hit))).of_eq fun p => ?_
  by_cases all : p.1.2.2.1 = true
  · by_cases h : p.1.2.1 = false ∨ p.1.1.2 < approx p.1.1.1 p.1.2.2.2 <;>
      simp [flips, all, h]
  by_cases h : p.1.2.2.2 < p.1.1.1 + 2 <;> simp [flips, all, h] <;> omega

open Primrec in
theorem payoff_prim : Primrec₂ payoff := by
  have pat : Primrec fun p : Outcome × Claim => pattern p.1.1 (flips p.1) p.2 :=
    Primrec.ite ((Primrec.eq.comp (fst.comp snd) (fst.comp fst)).and flips_prim)
      (const 1) (const 0)
  exact Primrec.ite (Primrec.eq.comp (fst.comp (snd.comp fst)) (const true))
    (Groups.Program.sub_prim.comp (const 1) pat) pat

theorem attainable : Winners worlds payoff :=
  winners_of_worlds payoff_prim.to_comp (true_re _)

/-- Buy every valid copy and short one reference share per copy. -/
private noncomputable def hedge (g : Group) : Portfolio Claim ℚ :=
  ∑ i ∈ range (g.1 + 2), (Finsupp.single (g, i) 1 + Finsupp.single ((0, 0), 2) (-1))

private theorem reference (w : Outcome) : pattern w.1 (flips w) ((0, 0), 2) = 0 := by
  refine ite_eq_right ?_
  rintro ⟨eq, mem⟩
  have lt := mem_range.mp (valid w mem)
  change (0, 0) = w.1 at eq
  rw [← eq] at lt
  exact lt_irrefl _ lt

private theorem difference (g : Group) (w : Outcome) :
    portfolioProfit price payoff (hedge g) w 0 =
      if g = w.1 then (flips w).card * (if w.2.1 then (-1 : ℚ) else 1) else 0 := by
  have unit (i) : portfolioProfit price payoff
      (Finsupp.single (g, i) 1 + Finsupp.single ((0, 0), 2) (-1)) w 0 =
      if g = w.1 ∧ i ∈ flips w then (if w.2.1 then -1 else 1) else 0 := by
    simp only [profit_value, value_add, value_single, payoff, reference, price]
    unfold pattern
    split <;> split <;> norm_num
  rw [hedge, sum_profit]
  simp_rw [unit]
  by_cases eq : g = w.1
  · subst g
    simp only [true_and, ite_true]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (valid w),
      sum_const, nsmul_eq_mul]
  simp [eq]

/-- A hedge at the barrier can lose one unit on a singleton flip and earn
`k + 2` on a whole-group flip. This violates every uniform depth bound. -/
theorem not_unrestricted : ¬ IsLogicalInductorStream worlds payoff Set.univ price := by
  intro safe
  obtain ⟨n, K, _, deep⟩ := depth_of_li safe
  obtain ⟨k, big⟩ := exists_nat_gt K
  let g := (k, barrier k)
  have risk (w : Outcome) (_ : w ∈ worlds.atDay n) :
      -1 ≤ portfolioProfit price payoff (hedge g) w 0 := by
    rw [difference]
    split
    · next eq =>
      rcases w with ⟨z, b, all, i⟩
      change g = z at eq
      subst z
      cases b
      · simp only [Bool.false_eq_true, ite_false, mul_one]
        exact (neg_nonpos.mpr zero_le_one).trans (Nat.cast_nonneg _)
      cases all
      · simp [flips]
        split <;> simp
      simp [flips, g, not_lt.mpr (approx_le k i)]
    norm_num
  have high : portfolioProfit price payoff (hedge g) (g, false, true, 0) 0 ≤ K :=
    deep n le_rfl _ risk _ trivial
  rw [difference] at high
  simp [g, flips] at high
  linarith

end Rati.LogicalInduction.Universal.Effective.Copies
