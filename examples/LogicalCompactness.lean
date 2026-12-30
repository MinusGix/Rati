/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactLoss
import Rati.LogicalInduction.CompactRational
import Rati.LogicalInduction.CompactPrice
import Rati.LogicalInduction.CompactHandoff

/-!
# When finite tests give a false answer

The same causal trader and the same binary menus are used throughout.
Each rational path admits some loss limit but gives unbounded gains.
Every finite collection of tests can be excused by a single loss
after the last tested date. No preassigned loss deadlines can do so.
-/

namespace LogicalCompactnessExamples

open Rati.LogicalInduction
open Compact OpenFrontier Finset

def menus (_ : ℕ × ℕ) := ({0,1} : Finset ℚ)

noncomputable def book (_ : Unit) := Loss.reader

noncomputable def marks := ledger bits bitPayoff book

theorem local_book : LocalOrders book := by
  intro _ n x
  obtain ⟨s, _, fixed⟩ := Loss.locality n
  exact ⟨s, fun y eq => fixed (Function.curry x) (Function.curry y) eq⟩

theorem no_path : ¬ ∃ P, Listed menus P ∧ Protects bits bitPayoff book P := by
  rintro ⟨P, _, safe⟩
  exact protects_iff.mp safe () (Loss.exploits P)

theorem fails_with_deadlines (b : Unit → ℚ) (d : Unit → ℚ → ℕ) :
    ¬ Trials menus marks b (byDate d) :=
  fun trials => no_path ((market_deadlines_iff local_book).mpr ⟨b, d, trials⟩)

theorem passing_late (b : Unit → ℚ) (d : Unit → ℚ → ℕ) :
    Trials menus marks b (fun i a => {z | d i a < z.1}) := by
  intro S F
  let L : ℚ := ∑ q ∈ S, |q.budget|
  obtain ⟨N, large⟩ := exists_nat_gt L
  let delay (q : Test Unit (ℕ → Bool) ℚ) := max (d q.who q.budget) q.date
  let m := max N (S.sup delay + 1)
  obtain ⟨w, live, profit⟩ := Loss.at_trial m
  refine ⟨Function.uncurry (Loss.trial m), fun q hq _ =>
    Or.inr ⟨(m, w), ?_, live, ?_⟩, fun c _ => ?_⟩
  · exact ((le_max_left _ _).trans_lt (Nat.lt_succ_of_le (le_sup (f := delay) hq))).trans_le
      (le_max_right N (S.sup delay + 1))
  · have upper : q.budget ≤ L := (le_abs_self _).trans (single_le_sum
      (f := fun a : Test Unit (ℕ → Bool) ℚ => |a.budget|) (fun _ _ => abs_nonneg _) hq)
    have lt : q.budget < (m : ℚ) := (upper.trans_lt large).trans_le
      (Nat.cast_le.mpr (le_max_left N (S.sup delay + 1)))
    change worldProfit (Loss.trial m) bitPayoff (Loss.reader (Loss.trial m)) w m < -q.budget
    rw [profit]
    exact neg_lt_neg (lt.trans (lt_add_one _))
  simpa [menus, Function.uncurry] using Loss.binary m c.1 c.2

theorem passing_without_deadlines (b : Unit → ℚ) :
    Trials menus marks b (fun _ _ => Set.univ) :=
  (passing_late b (fun _ _ => 0)).enlarge (fun _ _ => Set.subset_univ _)

theorem fails_with_only_ceilings (b : Unit → ℚ) : ¬ FiniteChecks menus marks b := by
  have floors : ∀ P, Listed menus P → ∀ i, BoundedBelowStream bits bitPayoff P (book i P) :=
    fun P _ _ => (Loss.exploits P).1
  exact fun checks => no_path ((market_funded_iff local_book floors).mpr ⟨b, checks⟩)

#guard ((List.range 6).map fun n => Loss.trial 4 n n) == [0,0,0,0,1,1]
#guard ((List.range 6).map fun n => Loss.quantity (Loss.trial 4) n)[4]? == some 9

end LogicalCompactnessExamples
