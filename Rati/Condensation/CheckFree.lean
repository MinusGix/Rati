/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.CheckRows
import Rati.Condensation.ZeroCeiling

/-!
# Decide free simultaneous inspections from finite rational tables

All inputs are rational, including any random output labels.
Only exact integer and rational operations are needed.
-/

namespace Rati.Condensation.Weights
open Real Set Rati.Learning

open Function TwoReader TwoReader.Experiment Law
variable {E X D : Type} [Fintype E] [Fintype D] [DecidableEq E] [DecidableEq X]
    (t : Weights E) (x : Bool → E → X)

/-- Count each *distinct* component once. The input may have repeated rows. -/
abbrev ComponentName := Set.range (component x Finset.univ)

def componentMass (c : ComponentName x) : ℚ :=
  t.count (fun e => decide (component x Finset.univ e = c.val)) / ∑ e, t.weight e

def freeBase : ℕ := rowBase (commonDen (t.componentMass x)) (integerMass (t.componentMass x))

/-- Decide whether arbitrarily many simultaneous inspections can be free. -/
def freeTest (K : Channel E D ℚ) : Bool :=
  decide (t.failures x = ∅) && exactRows x K && compatible (t.freeBase x) K

variable [Nonempty E]

theorem componentMass_eq {σ : Law (ComponentName x)}
    (u : t.law.Push σ (Set.rangeFactorization (component x Finset.univ)))
    (c : ComponentName x) : (t.componentMass x c : ℝ) = σ.p c := by
  rw [componentMass,Rat.cast_div,Rat.cast_sum,← u]
  exact (t.mass_count _ c _ (fun e => by rw [decide_eq_true_eq,Subtype.ext_iff]; rfl)).symm

theorem component_info (a : HasPerfect x t.law) :
    let j := Set.rangeFactorization (component x Finset.univ)
    (∀ i, FactorsThrough j (x i)) ∧ info t.law x = t.law.H j := by
  let j := Set.rangeFactorization (component x Finset.univ)
  have eq (v w) : j v = j w ↔ part x Finset.univ v = part x Finset.univ w :=
    Subtype.ext_iff.trans (component_eq x _ v w)
  exact ⟨fun i _ _ r => (eq _ _).mpr (visible x _ (Finset.mem_univ i) r),
    (perfect_information a).trans (t.law.H_congr (fun v w => (eq v w).symm))⟩

theorem freeTest_fraction (K : Channel E D ℚ) :
    t.freeTest x K ↔ FreeFraction (ExactCode t.law x (asReal K)) := by
  have l : 0 < t.freeBase x := rowBase_pos _ (commonDen_pos _)
  rw [freeTest,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,direct_test_iff,compatible_iff l]
  by_cases a : directPrice t.law x (asReal K) = 0
  · obtain ⟨σ,u⟩ := t.law.to_range (component x Finset.univ)
    obtain ⟨read,common⟩ := t.component_info x (direct_zero_iff.mp a).1
    have e := t.componentMass_eq x u
    exact (rational_fraction_iff u read common (integerMass_eq σ.p.nonneg e) (commonDen_pos _)
      (integerMass_primitive e)).symm
  exact ⟨fun h => (a h.1).elim,fun h => (a h.orders.direct).elim⟩

theorem freeTest_orders (K : Channel E D ℚ) :
    t.freeTest x K ↔ FreeOrders (ExactCode t.law x (asReal K)) := by
  rw [free_orders_iff t.rational,t.freeTest_fraction]

theorem freeTest_masked {U V : ℕ → Type} [∀ n, Fintype (U n)] [∀ n, Fintype (V n)]
    (α : ∀ n, Law (U n)) (β : ∀ n, Law (V n)) (K : Channel E D ℚ) :
    t.freeTest x K ↔ FreeFraction (fun n =>
      ExactCodeOn ((t.law.iid n).prod_fst ((α n).prod (β n))) (masked (words n x)) (asReal K)) := by
  rw [masked_literal_fraction_iff,t.freeTest_fraction]

/-- One order suffices. The length is existential and the
order is chosen using only the requested channel. -/
theorem freeTest_order (K : Channel E D ℚ) {r : ℕ} (i : 1 ≤ r) (w : rowDen K ≤ 2 ^ r) :
    t.freeTest x K ↔ ∃ n, 0 < n ∧ ExactCode t.law x (asReal K) n r 0 := by
  rw [freeTest_fraction]
  constructor
  · rintro ⟨L,l,h⟩
    exact ⟨_,Nat.mul_pos l i,h _ _ i le_rfl⟩
  rintro ⟨n,l,h⟩
  obtain ⟨σ,u⟩ := t.law.to_range (component x Finset.univ)
  obtain ⟨read,common⟩ := t.component_info x (direct_zero_iff.mp (h.zero_direct l i)).1
  have e := t.componentMass_eq x u
  exact h.zero_fraction l i u read common (integerMass_eq σ.p.nonneg e)
    (integerMass_primitive e) (commonDen_pos _) ((rowDen_iff K).mpr dvd_rfl) (rowDen_pos K) w

end Rati.Condensation.Weights
