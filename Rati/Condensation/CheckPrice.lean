/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.CheckFree
import Rati.Condensation.FreeFraction

/-!
# What happens at a fixed positive fraction?

A finite test with three outcomes. Both the literal free
test and the limit are reflected.
-/

namespace Rati.Condensation.Weights
open Real Set Rati.Learning

open Function TwoReader TwoReader.Experiment Law
variable {E X D : Type} [Fintype E] [Fintype D] [DecidableEq E] [DecidableEq X]
    (t : Weights E) (x : Bool → E → X) (K : Channel E D ℚ)

/-- Three possibilities at a sufficiently small fixed positive fraction.
The gap is measured above the unrestricted optimum per letter. -/
inductive PriceClass where
  | free
  | exponential
  | gap
  deriving Repr, DecidableEq

def priceClass : PriceClass :=
  if t.failures x = ∅ ∧ exactRows x K then
    if compatible (t.freeBase x) K then .free
    else if ∃ a b, component x Finset.univ a ≠ component x Finset.univ b
      then .exponential else .gap
  else .gap

theorem priceClass_free : t.priceClass x K = .free ↔ t.freeTest x K := by
  simp only [priceClass,freeTest,Bool.and_eq_true,decide_eq_true_eq]
  split_ifs <;> simp_all

variable [Nonempty E]

theorem different_iff (p : HasPerfect x t.law) :
    (∃ a b, component x Finset.univ a ≠ component x Finset.univ b) ↔ info t.law x ≠ 0 := by
  have c := t.law.H_eq_iff (f := fun _ => ()) (g := part x Finset.univ) (fun _ _ _ => rfl)
  rw [perfect_information p,ne_eq,eq_comm,← t.law.H_const (),c]
  simp [FactorsThrough,component_eq]

theorem priceClass_exponential : t.priceClass x K = .exponential ↔
    ¬ t.freeTest x K ∧ directPrice t.law x (asReal K) = 0 ∧ info t.law x ≠ 0 := by
  simp only [priceClass,freeTest,Bool.and_eq_true,decide_eq_true_eq,← direct_test_iff]
  by_cases a : t.failures x = ∅ ∧ exactRows x K
  · rw [ite_eq_left a,← different_iff t x ((t.failures_empty_iff x).mp a.1)]
    split_ifs <;> grind
  rw [ite_eq_right a]
  simp [a]

theorem priceClass_gap : t.priceClass x K = .gap ↔
    ¬ FixedFraction (ExactCode t.law x (asReal K)) (singleRate t.law x) := by
  rw [fixed_free_or_shared,← t.freeTest_fraction]
  have e := t.priceClass_exponential x K
  have y := t.priceClass_free x K
  cases h : t.priceClass x K <;> rw [h] at e y <;> simp_all

end Rati.Condensation.Weights
