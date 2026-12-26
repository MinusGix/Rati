/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Canonical
import Rati.Condensation.Correspondence

/-!
# How much extra entropy may the private records carry?

For an exact code each reader pays for the shared label conditional
on its own report, plus all remaining uncertainty in its private
record. A surplus of either reader is charged in full to the joint
block too. The shared record itself may be randomized.
-/

noncomputable section
namespace Rati.Condensation.TwoReader

variable {E X : Type} [Fintype E] {Y : Finset Bool → Type}

theorem pair (i : Bool) : cone {i} = {{i}, Finset.univ} := by cases i <;> decide

theorem single {Y : Finset Bool → Type} (μ : Law E)
    (a : (B : Finset Bool) → E → Y B) (i : Bool) :
    μ.score a {i} = μ.joint a (cone {i}) := by
  have ne : ({i} : Finset Bool) ≠ Finset.univ := by cases i <;> decide
  have erase : (cone {i}).erase {i} = {Finset.univ} := by cases i <;> decide
  have top : cone (Finset.univ : Finset Bool) = {Finset.univ} := by decide
  rw [Law.score, touch_one, Rank.cost, pair,
    Finset.sum_insert (by simpa only [Finset.mem_singleton] using ne),
    Finset.sum_singleton, Rank.charge, Rank.charge, erase, top, Finset.erase_singleton]
  change μ.joint a (cone {i}) - μ.joint a {Finset.univ} +
      (μ.joint a {Finset.univ} - μ.joint a ∅) = _
  rw [Law.joint_empty, sub_zero, sub_add_cancel, pair]

theorem accounting {Y : Finset Bool → Type} (μ : Law E)
    (a : (B : Finset Bool) → E → Y B) :
    μ.score a Finset.univ + μ.H (a Finset.univ) = μ.score a {false} + μ.score a {true} := by
  have cost := (μ.profile a).cost_modular (touch {false}) (touch {true})
  rw [show touch {false} ∪ touch {true} = touch (Finset.univ : Finset Bool) by decide,
    show touch {false} ∩ touch {true} = {Finset.univ} by decide] at cost
  have both : (μ.profile a).cost {Finset.univ} = μ.H (a Finset.univ) := by
    rw [Rank.cost, Finset.sum_singleton, Rank.charge,
      show cone (Finset.univ : Finset Bool) = {Finset.univ} by decide, Finset.erase_singleton]
    change μ.joint a {Finset.univ} - μ.joint a ∅ = _
    rw [Law.joint_empty, sub_zero, Law.joint_singleton]
  rw [both] at cost
  exact cost

section

variable (μ : Law E) {x : Bool → E → X} {a : (D : Finset Bool) → E → Y D}

/-- Remaining uncertainty in the private slot after observing both
the shared label and the reader's own report. -/
def privateSurplus (x : Bool → E → X) (a : (D : Finset Bool) → E → Y D) (i : Bool) :=
  μ.given (a {i}) (fun w => (a Finset.univ w,x i w))

theorem surplus_nonneg (x : Bool → E → X) (a : (D : Finset Bool) → E → Y D) (i : Bool) :
    0 ≤ privateSurplus μ x a i :=
  sub_nonneg.mpr (μ.H_mono fun _ _ h => congrArg Prod.snd h)

theorem surplus_zero (i : Bool) :
    privateSurplus μ x a i = 0 ↔
      Function.FactorsThrough (a {i}) (fun w => (a Finset.univ w,x i w)) :=
  μ.given_zero_iff _ _

theorem price_private (dec : Decodes x a) (i : Bool) :
    μ.score a {i} - μ.H (x i) =
      μ.given (a Finset.univ) (x i) + privateSurplus μ x a i := by
  have e : μ.score a {i} = μ.H (fun w => (a {i} w,a Finset.univ w,x i w)) := by
    rw [single]
    apply μ.H_congr
    intro u v
    constructor
    · intro h
      have k := (block_eq a).mp h
      exact Prod.ext (k _ (mem_cone.mpr (Finset.Subset.refl _)))
        (Prod.ext (k _ (mem_cone.mpr (Finset.subset_univ _))) (dec i h))
    intro h
    apply (block_eq a).mpr
    rw [pair]
    intro B hb
    simp only [Finset.mem_insert,Finset.mem_singleton] at hb
    rcases hb with rfl|rfl
    · exact congrArg Prod.fst h
    exact congrArg (fun z => z.2.1) h
  rw [e,privateSurplus,Law.given,Law.given]
  ring

end

/-- A private record pays no extra entropy exactly when the observation
and shared record together determine it. -/
theorem private_cost {x : Bool → E → X} {a : (B : Finset Bool) → E → Y B} (μ : Law E)
    (dec : Decodes x a) (i : Bool) :
    μ.given (a Finset.univ) (x i) ≤ μ.score a {i} - μ.H (x i) ∧
    (μ.given (a Finset.univ) (x i) = μ.score a {i} - μ.H (x i) ↔
      Function.FactorsThrough (a {i}) (fun w => (a Finset.univ w, x i w))) := by
  rw [price_private μ dec,le_add_iff_nonneg_right,← surplus_zero μ i]
  refine ⟨surplus_nonneg μ x a i,?_⟩
  constructor <;> intro h <;> linarith only [h]

end Rati.Condensation.TwoReader
