/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.DisclosureRegion

/-!
# The three coordinate minima and the point where all costs tie
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function

variable {E G F X Y D B : Type} [Fintype E] [Fintype G] [Fintype F]
    {μ : Law E} {ρ : Law G} {ν : Law F} {p : G → E} {u : F → G}
    {q : F → B} {d : G → D} {x : Bool → E → X} {r : Option Bool → ℝ}

theorem tension_bounds (x : Bool → E → X) (h : ρ.Push μ p) (q : G → B) :
    let y := fun i => x i ∘ p
    (∀ i, help ρ y q i ≤ costs x h q (some i)) ∧
      residualInfo ρ y q ≤ costs x h q none := by
  intro y
  have c : ρ.given q p ≤ hiddenEntropy ρ y q := ρ.given_le _ fun _ _ e => congrArg (reports x) e
  constructor
  · intro i
    have a : ρ.given q (y i) = costs x h q (some i) + ρ.given q p := by
      cases i
      · exact account_costs h x q (some false)
      exact account_costs h x q (some true)
    rw [help,a]
    linarith only [c]
  have a : info ρ y + ρ.given q (y false) + ρ.given q (y true) - ρ.H q =
      costs x h q none + ρ.given q p := account_costs h x q none
  rw [joint_gap] at a
  linarith only [a,c]

theorem costs_nonneg (x : Bool → E → X) (h : ρ.Push μ p) (q : G → B) :
    0 ≤ costs x h q := by
  obtain ⟨l,b⟩ := tension_bounds x h q
  rintro (_|i)
  · exact (residual_nonneg _ _ _).trans b
  exact (help_nonneg _ _ _ _).trans (l i)

theorem unconstrained_nonneg (a : r ∈ unconstrained μ x) : 0 ≤ r := by
  obtain ⟨_,_,_,_,_,_,q,h,b⟩ := unconstrained_iff.mp a
  exact (costs_nonneg x h q).trans b

theorem unconstrained_tied (a : r ∈ unconstrained μ x)
    (b : r ≤ fun _ => singleRate μ x) : r = fun _ => singleRate μ x := by
  obtain ⟨G,B,_,_,ρ,p,q,h,c⟩ := unconstrained_iff.mp a
  have k := c.trans b
  have e := (singleRate_le x h q).antisymm
    ((tension_le_price x h q).trans ((costs_le h q).mp k))
  obtain ⟨l,j⟩ := tied_minimum x h e.symm
  obtain ⟨s,u⟩ := tension_bounds x h q
  refine le_antisymm b fun i => ?_
  cases i with
  | none => exact j.symm.trans_le (u.trans (c _))
  | some i => exact (l i).symm.trans_le ((s i).trans (c _))

theorem unconstrained_shared (μ : Law E) (x : Bool → E → X) (s : E → B) :
    account (sharedCosts μ x s) ∈ unconstrained μ x := by
  classical
  let z := rangeFactorization s
  refine unconstrained_iff.mpr ⟨E,range s,inferInstance,inferInstance,μ,id,z,μ.push_id,fun i => ?_⟩
  rw [account_congr μ x (s := s) (t := z) (by simp [z,rangeFactorization]) i]
  exact (le_add_of_nonneg_right (μ.given_nonneg z id)).trans_eq
    (account_costs μ.push_id x z i).symm

theorem unconstrained_axis (μ : Law E) (x : Bool → E → X) (i : Option Bool) :
    ∃ r ∈ unconstrained μ x, r i = 0 := by
  cases i with
  | some i =>
    refine ⟨_,unconstrained_shared μ x (fun _ => ()),?_⟩
    cases i <;> exact (μ.given_zero_iff _ _).mpr fun _ _ _ => rfl
  | none =>
    refine ⟨_,unconstrained_shared μ x (x false),?_⟩
    rw [account,sharedCosts,joint_gap,own_residual,zero_add,hiddenEntropy]
    exact (μ.given_zero_iff _ _).mpr fun _ _ e => congrArg Prod.fst e

end Rati.Condensation.TwoReader.Experiment
