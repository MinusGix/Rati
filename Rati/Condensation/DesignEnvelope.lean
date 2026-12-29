/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.BudgetTransport
import Rati.Condensation.DesignPrice

/-!
# A uniform upper bound for the cost of a target experiment

A fixed design gives three linear estimates plus a single relative
entropy remainder. Their maximum bounds the optimum at every new
source. The common term need only be estimated once.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment Relative

variable {E F B X D A : Type} [Fintype E] [Fintype F] [Fintype B] [Fintype D] [Fintype A]
    {μ : Law E} {ν : Law F} {p : F → E} {x : Bool → E → X}
    {K : Channel E D ℝ} {v t : ℝ}

theorem budget_upper [Nonempty D] {r : Option Bool → ℝ}
    (a : r ∈ Budgets μ x K t) (b : ∀ i, r i ≤ v) : Region μ x K v t := by
  obtain ⟨L,⟨F,B,i,j,ν,p,q,h,u,d⟩,l⟩ := a
  exact budgets_uniform.mp ⟨L,⟨F,B,i,j,ν,p,q,h,fun k => (u k).trans (b k),d⟩,l⟩

theorem expect_mass (ρ : Law A) (u : A → E) {P : ProbDist E ℝ} (e : ρ.mass u = P.prob)
    (f : E → ℝ) : ρ.p.expect (f ∘ u) = P.expect f := by
  rw [comp_def,expect,← ρ.group_on u Finset.univ (fun _ => Finset.mem_univ _) f,e]
  rfl

variable [Nonempty D]

theorem design_upper (x : Bool → E → X) (h : ν.Push μ p) (q : F → B)
    (r : (h.observe q).Simulates K t) (P : ProbDist E ℝ)
    (b : ∀ i, P.expect (budgetScore x h q i) ≤ v) :
    designPrice x K t P ≤ v + divergence P.prob μ.p.prob := by
  obtain ⟨G,_,ρ,u,e⟩ := realize P
  rw [design_mass x K t ρ u e]
  have a := transport_budgets x h q r ρ u
  have k : 0 ≤ t := (tvDist_nonneg _ _).trans (r.choose_spec (Classical.choice μ.nonempty))
  apply (least_price _ _ _ k).2
  apply budget_upper a
  intro i
  rw [expect_mass ρ u e,e]
  exact add_le_add (b i) le_rfl

theorem design_envelope (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t) :
    ∃ (c : E → ℝ) (s : Option Bool → E → ℝ),
      (∀ i, μ.p.expect (s i) ≤ minimumPrice μ x K t - μ.p.expect c) ∧
      (∀ i e, |s i e| ≤ (match i with | some _ => 1 | none => 2) * (-log (μ.p e))) ∧
      ∀ P : ProbDist E ℝ, designPrice x K t P ≤ P.expect c +
        max (max (P.expect (s (some false))) (P.expect (s (some true)))) (P.expect (s none)) +
        divergence P.prob μ.p.prob := by
  obtain ⟨F,B,_,_,ν,p,q,h,b,r⟩ := (least_price μ x K a).1
  refine ⟨commonScore h q,residualScore x h q,fun i => ?_,residualScore_bound x h q,fun P => ?_⟩
  · have l := (costs_le h q).mpr b i
    change costs x h q i ≤ minimumPrice μ x K t at l
    rw [← budgetScore_mean] at l
    unfold budgetScore at l
    rw [expect_add] at l
    exact le_sub_iff_add_le'.mpr l
  apply design_upper x h q r P
  intro i
  unfold budgetScore
  rw [expect_add]
  refine add_le_add le_rfl ?_
  rcases i with _|(_|_)
  · exact le_max_right _ _
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  exact le_trans (le_max_right _ _) (le_max_left _ _)

end Rati.Condensation.TwoReader.Histogram
