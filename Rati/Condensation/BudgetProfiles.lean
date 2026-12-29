/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.BudgetMinimum
import Rati.Condensation.BudgetTransport
import Rati.Condensation.DesignPrice
import Rati.Condensation.CoalitionCost

/-!
# Choosing a feasible budget vector on each face of the simplex

A profile assigns the three budgets to a source law. Repeated
states have no effect on feasibility if the reports and reference
channel only use their visible letters. This allows a choice on
the design alphabet before the hidden source is specified.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment Relative

variable {E F X D : Type} [Fintype E] [Fintype F] [Fintype D]
    {μ : Law E} {ν : Law F} {x : Bool → E → X} {K : Channel E D ℝ} {t : ℝ}
    {r : Option Bool → ℝ} {w : ProbDist (Option Bool) ℝ}

theorem budgets_repeated (x : Bool → E → X) (K : Channel E D ℝ) {p : F → E}
    (h : ν.Push μ p) (t : ℝ) :
    Budgets ν (fun i => x i ∘ p) (onStates K p) t = Budgets μ x K t := by
  ext b
  constructor
  · intro a
    obtain ⟨G,B,i,j,ξ,z,q,k,u,c⟩ := budgets_design.mp a
    refine budgets_design.mpr ⟨G,B,i,j,ξ,_,q,k.comp h,?_,?_⟩
    · intro l
      have eq := account_costs k (fun i => x i ∘ p) q l
      have e := account_costs (k.comp h) x q l
      have le : ξ.given q z ≤ ξ.given q (p ∘ z) :=
        ξ.given_le _ (fun _ _ g => congrArg p g)
      linarith! only [eq,e,le,u l]
    have v := c.precomp h.conditional
    rwa [← k.observe_projection,onStates_average] at v
  intro a
  obtain ⟨G,B,i,j,ξ,z,q,k,u,c⟩ := budgets_design.mp a
  refine budgets_mono (transport_budgets x k q c ν p) ?_
  intro l
  have eq : ν.p.expect (budgetScore x k q l ∘ p) = μ.p.expect (budgetScore x k q l) :=
    h.expect _
  have e : divergence (ν.mass p) μ.p.prob = 0 := by
    simp [divergence,remainder,h _]
  simp only [e,add_zero,eq,budgetScore_mean]
  exact u l

def profiles (x : Bool → E → X) (K : Channel E D ℝ) (t : ℝ) (P : ProbDist E ℝ) :
    Set (Option Bool → ℝ) :=
  {r | ∀ {F : Type} [Fintype F] (ν : Law F) (p : F → E), ν.mass p = P.prob →
    r ∈ Budgets ν (fun i => x i ∘ p) (onStates K p) t}

theorem profiles_mass (x : Bool → E → X) (K : Channel E D ℝ) (t : ℝ)
    (ν : Law F) (p : F → E) {P : ProbDist E ℝ} (a : ν.mass p = P.prob) :
    profiles x K t P = Budgets ν (fun i => x i ∘ p) (onStates K p) t := by
  obtain ⟨G,_,κ,e,b⟩ := realize P
  obtain ⟨u,l,rfl⟩ := support_map κ e (a.trans b.symm)
  have eq := budgets_repeated (fun i => x i ∘ e) (onStates K e) l t
  refine Set.Subset.antisymm (fun _ k => k ν (e ∘ u) a) ?_
  intro v hv F' _ ν' p' a'
  obtain ⟨u',l',rfl⟩ := support_map κ e (a'.trans b.symm)
  exact (budgets_repeated (fun i => x i ∘ e) (onStates K e) l' t).symm ▸ (eq ▸ hv :
    v ∈ Budgets κ (fun i => x i ∘ e) (onStates K e) t)

variable [Nonempty D]

theorem uniform_profile (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t)
    (P : ProbDist E ℝ) : (fun _ => designPrice x K t P) ∈ profiles x K t P := by
  intro F _ ν p b
  rw [design_mass x K t ν p b]
  exact budgets_uniform.mpr (least_price _ _ _ a).1

theorem best_profile (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t)
    (g : (Option Bool → ℝ) → ℝ) (c : Continuous g) (m : Monotone g) :
    ∃ b : ProbDist E ℝ → Option Bool → ℝ, ∀ P,
      b P ∈ profiles x K t P ∧ ∀ r ∈ profiles x K t P, g (b P) ≤ g r := by
  refine Classical.axiomOfChoice (β := fun _ : ProbDist E ℝ => Option Bool → ℝ)
    (r := fun P v => v ∈ profiles x K t P ∧ ∀ r ∈ profiles x K t P, g v ≤ g r) ?_
  intro P
  obtain ⟨G,_,κ,e,b⟩ := realize P
  rw [profiles_mass x K t κ e b]
  exact budget_minimum _ _ _ a g c m

end Rati.Condensation.TwoReader.Histogram
