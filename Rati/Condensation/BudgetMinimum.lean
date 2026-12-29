/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ExactFrontier
import Rati.Condensation.SmallReadout

/-!
# Optimal prices for separate budgets

A fixed finite table suffices for any continuous increasing
objective of the three bills. In particular each fixed mixture
of bills has an attained price at every nonnegative tolerance.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Comparison
variable {E F X D : Type} [Fintype E] [Fintype F] [Fintype D]
    {μ : Law E} {ν : Law F} {x : Bool → E → X} {K : Channel E D ℝ} {t : ℝ}
    {r : Option Bool → ℝ} {w : ProbDist (Option Bool) ℝ}

def weightedPrice (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (t : ℝ)
    (w : ProbDist (Option Bool) ℝ) := sInf (w.expect '' Budgets μ x K t)

variable [Nonempty D]

theorem small_budgets (b : r ∈ Budgets μ x K t) :
    ∃ (A : Type) (_ : Fintype A) (ρ : Law A) (p : A → E) (q : A → Alphabet E D)
        (h : ρ.Push μ p),
      Fintype.card A ≤ supportSize (Fintype.card E) (Fintype.card D) ∧
      costs x h q ≤ r ∧ (h.observe q).Simulates K t := by
  have : Nonempty E := μ.nonempty
  obtain ⟨z,l,g⟩ := budgets_tables.mp b
  obtain ⟨A,i,ρ,e,u,h,k⟩ := Weighted.restrict z.property
  have m : h.observe (Prod.snd ∘ e) = signal z := by
    ext y b
    rw [h.observe_apply]
    exact congrArg (· / μ.p y) (k (y,b))
  refine ⟨A,i,ρ,_,_,h,u.trans_eq ?_,(table_costs x (t := z) h k).symm.trans_le l,?_⟩
  · simp [Alphabet,supportSize]
  rw [m]
  exact Channel.simulates_iff_deficiency.mpr g

theorem budget_minimum (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t)
    (f : (Option Bool → ℝ) → ℝ) (c : Continuous f) (m : Monotone f) :
    ∃ b, b ∈ Budgets μ x K t ∧ ∀ r ∈ Budgets μ x K t, f b ≤ f r := by
  let : CompactSpace (Tables μ D) := isCompact_iff_compactSpace.mp (Weighted.compact _ _)
  let S := {z : Tables μ D | (signal z).deficiency K ≤ t}
  have h : IsCompact S := (isClosed_le (continuous_table_error μ K) continuous_const).isCompact
  obtain ⟨s,_,g⟩ := budgets_tables.mp (budgets_uniform.mpr (least_price μ x K a).1)
  have l : Continuous (fun z : Tables μ D => tableCosts x z) :=
    continuous_pi fun i => continuous_tableCosts μ x D i
  obtain ⟨z,u,j⟩ := h.exists_isMinOn ⟨s,g⟩ (c.comp l).continuousOn
  refine ⟨tableCosts x z,budgets_tables.mpr ⟨z,le_rfl,u⟩,fun y e => ?_⟩
  obtain ⟨z',b',g'⟩ := budgets_tables.mp e
  exact (j g').trans (m b')

theorem least_weighted (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t)
    (w : ProbDist (Option Bool) ℝ) :
    IsLeast (w.expect '' Budgets μ x K t) (weightedPrice μ x K t w) := by
  have c : Continuous w.expect := by unfold ProbDist.expect; fun_prop
  obtain ⟨r,b,k⟩ := budget_minimum μ x K a w.expect c (fun _ _ e => w.expect_mono e)
  have low : IsLeast (w.expect '' Budgets μ x K t) (w.expect r) := by
    refine ⟨⟨_,b,rfl⟩,?_⟩
    rintro _ ⟨p,q,rfl⟩
    exact k p q
  rwa [weightedPrice,low.csInf_eq]

theorem weighted_le (a : 0 ≤ t) (b : r ∈ Budgets μ x K t) (w : ProbDist (Option Bool) ℝ) :
    weightedPrice μ x K t w ≤ w.expect r := (least_weighted μ x K a w).2 ⟨_,b,rfl⟩

end Rati.Condensation.TwoReader.Experiment
