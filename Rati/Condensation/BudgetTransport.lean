/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ConditionalScores
import Rati.Condensation.RepeatedStates
import Rati.Condensation.SharedWeights
import Rati.Condensation.GrossAccount

/-!
# All three budget estimates under an arbitrary change of law

The same three scores work on every new finite space. Each bill
is at most its new mean score plus the relative entropy from the
new visible law to the reference law. This remainder is shared
by the three inequalities and independent of the target alphabet.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment Relative

variable {E F B X D A : Type} [Fintype E] [Fintype F] [Fintype D] [Fintype A]
    {μ : Law E} {ν : Law F} {p : F → E} {x : Bool → E → X}
    {K : Channel E D ℝ} {v t : ℝ}

def residualScore (x : Bool → E → X) (h : ν.Push μ p) (q : F → B) : Option Bool → E → ℝ
  | some i => fun a => privateScore h q (x i) a - surprise μ (x i) a
  | none => fun a => privateScore h q (x false) a + privateScore h q (x true) a -
      surprise μ (reports x) a

def budgetScore (x : Bool → E → X) (h : ν.Push μ p) (q : F → B) (i : Option Bool) (a : E) :=
  commonScore h q a + residualScore x h q i a

theorem budgetScore_mean (x : Bool → E → X) (h : ν.Push μ p) (q : F → B) (i : Option Bool) :
    μ.p.expect (budgetScore x h q i) = costs x h q i := by
  unfold budgetScore
  cases i <;> simp only [residualScore,expect_add,expect_sub,commonScore_mean,
    privateScore_mean,average_surprise,costs] <;> ring

theorem residualScore_bound [Finite B] (x : Bool → E → X) (h : ν.Push μ p) (q : F → B)
    (i : Option Bool) (a : E) :
    |residualScore x h q i a| ≤ (match i with | some _ => 1 | none => 2) * (-log (μ.p a)) := by
  cases i with
  | some j =>
    have l := privateScore_bounds h q (x j) a
    have r := surprise_bounds μ (x j) a
    rw [residualScore,abs_le]
    constructor <;> linarith only [l.1,l.2,r.1,r.2]
  | none =>
    have l := privateScore_bounds h q (x false) a
    have r := privateScore_bounds h q (x true) a
    have d := surprise_bounds μ (reports x) a
    rw [residualScore,abs_le]
    constructor <;> linarith only [l.1,l.2,r.1,r.2,d.1,d.2]

def grossScore (x : Bool → E → X) (h : ν.Push μ p) (q : F → B) : Option Bool → E → ℝ
  | some i => fun a => commonScore h q a + privateScore h q (x i) a
  | none => fun a => commonScore h q a + privateScore h q (x false) a + privateScore h q (x true) a

theorem grossScore_mean (x : Bool → E → X) (h : ν.Push μ p) (q : F → B) (i : Option Bool) :
    μ.p.expect (grossScore x h q i) = costs x h q i + accountBase μ x i := by
  cases i <;> simp only [grossScore,expect_add,commonScore_mean,
    privateScore_mean,costs,accountBase] <;> ring

theorem transport_gross [Fintype B] (x : Bool → E → X) (h : ν.Push μ p) (q : F → B)
    (r : (h.observe q).Simulates K t) (ρ : Law A) (u : A → E) :
    (fun i => ρ.p.expect (grossScore x h q i ∘ u) -
      accountBase ρ (fun j => x j ∘ u) i) ∈
      Budgets ρ (fun i => x i ∘ u) (onStates K u) t := by
  obtain ⟨G,_,ξ,z,s,k,o,c,b⟩ := score_transport h q ρ u
  obtain ⟨d,l⟩ := r
  refine budgets_iff.mpr ⟨B,_,k.observe s,⟨G,B,_,_,ξ,z,s,k,?_,
    Channel.BlackwellDominates.refl _⟩,d,fun a => ?_⟩
  · intro i
    cases i with
    | some j =>
      simp only [costs,grossScore,accountBase,comp_def,expect_add]
      linarith! only [b (x j),c]
    | none =>
      simp only [costs,grossScore,accountBase,comp_def,expect_add]
      linarith! only [b (x false),b (x true),c]
  have e : d.comp (k.observe s) a = d.comp (h.observe q) (u a) := by
    ext y
    simp only [Channel.comp_apply,o]
  rw [e]
  exact l (u a)

theorem transport_budgets [Fintype B] (x : Bool → E → X) (h : ν.Push μ p) (q : F → B)
    (r : (h.observe q).Simulates K t) (ρ : Law A) (u : A → E) :
    (fun i => ρ.p.expect (budgetScore x h q i ∘ u) + divergence (ρ.mass u) μ.p.prob) ∈
      Budgets ρ (fun i => x i ∘ u) (onStates K u) t := by
  refine budgets_mono (transport_gross x h q r ρ u) (fun i => ?_)
  cases i with
  | some j =>
    simp only [grossScore,accountBase,budgetScore,residualScore,comp_def,expect_add,expect_sub]
    linarith! only [surprise_map_lower μ ρ u (x j)]
  | none =>
    simp only [grossScore,accountBase,budgetScore,residualScore,comp_def,expect_add,expect_sub]
    linarith! only [surprise_map_lower μ ρ u (reports x)]

end Rati.Condensation.TwoReader.Histogram
