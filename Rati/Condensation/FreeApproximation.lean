/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ApproximateRows
import Rati.Condensation.FactRows
import Rati.Condensation.CompareSupply

/-!
# Approximating a zero-direct-price channel by literally free channels

One nonconstant repeatable event suffices. The approximants have
exactly the original support and decision problems. Their allowed
inspection fractions need not have a common lower bound.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal Marginal.Arithmetic
variable {E J X D : Type} [Fintype E] [Fintype J] [Fintype D]
    {μ : Law E} {σ : Law J} {x : Bool → E → X} {j : E → J} {K : Channel E D ℝ} {ε : ℝ}

theorem approximate_distribution (a : (splitValues σ).Nonempty) (e : 0 < ε)
    (p : ProbDist D ℝ) :
    ∃ g : ProbDist D ℝ, ∀ d, (0 < g d ↔ 0 < p d) ∧ |g d - p d| < ε ∧
      (0 < g d → g d ∈ sourceField σ ∧ Positive σ (g d)) := by
  obtain ⟨f,u,m,w⟩ := approximate_rows a (fun _ => p) (fun _ _ _ => Iff.rfl) e
  let i₀ : places σ := ⟨realPlace σ,realPlace_mem σ⟩
  have t : ∑ d, (f d).val = 1 := by
    simpa only [map_sum,map_one,Subfield.subtype_apply] using congrArg (sourceField σ).subtype u
  refine ⟨⟨fun d => (f d).val,fun d => (w i₀ d).1,t⟩,fun d =>
    ⟨(w i₀ d).2.1,(w i₀ d).2.2,fun l => ⟨(f d).property,?_⟩⟩⟩
  exact (positive_iff_places (f d).property).mpr
    ⟨m d,fun i r => (w ⟨i,r⟩ d).2.1.mpr ((w i₀ d).2.1.mp l)⟩

theorem approximate_fraction (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (a : (splitValues σ).Nonempty)
    (p : directPrice μ x K = 0) (e : 0 < ε) :
    ∃ L : Channel E D ℝ, FreeFraction (ExactCode μ x L) ∧ K.decisions = L.decisions ∧
      ∀ i d, (0 < L i d ↔ 0 < K i d) ∧ |L i d - K i d| < ε := by
  choose g w using approximate_distribution (D := D) a e
  let L : Channel E D ℝ := ⟨fun i => g (K i)⟩
  obtain ⟨b,v⟩ := direct_rows_iff.mp p
  have t : FactRows (part x Finset.univ) L := by
    refine fun i k d => ⟨fun h => ?_,fun y z =>
      (v i k d).2 ((w _ d).1.mp y) ((w _ d).1.mp z)⟩
    have l : K i = K k := ProbDist.ext (funext fun c => (v i k c).1 h)
    change g (K i) d = g (K k) d
    rw [l]
  refine ⟨L,(finite_fraction_arithmetic_iff u read common).mpr
    ⟨direct_rows_iff.mpr ⟨b,t⟩,.inr (split_data a).1,fun i d => (w (K i) d).2.2⟩,?_,
    fun i d => ⟨(w _ d).1,(w _ d).2.1⟩⟩
  exact ((fact_rows_iff μ _).mpr v).symm.trans ((fact_rows_iff μ _).mpr t)

theorem approximate_tag (a : (splitValues σ).Nonempty) (e : 0 < ε) (κ : Law D) :
    ∃ τ : Law D, FreeFraction (ExactCode σ (fun _ => id) (withTag σ id τ)) ∧
      ∀ d, |τ.p d - κ.p d| < ε := by
  obtain ⟨g,w⟩ := approximate_distribution a e κ.p
  let τ : Law D := ⟨g,fun d => (w d).1.mpr (κ.pos d)⟩
  refine ⟨τ,?_,fun d => (w d).2.1⟩
  rcases subsingleton_or_nontrivial D with h|h
  · exact short_fraction short_of_subsingleton
  exact finite_tag_arithmetic_iff.mpr ⟨(split_data a).1,fun d => (w d).2.2 (τ.pos d)⟩

end Rati.Condensation.TwoReader.Experiment
