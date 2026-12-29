/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.WeightedDesign
import Rati.Condensation.ReportEntropy

/-!
# The weighted cost before credit for the original reports

This function has an exact affine majorant at every positive
source, valid over the closed simplex. In particular averaging
over random empirical laws only reduces this benchmark.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment Relative CountSimulation
variable {E F X D : Type} [Fintype E] [Fintype F] [Fintype D]
    {μ : Law E} {ν : Law F} {x : Bool → E → X} {K : Channel E D ℝ} {t : ℝ}
    {r : Option Bool → ℝ} {w : ProbDist (Option Bool) ℝ}

def weightedGross (x : Bool → E → X) (K : Channel E D ℝ) (t : ℝ)
    (w : ProbDist (Option Bool) ℝ) (P : ProbDist E ℝ) :=
  weightedRate x K t w P + w.expect (profileBase x P)

theorem gross_mass (x : Bool → E → X) (K : Channel E D ℝ) (t : ℝ)
    (w : ProbDist (Option Bool) ℝ) (ρ : Law F) (p : F → E) {P : ProbDist E ℝ}
    (e : ρ.mass p = P.prob) :
    weightedGross x K t w P = weightedPrice ρ (fun i => x i ∘ p) (onStates K p) t w +
      w.expect (accountBase ρ (fun j => x j ∘ p)) := by
  rw [weightedGross,weighted_mass x K t w ρ p e,funext (profileBase_mass x ρ p e)]

theorem gross_positive (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ)
    (t : ℝ) (w : ProbDist (Option Bool) ℝ) :
    weightedGross x K t w μ.p = weightedPrice μ x K t w + w.expect (accountBase μ x) :=
  gross_mass x K t w μ id (funext μ.push_id)

variable [Nonempty D]

theorem gross_tangent (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t)
    (w : ProbDist (Option Bool) ℝ) :
    ∃ l : E → ℝ, μ.p.expect l = weightedGross x K t w μ.p ∧
      ∀ P : ProbDist E ℝ, weightedGross x K t w P ≤ P.expect l := by
  obtain ⟨v,b,eq⟩ := (least_weighted μ x K a w).1
  obtain ⟨G,B,i,j,ν,p,q,h,u,c⟩ := budgets_design.mp b
  let g := grossScore x h q
  let l := fun e => w.expect (fun i => g i e)
  have swap (P : ProbDist E ℝ) : P.expect l = w.expect (fun i => P.expect (g i)) :=
    (expect_swap w P g).symm
  refine ⟨l,?_,fun P => ?_⟩
  · rw [swap,gross_positive]
    simp only [g,grossScore_mean,expect_add]
    exact congrArg (· + _) (le_antisymm ((w.expect_mono u).trans_eq eq)
      (Experiment.weighted_le a (budgets_design.mpr ⟨_,_,i,j,ν,p,q,h,le_rfl,c⟩) w))
  obtain ⟨A,_,ρ,z,e⟩ := realize P
  rw [gross_mass x K t w ρ z e,swap,← le_sub_iff_add_le]
  refine (Experiment.weighted_le a (transport_gross x h q c ρ z) w).trans_eq ?_
  simp only [expect_mass ρ z e,expect_sub,g]

theorem empirical_gross (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t)
    (w : ProbDist (Option Bool) ℝ) (n : ℕ) [NeZero n] :
    (μ.iid n).p.expect (fun u => weightedGross x K t w (Law.empirical u)) ≤
      weightedGross x K t w μ.p := by
  obtain ⟨l,e,h⟩ := gross_tangent μ x K a w
  exact ((μ.iid n).p.expect_mono fun u => h (Law.empirical u)).trans_eq
    ((empirical_unbiased μ n l).trans e)

end Rati.Condensation.TwoReader.Histogram
