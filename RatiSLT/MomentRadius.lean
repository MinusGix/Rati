/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DecisionRadius

/-! # Approximating a decision by a function of fewer moments -/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
variable {S : Schedule}
open MeasureTheory.LevyProkhorov
variable {g : Population → ℝ}
open Experiments
variable {R b : ℝ}

theorem radius_le_of_approximation (hg : Continuous g) {h : Population → ℝ}
    (hh : ∀ μ ν, MatchBelow k μ ν → h μ = h ν)
    (hb : ∀ μ, |g μ - h μ| ≤ R) : decisionRadius k g ≤ R := by
  rw [decisionRadius_le_iff hg]
  intro μ ν ha
  refine (dist_triangle _ (h μ) _).trans ?_
  rw [two_mul, dist_comm (h μ), Real.dist_eq, Real.dist_eq, hh μ ν ha]
  exact add_le_add (by rw [← hh μ ν ha]; exact hb μ) (hb ν)

theorem mean_approximation {f h : Signal → ℝ} (hf : Continuous f) (hh : Continuous h)
    (hb : ∀ x, |f x - h x| ≤ R) (μ : Population) :
    |populationMean f μ - populationMean h μ| ≤ R := by
  rw [populationMean, populationMean, ← integral_sub
    (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hh.integrable_of_hasCompactSupport (.of_compactSpace _)), ← Real.norm_eq_abs]
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
    (μ := (μ : Measure Signal)) (.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb x))

theorem Below.continuous {f : Signal → ℝ} (hf : Below k f) : Continuous f := by
  obtain ⟨a, c, h⟩ := hf
  rw [funext h]
  exact (continuous_finsetSum _ fun (j : Fin k) _ =>
    (continuous_power j.val).mul continuous_const).add continuous_const

theorem mean_radius_le {f h : Signal → ℝ} (hf : Continuous f) (hh : Below k h)
    (hb : ∀ x, |f x - h x| ≤ R) : decisionRadius k (populationMean f) ≤ R :=
  radius_le_of_approximation (continuous_populationMean hf) (fun _ _ => hh.equal)
    (mean_approximation hf hh.continuous hb)

theorem decisionRadius_antitone (hg : Continuous g) (h : j ≤ k) :
    decisionRadius k g ≤ decisionRadius j g := by
  obtain ⟨x, y, ha, he⟩ := decisionRadius_attained k hg
  have hb : MatchBelow j x y := fun _ hi => ha _ (hi.trans_le h)
  exact he.trans_le (hb.le_radius hg)

end Rati.SLT.DiscountProbe.FreshPanel
