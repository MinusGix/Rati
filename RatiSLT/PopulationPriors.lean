/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.ProbabilityBorel
import RatiSLT.AvailableMoments

/-! # Priors on populations

The evaluation σ-algebra on populations of signals is the Borel
σ-algebra of weak convergence. In particular, continuous decisions
and the probabilities of every panel outcome are measurable.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
variable {S : Schedule}
open MeasureTheory.LevyProkhorov
variable {g : Population → ℝ}

scoped instance populationBorel : BorelSpace Population := by
  refine Math.probability_borel_of_statistic (f := fun μ j => moment j μ)
    (continuous_pi fun j => continuous_moment j) (Measurable.of_eval fun j => ?_)
    (fun _ _ he => population_ext (fun j => congrFun he j))
  exact Math.measurable_probability_integral (measurable_subtype_coe.pow_const _)
    (power_integrable j)

def Schedule.family (S : Schedule) (i : ℕ) : LawFamily Population (S.Data i) where
  law := S.experiments i
  measurable a := (S.continuous_experiment i a).measurable

end Rati.SLT.DiscountProbe.FreshPanel
