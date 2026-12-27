/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ConditionalExperiment
import Rati.Condensation.DensityBound

/-!
# The value of a finite experiment is an average of posterior scores
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

open Rati.Math

variable {X F S A : Type} [Fintype X] [Fintype F] [Fintype S] [Fintype A] [Nonempty A]
  {μ : Law X} {ν : Law F} {p : F → X} (h : ν.Push μ p) (s : F → S)

/-- The rows of the given payoff table may include a prior
different from the one used to form the posteriors. -/
def posteriorValue (μ : Law X) (u : X → A → ℝ) (v : X → ℝ) :=
  finMax fun a => ∑ x, v x * (u x a / μ.p x)

theorem Push.observe_column (u : X → A → ℝ) (b : S) :
    (finMax fun a => ∑ x, h.observe s x b * u x a) =
      ν.mass s b * μ.posteriorValue u (ν.posterior p s b) := by
  rw [posteriorValue,← finMax_mul_nonneg (ν.mass_nonneg s b)]
  apply congrArg finMax
  funext a
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc,posterior_weight,h.observe_apply]
  ring

theorem Push.observe_optimum (u : X → A → ℝ) :
    (h.observe s).optimum u =
      ν.p.expect (fun a => μ.posteriorValue u (ν.posterior p s (s a))) := by
  rw [Channel.optimum_sum]
  simp_rw [h.observe_column]
  exact ν.group_on s Finset.univ (fun _ => Finset.mem_univ _)
    (fun b => μ.posteriorValue u (ν.posterior p s b))

/-- The new signal y recovers every decision available from s
if their posterior laws agree at each outcome. -/
theorem Push.dominates_of_posterior {Y : Type} [Fintype Y] (y : F → Y)
    (m : ∀ a, ν.posterior p s (s a) = ν.posterior p y (y a)) :
    (h.observe y).BlackwellDominates (h.observe s) := by
  have : Nonempty S := ν.nonempty.map s
  apply Channel.blackwell_optimum_iff.mpr
  intro u
  rw [h.observe_optimum,h.observe_optimum]
  exact le_of_eq (ν.p.expect_congr fun a => congrArg (μ.posteriorValue u) (m a))

end Rati.Condensation.Law
