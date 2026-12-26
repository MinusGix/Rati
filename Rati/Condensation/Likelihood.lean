/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Forecast
import Rati.Condensation.WordDensity

/-!
# Detecting redundant local distinctions from a table of ratios
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E X Y Z : Type} [Fintype E] (μ : Law E)

/-- Likelihood ratio of joint readings to independent readings.
The input worlds may differ, so the ratio covers unoccupied joint
cells as well. The two marginal masses are always positive. -/
def likelihood (f : E → X) (g : E → Y) (w v : E) : ℝ :=
  μ.mass (fun u => (f u,g u)) (f w,g v) / (μ.mass f (f w) * μ.mass g (g v))

theorem likelihood_swap (f : E → X) (g : E → Y) (w v : E) :
    μ.likelihood f g w v = μ.likelihood g f v w := by
  unfold likelihood
  rw [mul_comm]
  exact congrArg (· / _) (mass_congr (by simp [and_comm]))

theorem likelihood_posterior (f : E → X) (g : E → Y) (w v : E) :
    μ.likelihood f g w v = μ.posterior g f (f w) (g v) / μ.mass g (g v) := by
  rw [likelihood_swap,likelihood,posterior]
  ring

theorem likelihood_mean (f : E → X) (g : E → Y) (v : E) :
    μ.p.expect (fun w => μ.likelihood f g w v) = 1 := by
  have h := μ.posterior_mean g (g v) f
  simp only [ProbDist.expect,likelihood_posterior,← mul_div_assoc,← Finset.sum_div]
  exact (congrArg (· / μ.mass g (g v)) h).trans (div_self (μ.mass_pos g v).ne')

theorem likelihood_row_iff (f : E → X) (g : E → Y) (a b : E) :
    μ.likelihood f g a = μ.likelihood f g b ↔
      μ.posterior g f (f a) = μ.posterior g f (f b) := by
  constructor
  · intro eq
    funext z
    by_cases hit : ∃ v, g v = z
    · obtain ⟨v,rfl⟩ := hit
      have h := congrFun eq v
      rw [likelihood_posterior,likelihood_posterior] at h
      exact (div_left_inj₀ (μ.mass_pos g v).ne').mp h
    simp [posterior,mass,not_exists.mp hit]
  intro eq
  funext v
  rw [likelihood_posterior,likelihood_posterior,eq]

/-- Merging identical rows preserves the entire matrix of likelihood
ratios. The reading may carry an arbitrary amount of extra detail. -/
theorem likelihood_merge {f : E → X} {g : E → Y} {z : E → Z}
    (small : Function.FactorsThrough z f)
    (rows : Function.FactorsThrough (μ.likelihood f g) z) :
    μ.likelihood f g = μ.likelihood z g := by
  have eq := μ.given_eq_of_read g small fun b a v h =>
    congrFun ((μ.likelihood_row_iff f g a v).mp (rows h)) b
  have tie := (μ.given_eq_iff_posterior g small).mp eq
  funext w v
  rw [likelihood_posterior,likelihood_posterior,tie]

end Rati.Condensation.Law
