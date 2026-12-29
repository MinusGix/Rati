/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PriorPerturbation
import RatiSLT.TiltLearning
import RatiSLT.Uniform

/-! # Learning for reweighted mixtures

The priced Laplace integral is linear in the prior. A common
upper bound on the component integrals and convergence for
each component give learning for all the reweightings.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

namespace PricedChoice

variable {W : Type*} [MeasurableSpace W] [TopologicalSpace W] [OpensMeasurableSpace W]
    [CompactSpace W] (D : PricedChoice W)
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {π : Measure W} [IsProbabilityMeasure π] {C : ℕ → ℝ}
    {d : ∀ n, Y n → ProbDist Bool ℝ} {s : ℝ}
variable {T a : ℕ → ℝ} {K : W → ℝ} {r L : ℝ}
open Real (exp exp_pos exp_le_one_iff sqrt sqrt_pos sq_sqrt)
open SingularLearningTheory
variable {l m : ℝ} {ρ : ℕ → ProbabilityMeasure W}

omit [CompactSpace W] [IsProbabilityMeasure π] in
theorem pricedLaplace_eq (C T : ℕ → ℝ) (K : W → ℝ) (n : ℕ) :
    D.pricedLaplace π C T K 1 n =
      C n * laplaceIntegral (weightedPrior π D.costly) univ K (T n) := by
  rw [pricedLaplace, laplaceIntegral, setIntegral_univ, weightedPrior,
    integral_withDensity_eq_integral_toReal_smul D.costly_continuous.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  simp only [dampedCost, smul_eq_mul, one_mul, ENNReal.toReal_ofReal (D.costly_nonneg _),
    mul_assoc]

theorem pricedLaplace_upper (hv : HasLLCExponentsOn (weightedPrior π D.costly) univ K l m)
    (hk : Measurable K) (hn : ∀ w, 0 ≤ K w)
    (ht : Tendsto T atTop atTop) (hc : ∀ᶠ n in atTop, 0 ≤ C n) :
    ∃ b > (0 : ℝ), ∀ᶠ n in atTop,
      D.pricedLaplace π C T K 1 n ≤ b * (C n * laplaceScale l m (T n)) := by
  let _ := (BoundedReport.of_continuous D.costly_continuous).finite_weight (π := π)
  obtain ⟨_, _, b, hb, hu⟩ := uniform_laplace_bounds hv MeasurableSet.univ
    (measure_ne_top _ _) hk (fun w _ => hn w)
  refine ⟨b, hb, ?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop 2), hc] with n h₁ h₂
  rw [pricedLaplace_eq, mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (hu _ h₁).2 h₂

theorem geometric_laplace (hk : Measurable K) (hn : ∀ w, 0 ≤ K w)
    (ht : Tendsto T atTop atTop) (hr : 0 < r)
    (hs : ∀ j, Tendsto (D.pricedLaplace (ρ j : Measure W) C T K r) atTop (𝓝 0))
    (hb : ∃ b : ℝ, ∀ᶠ n in atTop, ∀ j, |D.pricedLaplace (ρ j : Measure W) C T K r n| ≤ b) :
    Tendsto (D.pricedLaplace (geometricMixture ρ : Measure W) C T K r) atTop (𝓝 0) :=
  geometric_limit ρ (F := D.dampedCost C T K r)
    ((ht.eventually (eventually_ge_atTop 0)).mono fun _ h =>
      D.dampedCost_integrable _ hk hn hr h) hs hb

theorem reweighted_laplace (hk : Measurable K) (hn : ∀ w, 0 ≤ K w)
    (ht : Tendsto T atTop atTop) (hr : 0 < r)
    (hs : ∀ j, Tendsto (D.pricedLaplace (ρ j : Measure W) C T K r) atTop (𝓝 0))
    (hb : ∃ b : ℝ, ∀ᶠ n in atTop, ∀ j, |D.pricedLaplace (ρ j : Measure W) C T K r n| ≤ b)
    (f : ℕ → ℕ) (t : unitInterval) :
    Tendsto (D.pricedLaplace (reweighted ρ f t : Measure W) C T K r) atTop (𝓝 0) := by
  have h := D.geometric_laplace hk hn ht hr hs hb
  obtain ⟨b, hu⟩ := hb
  have h' := D.geometric_laplace (ρ := ρ ∘ f) hk hn ht hr
    (fun j => hs (f j)) ⟨b, hu.mono fun n h j => h (f j)⟩
  have hh := (h.const_mul (1 - t.val)).add (h'.const_mul t.val)
  rw [mul_zero, mul_zero, add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [ht.eventually (eventually_ge_atTop 0)] with n h₀
  exact (reweighted_integral ρ f t (g := D.dampedCost C T K r n)
    (fun σ => D.dampedCost_integrable (σ : Measure W) hk hn hr h₀)).symm

end PricedChoice

end Rati.SLT.LawFamily
