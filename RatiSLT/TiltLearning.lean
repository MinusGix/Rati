/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TiltRule

/-! # Learning from a small priced Laplace integral

One sequence of data rules works for all priors whose
priced Laplace integrals vanish faster than a common
cutoff. For a single prior one may choose the cutoff
after computing that integral.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

namespace PricedChoice

variable {W : Type*} [MeasurableSpace W] [TopologicalSpace W] [OpensMeasurableSpace W]
    [CompactSpace W] [MeasurableSingletonClass W] (D : PricedChoice W)
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {π : Measure W} [IsProbabilityMeasure π] {C : ℕ → ℝ}
    {d : ∀ n, Y n → ProbDist Bool ℝ} {s : ℝ}
variable {T a : ℕ → ℝ} {K : W → ℝ} {r L : ℝ}
open Real (exp exp_pos exp_le_one_iff sqrt sqrt_pos sq_sqrt)

/-- A deterministic upper bound on the cost of errors before the cutoff. -/
def dampedCost (C T : ℕ → ℝ) (K : W → ℝ) (r : ℝ) (n : ℕ) (w : W) :=
  C n * D.costly w * exp (-(r * T n * K w))

def pricedLaplace (π : Measure W) (C T : ℕ → ℝ) (K : W → ℝ) (r : ℝ) (n : ℕ) :=
  ∫ w, D.dampedCost C T K r n w ∂π

omit [CompactSpace W] [OpensMeasurableSpace W] [MeasurableSingletonClass W] in
omit [MeasurableSpace W] in
theorem dampedCost_nonneg {n : ℕ} (hc : 0 ≤ C n) (w : W) : 0 ≤ D.dampedCost C T K r n w :=
  mul_nonneg (mul_nonneg hc (D.costly_nonneg w)) (exp_pos _).le

omit [MeasurableSingletonClass W] in
theorem dampedCost_integrable (π : Measure W) [IsProbabilityMeasure π] (hk : Measurable K)
    (hn : ∀ w, 0 ≤ K w) (hr : 0 < r) {n : ℕ} (ht : 0 ≤ T n) :
    Integrable (D.dampedCost C T K r n) π := by
  have hb := D.costly_continuous.integrable_of_hasCompactSupport
    (μ := π) (.of_compactSpace _)
  have hm := D.costly_continuous.measurable
  refine (hb.const_mul (C n)).abs.mono' (by unfold dampedCost; fun_prop) ?_
  filter_upwards with w
  rw [dampedCost, Real.norm_eq_abs, abs_mul _ (exp _), Real.abs_exp]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg hr.le ht) (hn w))))

omit [OpensMeasurableSpace W] [MeasurableSingletonClass W] [CompactSpace W] in
theorem expense_le_dampedCost {n : ℕ} (hc : 0 ≤ C n)
    (hu : ∀ w, (P n).uptake (d n) w ≤ exp (-(r * T n * K w)) / a n) (w : W) :
    D.expense (P n) (d n) (C n) w ≤ D.dampedCost C T K r n w / a n := by
  rw [expense, dampedCost, ← mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hu w) (mul_nonneg hc (D.costly_nonneg w))

theorem rules_of_laplace (he : EndpointScale P D.endpoint K T) (hr : 0 < r)
    (hc : Tendsto C atTop atTop) (ha : ∀ᶠ n in atTop, 0 < a n) (ht : Tendsto a atTop (𝓝 0)) :
    ∃ d : ∀ n, Y n → ProbDist Bool ℝ, ∀ (π : Measure W) [IsProbabilityMeasure π],
      Tendsto (fun n => D.pricedLaplace π C T K r n / a n) atTop (𝓝 0) →
      Tendsto (fun n => D.ruleRisk (P n) π (d n) (C n)) atTop (𝓝 0) := by
  obtain ⟨q, hq, hu⟩ := he.rules hr ha ht
  refine ⟨q, fun π _ hv => D.learning_of_use π hc hq ?_⟩
  have hh := hc.eventually (eventually_ge_atTop 0)
  refine squeeze_zero' (hh.mono fun n hn => mul_nonneg hn (D.weightedUse_nonneg _ _ _)) ?_ hv
  filter_upwards [hh, hu, he.grows.eventually (eventually_ge_atTop 0)] with n hn h hn'
  rw [← D.expense_integral, pricedLaplace, ← integral_div]
  exact integral_mono (D.expense_integrable _ _ _ _)
    ((D.dampedCost_integrable _ he.measurable he.nonneg hr hn').div_const _)
    (D.expense_le_dampedCost (P := P) (d := q) hn h)

theorem optimal_of_laplace (he : EndpointScale P D.endpoint K T) (hr : 0 < r)
    (hc : Tendsto C atTop atTop)
    (hl : Tendsto (D.pricedLaplace π C T K r) atTop (𝓝 0)) :
    Tendsto (fun n => (P n).optimalRisk π (D.regret (C n))) atTop (𝓝 0) := by
  let F := D.pricedLaplace π C T K r
  let a (n : ℕ) := sqrt (F n) + 1 / ((n : ℝ) + 1)
  have ha (n) : 0 < a n := by unfold a; positivity
  have ht : Tendsto a atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, add_zero] using hl.sqrt.add tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨q, hq⟩ := D.rules_of_laplace he hr hc (.of_forall ha) ht
  apply D.optimal_of_rule (d := q)
  apply hq
  have hn : ∀ᶠ n in atTop, 0 ≤ F n :=
    (hc.eventually (eventually_ge_atTop 0)).mono fun n h => integral_nonneg (D.dampedCost_nonneg h)
  have hh := hl.sqrt
  rw [Real.sqrt_zero] at hh
  refine squeeze_zero' (hn.mono fun n h => div_nonneg h (ha n).le) ?_ hh
  filter_upwards [hn] with n hu
  change F n / a n ≤ sqrt (F n)
  rw [div_le_iff₀ (ha n)]
  exact (sq_sqrt hu).symm.le.trans (by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))

end PricedChoice

end Rati.SLT.LawFamily
