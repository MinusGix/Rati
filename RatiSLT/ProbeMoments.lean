/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScoreTails
import RatiSLT.ProbeExpectation
import RatiSLT.MomentEnvelope

/-!
# Joint tails of the data and a posterior draw

Use a fraction of the posterior exponential tilt to absorb the score
fluctuations. After averaging over the data this gives a uniform exponential
moment for squared signal error times the information scale. The same
bound controls every positive moment and posterior tail probabilities.
-/

noncomputable section
namespace Rati.SLT

open Rati.Learning SingularLearningTheory MeasureTheory Filter
open scoped ENNReal

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W}
  {g f : W → ℝ} {l m : ℝ}

namespace DiscountProbe
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {u : ℝ}

theorem meanCost_const_mul (μ : Measure W) (S : Set W) (g f : W → ℝ) (d : ι → ℝ) (u c : ℝ) :
    meanCost μ S (fun w => c * g w) f d u = c * meanCost μ S g f d u := by
  unfold meanCost designCost
  simp_rw [posteriorMean_const_mul, ProbDist.expect_const_mul]

/-- This deterministic statement is also useful when the choice of probe
depends on earlier outcomes. No sampling assumption appears in the bound. -/
theorem designCost_envelope (hu : |u| ≤ 1)
    (h : HasLLCExponentsOn μ S (fun w => (f w - u) ^ 2) l m) (hS : MeasurableSet S)
    (hμ : μ S ≠ ⊤) (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) :
    ∃ A > (0 : ℝ), ∀ {I : Type*} [Fintype I] (d : I → ℝ), (∀ i, |d i| ≤ 1) →
      ∀ g : W → ℝ, Measurable g →
      (∀ w ∈ S, 0 ≤ g w ∧ g w ≤ Real.exp
        (curvature ^ 2 / 16 * ((2 + strength d) * (f w - u) ^ 2))) →
      ∀ x : I → Bool, designCost μ S g f d x ≤
        A * Real.exp (score d u x ^ 2 / (4 * (2 + strength d))) := by
  have hk := curvature_pos
  obtain ⟨a, ha, he⟩ := uniform_fractional_envelope h hS hμ (by fun_prop)
    (fun _ _ => sq_nonneg _) (by positivity : 0 < curvature / 2)
    (by positivity : 0 < 1/2 + curvature / 2)
  refine ⟨a * Real.exp (4 * curvature ^ 2), by positivity, ?_⟩
  intro I _ d hd g hg hg' x
  let t := 2 + strength d
  have ht : 2 ≤ t := le_add_of_nonneg_right (strength_nonneg d)
  have ht₀ : 0 < t := by linarith
  let M := score d u x ^ 2 / t
  let D := M / (2 * curvature) + 8 * curvature
  have hs : score d u x ^ 2 ≤ M * (2 + strength d) :=
    le_of_eq (div_mul_cancel₀ _ ht₀.ne').symm
  have hc := he t ht D (curvature / 4)
    ⟨by positivity, by linarith [curvature_le_half]⟩
    (fun w => likelihood d x (f w) / likelihood d x u) g
    ((measurable_likelihood hf d x).div_const _) hg
    (fun w hw => likelihood_bounds hd hu hs (hb w hw)) (fun w hw => by
      rw [show curvature / 4 * (curvature / 2 / 2) = curvature ^ 2 / 16 by ring]
      exact hg' w hw)
  simp only [show ∀ v, likelihood d x v / likelihood d x u =
    (likelihood d x u)⁻¹ * likelihood d x v from fun _ => div_eq_inv_mul _ _] at hc
  rw [posteriorMean_scale (inv_ne_zero (likelihood_pos d x u).ne')] at hc
  refine hc.trans_eq ?_
  rw [mul_assoc a, ← Real.exp_add]
  congr 2
  change 2 * (curvature / 4) * D = 4 * curvature ^ 2 + score d u x ^ 2 / (4 * t)
  unfold D M
  field_simp
  ring

theorem meanCost_envelope (hu : |u| ≤ 1)
    (h : HasLLCExponentsOn μ S (fun w => (f w - u) ^ 2) l m) (hS : MeasurableSet S)
    (hμ : μ S ≠ ⊤) (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) :
    ∃ A > (0 : ℝ), ∀ {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ),
      (∀ i, |d i| ≤ 1) → ∀ g : W → ℝ, Measurable g →
      (∀ w ∈ S, 0 ≤ g w ∧ g w ≤ Real.exp
        (curvature ^ 2 / 16 * ((2 + strength d) * (f w - u) ^ 2))) →
      meanCost μ S g f d u ≤ A := by
  obtain ⟨a, ha, he⟩ := designCost_envelope hu h hS hμ hf hb
  refine ⟨a * Real.sqrt 2, by positivity, ?_⟩
  intro I _ _ d hd g hg hg'
  have hc := (probeChannel d u).expect_mono (he d hd g hg hg')
  rw [ProbDist.expect_const_mul] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (score_exp_square d u) ha.le)

/-- An exponential tail under the joint law of data and posterior draw.
Averaging the posterior probability of the event includes atypical
action records as well as the typical ones. -/
theorem mean_signal_tail (hu : |u| ≤ 1)
    (h : HasLLCExponentsOn μ S (fun w => (f w - u) ^ 2) l m) (hS : MeasurableSet S)
    (hμ : μ S ≠ ⊤) (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) :
    ∃ A > (0 : ℝ), ∀ {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ),
      (∀ i, |d i| ≤ 1) → ∀ z : ℝ,
      meanCost μ S ({w | z ≤ (2 + strength d) * (f w - u) ^ 2}.indicator (fun _ => 1)) f d u ≤
        A * Real.exp (-(curvature ^ 2 / 16 * z)) := by
  obtain ⟨a, ha, he⟩ := meanCost_envelope hu h hS hμ hf hb
  refine ⟨a, ha, ?_⟩
  intro I _ _ d hd z
  let E := {w | z ≤ (2 + strength d) * (f w - u) ^ 2}
  let L := Real.exp (curvature ^ 2 / 16 * z)
  have hm : MeasurableSet E := measurableSet_le measurable_const (by fun_prop)
  have hi := he d hd (fun w => L * E.indicator (fun _ => 1) w)
    (measurable_const.mul (measurable_const.indicator hm)) (fun w _ => by
      by_cases hw : w ∈ E
      · rw [Set.indicator_of_mem hw, mul_one]
        exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hw (by positivity))⟩
      · rw [Set.indicator_of_notMem hw, mul_zero]
        exact ⟨le_rfl, (Real.exp_pos _).le⟩)
  rw [meanCost_const_mul] at hi
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hi

theorem rpow_le_exp {r c : ℝ} (hr : 0 ≤ r) (hc : 0 < c) :
    ∃ B > (0 : ℝ), ∀ x ≥ (0 : ℝ), x ^ r ≤ B * Real.exp (c * x) :=
  rpow_bound_exp hr hc

/-- All moments have the matching inverse-power order in expectation.
The exponent need not be integral. -/
theorem mean_signal_power_bounds {r : ℝ} (hr : 0 ≤ r) (hu : |u| ≤ 1)
    (h : HasLLCExponentsOn μ S (fun w => (f w - u) ^ 2) l m) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ),
      (∀ i, |d i| ≤ 1) →
      let L := meanCost μ S (fun w => ((f w - u) ^ 2) ^ r) f d u
      a * (2 + strength d) ^ (-r) ≤ L ∧ L ≤ b * (2 + strength d) ^ (-r) := by
  obtain ⟨a, ha, hlo⟩ := mean_signal_power_lower hr hu h hl hS hμ hf hb
  obtain ⟨A, hA, he⟩ := meanCost_envelope hu h hS hμ hf hb
  have hk := curvature_pos
  obtain ⟨B, hB, hpow⟩ := rpow_le_exp hr (by positivity : 0 < curvature ^ 2 / 16)
  refine ⟨a, ha, B * A, by positivity, ?_⟩
  intro I _ _ d hd
  refine ⟨hlo d hd, ?_⟩
  let t := 2 + strength d
  have ht : 0 < t := by unfold t; have := strength_nonneg d; linarith
  have hupp := he d hd (fun w => (t ^ r / B) * ((f w - u) ^ 2) ^ r) (by fun_prop)
    (fun w _ => by
      refine ⟨by positivity, ?_⟩
      rw [div_mul_eq_mul_div, ← Real.mul_rpow ht.le (sq_nonneg _), div_le_iff₀ hB, mul_comm _ B]
      exact hpow _ (mul_nonneg ht.le (sq_nonneg _)))
  rw [meanCost_const_mul, div_mul_eq_mul_div, div_le_iff₀ hB] at hupp
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht r),
    mul_comm, mul_comm B A]
  exact hupp

end DiscountProbe
end Rati.SLT
