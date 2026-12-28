/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Decision
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The decision cost of a product signal

Under independent uniform coordinates on [-1,1], integrate out either
coordinate at fixed product z. The conditional squared coordinate is
the logarithmic mean of 1 and z². We prove the equality of the integrals
against any continuous test function, avoiding conditional distributions
at null fibers. The formula extends continuously to zero and the endpoints.
-/

noncomputable section
namespace Rati.SLT.ProductDecision

open MeasureTheory Filter Set
open scoped Topology

/-- The logarithmic mean of 1 and z², written continuously at z = 0, ±1. -/
def cost (z : ℝ) := ∫ t in Ioc (0 : ℝ) 1, (z ^ 2) ^ t

private theorem power_bound (x : ℝ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (x ^ 2) ^ t ≤ max 1 (x ^ 2) := by
  rcases le_total (x ^ 2) 1 with h | h
  · exact (Real.rpow_le_one (sq_nonneg _) h ht.1.le).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_exponent_le h ht.2).trans
      ((Real.rpow_one _).le.trans (le_max_right _ _))

theorem continuous_cost : Continuous cost := by
  refine continuous_iff_continuousAt.mpr fun x =>
    continuousAt_of_dominated (F := fun z t : ℝ => (z ^ 2) ^ t)
      (bound := fun _ => max 1 (x ^ 2 + 1))
      (μ := volume.restrict (Ioc (0 : ℝ) 1)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun z => (by fun_prop : Measurable
      (fun t : ℝ => (z ^ 2) ^ t)).aestronglyMeasurable
  · have ht : ∀ᶠ z in 𝓝 x, z ^ 2 < x ^ 2 + 1 :=
      (continuousAt_id.pow 2).eventually (gt_mem_nhds (by change x ^ 2 < x ^ 2 + 1; linarith))
    filter_upwards [ht] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    rw [Real.norm_of_nonneg (by positivity)]
    exact (power_bound z ht').trans (max_le_max le_rfl hz.le)
  · exact (integrableOn_const (by simp)).mono_set Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (continuousAt_id.pow 2).rpow_const (Or.inr ht.1.le)

theorem cost_mem {z : ℝ} (hz : |z| ≤ 1) : cost z ∈ Icc (0 : ℝ) 1 := by
  have h : z ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hz 2
  refine ⟨integral_nonneg fun t => by positivity, ?_⟩
  have hu : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), ‖(z ^ 2) ^ t‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one (sq_nonneg _) h ht.1.le
  exact (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const hu).trans ?_
    norm_num [Measure.real, Real.volume_Ioc])

theorem cost_neg (z : ℝ) : cost (-z) = cost z := by simp only [cost, neg_sq]

@[simp] theorem cost_zero : cost 0 = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  rw [zero_pow (by decide : 2 ≠ 0), Real.zero_rpow ht.1.ne']

@[simp] theorem cost_one : cost 1 = 1 := by
  norm_num [cost, setIntegral_const, Measure.real, Real.volume_Ioc]

theorem log_mul_cost {z : ℝ} (hz : z ≠ 0) :
    Real.log z * cost z = (z ^ 2 - 1) / 2 := by
  have ht : 0 < z ^ 2 := sq_pos_of_ne_zero hz
  have h (t : ℝ) : HasDerivAt (fun s : ℝ => (z ^ 2) ^ s)
      (Real.log (z ^ 2) * (z ^ 2) ^ t) t := by
    simp only [Real.rpow_def_of_pos ht]
    have he := ((hasDerivAt_id' t).const_mul (Real.log (z ^ 2))).exp
    simpa only [mul_one, mul_comm (Real.exp _)] using he
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun t _ => h t)
    (Continuous.intervalIntegrable (by fun_prop (disch := exact Or.inl ht.ne')) _ _)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_const_mul,
    Real.rpow_one, Real.rpow_zero, Real.log_pow] at hi
  unfold cost
  norm_num at hi
  linarith only [hi]

theorem cost_eq {z : ℝ} (hz : z ≠ 0) (h : |z| ≠ 1) :
    cost z = (1 - z ^ 2) / (-2 * Real.log |z|) := by
  have hn : Real.log |z| ≠ 0 := by
    rw [Ne, Real.log_eq_zero]
    simp [h, abs_ne_zero.mpr hz, show |z| ≠ -1 by linarith [abs_nonneg z]]
  rw [eq_div_iff (mul_ne_zero (by norm_num) hn), Real.log_abs]
  linarith only [log_mul_cost hz]

theorem cost_strict {z : ℝ} (hz : z ≠ 0) (h : |z| < 1) : z ^ 2 < cost z ∧ cost z < 1 := by
  have ht : z ^ 2 < 1 := by
    nlinarith only [sq_abs z, abs_nonneg z, h]
  have hp := sq_pos_of_ne_zero hz
  have hl : 0 < -2 * Real.log |z| :=
    mul_pos_of_neg_of_neg (by norm_num) (Real.log_neg (abs_pos.mpr hz) h)
  have ha := Real.log_lt_sub_one_of_pos hp ht.ne
  have hb := Real.log_lt_sub_one_of_pos (inv_pos.mpr hp) (one_lt_inv₀ hp |>.mpr ht).ne'
  rw [Real.log_inv, Real.log_pow, Nat.cast_ofNat] at hb
  rw [Real.log_pow, Nat.cast_ofNat] at ha
  have hc := mul_lt_mul_of_pos_right hb hp
  rw [sub_mul, inv_mul_cancel₀ hp.ne'] at hc
  rw [cost_eq hz h.ne, lt_div_iff₀ hl, div_lt_iff₀ hl, Real.log_abs]
  constructor <;> linarith only [ha, hc]

private abbrev U := Icc (-1 : ℝ) 1

private def slice (F : ℝ → ℝ) (x : ℝ) := ∫ y in U, F (x * y)

variable {F : ℝ → ℝ}

private theorem continuous_slice (hF : Continuous F) : Continuous (slice F) := by
  have he : slice F = fun x => ∫ y in (-1 : ℝ)..1, F (x * y) := by
    ext x
    rw [slice, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc]
  rw [he]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun x y => F (x * y)) (by unfold Function.uncurry; fun_prop) continuous_const

private def primitive (F : ℝ → ℝ) (x : ℝ) := x * slice F x

private theorem derivative (hF : Continuous F) (x : ℝ) :
    HasDerivAt (primitive F) (F x + F (-x)) x := by
  let J y := ∫ t in (0 : ℝ)..y, F t
  have he : primitive F = fun y => J y - J (-y) := by
    ext y
    unfold primitive slice J
    rw [show U = Icc (-1 : ℝ) 1 by rfl, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.mul_integral_comp_mul_left, mul_neg_one, mul_one,
      sub_eq_add_neg, ← intervalIntegral.integral_symm 0 (-y), add_comm]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)).symm
  have hd (y) : HasDerivAt J (F y) y := intervalIntegral.integral_hasDerivAt_right
    (hF.intervalIntegrable _ _) (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt
  rw [he]
  simpa [Function.comp_def] using (hd x).fun_sub ((hd (-x)).comp x (hasDerivAt_id' x).neg)

/-- An antiderivative whose zero boundary values implement the
conditional expectation identity. -/
private def boundary (F : ℝ → ℝ) (x : ℝ) :=
  Real.log x * primitive (cost * F) x + (1 - x ^ 2) / 2 * primitive F x

private theorem continuous_boundary (hF : Continuous F) : Continuous (boundary F) := by
  have he : boundary F = fun x => (x * Real.log x) * slice (cost * F) x +
      (1 - x ^ 2) / 2 * (x * slice F x) := by
    ext; unfold boundary primitive; ring
  rw [he]
  exact (Real.continuous_mul_log.mul (continuous_slice (continuous_cost.mul hF))).add
    ((by fun_prop : Continuous (fun x : ℝ => (1 - x ^ 2) / 2)).mul
      (continuous_id'.mul (continuous_slice hF)))

private theorem boundary_deriv (hF : Continuous F) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (boundary F) (slice (cost * F) x - x ^ 2 * slice F x) x := by
  have h₁ := (Real.hasDerivAt_log hx).mul (derivative (continuous_cost.mul hF) x)
  have h₂ := ((((hasDerivAt_id' x).pow 2).const_sub 1).div_const 2).mul (derivative hF x)
  convert! h₁.add h₂ using 1
  simp only [primitive, Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub,
    pow_one, cost_neg,
    ← mul_assoc x⁻¹ x, inv_mul_cancel₀ hx, one_mul]
  have h := congrArg (· * (F x + F (-x))) (log_mul_cost hx)
  linarith only [h]

private theorem slice_integral (hF : Continuous F) :
    (∫ x in U, slice (cost * F) x) = ∫ x in U, x ^ 2 * slice F x := by
  have hc := continuous_slice (continuous_cost.mul hF)
  have hd : Continuous (fun x : ℝ => x ^ 2 * slice F x) :=
    (continuous_id'.pow 2).mul (continuous_slice hF)
  let G (x : ℝ) := slice (cost * F) x - x ^ 2 * slice F x
  have hg : Continuous G := hc.sub hd
  have h₁ : (∫ x in (-1 : ℝ)..0, G x) = boundary F 0 - boundary F (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      (continuous_boundary hF).continuousOn (fun _ hx => boundary_deriv hF hx.2.ne)
      (hg.intervalIntegrable _ _)
  have h₂ : (∫ x in (0 : ℝ)..1, G x) = boundary F 1 - boundary F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      (continuous_boundary hF).continuousOn (fun _ hx => boundary_deriv hF hx.1.ne')
      (hg.intervalIntegrable _ _)
  rw [← sub_eq_zero, ← integral_sub hc.integrableOn_Icc hd.integrableOn_Icc]
  change (∫ x in Icc (-1 : ℝ) 1, G x) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ 0)
      (hg.intervalIntegrable _ _), h₁, h₂]
  norm_num [boundary]

theorem iterated_integral (hF : Continuous F) :
    (∫ x in U, ∫ y in U, cost (x * y) * F (x * y)) =
    ∫ x in U, ∫ y in U, x ^ 2 * F (x * y) := by
  simp_rw [integral_const_mul]
  exact slice_integral hF

end Rati.SLT.ProductDecision
