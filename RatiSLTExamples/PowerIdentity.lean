/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PowerPriors
import RatiSLTExamples.ProductRecovery
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# An exact identity on product fibers

The vector field (x, -y) is tangent to xy = constant. Multiplying by
(1-x²)(1-y²) kills the boundary term. Integration by parts then relates
the two posterior moments without differentiating the data law in n.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe

open MeasureTheory Filter Set ProbeRates
open scoped ENNReal Topology

variable {p q : ℝ} {F G : ℝ → ℝ}

theorem continuous_powerWeight (hp : 0 ≤ p) (hq : 0 ≤ q) : Continuous (powerWeight p q) := by
  exact (((continuous_apply (0 : Fin 2) (A := fun _ => ℝ)).abs).rpow_const
    (fun _ => Or.inr hp)).mul ((continuous_apply 1).abs.rpow_const (fun _ => Or.inr hq))

theorem compact_box : IsCompact box :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem integrable_power (hp : 0 ≤ p) (hq : 0 ≤ q) {f : W → ℝ} (hf : Continuous f) :
    IntegrableOn (fun w => powerWeight p q w * f w) box :=
  ((continuous_powerWeight hp hq).mul hf).continuousOn.integrableOn_compact compact_box

theorem power_integral_pos (hp : 0 ≤ p) (hq : 0 ≤ q) {f : W → ℝ}
    (hf : Continuous f) (hpos : ∀ w, 0 < f w) : 0 < ∫ w in box, powerWeight p q w * f w := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall (fun w => mul_nonneg (powerWeight_nonneg _ _ _) (hpos w).le))
    (integrable_power hp hq hf)]
  let S : Set W := Set.univ.pi fun _ => Icc (1/2 : ℝ) 1
  have hS : 0 < volume S := by
    change 0 < (Measure.pi fun _ : Fin 2 => volume) S
    rw [show S = Set.univ.pi (fun _ => Icc (1/2 : ℝ) 1) by rfl, Measure.pi_pi]
    norm_num [Fin.prod_univ_two, Real.volume_Icc]
    positivity
  refine hS.trans_le (measure_mono fun w hw => ⟨?_, ?_⟩)
  · have hx : 0 < w 0 := lt_of_lt_of_le (by norm_num) (hw 0 (mem_univ _)).1
    have hy : 0 < w 1 := lt_of_lt_of_le (by norm_num) (hw 1 (mem_univ _)).1
    exact (mul_pos (show 0 < powerWeight p q w by unfold powerWeight; positivity) (hpos w)).ne'
  · intro i hi
    exact Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ 1/2) le_rfl (hw i hi)

private theorem radial_deriv (hp : 0 ≤ p) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t * |t| ^ p) ((p+1) * |x| ^ p) x := by
  by_cases hx : x = 0
  · subst x
    rcases hp.eq_or_lt with rfl | h
    · simpa using hasDerivAt_id' (0:ℝ)
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hc : Continuous (fun t : ℝ => |t| ^ p) :=
      continuous_id'.abs.rpow_const (fun _ => Or.inr hp)
    rw [abs_zero, Real.zero_rpow h.ne', mul_zero, mul_zero]
    have ht : Tendsto (fun t : ℝ => |t| ^ p) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Real.zero_rpow h.ne'] using
        (hc.continuousAt (x := 0)).continuousWithinAt (s := {0}ᶜ) |>.tendsto
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp [ht']
  have ha := (abs_pos.mpr hx).ne'
  have hd := (hasDerivAt_id' x).mul
    ((hasDerivAt_abs hx).rpow_const (p := p) (Or.inl ha))
  have hs : (SignType.sign x : ℝ) * x = |x| := by
    rcases lt_or_gt_of_ne hx with h | h
    · simp [sign_neg h, abs_of_neg h]
    · simp [sign_pos h, abs_of_pos h]
  convert hd using 1
  rw [Real.rpow_sub_one ha]
  field_simp
  linear_combination -p * hs

/-- Vertical flux derivative, including the likelihood derivative G. -/
private def vertical (p q : ℝ) (F G : ℝ → ℝ) (x y : ℝ) :=
  |x| ^ p * |y| ^ q * (1 - x^2) *
    (((q+1) * (1 - y^2) - 2 * y^2) * F (x*y) + (x*y) * (1 - y^2) * G (x*y))

private theorem vertical_continuous (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hf : Continuous F) (hg : Continuous G) :
    Continuous (Function.uncurry (vertical p q F G)) := by
  unfold Function.uncurry vertical
  fun_prop (disch := first | exact Or.inr hp | exact Or.inr hq)

private def flux (p q : ℝ) (F : ℝ → ℝ) (x y : ℝ) :=
  |x| ^ p * (1 - x^2) * (y * |y| ^ q) * (1 - y^2) * F (x*y)

private theorem flux_deriv (p : ℝ) (hq : 0 ≤ q)
    (hF : ∀ v, HasDerivAt F (G v) v) (x y : ℝ) :
    HasDerivAt (flux p q F x) (vertical p q F G x y) y := by
  have h₁ := (radial_deriv hq y).const_mul (|x| ^ p * (1 - x^2))
  have h₂ := ((hasDerivAt_id' y).pow 2).const_sub 1
  have h₃ := (hF (x*y)).comp y ((hasDerivAt_id' y).const_mul x)
  convert! (h₁.mul h₂).mul h₃ using 1
  simp only [vertical, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply, Pi.mul_apply,
    Function.comp_apply]
  ring

private theorem vertical_zero (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hF : ∀ v, HasDerivAt F (G v) v) (hg : Continuous G) :
    (∫ w in box, vertical p q F G (w 0) (w 1)) = 0 := by
  have hf := continuous_iff_continuousAt.mpr (fun v => (hF v).continuousAt)
  rw [(box_integrals _ (vertical_continuous hp hq hf hg)).1]
  suffices h : ∀ x, (∫ y in Icc (-1:ℝ) 1, vertical p q F G x y) = 0 by
    simp_rw [h, integral_zero]
  intro x
  have hc : Continuous (vertical p q F G x) := by
    unfold vertical
    fun_prop (disch := exact Or.inr hq)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => flux_deriv p hq hF x y)
      (hc.intervalIntegrable _ _)]
  norm_num [flux]

private theorem vertical_integrable (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hf : Continuous F) (hg : Continuous G) (i j : Fin 2) :
    IntegrableOn (fun w => vertical p q F G (w i) (w j)) box := by
  refine ContinuousOn.integrableOn_compact compact_box (Continuous.continuousOn ?_)
  unfold vertical
  fun_prop (disch := first | exact Or.inr hp | exact Or.inr hq)

private theorem flux_difference (p q : ℝ) (F G : ℝ → ℝ) (w : W) :
    vertical p q F G (w 0) (w 1) - vertical q p F G (w 1) (w 0) =
    (p-q+2) * (powerWeight p q w * (w 0 ^ 2 * F (w 0 * w 1))) -
      (p-q) * (powerWeight p q w * F (w 0 * w 1)) -
      ((2-(p-q)) * (powerWeight p q w * (w 1 ^ 2 * F (w 0 * w 1))) +
        (p-q) * (powerWeight p q w * (base w * F (w 0 * w 1)))) := by
  unfold vertical powerWeight base
  rw [mul_comm (w 1) (w 0)]
  ring

/-- The posterior expectation for an arbitrary likelihood of the product. -/
def productMean (p q : ℝ) (F : ℝ → ℝ) (g : W → ℝ) :=
  posteriorMean (powerPrior p q) box g fun w => F (w 0 * w 1)

theorem productMean_swap (p q : ℝ) (F : ℝ → ℝ) :
    productMean p q F (fun w => w 1 ^ 2) = productMean q p F (fun w => w 0 ^ 2) := by
  unfold productMean posteriorMean
  refine congrArg₂ (fun a b : ℝ => a / b) ?_ (powerPrior_same_evidence p q F)
  apply powerPrior_swap
  intro v w h₀ h₁
  dsimp
  rw [h₀, h₁, mul_comm (w 1) (w 0)]

/-- Write X, Y and M for the posterior means of x², y² and (xy)².
Then (d+2)X = d + (2-d)Y + dM, where d = p-q. This is exact for
every positive continuously differentiable likelihood of xy. -/
theorem productMean_identity (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hF : ∀ v, HasDerivAt F (G v) v) (hg : Continuous G) (hn : ∀ v, 0 < F v) :
    (p-q+2) * productMean p q F (fun w => w 0 ^ 2) =
      (p-q) + (2-(p-q)) * productMean p q F (fun w => w 1 ^ 2) +
      (p-q) * productMean p q F base := by
  have hf := continuous_iff_continuousAt.mpr (fun v => (hF v).continuousAt)
  have hc : Continuous (fun w : W => F (w 0 * w 1)) := by fun_prop
  have hd := power_integral_pos hp hq hc (fun _ => hn _)
  have hz := vertical_zero hp hq hF hg
  have hz' : (∫ w in box, vertical q p F G (w 1) (w 0)) = 0 := by
    rw [← vertical_zero hq hp hF hg]
    apply integral_swap
    intro v w h₀ h₁
    rw [h₀, h₁]
  have he := sub_eq_zero.mpr (hz.trans hz'.symm)
  rw [← integral_sub (vertical_integrable hp hq hf hg 0 1)
    (vertical_integrable hq hp hf hg 1 0)] at he
  simp_rw [flux_difference] at he
  have hi := integrable_power hp hq hc
  have ix := integrable_power hp hq (
    (show Continuous (fun w : W => w 0 ^ 2) by fun_prop).fun_mul hc)
  have iy := integrable_power hp hq (
    (show Continuous (fun w : W => w 1 ^ 2) by fun_prop).fun_mul hc)
  have im := integrable_power hp hq ((show Continuous base by unfold base; fun_prop).fun_mul hc)
  rw [integral_sub, integral_sub (ix.const_mul _) (hi.const_mul _),
    integral_add (iy.const_mul _) (im.const_mul _)] at he
  · simp_rw [integral_const_mul] at he
    simp only [productMean, posteriorMean, powerPrior_integral]
    have divide {D X Y M : ℝ} (hD : 0 < D)
        (h : (p-q+2)*X - (p-q)*D - ((2-(p-q))*Y + (p-q)*M) = 0) :
        (p-q+2)*(X/D) = (p-q) + (2-(p-q))*(Y/D) + (p-q)*(M/D) := by
      field_simp
      linarith only [h]
    exact divide hd he
  · exact (ix.const_mul (p-q+2)).sub (hi.const_mul (p-q))
  · exact (iy.const_mul (2-(p-q))).add (im.const_mul (p-q))

/-- The two priors agree on all posterior predictions of the product. -/
theorem productMean_same_predictions (p q : ℝ) (F g : ℝ → ℝ) :
    productMean p q F (fun w => g (w 0 * w 1)) = productMean q p F (fun w => g (w 0 * w 1)) :=
  congrArg₂ (fun a b : ℝ => a / b) (powerPrior_same_evidence p q (fun v => g v * F v))
    (powerPrior_same_evidence p q F)

theorem productMean_base_bounds (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hf : Continuous F) (hn : ∀ v, 0 < F v) :
    0 ≤ productMean p q F base ∧ productMean p q F base ≤ productMean p q F (fun w => w 1 ^ 2) := by
  have hc : Continuous (fun w : W => F (w 0 * w 1)) := by fun_prop
  have hd := power_integral_pos hp hq hc (fun _ => hn _)
  simp only [productMean, posteriorMean, powerPrior_integral]
  refine ⟨div_nonneg (integral_nonneg fun w =>
    mul_nonneg (powerWeight_nonneg _ _ _) (mul_nonneg
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hn _).le)) hd.le, ?_⟩
  refine div_le_div_of_nonneg_right (setIntegral_mono_on
    (integrable_power hp hq (by unfold base; fun_prop)) (integrable_power hp hq (by fun_prop))
    box_measurable ?_) hd.le
  intro w hw
  have hx : w 0 ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le hw 0) 2
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) hx) (hn _).le)
    (powerWeight_nonneg _ _ _)

/-- A deterministic comparison. If d=p-q is nonnegative, learning y
controls the error in predicting the limiting mean squared reward. -/
theorem productMean_error (hq : 0 ≤ q) (h : q ≤ p)
    (hF : ∀ v, HasDerivAt F (G v) v) (hg : Continuous G) (hn : ∀ v, 0 < F v) :
    |productMean p q F (fun w => w 0 ^ 2) - (p-q)/(p-q+2)| ≤
      productMean q p F (fun w => w 0 ^ 2) := by
  have he := productMean_identity (hq.trans h) hq hF hg hn
  obtain ⟨hm, hym⟩ := productMean_base_bounds (hq.trans h) hq
    (continuous_iff_continuousAt.mpr fun v => (hF v).continuousAt) hn
  rw [← productMean_swap p q F]
  have hb : 0 < p-q+2 := by linarith
  have h₁ := mul_nonneg (sub_nonneg.mpr h) hm
  have h₂ := mul_le_mul_of_nonneg_left hym (sub_nonneg.mpr h)
  rw [abs_le]
  constructor <;> field_simp <;> linarith only [he, h₁, h₂, hm, hym]

end Rati.SLT.DiscountProbe
