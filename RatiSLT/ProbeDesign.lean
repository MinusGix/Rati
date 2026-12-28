/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DiscountProbe
import RatiSLT.Empirical
import Mathlib.Probability.Moments.Variance

/-!
# Changing the demonstrator's discount over a sample

A finite design d assigns each independent binary action i a known multiplier
dᵢ. The log odds under scalar signal v are 2 dᵢ v. The signal itself can be
a singular function of many parameters. Designs can change with the horizon.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe

open Rati.Irrationality Rati.Learning SingularLearningTheory MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
  {d : ι → ℝ} {u v : ℝ} {P : Measure Ω} {X : ι → Ω → Bool}

/-- The sum of squared multipliers. At signal zero this is exactly the
Fisher information for the scalar signal. -/
def strength (d : ι → ℝ) : ℝ := ∑ i, (d i) ^ 2

theorem strength_nonneg (d : ι → ℝ) : 0 ≤ strength d :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A deterministic triangular array. The learner knows the entire row. -/
abbrev Design := (n : ℕ) → Fin n → ℝ

/-- In a new experiment of size n all n observations use d n. -/
def batch (d : ℕ → ℝ) : Design := fun n _ => d n

/-- Keep the first n observations. The first uses d 1. -/
def cumulative (d : ℕ → ℝ) : Design := fun _ i => d (i.val + 1)

theorem strength_batch (d : ℕ → ℝ) (n : ℕ) :
    strength (batch d n) = n * (d n) ^ 2 := by
  simp [strength, batch]

theorem strength_cumulative (d : ℕ → ℝ) (n : ℕ) :
    strength (cumulative d n) = ∑ i ∈ Finset.range n, d (i + 1) ^ 2 :=
  Fin.sum_univ_eq_sum_range (fun i => d (i + 1) ^ 2) n

theorem cumulative_diverges_iff (d : ℕ → ℝ) :
    Tendsto (fun n => strength (cumulative d n)) atTop atTop ↔
      ¬ Summable (fun i => d i ^ 2) := by
  simp_rw [strength_cumulative]
  rw [← summable_nat_add_iff 1]
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => sq_nonneg _)).symm

/-- Raw data likelihood under a fixed design. -/
def likelihood (d : ι → ℝ) (x : ι → Bool) (v : ℝ) : ℝ :=
  ∏ i, choice (d i * v) (x i)

theorem likelihood_pos (d : ι → ℝ) (x : ι → Bool) (v : ℝ) : 0 < likelihood d x v :=
  Finset.prod_pos fun _ _ => choice_pos _ _

/-- One centered contribution to the likelihood score. -/
def scoreTerm (d u : ℝ) (a : Bool) : ℝ := d * (sign a - Real.tanh (d * u))

/-- Fisher information for the scalar signal. -/
def information (d : ι → ℝ) (u : ℝ) : ℝ := ∑ i, d i ^ 2 * (1 - Real.tanh (d i * u) ^ 2)

/-- Derivative of the sample log likelihood at the true signal u. -/
def score (d : ι → ℝ) (u : ℝ) (x : ι → Bool) : ℝ :=
  ∑ i, scoreTerm (d i) u (x i)

/-- Sum of the KL divergences of the individual observations. -/
def divergence (d : ι → ℝ) (u v : ℝ) :=
  ∑ i, klDiv (choice (d i * u)) (choice (d i * v))

theorem likelihood_ratio (d : ι → ℝ) (x : ι → Bool) (u v : ℝ) :
    likelihood d x v / likelihood d x u =
      Real.exp (score d u x * (v - u) - divergence d u v) := by
  unfold likelihood score scoreTerm divergence
  rw [← Finset.prod_div_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have he := log_ratio_sub (d i * v) (d i * u) (x i)
  rw [kl_choice_eq, show d i * (sign (x i) - Real.tanh (d i * u)) * (v - u) -
    (Real.log (Real.cosh (d i * v)) - Real.log (Real.cosh (d i * u)) -
      Real.tanh (d i * u) * (d i * v - d i * u)) =
    Real.log (choice (d i * v) (x i) / choice (d i * u) (x i)) by rw [he]; ring]
  exact (Real.exp_log (div_pos (choice_pos _ _) (choice_pos _ _))).symm

theorem divergence_bounds (hd : ∀ i, |d i| ≤ 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    curvature * strength d * (v - u) ^ 2 ≤ divergence d u v ∧
    divergence d u v ≤ strength d * (v - u) ^ 2 / 2 := by
  unfold strength divergence
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
  have hp (i : ι) (z : ℝ) (hz : |z| ≤ 1) : |d i * z| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans (hd i)
  constructor <;> apply Finset.sum_le_sum <;> intro i _
  · have h := (kl_choice_bounds (hp i _ hu) (hp i _ hv)).1
    rwa [← mul_sub, mul_pow, ← mul_assoc] at h
  · have h := (kl_choice_bounds (hp i _ hu) (hp i _ hv)).2
    rwa [← mul_sub, mul_pow] at h

/-- Realized actions under the true signal. The law can vary across i. -/
structure IsProbeSample (P : Measure Ω) (d : ι → ℝ) (u : ℝ) (X : ι → Ω → Bool) : Prop where
  law : ∀ i, MeasurePreserving (X i) P (choice (d i * u)).toPMF.toMeasure
  indep : iIndepFun X P

omit [Fintype ι] in
theorem IsProbeSample.weighted_mean (h : IsProbeSample P d u X) (i : ι) (w : ℝ) :
    (∫ ω, w * (sign (X i ω) - Real.tanh (d i * u)) ∂P) = 0 := by
  have hm : Measurable (fun a => w * (sign a - Real.tanh (d i * u))) := measurable_of_finite _
  rw [← integral_map (h.law i).measurable.aemeasurable hm.aestronglyMeasurable,
    (h.law i).map_eq, ProbDist.integral_toPMF]
  rw [ProbDist.expect_const_mul, ProbDist.expect_sub, expect_sign, ProbDist.expect_const]
  ring

omit [Fintype ι] in
theorem IsProbeSample.weighted_variance [IsProbabilityMeasure P]
    (h : IsProbeSample P d u X) (i : ι) (w : ℝ) :
    variance (fun ω => w * (sign (X i ω) - Real.tanh (d i * u))) P =
      w ^ 2 * (1 - Real.tanh (d i * u) ^ 2) := by
  rw [(h.law i).variance_fun_comp (f := fun a => w * (sign a - Real.tanh (d i * u)))
    (measurable_of_finite _).aemeasurable]
  rw [variance_const_mul, variance_sub_const (measurable_of_finite sign).aestronglyMeasurable,
    variance_eq_sub MemLp.of_discrete, ProbDist.integral_toPMF, ProbDist.integral_toPMF,
    expect_sign, show sign ^ 2 = (fun _ => (1 : ℝ)) from funext sign_sq, ProbDist.expect_const]

omit [Fintype ι] in
theorem IsProbeSample.term_mean (h : IsProbeSample P d u X) (i : ι) :
    (∫ ω, scoreTerm (d i) u (X i ω) ∂P) = 0 :=
  h.weighted_mean i (d i)

omit [Fintype ι] in
theorem IsProbeSample.term_variance [IsProbabilityMeasure P]
    (h : IsProbeSample P d u X) (i : ι) :
    variance (fun ω => scoreTerm (d i) u (X i ω)) P =
      d i ^ 2 * (1 - Real.tanh (d i * u) ^ 2) :=
  h.weighted_variance i (d i)

omit [Fintype ι] in
theorem IsProbeSample.term_moment [IsProbabilityMeasure P]
    (h : IsProbeSample P d u X) (i : ι) :
    (∫ ω, scoreTerm (d i) u (X i ω) ^ 2 ∂P) = d i ^ 2 * (1 - Real.tanh (d i * u) ^ 2) := by
  have hm : Measurable (fun ω => scoreTerm (d i) u (X i ω)) :=
    (measurable_of_finite (scoreTerm (d i) u)).comp (h.law i).measurable
  have hv := h.term_variance i
  rw [variance_of_integral_eq_zero hm.aemeasurable (h.term_mean i)] at hv
  exact hv

/-- The exact score variance. This is valid even for an empty design. -/
theorem IsProbeSample.score_moment [IsProbabilityMeasure P] (h : IsProbeSample P d u X) :
    Integrable (fun ω => score d u (fun i => X i ω) ^ 2) P ∧
    (∫ ω, score d u (fun i => X i ω) ^ 2 ∂P) =
      ∑ i, d i ^ 2 * (1 - Real.tanh (d i * u) ^ 2) := by
  let f (i : ι) := scoreTerm (d i) u
  let Y (i : ι) (ω : Ω) := f i (X i ω)
  have hm (i : ι) : MemLp (Y i) 2 P :=
    (show MemLp (f i) 2 _ from MemLp.of_discrete).comp_measurePreserving (h.law i)
  have hs := memLp_finsetSum' Finset.univ (fun i _ => hm i)
  have he (i : ι) : ∫ ω, Y i ω ∂P = 0 := h.term_mean i
  have hs₀ : ∫ ω, (∑ i, Y i) ω ∂P = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hm i).integrable one_le_two)]
    simp [he]
  have hv := IndepFun.variance_sum (s := Finset.univ) (fun i _ => hm i)
    (fun i _ j _ hij => (h.indep.indepFun hij).comp (measurable_of_finite (f i))
      (measurable_of_finite (f j)))
  rw [variance_of_integral_eq_zero hs.aemeasurable hs₀] at hv
  have hy (i : ι) : variance (Y i) P = d i ^ 2 * (1 - Real.tanh (d i * u) ^ 2) :=
    h.term_variance i
  constructor
  · simpa only [Finset.sum_apply, Y, f, score] using hs.integrable_sq
  · simpa only [hy, Finset.sum_apply, Pi.pow_apply, Y, f, score] using hv

/-- Markov bound using the second moment, which equals the strength at signal zero. -/
theorem IsProbeSample.score_tail [IsProbabilityMeasure P] (h : IsProbeSample P d u X)
    {b : ℝ} (hb : 0 < b) :
    P.real {ω | b ≤ score d u (fun i => X i ω) ^ 2} ≤ strength d / b := by
  rw [le_div_iff₀ hb, mul_comm]
  obtain ⟨hi, he⟩ := h.score_moment
  refine (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => sq_nonneg _) hi b).trans ?_
  rw [he]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (sq_nonneg _))

theorem IsProbeSample.score_bound [IsProbabilityMeasure P] (h : IsProbeSample P d u X)
    {ε : ℝ} (hε : 0 < ε) :
    P {ω | ¬ (score d u (fun i => X i ω)) ^ 2 ≤ ε⁻¹ * (2 + strength d)} ≤ ENNReal.ofReal ε := by
  have ht : 0 < 2 + strength d := by have := strength_nonneg d; linarith
  have hb := mul_pos (inv_pos.mpr hε) ht
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε.le]
  refine (measureReal_mono ?_).trans ((h.score_tail hb).trans ?_)
  · exact fun ω hω => (lt_of_not_ge hω).le
  · rw [div_le_iff₀ hb, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
    linarith

theorem score_product_bounds {z s t M k : ℝ}
    (hk : 0 < k) (ht : 0 < t) (hs : s ^ 2 ≤ M * t) :
    -(k / 2 * t * z ^ 2 + M / (2 * k)) ≤ s * z ∧
    s * z ≤ k / 2 * t * z ^ 2 + M / (2 * k) := by
  have hkt : 0 < 2 * k * t := by positivity
  constructor
  · apply (mul_le_mul_iff_right₀ hkt).mp
    field_simp
    nlinarith [sq_nonneg (s + k * t * z)]
  · apply (mul_le_mul_iff_right₀ hkt).mp
    field_simp
    nlinarith [sq_nonneg (s - k * t * z)]

/-- A deterministic comparison, simultaneously for all candidate signals.
The offset 2 keeps the scale and its logarithm positive for zero designs. -/
theorem likelihood_bounds (hd : ∀ i, |d i| ≤ 1) (hu : |u| ≤ 1)
    {x : ι → Bool} {M : ℝ} (hs : score d u x ^ 2 ≤ M * (2 + strength d))
    (hv : |v| ≤ 1) :
    let D := M / (2 * curvature) + 8 * curvature
    let t := 2 + strength d
    Real.exp (-D - t * ((1 / 2 + curvature / 2) * (v - u) ^ 2)) ≤
      likelihood d x v / likelihood d x u ∧
    likelihood d x v / likelihood d x u ≤
      Real.exp (D - t * (curvature / 2 * (v - u) ^ 2)) := by
  have hk := curvature_pos
  have ht : 0 < 2 + strength d := by have := strength_nonneg d; linarith
  obtain ⟨hl, hr⟩ := score_product_bounds (z := v - u) hk ht hs
  obtain ⟨h₁, h₂⟩ := divergence_bounds hd hu hv
  have hz : (v - u) ^ 2 ≤ 4 := by
    obtain ⟨ha, hb⟩ := abs_le.mp hu
    obtain ⟨hc, hd'⟩ := abs_le.mp hv
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 + (v - u)) (by linarith : 0 ≤ 2 - (v - u))]
  dsimp only
  rw [likelihood_ratio, Real.exp_le_exp, Real.exp_le_exp]
  constructor
  · linarith [sq_nonneg (v - u)]
  · linarith [mul_le_mul_of_nonneg_left hz hk.le]

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W}
  {g f : W → ℝ} {l m l' m' : ℝ}

/-- Ordinary posterior mean with the raw product likelihood. -/
def designCost (μ : Measure W) (S : Set W) (g f : W → ℝ) (d : ι → ℝ)
    (x : ι → Bool) : ℝ :=
  posteriorMean μ S g (fun w => likelihood d x (f w))

theorem continuous_likelihood (d : ι → ℝ) (x : ι → Bool) :
    Continuous (likelihood d x) := by
  unfold likelihood
  apply continuous_finsetProd
  intro i _
  simp only [choice, boltzPolicy_apply, Fintype.sum_bool]
  let e (a : Bool) (v : ℝ) := Real.exp (1 * (sign a * (d i * v)))
  have he (a : Bool) : Continuous (e a) := by unfold e; fun_prop
  exact (he (x i)).div ((he true).add (he false)) fun v =>
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'

theorem measurable_likelihood (hf : Measurable f) (d : ι → ℝ) (x : ι → Bool) :
    Measurable fun w => likelihood d x (f w) :=
  (continuous_likelihood d x).measurable.comp hf

/-- Uniform pathwise rate. All dependence on the observed actions is
through a single bound on the score. The constants work for any finite
number of probes and any choices of the signed multipliers in [-1, 1]. -/
theorem designCost_bounds (hu : |u| ≤ 1)
    (h : HasLLCExponentsOn μ S (fun w => (f w - u) ^ 2) l m)
    (h' : HasLLCExponentsOn (weightedPrior μ g) S (fun w => (f w - u) ^ 2) l' m')
    (hS : MeasurableSet S) (hg : Measurable g) (hg₀ : ∀ w ∈ S, 0 ≤ g w)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1)
    (hμ : μ S ≠ ⊤) (hμ' : weightedPrior μ g S ≠ ⊤) (M : ℝ) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {I : Type*} [Fintype I] (d : I → ℝ),
      (∀ i, |d i| ≤ 1) → ∀ x : I → Bool, score d u x ^ 2 ≤ M * (2 + strength d) →
      let t := 2 + strength d
      let r := t ^ (l - l') * Real.log t ^ (m' - m)
      a * r ≤ designCost μ S g f d x ∧ designCost μ S g f d x ≤ b * r := by
  have hk := curvature_pos
  obtain ⟨a, ha, b, hb', he⟩ :=
    uniform_posteriorMean_bounds h h' hS hg hg₀ (by fun_prop) (fun _ _ => sq_nonneg _)
      hμ hμ' (by positivity : 0 < curvature / 2) (by positivity : 0 < 1/2 + curvature / 2)
      (M / (2 * curvature) + 8 * curvature)
  refine ⟨a, ha, b, hb', ?_⟩
  intro I _ d hd x hx
  have bound := he (2 + strength d) (le_add_of_nonneg_right (strength_nonneg d))
    (fun w => likelihood d x (f w) / likelihood d x u)
    ((measurable_likelihood hf d x).div_const _)
    (fun w hw => likelihood_bounds hd hu hx (hb w hw))
  simp only [div_eq_inv_mul] at bound
  rw [posteriorMean_scale (inv_ne_zero (likelihood_pos d x u).ne')] at bound
  exact bound

/-- The rate holds for any sequence of deterministic designs. Only
within-row independence is needed. Rows may share observations. -/
theorem designCost_rate [IsProbabilityMeasure P] {D : (n : ℕ) → Fin n → ℝ}
    {Y : (n : ℕ) → Fin n → Ω → Bool}
    (hu : |u| ≤ 1)
    (h : HasLLCExponentsOn μ S (fun w => (f w - u) ^ 2) l m)
    (h' : HasLLCExponentsOn (weightedPrior μ g) S (fun w => (f w - u) ^ 2) l' m')
    (hS : MeasurableSet S) (hg : Measurable g) (hg₀ : ∀ w ∈ S, 0 ≤ g w)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1)
    (hμ : μ S ≠ ⊤) (hμ' : weightedPrior μ g S ≠ ⊤)
    (hD : ∀ n i, |D n i| ≤ 1) (hY : ∀ n, IsProbeSample P (D n) u (Y n)) :
    HasRateInProbability P
      (fun n ω => designCost μ S g f (D n) (fun i => Y n i ω))
      (fun n => (2 + strength (D n)) ^ (l - l') *
        Real.log (2 + strength (D n)) ^ (m' - m)) := by
  intro ε hε
  obtain ⟨a, ha, b, hb', hcost⟩ := designCost_bounds hu h h' hS hg hg₀ hf hb hμ hμ' ε⁻¹
  refine ⟨a, ha, b, hb', Eventually.of_forall fun n => ?_⟩
  refine le_trans (measure_mono ?_) ((hY n).score_bound hε)
  exact fun ω hbad hok => hbad (hcost (D n) (hD n) (fun i => Y n i ω) hok)

end Rati.SLT.DiscountProbe
