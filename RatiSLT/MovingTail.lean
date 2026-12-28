/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MovingKernel
import RatiSLT.MovingWindow

/-! # Remote alternatives when the prior atom moves

At x = J K larger than a fixed d either the likelihood is exponentially
small, or the exceptional score D must pay for both a power of x and U².
Keeping the normalized posterior kernel in the second term lets us
integrate using the atom mass, even if K is unbounded.
-/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure W} {S A : Set W}
  {K : W → ℝ} {F : Ω → W → ℝ} {D : Ω → ℝ} {t c C p M : ℝ}
variable {g : W → ℝ} {a b u j R B r : ℝ}

private theorem absorb (hc : 0 < c) (hp : 0 < p) (r : ℝ) :
    ∃ d > (0 : ℝ), ∀ᶠ y in atTop, ∀ x > d,
      (r + 1) * x + 2 * y ≤ c * y * x / 2 ∧
      r * x + 2 * y ≤ p * (c * y * x / 2) := by
  refine ⟨max (8 / c) (8 / (p * c)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4 * (r + 1) / c),
    eventually_ge_atTop (4 * r / (p * c)), eventually_ge_atTop 0] with y h₁ h₂ hy
  intro x hx
  obtain ⟨ha, hb⟩ := max_lt_iff.mp hx
  have hx' : 0 < x := lt_trans (by positivity) ha
  constructor
  · linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp h₁) hx'.le,
      mul_le_mul_of_nonneg_right ((div_lt_iff₀ hc).mp ha).le hy]
  · linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp h₂) hx'.le,
      mul_le_mul_of_nonneg_right ((div_lt_iff₀ (by positivity)).mp hb).le hy]

theorem tail_envelope (hc : 0 < c) (hp : 0 < p) (hr : 0 ≤ r) :
    ∃ d > (0 : ℝ), ∀ᶠ u in atTop, ∀ j > (0 : ℝ), ∀ k > d / j, ∀ z q : ℝ,
      0 ≤ q → q ≤ Real.exp (z - (j * Real.log u) * (c * k)) →
      k ^ r * q ≤ j ^ (-r) * u ^ (-(2 : ℝ)) *
        (Real.exp (-(j * k)) + Real.exp (p * z) * q) := by
  obtain ⟨d, hd, he⟩ := absorb hc hp r
  refine ⟨d, hd, ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually he, eventually_gt_atTop 1]
    with u hu hu'
  intro j hj k hk z q hq hq'
  have hk' : 0 < k := (by positivity : 0 < d / j).trans hk
  have ht := zero_lt_one.trans hu'
  obtain ⟨h₁, h₂⟩ := hu (j * k) ((div_lt_iff₀ hj).mp hk |>.trans_eq (mul_comm _ _))
  rw [Real.rpow_neg hj.le, Real.rpow_def_of_pos ht, mul_assoc,
    ← div_eq_inv_mul, le_div_iff₀' (by positivity), ← mul_assoc, ← Real.mul_rpow hj.le hk'.le]
  have h : j * k ≤ Real.exp (j * k) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) h hr) hq).trans ?_
  rw [← Real.exp_mul, mul_add]
  rcases le_total z (c * Real.log u * (j * k) / 2) with hz | hz
  · refine (mul_le_mul_of_nonneg_left hq' (Real.exp_pos _).le).trans
      (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [hz, h₁]
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [← mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by linarith only [h₂, mul_le_mul_of_nonneg_left hz hp.le])) hq

private theorem prior_kernel (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) (hj : 0 < j) :
    IntegrableOn (fun w => Real.exp (-(j * K w))) S μ := by
  refine (integrableOn_const (C := (1 : ℝ)) hμ).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem hS] with w hw
  rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hj.le (h₀ w hw))

namespace Experiment

variable (e : Experiment P S K t c C p M F D)
include e

omit [IsProbabilityMeasure P] in
private theorem tail_record (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) (hj : 0 < j)
    (hA : MeasurableSet A) (ha : A ⊆ S) (hR : 0 < R) (hg : Measurable g)
    (ω : Ω) (hi : IntegrableOn (kernel (relative μ R) S (F ω)) S μ)
    {H : ℝ} (hH : 0 ≤ H) (hb : ∀ w ∈ A, 0 ≤ g w ∧
      g w * kernel (relative μ R) S (F ω) w ≤ H * (Real.exp (-(j * K w)) +
        Real.exp (p * D ω) * kernel (relative μ R) S (F ω) w)) :
    (∫ w in A, kernel (relative μ R) S (F ω) w ∂weightedPrior μ g) ≤
      H * (laplaceIntegral μ S K j + Real.exp (p * D ω) * R) := by
  have hl := prior_kernel hS hμ hK h₀ hj
  have he := hi.const_mul (Real.exp (p * D ω))
  have ht := (hl.add he).const_mul H
  rw [weightedPrior, setIntegral_withDensity_eq_setIntegral_toReal_smul hg.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hA]
  refine (integral_mono_of_nonneg ?_ (IntegrableOn.mono_set ht ha) ?_).trans
    ((setIntegral_mono_set ht ?_ (ae_of_all _ fun _ => @ha _)).trans ?_)
  · filter_upwards [ae_restrict_mem hA] with w hw
    exact mul_nonneg ENNReal.toReal_nonneg (e.kernel_mem hS _ ω (ha hw)).1
  · filter_upwards [ae_restrict_mem hA] with w hw
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hb w hw).1]
    exact (hb w hw).2
  · filter_upwards [ae_restrict_mem hS] with w hw
    exact mul_nonneg hH (add_nonneg (Real.exp_pos _).le
      (mul_nonneg (Real.exp_pos _).le (e.kernel_mem hS _ ω hw).1))
  · simp only [Pi.add_apply, integral_const_mul, integral_add hl he]
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (e.kernel_cap hS hR μ ω) (Real.exp_pos _).le) _) hH

theorem tail (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) (hj : 0 < j)
    (hA : MeasurableSet A) (ha : A ⊆ S) (hR : 0 < R) (hg : Measurable g)
    (hν : weightedPrior μ g A ≠ ⊤) {H : ℝ} (hH : 0 ≤ H)
    (hb : ∀ w ∈ A, 0 ≤ g w ∧ ∀ z q : ℝ, 0 ≤ q → q ≤ Real.exp (z - t * (c * K w)) →
      g w * q ≤ H * (Real.exp (-(j * K w)) + Real.exp (p * z) * q)) :
    (∫ w in A, density P (relative μ R) S F w ∂weightedPrior μ g) ≤
      H * (laplaceIntegral μ S K j + M * R) := by
  let : IsFiniteMeasure ((weightedPrior μ g).restrict A) := ⟨by simpa using hν.lt_top⟩
  let : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hμ.lt_top⟩
  let ρ := relative μ R
  have hρ := relative_finite R hμ
  have hi := e.kernel_prod hS hρ hA ha hν
  have hh := e.moment.1.mul_const R
  have hL := integrable_const (μ := P) (laplaceIntegral μ S K j)
  unfold density
  rw [← integral_integral_swap hi]
  refine (integral_mono_ae hi.integral_prod_left ((hL.add hh).const_mul H) ?_).trans ?_
  · filter_upwards [(e.kernel_prod hS hρ hS Subset.rfl hμ).prod_right_ae, e.upper] with ω hω hu
    refine e.tail_record hS hμ hK h₀ hj hA ha hR hg ω hω hH fun w hw => ?_
    obtain ⟨hl, he⟩ := e.kernel_mem hS ρ ω (ha hw)
    exact ⟨(hb w hw).1, (hb w hw).2 _ _ hl (he.trans (hu w (ha hw)))⟩
  · simp only [Pi.add_apply, integral_const_mul, integral_add hL hh, integral_mul_const,
      integral_const, probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_right e.moment.2 hR.le) _) hH

end Experiment

end Rati.SLT.Spike
