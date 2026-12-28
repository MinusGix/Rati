/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LossWeight
import RatiSLT.MeanLoss
import RatiSLT.ProbeRisk

/-!
# Mean posterior losses over the action law

In every finite design, the expected posterior squared signal error is
at most a constant divided by 2 + B. This needs only the ordinary
sublevel law. For a decision cost admitting a weighted sublevel law,
its two-sided rate in probability also gives a matching lower bound
in expectation. An upper bound for a general decision needs more input.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe

open Rati.Learning SingularLearningTheory MeasureTheory Filter
open scoped ENNReal

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ} {u : ℝ}
  {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W}
  {g f : W → ℝ} {l m l' m' : ℝ}

theorem IsProbeSample.joint_law [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → Bool}
    (h : IsProbeSample P d u X) :
    MeasurePreserving (fun ω i => X i ω) P (probeChannel d u).toPMF.toMeasure := by
  refine ⟨Measurable.of_eval fun i => (h.law i).measurable, ?_⟩
  change P.map _ = (ProbDist.pi (Y := fun _ : ι => Bool)
    (fun i => choice (d i * u))).toPMF.toMeasure
  rw [h.indep.map_fun_eq_pi_map (fun i => (h.law i).measurable.aemeasurable),
    ProbDist.pi_toMeasure]
  simp_rw [fun i => (h.law i).map_eq]

theorem IsProbeSample.integral_joint [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → Bool}
    (h : IsProbeSample P d u X) (g : (ι → Bool) → ℝ) :
    (∫ ω, g (fun i => X i ω) ∂P) = (probeChannel d u).expect g := by
  rw [← integral_map h.joint_law.measurable.aemeasurable
    (measurable_of_finite g).aestronglyMeasurable, h.joint_law.map_eq, ProbDist.integral_toPMF]

/-- The frequentist mean of the posterior mean cost. -/
def meanCost (μ : Measure W) (S : Set W) (g f : W → ℝ) (d : ι → ℝ) (u : ℝ) :=
  (probeChannel d u).expect (designCost μ S g f d)

/-- This bound is pathwise. A large score affects the bound only through
its square divided by the information scale. -/
theorem signal_cost_bound (hu : |u| ≤ 1)
    (h : HasLLCExponentsOn μ S (fun w => (f w - u) ^ 2) l m) (hS : MeasurableSet S)
    (hμ : μ S ≠ ⊤) (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) :
    ∃ A > (0 : ℝ), ∀ {I : Type*} [Fintype I] (d : I → ℝ), (∀ i, |d i| ≤ 1) →
      ∀ x : I → Bool, let t := 2 + strength d
      t * designCost μ S (fun w => (f w - u) ^ 2) f d x ≤
        A * (1 + t⁻¹ * score d u x ^ 2) := by
  have hk := curvature_pos
  obtain ⟨a, ha, he⟩ := uniform_posterior_loss h hS hμ (by fun_prop)
    (fun _ _ => sq_nonneg _) (by positivity : 0 < curvature / 2)
    (by positivity : 0 < 1/2 + curvature / 2)
  refine ⟨(a + 16 * curvature + 1 / curvature) / (curvature / 2 / 2),
    by positivity, ?_⟩
  intro I _ d hd x
  let t := 2 + strength d
  have ht : 2 ≤ t := le_add_of_nonneg_right (strength_nonneg d)
  have ht₀ : 0 < t := by linarith
  let M := t⁻¹ * score d u x ^ 2
  have hm : 0 ≤ M := by unfold M; positivity
  have hs : score d u x ^ 2 ≤ M * (2 + strength d) := by
    change _ ≤ M * t
    unfold M
    field_simp
    exact le_rfl
  have hbound := he t ht (M / (2 * curvature) + 8 * curvature)
    (fun w => likelihood d x (f w) / likelihood d x u)
    ((measurable_likelihood hf d x).div_const _)
    (fun w hw => likelihood_bounds hd hu hs (hb w hw))
  simp only [show ∀ v, likelihood d x v / likelihood d x u =
    (likelihood d x u)⁻¹ * likelihood d x v from fun _ => div_eq_inv_mul _ _] at hbound
  rw [posteriorMean_scale (inv_ne_zero (likelihood_pos d x u).ne')] at hbound
  change t * posteriorMean μ S (fun w => (f w - u) ^ 2) (fun w => likelihood d x (f w)) ≤
    _ * (1 + M)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_right_comm]
  refine hbound.trans ?_
  field_simp
  nlinarith [mul_nonneg (mul_nonneg hk.le ha.le) hm, mul_nonneg (sq_nonneg curvature) hm]

theorem mean_signal_upper (hu : |u| ≤ 1)
    (h : HasLLCExponentsOn μ S (fun w => (f w - u) ^ 2) l m) (hS : MeasurableSet S)
    (hμ : μ S ≠ ⊤) (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) :
    ∃ A > (0 : ℝ), ∀ {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ),
      (∀ i, |d i| ≤ 1) →
      meanCost μ S (fun w => (f w - u) ^ 2) f d u ≤ A / (2 + strength d) := by
  obtain ⟨A, hA, hc⟩ := signal_cost_bound hu h hS hμ hf hb
  refine ⟨2*A, by positivity, ?_⟩
  intro I _ _ d hd
  have ht : 0 < 2 + strength d := by have := strength_nonneg d; linarith
  have he := (probeChannel d u).expect_mono (hc d hd)
  rw [ProbDist.expect_const_mul, ProbDist.expect_const_mul, ProbDist.expect_add,
    ProbDist.expect_const, ProbDist.expect_const_mul, score_square_mean] at he
  have hi : (2 + strength d)⁻¹ * information d u ≤ 1 := by
    rw [inv_mul_le_iff₀ ht]
    linarith [information_le_strength d u]
  rw [le_div_iff₀ ht, mul_comm]
  exact he.trans (by nlinarith)

private theorem score_average_lower {g : (ι → Bool) → ℝ} (h₀ : ∀ a, 0 ≤ g a)
    {b : ℝ} (hb : 0 ≤ b) (hl : ∀ a, score d u a ^ 2 ≤ 2 * (2 + strength d) → b ≤ g a) :
    b / 2 ≤ (probeChannel d u).expect g := by
  let t := 2 + strength d
  have ht : 0 < t := by unfold t; have := strength_nonneg d; linarith
  have aux (a : ι → Bool) : b ≤ g a + (b / (2 * t)) * score d u a ^ 2 := by
    rcases le_total (score d u a ^ 2) (2*t) with h | h
    · exact (hl a h).trans (le_add_of_nonneg_right (by positivity))
    refine le_add_of_nonneg_of_le (h₀ a) ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h hb
  have he := (probeChannel d u).expect_mono aux
  rw [ProbDist.expect_const, ProbDist.expect_add, ProbDist.expect_const_mul,
    score_square_mean] at he
  have he' : b / (2 * t) * information d u ≤ b/2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hi : information d u ≤ t := (information_le_strength _ _).trans
      (le_add_of_nonneg_left (by norm_num))
    linarith only [mul_le_mul_of_nonneg_left hi hb]
  linarith

/-- A weighted sublevel law supplies a lower bound in expectation at
every design. Rare events cannot destroy a lower bound that already
holds on a fixed positive fraction of the samples. -/
theorem meanCost_lower (hu : |u| ≤ 1)
    (h : HasLLCExponentsOn μ S (fun w => (f w - u) ^ 2) l m)
    (h' : HasLLCExponentsOn (weightedPrior μ g) S (fun w => (f w - u) ^ 2) l' m')
    (hS : MeasurableSet S) (hg : Measurable g) (hg₀ : ∀ w ∈ S, 0 ≤ g w)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1)
    (hμ : μ S ≠ ⊤) (hμ' : weightedPrior μ g S ≠ ⊤) :
    ∃ a > (0 : ℝ), ∀ {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ),
      (∀ i, |d i| ≤ 1) → let t := 2 + strength d
      a * (t ^ (l - l') * Real.log t ^ (m' - m)) ≤ meanCost μ S g f d u := by
  obtain ⟨a, ha, _, _, he⟩ := designCost_bounds hu h h' hS hg hg₀ hf hb hμ hμ' 2
  refine ⟨a/2, half_pos ha, ?_⟩
  intro I _ _ d hd
  have ht : 1 < 2 + strength d := by have := strength_nonneg d; linarith
  have hl := Real.log_pos ht
  dsimp only
  rw [div_mul_eq_mul_div]
  refine score_average_lower (fun x => ?_) (by have := zero_lt_one.trans ht; positivity)
    (fun x hx => (he d hd x hx).1)
  unfold designCost posteriorMean
  exact div_nonneg (setIntegral_nonneg hS fun w hw =>
    mul_nonneg (hg₀ w hw) (likelihood_pos _ _ _).le) (integral_nonneg fun _ =>
      (likelihood_pos _ _ _).le)

private theorem signal_power_finite {r : ℝ} (hr : 0 ≤ r) (hu : |u| ≤ 1)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hb : ∀ w ∈ S, |f w| ≤ 1) :
    weightedPrior μ (fun w => ((f w - u) ^ 2) ^ r) S ≠ ⊤ := by
  refine weightedPrior_finite (c := (4 : ℝ) ^ r) hS hμ fun w hw =>
    Real.rpow_le_rpow (sq_nonneg _) ?_ hr
  rw [← sq_abs]
  have hl := (abs_sub (f w) u).trans (add_le_add (hb w hw) hu)
  nlinarith [abs_nonneg (f w - u)]

/-- Every positive power of squared signal error has the corresponding
inverse power rate, independent of the original power and logarithm. -/
theorem signal_power_rate [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool} {r : ℝ}
    (hr : 0 ≤ r) (hu : |u| ≤ 1) (h : HasLLCExponentsOn μ S (fun w => (f w - u) ^ 2) l m)
    (hl : 0 < l) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1)
    (hd : ∀ n i, |D n i| ≤ 1) (hy : ∀ n, IsProbeSample P (D n) u (Y n)) :
    HasRateInProbability P (fun n ω =>
      designCost μ S (fun w => ((f w - u) ^ 2) ^ r) f (D n) (fun i => Y n i ω))
      (fun n => (2 + strength (D n)) ^ (-r)) := by
  have hw := weightedPrior_loss_power h hl hS hμ (by fun_prop) (fun _ _ => sq_nonneg _) hr
  have he := designCost_rate hu h hw hS (by fun_prop)
    (fun _ _ => Real.rpow_nonneg (sq_nonneg _) _) hf hb hμ
    (signal_power_finite hr hu hS hμ hb) hd hy
  simpa only [sub_self, Real.rpow_zero, mul_one, show l - (l + r) = -r by ring] using he

theorem mean_signal_power_lower {r : ℝ} (hr : 0 ≤ r) (hu : |u| ≤ 1)
    (h : HasLLCExponentsOn μ S (fun w => (f w - u) ^ 2) l m) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) :
    ∃ a > (0 : ℝ), ∀ {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ),
      (∀ i, |d i| ≤ 1) →
      a * (2 + strength d) ^ (-r) ≤ meanCost μ S (fun w => ((f w - u) ^ 2) ^ r) f d u := by
  have hw := weightedPrior_loss_power h hl hS hμ (by fun_prop) (fun _ _ => sq_nonneg _) hr
  obtain ⟨a, ha, hlo⟩ := meanCost_lower hu h hw hS (by fun_prop)
    (fun _ _ => Real.rpow_nonneg (sq_nonneg _) _) hf hb hμ (signal_power_finite hr hu hS hμ hb)
  refine ⟨a, ha, ?_⟩
  intro I _ _ d hd
  simpa only [sub_self, Real.rpow_zero, mul_one, show l - (l + r) = -r by ring] using hlo d hd

/-- Two-sided finite-design mean squared error of a posterior signal draw. -/
theorem mean_signal_bounds (hu : |u| ≤ 1)
    (h : HasLLCExponentsOn μ S (fun w => (f w - u) ^ 2) l m) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ),
      (∀ i, |d i| ≤ 1) →
      let L := meanCost μ S (fun w => (f w - u) ^ 2) f d u
      a / (2 + strength d) ≤ L ∧ L ≤ b / (2 + strength d) := by
  obtain ⟨a, ha, hlo⟩ := mean_signal_power_lower zero_le_one hu h hl hS hμ hf hb
  obtain ⟨b, hb', hup⟩ := mean_signal_upper hu h hS hμ hf hb
  refine ⟨a, ha, b, hb', ?_⟩
  intro I _ _ d hd
  refine ⟨?_, hup d hd⟩
  simpa only [Real.rpow_one, Real.rpow_neg_one, div_eq_mul_inv] using hlo d hd

end Rati.SLT.DiscountProbe
