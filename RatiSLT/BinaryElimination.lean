/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryMixture
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Consistent tests eliminate weighted evidence

If a single test asymptotically accepts fair data and rejects almost
every alternative with positive cost, the likelihood ratio of the cost
numerator converges to zero almost surely. Neither a uniform test rate
nor summability of error probabilities is required.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence

open Rati.Learning MeasureTheory SingularLearningTheory Filter DiscountProbe
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → Bool}
  {μ : Measure W} {v : W → ℕ → ℝ} {g : W → ℝ}

def reference (n : ℕ) := probeChannel (fun _ : Fin n => 0) 0

private theorem test_mean (hv : Measurable v) (hg : Integrable g μ) (h₀ : 0 ≤ g)
    {f : Weight} (hf : ∀ n a, f n a ∈ Set.Icc (0 : ℝ) 1)
    (halt : ∀ᵐ w ∂μ, 0 < g w →
      Tendsto (fun n => (model v n w).expect (f n)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, g w * (model v n w).expect (f n) ∂μ) atTop (𝓝 0) := by
  have he := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n w => g w * (model v n w).expect (f n)) (f := fun _ => (0 : ℝ)) g
    (fun n => hg.aestronglyMeasurable.mul (Finset.measurable_fun_sum _ fun a _ =>
      (model_measurable hv n a).mul_const (f n a)).aestronglyMeasurable) hg
  rw [integral_zero] at he
  refine he (fun n => Eventually.of_forall fun w => ?_) ?_
  · have hl := (model v n w).expect_mono (fun a => (hf n a).1)
    have hu := (model v n w).expect_mono (fun a => (hf n a).2)
    rw [ProbDist.expect_const] at hl hu
    rw [Real.norm_of_nonneg (mul_nonneg (h₀ w) hl)]
    exact mul_le_of_le_one_right (h₀ w) hu
  filter_upwards [halt] with w hw
  rcases (h₀ w).eq_or_lt with hz | hp
  · simp [show g w = 0 from hz.symm]
  simpa only [mul_zero] using (hw hp).const_mul (g w)

private theorem test_bound {x t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    min 1 x ≤ 1 - t + x * t := by
  rcases le_total x 1 with h | h
  · rw [min_eq_right h]
    nlinarith [ht.2]
  · rw [min_eq_left h]
    nlinarith [ht.1]

theorem ae_zero_of_test (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P)
    (hv : Measurable v) (hg : Integrable g μ) (h₀ : 0 ≤ g)
    {f : Weight} (hf : ∀ n a, f n a ∈ Set.Icc (0 : ℝ) 1)
    (hfair : Tendsto (fun n => (reference n).expect (fun a => 1 - f n a)) atTop (𝓝 0))
    (halt : ∀ᵐ w ∂μ, 0 < g w →
      Tendsto (fun n => (model v n w).expect (f n)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => relative (weight μ v g) n (history X n ω)) atTop (𝓝 0) := by
  let D := relative (weight μ v g)
  let C (n : ℕ) (ω : Ω) := min 1 (D n (history X n ω))
  have hd (n : ℕ) (a : Row n) : 0 ≤ D n a :=
    mul_nonneg (by positivity) ((weight_coherent hv hg h₀).nonneg n a)
  have hc (n : ℕ) : Integrable (C n) P := history_integrable hiid n (fun a => min 1 (D n a))
  have hn (n : ℕ) (ω : Ω) : 0 ≤ C n ω := le_min zero_le_one (hd _ _)
  have he := hfair.add (test_mean hv hg h₀ hf halt)
  rw [add_zero] at he
  have ht : Tendsto (fun n => ∫ ω, C n ω ∂P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun n => integral_nonneg (hn n)) (fun n => ?_)
    have hi (q : Row n → ℝ) : Integrable (fun ω => q (history X n ω)) P :=
      history_integrable hiid n q
    have hr : (reference n).expect (fun a => 1 - f n a) =
        ∫ ω, 1 - f n (history X n ω) ∂P :=
      ((fair_prefix hiid n).integral_joint (fun a => 1 - f n a)).symm
    rw [hr, ← integrate_test hiid hv hg, ← integral_add (hi (fun a => 1 - f n a))
      (hi (fun a => D n a * f n a))]
    exact integral_mono (hc n) (hi (fun a => 1 - f n a + D n a * f n a))
      fun ω => test_bound (hf _ _)
  have hm : TendstoInMeasure P C atTop 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
    have hh := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at hh
    refine hh.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm (hc n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hc n)]
    simp only [Real.norm_of_nonneg (hn n _)]
  obtain ⟨s, hs, he⟩ := hm.exists_seq_tendsto_ae
  filter_upwards [he, ae_weight_limit hiid hv hg h₀] with ω hω hw
  obtain ⟨c, _, hlim⟩ := hw
  have hz : min 1 c = (0 : ℝ) :=
    tendsto_nhds_unique ((tendsto_const_nhds.min hlim).comp hs.tendsto_atTop) hω
  rcases le_total 1 c with h | h
  · exact (one_ne_zero ((min_eq_left h).symm.trans hz)).elim
  rw [min_eq_right h] at hz
  exact hz ▸ hlim

end Rati.SLT.BinaryEvidence
