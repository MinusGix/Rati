/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignalPrior
import RatiSLTExamples.ProductLimits
import RatiSLTExamples.HistoryModels

/-!
# Different limiting reward decisions at the same nonzero signal

After retaining observations, uncertainty about any speed through
1 / 2 disappears at a nonzero signal, even when the speed prior has
a faster tail. Ambiguity between reward and amplitude remains.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Filter MeasureTheory Set ProbeRates BinaryEvidence
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Bool} {x b : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem latent_report {n : ℕ} (a : Row n) :
    fullLatent ν n a = jointCost volume box (fun w => ProductDecision.cost (w 0 * w 1))
      (fun w => w 0 * w 1) ν n a := by
  have hi : IntegrableOn (fun w : W => ProductDecision.cost (w 0 * w 1)) box := by
    refine ContinuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc) ?_
    exact (ProductDecision.continuous_cost.comp (by fun_prop)).continuousOn
  rw [fullLatent, jointCost_full box_finite (by fun_prop) box_integrable,
    jointCost_full box_finite (by fun_prop) hi]
  exact product_decision (continuous_fullLikelihood ν a)

theorem latent_model_full {n : ℕ} (a : Row n) :
    fullLatent ν n a = ProductModel.latentCost (fullLikelihood ν a) := by
  rw [fullLatent, jointCost_full box_finite (by fun_prop) box_integrable,
    ProductModel.latentCost, latent_integral (continuous_fullLikelihood ν a) (by fun_prop),
    latent_integral (continuous_fullLikelihood ν a) (by exact continuous_const),
    div_div_div_cancel_right₀ (by norm_num : (4 : ℝ) ≠ 0)]
  simp only [Pi.one_apply, one_mul, posteriorMean]

theorem direct_model_full {n : ℕ} (a : Row n) :
    fullDirect ν n a = ProductModel.directCost (fullLikelihood ν a) := by
  rw [fullDirect, jointCost_full isCompact_Icc.measure_lt_top.ne measurable_id
    square_integrable, ProductModel.directCost_eq]
  rfl

variable (hs : IsProbeSample P (fun i : ℕ => decay b (i + 1)) x X)
  (hb : b ∈ Icc 0 (1 / 2)) (hx : |x| ≤ 1) (hx' : x ≠ 0)
  (ha : ∀ᵐ a ∂ν, 0 ≤ a)

include hs hb hx hx' ha

theorem observable_limit {U : Type*} [MeasurableSpace U]
    {μ : Measure U} {S : Set U} {f : U → ℝ} {G : ℝ → ℝ} {d : ℝ}
    (hμ : μ S ≠ ⊤) (hf : Measurable f) (hu : ∀ᵐ w ∂μ.restrict S, |f w| ≤ 1)
    (ht : Thick (joint μ S ν) (fun w => f w.1) Prod.snd x b)
    (hg : Measurable G) (hg' : ∀ᵐ w ∂μ.restrict S, |G (f w)| ≤ d)
    (hG : ContinuousAt G x) :
    ∀ᵐ ω ∂P, Tendsto (fun n => jointCost μ S (fun w => G (f w)) f ν n (history X n ω))
      atTop (𝓝 (G x)) := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hμ
  have : IsFiniteMeasure (joint μ S ν) := by unfold joint; infer_instance
  let F (w : U × ℝ) := f w.1
  have hF : Measurable F := hf.comp measurable_fst
  have hv : ∀ᵐ w ∂joint μ S ν, |F w| ≤ 1 := Measure.quasiMeasurePreserving_fst.ae hu
  have hh : ∀ᵐ w ∂joint μ S ν, |F w| ≤ 1 ∧ 0 ≤ w.2 :=
    hv.and (Measure.quasiMeasurePreserving_snd.ae ha)
  have hG' : ∀ᵐ w ∂joint μ S ν, |G (F w)| ≤ d :=
    Measure.quasiMeasurePreserving_fst.ae hg'
  exact functional_limit hs ht hb hx hx' hF measurable_snd hh hg hG hG'

variable (hp : PolynomialMass ν b)
include hp

theorem decision_limits :
    ∀ᵐ ω ∂P, Tendsto (fun n => fullDirect ν n (history X n ω)) atTop (𝓝 (x ^ 2)) ∧
      Tendsto (fun n => fullLatent ν n (history X n ω)) atTop
        (𝓝 (ProductDecision.cost x)) := by
  have hd := observable_limit hs hb hx hx' ha (G := fun z => z ^ 2)
    (f := id) (d := 1) isCompact_Icc.measure_lt_top.ne
    measurable_id ((ae_restrict_mem measurableSet_Icc).mono fun _ h => abs_le.mpr h)
    (direct_thick hp hx) (by fun_prop)
    ((ae_restrict_mem measurableSet_Icc).mono fun z hz => by
      rw [abs_of_nonneg (sq_nonneg _)]
      simpa using pow_le_pow_left₀ (abs_nonneg z) (abs_le.mpr hz) 2)
    (by fun_prop)
  have hl := observable_limit hs hb hx hx' ha (G := ProductDecision.cost)
    (f := fun w : W => w 0 * w 1)
    (d := 1) box_finite (by fun_prop)
    ((ae_restrict_mem box_measurable).mono fun _ hw => abs_prod_le hw)
    (latent_thick hp hx) ProductDecision.continuous_cost.measurable
    ((ae_restrict_mem box_measurable).mono fun w hw => by
      obtain ⟨h₁, h₂⟩ := ProductDecision.cost_mem (abs_prod_le hw)
      exact (abs_of_nonneg h₁).le.trans h₂)
    ProductDecision.continuous_cost.continuousAt
  filter_upwards [hd, hl] with ω h h'
  refine ⟨h, ?_⟩
  simp_rw [latent_report]
  exact h'

theorem opposite_actions {t : ℝ} (ht : x ^ 2 < t) (hu : t < ProductDecision.cost x) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, fullDirect ν n (history X n ω) < t ∧
      t < fullLatent ν n (history X n ω) := by
  filter_upwards [decision_limits hs hb hx hx' ha hp] with ω hw
  exact (hw.1.eventually (gt_mem_nhds ht)).and (hw.2.eventually (lt_mem_nhds hu))

end Rati.SLT.DiscountProbe.Ages.SpeedBand
