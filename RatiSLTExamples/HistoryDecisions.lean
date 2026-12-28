/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.HistoryEvidence

/-!
# Joint decision rates with an unknown exponent

A cost g(w) k(α) can weight the reward prior, the speed prior or both.
Take differences of the ordinary and weighted sublevel exponents on
each side. Reward and speed terms use different information scales.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open MeasureTheory Set Filter SingularLearningTheory BinaryEvidence UnknownSpeed
open scoped Topology ENNReal

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} {S : Set U} {f g : U → ℝ}
  {ν : Measure ℝ} [IsFiniteMeasure ν] {k : ℝ → ℝ} {b l m p q l' m' p' q' : ℝ}

def productCost (μ : Measure U) (S : Set U) (f : U → ℝ) (ν : Measure ℝ)
    (g : U → ℝ) (k : ℝ → ℝ) :=
  cost (joint μ S ν) (fun z => f z.1) Prod.snd (fun z => g z.1 * k z.2)

theorem product_ratio (hS : MeasurableSet S)
    (hg : Measurable g) (hg₀ : 0 ≤ g) (hk : Measurable k) (hk₀ : 0 ≤ k)
    (n : ℕ) (a : Row n) :
    productCost μ S f ν g k n a =
      normalizer (weightedPrior μ g) S f (weightedPrior ν k) n a / normalizer μ S f ν n a := by
  have hp : joint (weightedPrior μ g) S (weightedPrior ν k) =
      weightedPrior (joint μ S ν) (fun z => g z.1 * k z.2) := by
    rw [joint, joint, weightedPrior, weightedPrior, weightedPrior, restrict_withDensity hS,
      prod_withDensity hg.ennreal_ofReal hk.ennreal_ofReal]
    simp only [ENNReal.ofReal_mul (hg₀ _)]
  rw [productCost, cost, posteriorMean_eq_ratio (g := fun z : U × ℝ => g z.1 * k z.2)
    MeasurableSet.univ
    ((hg.comp measurable_fst).mul (hk.comp measurable_snd))
    (fun z _ => mul_nonneg (hg₀ z.1) (hk₀ z.2)), normalizer, normalizer,
    marginal, marginal, hp, BinaryEvidence.relative, BinaryEvidence.relative,
    mul_div_mul_left _ _ (by positivity)]
  simp only [BinaryEvidence.weight, Pi.one_apply, one_mul, setIntegral_univ]
  rfl

def changeScale (l m l' m' A : ℝ) := A ^ (l-l') * Real.log A ^ (m'-m)

theorem scale_quotient {A : ℝ} (hA : 1 < A) :
    laplaceScale l' m' A / laplaceScale l m A = changeScale l m l' m' A := by
  rw [laplaceScale, laplaceScale, mul_div_mul_comm,
    ← Real.rpow_sub (zero_lt_one.trans hA), ← Real.rpow_sub (Real.log_pos hA), changeScale]
  ring_nf

theorem weighted_one {V : Type*} [MeasurableSpace V] (ρ : Measure V) :
    weightedPrior ρ 1 = ρ := by
  simp only [weightedPrior, Pi.one_apply, ENNReal.ofReal_one]
  exact withDensity_one

variable (h : HasLLCExponentsOn μ S (fun w => f w ^ 2) l m) (hl : 0 < l)
  (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hf : Measurable f)
  (hν : HasLLCExponentsOn ν univ (speedGap b) p q) (hb : b ≤ 1 / 2)
  (hx : ∀ w ∈ S, |f w| ≤ 1) (ha : ∀ᵐ α ∂ν, α ∈ Icc 0 b)

include h hl hS hμ hf hν hb hx ha

theorem product_log_rate
    (hg : Measurable g) (hg₀ : 0 ≤ g) (hk : Measurable k) (hk₀ : 0 ≤ k)
    (hw : HasLLCExponentsOn (weightedPrior μ g) S (fun w => f w ^ 2) l' m')
    (hl' : 0 < l') (hμ' : weightedPrior μ g S ≠ ⊤)
    (hv : HasLLCExponentsOn (weightedPrior ν k) univ (speedGap b) p' q')
    (hν' : weightedPrior ν k univ ≠ ⊤) :
    HasLogRate reference (productCost μ S f ν g k) (fun n =>
      changeScale l m l' m' (endpointStrength b n) * changeScale p q p' q' (Real.log n)) := by
  have : IsFiniteMeasure (weightedPrior ν k) := ⟨hν'.lt_top⟩
  have ha' : ∀ᵐ α ∂weightedPrior ν k, α ∈ Icc 0 b :=
    ha.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have h₁ := evidence_log_rate hw hl' hS hμ' hf hv hb hx ha'
  have h₂ := evidence_log_rate h hl hS hμ hf hν hb hx ha
  refine (h₁.div h₂).congr
    (Eventually.of_forall fun n a => (product_ratio hS hg hg₀ hk hk₀ n a).symm) ?_
  filter_upwards [(endpoint_atTop hb).eventually (eventually_gt_atTop 1),
    log_n_atTop.eventually (eventually_gt_atTop 1)] with n hn ht
  rw [evidenceScale, evidenceScale, mul_div_mul_comm, scale_quotient hn, scale_quotient ht]

/-- The entire speed factor cancels for a reward-only target. -/
theorem decision_log_rate
    (hg : Measurable g) (hg₀ : 0 ≤ g)
    (hw : HasLLCExponentsOn (weightedPrior μ g) S (fun w => f w ^ 2) l' m')
    (hl' : 0 < l') (hμ' : weightedPrior μ g S ≠ ⊤) :
    HasLogRate reference (jointCost μ S g f ν)
      (fun n => changeScale l m l' m' (endpointStrength b n)) := by
  have ht := product_log_rate h hl hS hμ hf hν hb hx ha hg hg₀
    (k := 1) measurable_const (fun _ => zero_le_one) hw hl' hμ' (p' := p) (q' := q)
    (by rw [weighted_one]; exact hν) (by rw [weighted_one]; exact measure_ne_top _ _)
  refine ht.congr (Eventually.of_forall fun n a => ?_) (Eventually.of_forall fun n => ?_)
  · simp only [productCost, Pi.one_apply, mul_one, jointCost]
  · simp [changeScale]

/-- Dually the signal factor cancels for a speed-only target. -/
theorem speed_log_rate (hk : Measurable k) (hk₀ : 0 ≤ k)
    (hv : HasLLCExponentsOn (weightedPrior ν k) univ (speedGap b) p' q')
    (hν' : weightedPrior ν k univ ≠ ⊤) :
    HasLogRate reference (cost (joint μ S ν) (fun z => f z.1) Prod.snd (fun z => k z.2))
      (fun n => changeScale p q p' q' (Real.log n)) := by
  have ht := product_log_rate h hl hS hμ hf hν hb hx ha
    (g := 1) (l' := l) (m' := m) measurable_const (fun _ => zero_le_one) hk hk₀
    (by rw [weighted_one]; exact h) hl (by rw [weighted_one]; exact hμ) hv hν'
  refine ht.congr (Eventually.of_forall fun n a => ?_) (Eventually.of_forall fun n => ?_)
  · simp only [productCost, Pi.one_apply, one_mul]
  · simp [changeScale]

end Rati.SLT.DiscountProbe.Ages
