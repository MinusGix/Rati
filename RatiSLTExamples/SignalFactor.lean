/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogArithmetic
import RatiSLTExamples.SignalProduct
import RatiSLTExamples.SignalCosts

/-!
# Model evidence at nonzero signals

The models may use different priors for the exponent. At either
signal endpoint, the latent model pays for the vanishing density
of the product in addition to any difference in speed mass.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Filter MeasureTheory Set ProbeRates BinaryEvidence ProductModel

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} [IsFiniteMeasure μ]
  {f : U → ℝ} {ν η : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
  {n : ℕ} {x b : ℝ} {q p : ℕ} {M N : ℝ → ℝ}

/-- The factor comparing a latent model with speed prior η to a
direct model with speed prior ν. Both reward priors are normalized. -/
def pairFactor (ν η : Measure ℝ) : Weight :=
  fun _ a => ProductModel.latent (fullLikelihood η a) 1 / ProductModel.direct (fullLikelihood ν a) 1

theorem marginal_full (hf : Measurable f) (a : Row n) :
    weight (μ.prod ν) (curve f) 1 n a = ∫ w, fullLikelihood ν a (f w) ∂μ := by
  have hv : Measurable (curve f) := sequence_measurable (hf.comp measurable_fst) measurable_snd
  simp only [weight, Pi.one_apply, one_mul]
  rw [integral_prod _ (likelihood_integrable hv a)]
  rfl

theorem pairFactor_eq (u : ℕ → ℝ) (a : Row n) :
    pairFactor ν η n a = 1/2 *
      (evidenceAt (cube.prod η) u (curve productSignal) n a /
        evidenceAt (flat.prod ν) u (curve id) n a) := by
  have : IsFiniteMeasure cube := isFiniteMeasure_restrict.mpr box_finite
  rw [pairFactor, latent_integral (g := 1) (continuous_fullLikelihood η a) continuous_const,
    ProductModel.direct, evidenceAt,evidenceAt,div_div_div_cancel_right₀ (truth_pos u a).ne',
    marginal_full (by unfold productSignal; fun_prop),marginal_full measurable_id]
  simp only [Pi.one_apply,one_mul,id_eq,cube,flat,productSignal,ProductModel.unitInterval,interval]
  ring

theorem pairFactor_rate (hν : SpeedMass ν b q M) (hη : SpeedMass η b p N)
    (hx : |x| ≤ 1) (hx' : x ≠ 0) (hb : b ∈ Icc 0 (1 / 2)) :
    HasLogRate (truth (path x b)) (pairFactor ν η)
      (fun n => rewardWidth b n ^ productOrder x * (N (speedWidth b n) / M (speedWidth b n))) := by
  have hd := (both_sharp hν hx hx' hb).1.evidence
  have hl := (both_sharp hη hx hx' hb).2.evidence
  refine ((hl.div hd).const_mul (by norm_num : (0 : ℝ) < 1/2)).congr
    (Eventually.of_forall fun _ a => (pairFactor_eq _ a).symm) ?_
  filter_upwards [eventually_valid hb,hν.eventually_pos hb] with n h hm
  have hp := h.noise_pos
  simp only [stripScale,pow_zero,mul_one]
  field_simp

def fullFactor (ν : Measure ℝ) : Weight := fun _ a => factor (fullLikelihood ν a)

theorem fullFactor_rate (hν : SpeedMass ν b q M)
    (hx : |x| ≤ 1) (hx' : x ≠ 0) (hb : b ∈ Icc 0 (1 / 2)) :
    HasLogRate (truth (path x b)) (fullFactor ν)
      (fun n => rewardWidth b n ^ productOrder x) := by
  refine (pairFactor_rate hν hν hx hx' hb).congr
    (Eventually.of_forall fun _ _ => rfl) ?_
  filter_upwards [hν.eventually_pos hb] with n hn
  rw [div_self hn.ne',mul_one]

def fullProb (ν : Measure ℝ) (ρ : ℕ → ℝ) : Weight :=
  fun n a => directProb (ρ n) (fullLikelihood ν a)

theorem probability_of_rate {s : ℕ → ℝ}
    (hf : HasLogRate (truth (path x b)) (fullFactor ν) s)
    {ρ : ℕ → ℝ} (hρ : ∀ᶠ n in atTop, 0 < ρ n) :
    let u := fun n => ρ n * s n
    HasLogRate (truth (path x b)) (fullProb ν ρ) (fun n => 1 / (1 + u n)) ∧
      HasLogRate (truth (path x b)) (fun n a => 1 - fullProb ν ρ n a)
        (fun n => u n / (1 + u n)) := by
  have he : fullProb ν ρ = fun n a => 1 / (1 + ρ n * fullFactor ν n a) :=
    funext fun _ => funext fun a =>
      prob_factor (continuous_fullLikelihood ν a) (fullLikelihood_pos a) _
  rw [he]
  exact ((HasLogRate.deterministic hρ).mul hf).probabilities

/-- The same relative prior odds are used for each record of a
given length. No boundedness or convergence of those odds is needed. -/
theorem probability_rates (hν : SpeedMass ν b q M)
    (hx : |x| ≤ 1) (hx' : x ≠ 0) (hb : b ∈ Icc 0 (1 / 2))
    {ρ : ℕ → ℝ} (hρ : ∀ᶠ n in atTop, 0 < ρ n) :
    let u := fun n => ρ n * rewardWidth b n ^ productOrder x
    HasLogRate (truth (path x b)) (fullProb ν ρ) (fun n => 1 / (1 + u n)) ∧
      HasLogRate (truth (path x b)) (fun n a => 1 - fullProb ν ρ n a)
        (fun n => u n / (1 + u n)) :=
  probability_of_rate (fullFactor_rate hν hx hx' hb) hρ

end Rati.SLT.DiscountProbe.Ages.SpeedBand
