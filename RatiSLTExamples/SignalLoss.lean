/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductLoss
import RatiSLTExamples.SignalTransfer
import RatiSLTExamples.SignalCosts

/-!
# When does a posterior draw recover the signed reward?

The direct model can identify the reward at nonzero signals. The
product model has an exact polarity symmetry on every record. The
posterior mean of its signed reward stays at zero, even when the
signal determines the magnitude.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open MeasureTheory Filter Set ProbeRates BinaryEvidence
open scoped ENNReal Topology

variable {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

def directError (r : ℝ) :=
  jointCost volume (Icc (-1 : ℝ) 1) (fun z => (z - r) ^ 2) id

def latentError (r : ℝ) :=
  jointCost volume box (fun w => (w 0 - r) ^ 2) (fun w => w 0 * w 1)

def latentMean := jointCost volume box (fun w => w 0) (fun w => w 0 * w 1)

theorem latent_report_eq {g : ℝ → ℝ} (hg : Continuous g) (a : Row n) :
    jointCost volume box (fun w => g (w 0)) (fun w => w 0 * w 1) ν n a =
      ProductModel.latent (fullLikelihood ν a) g / ProductModel.latent (fullLikelihood ν a) 1 := by
  have hi : IntegrableOn (fun w : W => g (w 0)) box :=
    (hg.comp (continuous_apply 0)).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc)
  rw [jointCost_full box_finite (by fun_prop) hi,
    latent_integral (continuous_fullLikelihood ν a) hg,
    latent_integral (continuous_fullLikelihood ν a) (by exact continuous_const),
    div_div_div_cancel_right₀ (by norm_num : (4 : ℝ) ≠ 0)]
  simp only [Pi.one_apply, one_mul, posteriorMean]

theorem latentMean_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] (a : Row n) :
    latentMean ν n a = 0 := by
  refine (latent_report_eq (ν := ν) (g := id) continuous_id a).trans ?_
  rw [ProductModel.latent_signed, zero_div]

theorem latentError_eq (r : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (a : Row n) :
    latentError r ν n a = fullLatent ν n a + r ^ 2 := by
  rw [latentError, latent_report_eq (g := fun x => (x - r) ^ 2) (by fun_prop),
    ProductModel.latent_error_eq (continuous_fullLikelihood ν a) (fullLikelihood_pos a) r,
    latent_model_full]

theorem latentError_lower (r : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (a : Row n) :
    r ^ 2 ≤ latentError r ν n a := by
  rw [latentError_eq, latent_model_full]
  exact le_add_of_nonneg_left (ProductModel.latentCost_nonneg
    (fun _ => (fullLikelihood_pos _ _).le))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {r y x b : ℝ} (ha : ∀ᵐ a ∂ν, 0 ≤ a)

include ha

theorem latent_recovers_iff (hs : IsProbeSample P (fun i : ℕ => decay b (i + 1)) (r*y) X) :
    ∀ᵐ ω ∂P, Tendsto (fun n => latentError r ν n (history X n ω)) atTop (𝓝 0) ↔
      r = 0 ∧ ν (Ioi (1 / 2)) = 0 := by
  by_cases hr : r = 0
  · subst r
    have he : finiteEnergy (0 * y) b := Or.inl (zero_mul _)
    filter_upwards [finite_prior_boundary hs he ha] with ω hw
    simpa only [latentError_eq, zero_pow (by decide : 2 ≠ 0), add_zero, true_and] using hw.2
  refine Eventually.of_forall fun ω => iff_of_false (fun ht => ?_) (fun h => hr h.1)
  exact (sq_pos_of_ne_zero hr).not_ge
    (ge_of_tendsto ht (Eventually.of_forall fun _ => latentError_lower _ _ _))

theorem error_at_signal [IsProbabilityMeasure P]
    (hs : IsProbeSample P (fun i : ℕ => decay b (i + 1)) x X)
    (hb : b ∈ Icc 0 (1 / 2)) (hx : |x| ≤ 1) (hx' : x ≠ 0) (hp : PolynomialMass ν b) :
    ∀ᵐ ω ∂P, Tendsto (fun n => directError x ν n (history X n ω)) atTop (𝓝 0) ∧
      ∀ r, Tendsto (fun n => latentError r ν n (history X n ω)) atTop
        (𝓝 (ProductDecision.cost x + r ^ 2)) := by
  have h := observable_limit hs hb hx hx' ha (G := fun z => (z-x) ^ 2)
    (f := id) (d := 4) isCompact_Icc.measure_lt_top.ne
    measurable_id ((ae_restrict_mem measurableSet_Icc).mono fun _ h => abs_le.mpr h)
    (direct_thick hp hx) (by fun_prop)
    ((ae_restrict_mem measurableSet_Icc).mono fun z hz =>
      signalLoss_le (f := id) (w := z) hx (abs_le.mpr hz)) (by fun_prop)
  rw [sub_self, zero_pow (by decide : 2 ≠ 0)] at h
  filter_upwards [h, decision_limits hs hb hx hx' ha hp] with ω hw ht
  refine ⟨hw, fun r => ?_⟩
  simp_rw [latentError_eq]
  exact ht.2.add_const _

end Rati.SLT.DiscountProbe.Ages.SpeedBand
