/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LossWeight
import RatiSLTExamples.HistoryDecisions
import RatiSLTExamples.UniformSpeed

/-!
# Learning the speed endpoint and the observable signal at zero

If speed mass near the fastest allowed speed b has positive exponent,
all positive posterior moments of the gap b - α have scale (log n)^(-r).
At a zero signal no speed can be identified from the true law.
This is a statement about how posterior mass is allocated.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe

open MeasureTheory Set Filter SingularLearningTheory BinaryEvidence UnknownSpeed
open scoped Topology ENNReal

theorem UnknownSpeed.uniform_exponents {a b : ℝ} (hab : a < b) :
    HasLLCExponentsOn (uniformSpeed hab) univ (speedGap b) 1 1 := by
  have hd := sub_pos.mpr hab
  rw [hasLLCExponentsOn_iff_eventually_bounds]
  refine ⟨(b-a)⁻¹, by positivity, (b-a)⁻¹, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hd] with t ht
  have he : (univ ∩ {α | speedGap b α ≤ t}) ∩ Icc a b = Icc (b-t) b := by
    ext α
    simp only [univ_inter, mem_inter_iff, mem_ofPred_eq, mem_Icc, speedGap, max_le_iff]
    constructor
    · exact fun h => ⟨by linarith [h.1.1], h.2.2⟩
    · exact fun h => ⟨⟨by linarith [h.1], ht.1.le⟩, by linarith [h.1, ht.2], h.2⟩
  have hv : sublevelVol (uniformSpeed hab) univ (speedGap b) t = (b-a)⁻¹ * llcScale 1 1 t := by
    rw [sublevelVol, uniformSpeed, ProbabilityTheory.cond, smul_apply,
      Measure.restrict_apply' measurableSet_Icc, he, smul_eq_mul, Real.volume_Icc,
      Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hd.le, sub_sub_cancel, ENNReal.toReal_ofReal ht.1.le]
    simp [llcScale]
  exact ⟨hv.ge, hv.le⟩

namespace Ages

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} {S : Set U} {f : U → ℝ}
  {ν : Measure ℝ} [IsFiniteMeasure ν] {b l m p q r : ℝ}

def gapMoment (μ : Measure U) (S : Set U) (f : U → ℝ) (ν : Measure ℝ) (b r : ℝ) :=
  cost (joint μ S ν) (fun z => f z.1) Prod.snd (fun z => speedGap b z.2 ^ r)

theorem gap_finite (hb : b ≤ 1 / 2) (ha : ∀ᵐ α ∂ν, α ∈ Icc 0 b) (hr : 0 ≤ r) :
    weightedPrior ν (fun α => speedGap b α ^ r) univ ≠ ⊤ := by
  rw [weightedPrior, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  refine ne_top_of_le_ne_top (b := ∫⁻ _ : ℝ, 1 ∂ν) (by simp) (lintegral_mono_ae ?_)
  filter_upwards [ha] with α hα
  refine ENNReal.ofReal_le_one.mpr (Real.rpow_le_one (le_max_right _ _) ?_ hr)
  exact max_le (by linarith [hα.1]) zero_le_one

variable (h : HasLLCExponentsOn μ S (fun w => f w ^ 2) l m) (hl : 0 < l)
  (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hf : Measurable f)
  (hν : HasLLCExponentsOn ν univ (speedGap b) p q) (hb : b ≤ 1 / 2)
  (hx : ∀ w ∈ S, |f w| ≤ 1) (ha : ∀ᵐ α ∂ν, α ∈ Icc 0 b)

include h hl hS hμ hf hν hb hx ha

theorem gap_log_rate (hp : 0 < p) (hr : 0 ≤ r) :
    HasLogRate reference (gapMoment μ S f ν b r) (fun n => Real.log n ^ (-r)) := by
  have hw := weightedPrior_loss_power hν hp MeasurableSet.univ (measure_ne_top _ _)
    (by unfold speedGap; fun_prop) (fun _ _ => le_max_right _ _) hr
  have ht := speed_log_rate (k := fun α => speedGap b α ^ r)
    h hl hS hμ hf hν hb hx ha (by unfold speedGap; fun_prop)
    (fun _ => Real.rpow_nonneg (le_max_right _ _) _) hw (gap_finite hb ha hr)
  simpa only [changeScale, sub_self, Real.rpow_zero, mul_one, sub_add_cancel_left,
    gapMoment] using ht

theorem signal_log_rate :
    HasLogRate reference (jointCost μ S (fun w => f w ^ 2) f ν)
      (fun n => (endpointStrength b n)⁻¹) := by
  have hw := weightedPrior_loss h hl hS hμ (by fun_prop) (fun _ _ => sq_nonneg _)
  have ht := decision_log_rate (g := fun w => f w ^ 2) h hl hS hμ hf hν hb hx ha
    (hf.pow_const 2) (fun _ => sq_nonneg _)
    hw (by positivity) (weightedPrior_finite (c := 1) hS hμ (fun w hw => by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hx w hw) 2))
  simpa only [changeScale, sub_self, Real.rpow_zero, mul_one, sub_add_cancel_left,
    Real.rpow_neg_one] using ht

end Ages
end Rati.SLT.DiscountProbe
