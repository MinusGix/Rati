/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorEntropy

/-! # Relative entropy from a lower bound on mass

A measure dominating a positive fraction of another measure at
each point admits a KL bound in terms of that fraction. Only the
logarithm needs to be integrable. There need be no uniform lower
bound and the larger measure can have a singular component.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory Real Set Filter
open scoped ENNReal Topology
variable {W : Type*} [MeasurableSpace W] {μ ν : Measure W}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : W → ℝ}

theorem rn_lower_of_weight (hf : Measurable f)
    (h : μ.withDensity (fun w => ENNReal.ofReal (f w)) ≤ ν) :
    ∀ᵐ w ∂μ, f w ≤ (ν.rnDeriv μ w).toReal := by
  let ξ := μ.withDensity (fun w => ENNReal.ofReal (f w))
  have : IsFiniteMeasure ξ := isFiniteMeasure_of_le ν h
  have hd := Measure.rnDeriv_add (ν - ξ) ξ μ
  rw [Measure.sub_add_cancel_of_le h] at hd
  filter_upwards [hd, Measure.rnDeriv_withDensity μ hf.ennreal_ofReal,
    Measure.rnDeriv_lt_top ν μ] with w hw hw' ht
  rcases le_total (f w) 0 with hn|hn
  · exact hn.trans ENNReal.toReal_nonneg
  refine (ENNReal.toReal_ofReal hn).symm.le.trans (ENNReal.toReal_mono ht.ne ?_)
  rw [hw, Pi.add_apply, ← hw']
  exact le_add_self

theorem integrable_llr_of_upper (ha : μ ≪ ν) (hi : Integrable f μ)
    (hu : llr μ ν ≤ᵐ[μ] f) : Integrable (llr μ ν) μ := by
  refine integrable_of_le_of_le (measurable_llr _ _).aestronglyMeasurable ?_ hu
    (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := μ)).neg hi
  filter_upwards [exp_neg_llr ha] with w hw
  change -(ν.rnDeriv μ w).toReal ≤ _
  rw [← hw]
  linarith only [Real.add_one_le_exp (-llr μ ν w)]

theorem kl_weight_bound (hf : Measurable f) (hp : ∀ᵐ w ∂μ, 0 < f w)
    (hi : Integrable (fun w => log (f w)) μ)
    (h : μ.withDensity (fun w => ENNReal.ofReal (f w)) ≤ ν) :
    InformationTheory.klDiv μ ν ≠ ∞ ∧
      (InformationTheory.klDiv μ ν).toReal ≤ -∫ w, log (f w) ∂μ := by
  have ha : μ ≪ ν := (withDensity_absolutelyContinuous' hf.ennreal_ofReal.aemeasurable
    (hp.mono fun w hw => (ENNReal.ofReal_pos.mpr hw).ne')).trans
      (Measure.absolutelyContinuous_of_le h)
  have hu : llr μ ν ≤ᵐ[μ] -(fun w => log (f w)) := by
    filter_upwards [rn_lower_of_weight hf h, hp, exp_neg_llr ha] with w hw hpw he
    rw [← he] at hw
    change llr μ ν w ≤ -log (f w)
    have hh := log_le_log hpw hw
    rw [log_exp] at hh
    exact le_neg.mpr hh
  have hint := integrable_llr_of_upper ha hi.neg hu
  refine ⟨InformationTheory.klDiv_ne_top ha hint, ?_⟩
  rw [InformationTheory.toReal_klDiv_of_measure_eq ha (by simp), ← integral_neg]
  exact integral_mono_ae hint hi.neg hu

theorem kl_fraction_bound {c : ℝ} (hc : 0 < c) (h : ENNReal.ofReal c • μ ≤ ν) :
    InformationTheory.klDiv μ ν ≠ ∞ ∧ (InformationTheory.klDiv μ ν).toReal ≤ -log c := by
  have hb := kl_weight_bound (f := fun _ => c) (μ := μ) (ν := ν) measurable_const
    (Eventually.of_forall fun _ => hc) (integrable_const _) (by rwa [withDensity_const])
  simpa using hb

end Rati.SLT.LawFamily
