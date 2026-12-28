/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LossWeight
import Mathlib.MeasureTheory.Integral.Layercake

/-! # A sublevel formula for power-weighted volume

For a threshold ε, average over the volume at smaller thresholds
ε u^(1/r). The resulting integral is the difference between ordinary
volume and the moment of (K/ε)^r on the sublevel set.
-/

noncomputable section
namespace Rati.SLT
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W} {K : W → ℝ}
  {l m c r ε : ℝ}

omit [MeasurableSpace W] in
private theorem smaller_level (h₀ : ∀ w ∈ S, 0 ≤ K w) (hε : 0 < ε) (hr : 0 < r)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    {w | t ≤ 1 - K w ^ r / ε ^ r} ∩ (S ∩ {w | K w ≤ ε}) =
      S ∩ {w | K w ≤ ε * (1 - t) ^ r⁻¹} := by
  have hl (w : W) (hw : w ∈ S) :
      K w ≤ ε * (1 - t) ^ r⁻¹ ↔ t ≤ 1 - K w ^ r / ε ^ r := by
    rw [mul_comm, ← div_le_iff₀ hε, Real.le_rpow_inv_iff_of_pos
      (div_nonneg (h₀ w hw) hε.le) (sub_nonneg.mpr ht.2) hr, Real.div_rpow (h₀ w hw) hε.le,
      le_sub_comm]
  have hm : ε * (1 - t) ^ r⁻¹ ≤ ε := mul_le_of_le_one_right hε.le
    (Real.rpow_le_one (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1.le) (by positivity))
  exact Set.ext fun w => ⟨fun hw => ⟨hw.2.1, (hl w hw.2.1).mpr hw.1⟩,
    fun hw => ⟨(hl w hw.1).mp hw.2, hw.1, le_trans hw.2 hm⟩⟩

theorem sublevel_moment (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) (hr : 0 < r) (hε : 0 < ε) :
    let V := sublevelVol μ S K
    let U := sublevelVol (weightedPrior μ (fun w => K w ^ r)) S K
    V ε - U ε / ε ^ r = ∫ t in Ioc (0 : ℝ) 1, V (ε * t ^ r⁻¹) := by
  intro V U
  let A := S ∩ {w | K w ≤ ε}
  have hA : MeasurableSet A := hS.inter (measurableSet_le hK measurable_const)
  have hfin : μ A ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hμ
  have hu : ∀ᵐ w ∂μ.restrict A, 0 ≤ K w ^ r ∧ K w ^ r ≤ ε ^ r :=
    (ae_restrict_mem hA).mono fun w hw =>
      ⟨Real.rpow_nonneg (h₀ w hw.1) _, Real.rpow_le_rpow (h₀ w hw.1) hw.2 hr.le⟩
  have hi : IntegrableOn (fun w => K w ^ r) A μ := by
    refine (integrableOn_const (C := ε ^ r) hfin).mono'
      (hK.pow_const r).aestronglyMeasurable ?_
    exact hu.mono fun _ h => (Real.norm_of_nonneg h.1).trans_le h.2
  have h₀' : 0 ≤ᵐ[μ.restrict A] (fun w => K w ^ r) := hu.mono fun _ h => h.1
  have he : U ε = ∫ w in A, K w ^ r ∂μ := by
    change (weightedPrior μ (fun w => K w ^ r) A).toReal = _
    rw [weightedPrior, withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal hi h₀',
      ENNReal.toReal_ofReal (integral_nonneg_of_ae h₀')]
  have hc := integrableOn_const (μ := μ) (s := A) (C := (1 : ℝ)) hfin
  have hh : IntegrableOn (fun w => 1 - K w ^ r / ε ^ r) A μ := hc.sub (hi.div_const _)
  have h₁ : ∀ᵐ w ∂μ.restrict A, 0 ≤ 1 - K w ^ r / ε ^ r :=
    hu.mono fun _ h => sub_nonneg.mpr ((div_le_one (by positivity)).mpr h.2)
  have h₂ : ∀ᵐ w ∂μ.restrict A, 1 - K w ^ r / ε ^ r ≤ 1 :=
    hu.mono fun _ h => sub_le_self _ (div_nonneg h.1 (by positivity))
  have hl := hh.integral_eq_integral_Ioc_meas_le h₁ h₂
  rw [integral_sub hc (hi.div_const _), integral_div, setIntegral_const, smul_eq_mul, mul_one] at hl
  rw [he]
  refine hl.trans ?_
  have hs := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t => V (ε * t ^ r⁻¹)) 1
  rw [sub_self, sub_zero, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one] at hs
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioc ?_) hs
  intro t ht
  have hm : MeasurableSet {w | t ≤ 1 - K w ^ r / ε ^ r} :=
    measurableSet_le measurable_const (measurable_const.sub ((hK.pow_const r).div_const _))
  dsimp only [A]
  rw [measureReal_restrict_apply hm, smaller_level h₀ hε hr ht]
  rfl

end Rati.SLT
