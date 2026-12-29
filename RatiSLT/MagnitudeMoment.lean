/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProfileIdentification

/-! # One initial cost fixes the missing scale

For a normalized prior the cost before observing any action is
its second moment. Once the positive conditional magnitude law is
known, this moment also identifies the mass at reward zero.
-/

noncomputable section
namespace Rati.SLT.ProductModel.Edge
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s x y c k : ℝ}

theorem magnitudeLaw_of_tail [IsFiniteMeasure μ]
    (hm : μ unitInterval = ν unitInterval) (ht : magnitudeTail μ 0 = magnitudeTail ν 0) :
    magnitudeLaw μ = magnitudeLaw ν := by
  apply tail_ext
  intro x
  rcases le_or_gt 0 x with hx | hx
  · have hs : Ioi x ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hx
    rw [← inter_eq_self_of_subset_left hs, ← Measure.restrict_apply measurableSet_Ioi,
      ← Measure.restrict_apply measurableSet_Ioi]
    exact congrArg (fun ρ : Measure ℝ => ρ (Ioi x)) ht
  have he : (fun z : ℝ => |z|) ⁻¹' Ioi x = univ :=
    eq_univ_of_forall fun z => hx.trans_le (abs_nonneg z)
  rw [magnitudeLaw_apply _ measurableSet_Ioi, magnitudeLaw_apply _ measurableSet_Ioi,
    he, univ_inter, hm]

theorem initial_integral (hm : μ unitInterval = 1) :
    priorCost μ 1 = ∫ y, y ^ 2 ∂magnitudeTail μ 0 := by
  rw [priorCost, posteriorMean, magnitudeTail, magnitudeLaw,
    setIntegral_map measurableSet_Ioi (by fun_prop) (by fun_prop), ← integral_indicator
      (measurable_id'.abs measurableSet_Ioi)]
  simp only [Pi.one_apply, mul_one, setIntegral_const, measureReal_def, hm, ENNReal.toReal_one,
    smul_eq_mul, div_one]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  by_cases hx : x = 0
  · simp [hx]
  rw [indicator_of_mem (show x ∈ (fun z : ℝ => |z|) ⁻¹' Ioi 0 from abs_pos.mpr hx), sq_abs]

theorem initial_of_magnitude (hm : μ unitInterval = 1) (hn : ν unitInterval = 1)
    (he : magnitudeLaw μ = magnitudeLaw ν) : priorCost μ 1 = priorCost ν 1 := by
  rw [initial_integral hm, initial_integral hn, magnitudeTail, magnitudeTail, he]

theorem initial_range (hm : μ unitInterval = 1) [IsFiniteMeasure μ] :
    priorCost μ 1 ∈ Icc (0 : ℝ) 1 := by
  have hp := priorRadius_mem (hm.trans_ne one_ne_zero)
  have ht := prior_mass_pos (hm.trans_ne one_ne_zero) continuous_one (fun _ => zero_lt_one)
  refine ⟨div_nonneg (integral_nonneg fun x => mul_nonneg (sq_nonneg x) zero_le_one) ht.le, ?_⟩
  have hh := pow_le_pow_left₀ hp.1 hp.2 2
  rw [one_pow] at hh
  exact (priorCost_le_radius (hm.trans_ne one_ne_zero) continuous_one.integrableOn_Icc
    (fun _ => zero_le_one) ht).trans hh

theorem SamePositiveLaw.initial [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : μ unitInterval = 1) (hn : ν unitInterval = 1) (h : SamePositiveLaw μ ν)
    (he : priorCost μ 1 = priorCost ν 1) : magnitudeLaw μ = magnitudeLaw ν := by
  obtain ⟨k, hk, hh⟩ := h
  refine magnitudeLaw_of_tail (hm.trans hn.symm) ?_
  by_cases hv : OffZero ν
  · have hi := hv.prior_positive
    rw [initial_integral hn] at hi
    rw [initial_integral hm, initial_integral hn, hh, integral_smul_measure,
      ENNReal.toReal_ofReal hk.le, smul_eq_mul] at he
    have ht := (mul_right_cancel₀ hi.ne' (he.trans (one_mul _).symm))
    rwa [ht, ENNReal.ofReal_one, one_smul] at hh
  have hz : magnitudeTail ν 0 = 0 := by
    rw [← Measure.measure_univ_eq_zero, magnitudeTail_total]
    have ht : outside 0 ∩ unitInterval = unitInterval \ {0} := by
      ext x
      simp [outside, abs_pos, and_comm]
    rw [ht]
    exact of_not_not hv
  rw [hh, hz, smul_zero]

end Rati.SLT.ProductModel.Edge
