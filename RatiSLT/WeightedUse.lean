/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalContiguity
import RatiSLT.RescaledVolumes

/-! # The cost of using the expensive action reliably

A rule that takes the costly action with probability tending
to one at the endpoint also takes it throughout every bounded
neighborhood in resolution units. The weighted volume of these
neighborhoods can be arbitrarily large relative to one unit.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter SingularLearningTheory
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {Y : ℕ → Type*} [∀ n, Fintype (Y n)]
    {P : ∀ n, LawFamily W (Y n)} {x : W} {K g : W → ℝ} {T : ℕ → ℝ}
    {π : Measure W} [IsProbabilityMeasure π] {l m : ℝ}
open Real (rpow_pos_of_pos rpow_neg inv_rpow)

theorem volume_expansion {ν : Measure W} (hv : HasLLCExponentsOn ν univ K l m) (hl : 0 < l)
    (M : ℝ) :
    ∃ a > (0 : ℝ), ∀ᶠ t in atTop, M * laplaceScale l m t ≤ ν.real {w | K w ≤ a / t} := by
  obtain ⟨b, hb, hh⟩ := rescaled_volume_lower hv one_pos
  obtain ⟨a, ha, hu⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_rpow_atTop hl).eventually (eventually_gt_atTop (M / b)))).exists
  have hd := laplaceScale_dilation l m (inv_pos.mpr ha)
  rw [inv_rpow ha.le, rpow_neg ha.le, inv_inv] at hd
  refine ⟨a, ha, ?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop (inv_pos.mpr ha)).eventually hh,
    hd.eventually (lt_mem_nhds hu), eventually_gt_atTop 1] with t h h' ht
  simp only [id_eq, one_mul, inv_mul_eq_div, inv_div] at h
  rw [div_lt_div_iff₀ hb (laplaceScale_pos ht), mul_comm _ b] at h'
  rw [inv_mul_eq_div] at h'
  exact h'.le.trans h

theorem LocallyContiguous.weighted_use (hc : LocallyContiguous P x K T)
    (ht : Tendsto T atTop atTop) (hk : Measurable K)
    (hg : BoundedReport g) (hv : HasLLCExponentsOn (weightedPrior π g) univ K l m)
    (hl : 0 < l) {d : ∀ n, Y n → ProbDist Bool ℝ}
    (hu : Tendsto (fun n => (P n).uptake (d n) x) atTop (𝓝 1)) :
    Tendsto (fun n => (∫ w, (P n).uptake (d n) w ∂weightedPrior π g) /
      laplaceScale l m (T n)) atTop atTop := by
  let _ := hg.finite_weight (π := π)
  apply tendsto_atTop.2
  intro M
  obtain ⟨a, ha, he⟩ := volume_expansion hv hl (2 * M)
  filter_upwards [hc.uptake hu ha, ht.eventually he, ht.eventually laplaceScale_eventually_pos]
    with n hh h h₀
  rw [le_div_iff₀ h₀]
  have hi : Integrable ((P n).uptake (d n)) (weightedPrior π g) :=
    (P n).integrable_law_expect _ (fun y => d n y true)
  have he' := setIntegral_mono_on (integrable_const _) hi.integrableOn
    (measurableSet_le hk measurable_const) hh
  rw [setIntegral_const, smul_eq_mul] at he'
  refine le_trans ?_ (he'.trans (integral_mono_measure Measure.restrict_le_self
    (.of_forall fun w => ((P n).uptake_mem (d n) w).1) hi))
  linarith only [h]

end Rati.SLT.LawFamily
