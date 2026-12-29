/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalFit
import RatiSLT.SignalRecovery

/-! # Minimum prior mass in signal windows

Every fixed-width window centered at a feasible signal has a common
positive mass floor. Only the image of the prior needs to have full
interval support. No density or smoothness is assumed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a : ι → Bool}
  {u v w z R r : ℝ}
variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W}
  {f : W → ℝ} {m ε : ℝ}

structure SignalInterval (μ : Measure W) (S : Set W) (f : W → ℝ) (R : ℝ) : Prop where
  radius : R ∈ Icc (0 : ℝ) 1
  finite : μ S ≠ ∞
  nonzero : μ S ≠ 0
  measurable : Measurable f
  feasible : ∀ᵐ w ∂μ.restrict S, |f w| ≤ R
  localMass : ∀ v, |v| ≤ R → HasLocalMass μ S f v

def WindowMass (μ : Measure W) (S : Set W) (f : W → ℝ) (R r m : ℝ) :=
  ∀ v, |v| ≤ R → ∃ T ⊆ S, MeasurableSet T ∧ m ≤ μ.real T ∧ ∀ w ∈ T, |f w - v| ≤ r

namespace SignalInterval
variable (h : SignalInterval μ S f R)
include h

theorem windows (hr : 0 < r) : ∃ m > (0 : ℝ), WindowMass μ S f R r m := by
  have hu : (0 : ℝ) ∈ Icc (-R) R := abs_le.mp (by rw [abs_zero]; exact h.radius.1)
  obtain ⟨t, ht, he⟩ := (isCompact_Icc (a := -R) (b := R)).elim_nhds_subcover
    (fun v => Metric.ball v (r / 2)) (fun _ _ => Metric.ball_mem_nhds _ (half_pos hr))
  have hh (v : ℝ) (hv : v ∈ t) := h.localMass v (abs_le.mpr (ht v hv)) _ (half_pos hr)
  choose! T hs hm hp hb using hh
  obtain ⟨y, hy, _⟩ := mem_iUnion₂.mp (he hu)
  obtain ⟨x, hx, hx'⟩ := Finset.exists_min_image t (fun x => μ.real (T x)) ⟨y, hy⟩
  refine ⟨μ.real (T x), ENNReal.toReal_pos (hp x hx).ne'
    ((measure_mono (hs x hx)).trans_lt h.finite.lt_top).ne, fun v hv => ?_⟩
  obtain ⟨z, hz, hvz⟩ := mem_iUnion₂.mp (he (abs_le.mp hv))
  rw [Metric.mem_ball, Real.dist_eq] at hvz
  refine ⟨T z, hs z hz, hm z hz, hx' z hz, fun w hw => ?_⟩
  exact (abs_sub_le _ z _).trans (by rw [abs_sub_comm z v]; linarith [hb z hz w hw])

theorem integrable (d : ι → ℝ) (a : ι → Bool) :
    IntegrableOn (fun w => likelihood d a (f w)) S μ := by
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using h.finite.lt_top⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-R)) (b := R)).bddAbove_image
    (continuous_likelihood d a).continuousOn
  apply (integrable_const M).mono' ((continuous_likelihood d a).measurable.comp
    h.measurable).aestronglyMeasurable
  filter_upwards [h.feasible] with w hw
  rw [Real.norm_eq_abs, Function.comp_apply, abs_of_pos (likelihood_pos _ _ _)]
  exact hM (mem_image_of_mem _ (abs_le.mp hw))

theorem evidence (d : ι → ℝ) (a : ι → Bool) :
    0 < ∫ w in S, likelihood d a (f w) ∂μ := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun _ => (likelihood_pos _ _ _).le) (h.integrable d a)]
  have he : Function.support (fun w => likelihood d a (f w)) = univ :=
    Set.eq_univ_of_forall fun _ => (likelihood_pos _ _ _).ne'
  simpa only [he, univ_inter, pos_iff_ne_zero] using h.nonzero

theorem error_integrable (d : ι → ℝ) (a : ι → Bool) (hz : |z| ≤ 1) :
    IntegrableOn (fun w => |f w - z| * likelihood d a (f w)) S μ := by
  refine (h.integrable d a).bdd_mul (c := (2 : ℝ))
    (h.measurable.sub measurable_const).abs.aestronglyMeasurable ?_
  filter_upwards [h.feasible] with w hw
  rw [Real.norm_eq_abs, abs_abs]
  exact (abs_sub _ _).trans (by linarith [h.radius.2])

end SignalInterval
end Rati.SLT.DiscountProbe
