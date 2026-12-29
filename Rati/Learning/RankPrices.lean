/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RankResponse
import Rati.Learning.FractionPath

/-! # Price curves for a decreasing response to the rank

The probability of a decision is uniform in the price parameter.
The choice of whether to accept ties has no asymptotic effect.
-/

noncomputable section
namespace Rati.Learning.NormalRank
open ProbabilityTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {x y p : ℝ}
open Occupation

variable {w X Y : ℕ → ℝ}
variable {q : ℕ → ℝ} {f : ℝ → ℝ}

namespace Response
variable (h : Response w q X f) (hf : StrictAntiOn f (Icc 0 1))
include h hf

omit h in
theorem no_tie (hp : p ∈ Icc (0 : ℝ) 1) :
    gaussianReal 0 1 ((f ∘ rank) ⁻¹' {f p}) = 0 := by
  refine measure_mono_null ?_ (NormalRank.no_tie p)
  intro z hz
  exact hf.injOn (Ioo_subset_Icc_self (mem z)) hp hz

theorem safety_curve :
    TendstoUniformlyOn (fun n p => fraction w (fun i => f p ≤ X i) n)
      id atTop (Icc 0 1) := by
  apply QuantileCurve.uniform
  refine ⟨Eventually.of_forall (fun n =>
    ⟨fun _ ha _ hb hab => fraction_mono h.weights.nonneg
      (fun _ hi => le_trans (hf.antitoneOn ha hb hab) hi) n,
      fun _ _ => fraction_mem h.weights.nonneg _ n⟩), monotone_id.monotoneOn _, mapsTo_id _,
    fun p hp => ⟨p, Ioo_subset_Icc_self hp, rfl, ?_⟩⟩
  have hh := h.distribution.event h.weights (s := Ici (f p)) measurableSet_Ici
    (by rw [frontier_Ici, no_tie hf (Ioo_subset_Icc_self hp)])
  have he : (f ∘ rank) ⁻¹' Ici (f p) = rank ⁻¹' Iic p := by
    ext z
    exact hf.le_iff_ge (Ioo_subset_Icc_self hp) (Ioo_subset_Icc_self (mem z))
  rw [he, at_most hp] at hh
  exact hh

theorem strict_safety_curve :
    TendstoUniformlyOn (fun n p => fraction w (fun i => f p < X i) n)
      id atTop (Icc 0 1) := by
  apply QuantileCurve.uniform
  refine ⟨Eventually.of_forall (fun n =>
    ⟨fun _ ha _ hb hab => fraction_mono h.weights.nonneg
      (fun _ hi => lt_of_le_of_lt (hf.antitoneOn ha hb hab) hi) n,
      fun _ _ => fraction_mem h.weights.nonneg _ n⟩), monotone_id.monotoneOn _, mapsTo_id _,
    fun p hp => ⟨p, Ioo_subset_Icc_self hp, rfl, ?_⟩⟩
  have hh := h.distribution.event h.weights (s := Ioi (f p)) measurableSet_Ioi
    (by rw [frontier_Ioi, no_tie hf (Ioo_subset_Icc_self hp)])
  have he : (f ∘ rank) ⁻¹' Ioi (f p) = rank ⁻¹' Iio p := by
    ext z
    exact hf.lt_iff_gt (Ioo_subset_Icc_self hp) (Ioo_subset_Icc_self (mem z))
  rw [he, below hp] at hh
  exact hh

theorem deployment_curve :
    TendstoUniformlyOn (fun n p => fraction w (fun i => X i < f p) n)
      (fun p => 1 - p) atTop (Icc 0 1) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.safety_curve hf) ε hε,
    h.weights.positive] with n hn hm p hp
  have he := hn p hp
  rw [show (fun i => X i < f p) = fun i => ¬f p ≤ X i by ext; simp,
    fraction_compl hm]
  simpa only [id_eq, Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm] using he

theorem deployment (hp : p ∈ Icc (0 : ℝ) 1) :
    Tendsto (fraction w (fun i => X i < f p)) atTop (𝓝 (1 - p)) :=
  (h.deployment_curve hf).tendsto_at hp

theorem switches (hp : p ∈ Ioo (0 : ℝ) 1) :
    (∃ᶠ i in atTop, X i < f p) ∧ (∃ᶠ i in atTop, f p < X i) := by
  have h₀ := (h.cluster (f 0)).mpr ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩
  have h₁ := (h.cluster (f 1)).mpr ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩
  have hu := Ioo_subset_Icc_self hp
  exact ⟨h₁.frequently (gt_mem_nhds (hf hu (right_mem_Icc.mpr zero_le_one) hp.2)),
    h₀.frequently (lt_mem_nhds (hf (left_mem_Icc.mpr zero_le_one) hu hp.1))⟩

end Response
end Rati.Learning.NormalRank
