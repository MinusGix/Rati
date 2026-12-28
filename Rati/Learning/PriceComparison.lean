/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SaddlePrice

/-! # Comparing gains when the reference scale may be much smaller

Suppose u/s approaches the geometric factor at a moving weight z,
and v/s approaches F(z). Strict inequalities on the compact weight
interval give eventual bounds for v/u. A unique point of equality
then characterizes all sequences attaining the bound.
-/

noncomputable section
namespace Rati.Learning
open Set Filter
open scoped Topology

variable {ι : Type*} {L : Filter ι} {u v s z : ι → ℝ} {F : ℝ → ℝ} {p m a c : ℝ}

theorem compact_zero {K : Set ℝ} (hk : IsCompact K) (hc : ContinuousOn F K)
    (he : ∀ x ∈ K, F x = 0 → x = a) (hz : ∀ᶠ i in L, z i ∈ K)
    (hl : Tendsto (fun i => F (z i)) L (𝓝 0)) : Tendsto z L (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let T := K ∩ {x | ε ≤ dist x a}
  have ht : IsCompact T := hk.inter_right (isClosed_le continuous_const (by fun_prop))
  by_cases hn : T.Nonempty
  · obtain ⟨x, hx, hm⟩ := ht.exists_isMinOn hn (hc.abs.mono inter_subset_left)
    have hp : 0 < |F x| := abs_pos.mpr fun h => by
      have hh : ε ≤ dist x a := hx.2
      rw [he x hx.1 h, dist_self] at hh
      exact hε.not_ge hh
    filter_upwards [hz, Metric.tendsto_nhds.mp hl _ hp] with i hi hh
    rw [Real.dist_eq, sub_zero] at hh
    exact lt_of_not_ge fun h => hh.not_ge (hm (show z i ∈ T from ⟨hi, h⟩))
  exact hz.mono fun _ hi => lt_of_not_ge fun h => hn ⟨_, hi, h⟩

/-- The reference scale u is positive but u/s need not be bounded away from zero. -/
structure PriceComparison (L : Filter ι) (u v s z : ι → ℝ) (F : ℝ → ℝ) : Prop where
  ref_pos : ∀ᶠ i in L, 0 < u i
  scale_pos : ∀ᶠ i in L, 0 < s i
  weight : ∀ᶠ i in L, z i ∈ Icc (0 : ℝ) 1
  reference : Tendsto (fun i => u i / s i - rootMix (z i)) L (𝓝 0)
  gain : Tendsto (fun i => v i / s i - F (z i)) L (𝓝 0)
  continuous : ContinuousOn F (Icc (0 : ℝ) 1)
  pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < F x

namespace PriceComparison

variable (h : PriceComparison L u v s z F)
include h

theorem lower (hf : ∀ x ∈ Icc (0 : ℝ) 1, a * rootMix x ≤ F x) (hc : c < a) :
    ∀ᶠ i in L, c < v i / u i := by
  have hg : ContinuousOn (fun x => F x - c * rootMix x) (Icc (0 : ℝ) 1) :=
    h.continuous.sub (by unfold rootMix; fun_prop)
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hg
  have hp : 0 < F x - c * rootMix x := by
    apply sub_pos.mpr
    rcases (rootMix_mem hx).1.eq_or_lt with he | he
    · rw [← he, mul_zero]
      exact h.pos _ hx
    exact (mul_lt_mul_of_pos_right hc he).trans_le (hf _ hx)
  have hh := h.gain.sub (h.reference.const_mul c)
  rw [mul_zero, sub_zero] at hh
  filter_upwards [h.weight, h.ref_pos, h.scale_pos,
    hh.eventually (lt_mem_nhds (neg_lt_zero.mpr hp))] with i hi hu hs hl
  have h₁ : F x - c * rootMix x ≤ F (z i) - c * rootMix (z i) := hm hi
  rw [lt_div_iff₀ hu, ← div_lt_div_iff_of_pos_right hs, mul_div_assoc]
  linarith only [hl, h₁]

theorem limit (hm : m ∈ Ioo (0 : ℝ) 1) (hl : Tendsto z L (𝓝 m)) :
    Tendsto (fun i => v i / u i) L (𝓝 (F m / rootMix m)) := by
  have hv := h.continuous m (Ioo_subset_Icc_self hm) |>.tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hl, h.weight⟩)
  have hu : Tendsto (fun i => rootMix (z i)) L (𝓝 (rootMix m)) :=
    (hl.mul (hl.const_sub 1)).sqrt
  have hh := (h.gain.add hv).div (h.reference.add hu) (by
    rw [zero_add]
    exact (rootMix_pos hm).ne')
  simp only [Function.comp_apply, sub_add_cancel, zero_add] at hh
  exact hh.congr' (h.scale_pos.mono fun i hs => div_div_div_cancel_right₀ hs.ne' (v i) (u i))

theorem residual (hl : Tendsto (fun i => v i / u i) L (𝓝 a)) :
    Tendsto (fun i => F (z i) - a * rootMix (z i)) L (𝓝 0) := by
  have hw := h.weight.mono fun _ hi => rootMix_mem hi
  have hd := hl.sub_const a
  rw [sub_self] at hd
  have hh := ((hl.mul h.reference).add (bdd_le_mul_tendsto_zero
    (hw.mono fun _ hi => hi.1) (hw.mono fun _ hi => hi.2) hd)).sub h.gain
  rw [mul_zero, add_zero, sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [h.ref_pos] with i hi
  rw [mul_sub, ← mul_div_assoc, div_mul_cancel₀ _ hi.ne']
  ring

theorem sharp_iff (hm : m ∈ Ioo (0 : ℝ) 1)
    (he : ∀ x ∈ Icc (0 : ℝ) 1, F x = a * rootMix x ↔ x = m) :
    Tendsto (fun i => v i / u i) L (𝓝 a) ↔ Tendsto z L (𝓝 m) := by
  constructor
  · intro hl
    have hc : ContinuousOn (fun x => F x - a * rootMix x) (Icc (0 : ℝ) 1) :=
      h.continuous.sub (by unfold rootMix; fun_prop)
    exact compact_zero isCompact_Icc hc (fun x hx hh => (he x hx).mp (sub_eq_zero.mp hh))
      h.weight (h.residual hl)
  intro hl
  have hh := h.limit hm hl
  rwa [(he m (Ioo_subset_Icc_self hm)).mpr rfl, mul_div_cancel_right₀ _
    (rootMix_pos hm).ne'] at hh

theorem escapes_iff :
    Tendsto (fun i => v i / u i) L atTop ↔ Tendsto (fun i => rootMix (z i)) L (𝓝 0) := by
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) h.continuous
  obtain ⟨y, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) h.continuous
  have hc := h.pos x hx
  have hv : ∀ᶠ i in L, F x / 2 < v i / s i ∧ v i / s i < F y + 1 := by
    filter_upwards [h.weight, h.gain.eventually (lt_mem_nhds (neg_lt_zero.mpr (half_pos hc))),
      h.gain.eventually (gt_mem_nhds zero_lt_one)] with i hi hl hr
    have h₁ : F x ≤ F (z i) := hmin hi
    have h₂ : F (z i) ≤ F y := hmax hi
    constructor <;> linarith only [h₁, h₂, hl, hr]
  constructor
  · intro ht
    have hh := (bdd_le_mul_tendsto_zero (hv.mono fun _ hi => hi.1.le)
      (hv.mono fun _ hi => hi.2.le) ht.inv_tendsto_atTop).sub h.reference
    rw [sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hv, h.scale_pos] with i hi hs
    have hp := (half_pos hc).trans hi.1
    have hn := (div_pos_iff_of_pos_right hs).mp hp
    rw [Pi.inv_apply, inv_div, div_mul_div_comm, mul_comm (s i), mul_div_mul_left _ _ hn.ne',
      sub_sub_cancel]
  intro ht
  have hu := h.reference.add ht
  simp only [sub_add_cancel, zero_add] at hu
  have hh := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hu, (h.ref_pos.and h.scale_pos).mono fun _ hi => div_pos hi.1 hi.2⟩)
  refine tendsto_atTop_mono' _ ?_ (hh.const_mul_atTop (half_pos hc))
  filter_upwards [hv, h.ref_pos, h.scale_pos] with i hi h₁ h₂
  simp only [Function.comp_apply, ← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_right hi.1.le (div_pos h₁ h₂).le).trans_eq
    (div_div_div_cancel_right₀ h₂.ne' _ _)

/-- An external reference unit suffices if it is asymptotically equivalent. -/
theorem change_unit {u' : ι → ℝ} (hr : Tendsto (fun i => u' i / u i) L (𝓝 1)) :
    PriceComparison L u' v s z F := by
  have hp : ∀ᶠ i in L, 0 < u' i := by
    filter_upwards [h.ref_pos, hr.eventually (lt_mem_nhds zero_lt_one)] with i hi hh
    exact (div_pos_iff_of_pos_right hi).mp hh
  refine ⟨hp, h.scale_pos, h.weight, ?_, h.gain, h.continuous, h.pos⟩
  have hw := h.weight.mono fun _ hi => rootMix_mem hi
  have he := hr.sub_const 1
  rw [sub_self] at he
  have hh := (hr.mul h.reference).add (bdd_le_mul_tendsto_zero
    (hw.mono fun _ hi => hi.1) (hw.mono fun _ hi => hi.2) he)
  rw [mul_zero, add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [h.ref_pos] with i hi
  rw [mul_sub, ← mul_div_assoc, div_mul_cancel₀ _ hi.ne']
  ring

end PriceComparison
end Rati.Learning
