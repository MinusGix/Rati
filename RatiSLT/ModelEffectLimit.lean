/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ModelEffect
import RatiSLT.ProbabilityComparison

/-! # The transition in relative posterior cost

The relevant odds scale is the baseline cost per unit of direct
posterior mass. For the mean effect this is a ratio of means.
-/

noncomputable section
namespace Rati.SLT.ModelEffect
open MeasureTheory Rati.Learning Filter Asymptotics
open scoped ENNReal Topology

variable {ι : Type*} {L : Filter ι} {Y X S Z R U : ι → ℝ} {c : ℝ}

theorem fraction_eq {ρ z : ℝ} (hz : 0 < z) :
    fraction ρ z = (ρ / z) / (2 + ρ / z) := by
  rw [fraction]
  field_simp

theorem fraction_limit (hz : ∀ᶠ i in L, 0 < Z i)
    {q : ℝ} (hq : 0 ≤ q) (ht : Tendsto (fun i => R i / Z i) L (𝓝 q)) :
    Tendsto (fun i => fraction (R i) (Z i)) L (𝓝 (q / (2 + q))) := by
  refine (ht.div (ht.const_add 2) (by positivity)).congr' ?_
  exact hz.mono fun _ hi => (fraction_eq hi).symm

theorem fraction_zero_iff (hz : ∀ᶠ i in L, 0 < Z i) (hr : ∀ᶠ i in L, 0 ≤ R i) :
    Tendsto (fun i => fraction (R i) (Z i)) L (𝓝 0) ↔ Tendsto (fun i => R i / Z i) L (𝓝 0) := by
  constructor
  · intro h
    have ht := (h.const_mul 2).div (h.const_sub 1) (by norm_num)
    rw [mul_zero, zero_div] at ht
    refine ht.congr' ?_
    filter_upwards [hz, hr] with i hz hr
    rw [Pi.div_apply, fraction_compl hr hz, fraction]
    field_simp
  · intro h
    simpa only [zero_div] using fraction_limit hz le_rfl h

theorem fraction_one_iff (hz : ∀ᶠ i in L, 0 < Z i) (hr : ∀ᶠ i in L, 0 ≤ R i) :
    Tendsto (fun i => fraction (R i) (Z i)) L (𝓝 1) ↔ Tendsto (fun i => R i / Z i) L atTop := by
  constructor
  · intro h
    have hm := h.const_sub 1
    rw [sub_self] at hm
    have hp : Tendsto (fun i => 1 - fraction (R i) (Z i)) L (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hm, ?_⟩
      filter_upwards [hz, hr] with i hz hr
      rw [fraction_compl hr hz]
      exact (by positivity : 0 < 2 * Z i / (2 * Z i + R i))
    have ht := tendsto_atTop_add_const_left _ (-2)
      ((tendsto_inv_nhdsGT_zero.comp hp).const_mul_atTop zero_lt_two)
    refine ht.congr' ?_
    filter_upwards [hz, hr] with i hz hr
    simp only [Function.comp_apply, fraction_compl hr hz]
    field_simp
    ring
  · intro ht
    have h := tendsto_const_nhds.div_atTop (a := (2 : ℝ)) (tendsto_atTop_add_const_left _ 2 ht)
    have hr' := h.const_sub 1
    rw [sub_zero] at hr'
    refine hr'.congr' ?_
    filter_upwards [hz, hr] with i hz hr
    rw [fraction_eq hz]
    field_simp
    ring

/-- Uniform in arbitrarily changing prior odds. The error bound
depends only on the reference posterior and the Bayes factor bound. -/
theorem approximation (h : ∀ᶠ i in L, Bounds (Y i) (X i) (S i) (R i) (U i))
    (ht : Tendsto (fun i => (1 + 2 * U i) * (Y i / S i)) L (𝓝 0)) :
    Tendsto (fun i => fraction (R i) (Y i / S i) - change (Y i) (X i)) L (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (h.mono fun _ hi => sub_nonneg.mpr hi.le) ?_
  filter_upwards [h, ht.eventually (gt_mem_nhds zero_lt_one)] with i hi he
  have hz := div_pos hi.base hi.mass
  have hu := hi.factor
  have hf := (fraction_mem hi.odds hz).2
  have hm := mul_le_of_le_one_right (show 0 ≤ (1 + 2 * U i) * (Y i / S i) by positivity) hf
  linarith only [hi.ge he.le, hm]

theorem limit_iff (h : ∀ᶠ i in L, Bounds (Y i) (X i) (S i) (R i) (U i))
    (ht : Tendsto (fun i => (1 + 2 * U i) * (Y i / S i)) L (𝓝 0)) :
    Tendsto (fun i => change (Y i) (X i)) L (𝓝 c) ↔
      Tendsto (fun i => fraction (R i) (Y i / S i)) L (𝓝 c) := by
  have he := approximation h ht
  constructor
  · intro hc
    simpa only [Pi.add_apply, sub_add_cancel, zero_add] using he.add hc
  · intro hc
    simpa only [Pi.sub_apply, sub_sub_cancel, sub_zero] using hc.sub he

theorem zero_iff (h : ∀ᶠ i in L, Bounds (Y i) (X i) (S i) (R i) (U i))
    (ht : Tendsto (fun i => (1 + 2 * U i) * (Y i / S i)) L (𝓝 0)) :
    Tendsto (fun i => change (Y i) (X i)) L (𝓝 0) ↔
      Tendsto (fun i => R i / (Y i / S i)) L (𝓝 0) :=
  (limit_iff h ht).trans (fraction_zero_iff (h.mono fun _ hi => div_pos hi.base hi.mass)
    (h.mono fun _ hi => hi.odds))

theorem one_iff (h : ∀ᶠ i in L, Bounds (Y i) (X i) (S i) (R i) (U i))
    (ht : Tendsto (fun i => (1 + 2 * U i) * (Y i / S i)) L (𝓝 0)) :
    Tendsto (fun i => change (Y i) (X i)) L (𝓝 1) ↔
      Tendsto (fun i => R i / (Y i / S i)) L atTop :=
  (limit_iff h ht).trans (fraction_one_iff (h.mono fun _ hi => div_pos hi.base hi.mass)
    (h.mono fun _ hi => hi.odds))

end Rati.SLT.ModelEffect
