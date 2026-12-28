/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.GainFamily
import Rati.Learning.ReportTV
import Rati.Learning.RetentionDistance

/-! # Sharp tradeoffs for asymptotically close reports

A gain is a difference between retained shares divided by a common scale.
A rule may depend on the entire record. Uniform upper bounds over rules
and a family attaining the bounds determine the total variation distance,
even when the scale tends to zero or the gain curve keeps changing.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Set Filter
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : Filter ι}
  {f g U V : ι → Ω → ℝ} {s z B : ι → ℝ} {F : ℝ → ℝ → ℝ} {cut : ι → ℝ → Ω → ℝ}
  {ε : ℝ}

def scaledGain (P : Measure Ω) (f g : Ω → ℝ) (s : ℝ) (u : Ω → ℝ) :=
  (weightedMean P u f - weightedMean P u g) / s

structure ScaledTradeoff (P : Measure Ω) (L : Filter ι) (f g : ι → Ω → ℝ)
    (s z : ι → ℝ) (F : ℝ → ℝ → ℝ) (cut : ι → ℝ → Ω → ℝ) : Prop where
  family : GainFamily F
  first : ∀ᶠ i in L, SamplingWeight P (f i)
  second : ∀ᶠ i in L, SamplingWeight P (g i)
  pos : ∀ᶠ i in L, 0 < s i
  parameter : ∀ᶠ i in L, z i ∈ Icc (0 : ℝ) 1
  rule : ∀ᶠ i in L, ∀ b ∈ Icc (0 : ℝ) 1, Retention (cut i b)
  upper : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ i in L, ∀ u : Ω → ℝ, Retention u →
    scaledGain P (f i) (g i) (s i) u ≤ F (z i) (weightedMean P u (f i)) + ε
  attain : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ i in L, ∀ b ∈ Icc (0 : ℝ) 1,
    |weightedMean P (cut i b) (f i) - b| < ε ∧
      |scaledGain P (f i) (g i) (s i) (cut i b) - F (z i) b| < ε

namespace ScaledTradeoff

variable (h : ScaledTradeoff P L f g s z F cut)
include h

theorem threshold (hb : ∀ᶠ i in L, B i ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun i => weightedMean P (cut i (B i)) (f i) - B i) L (𝓝 0) ∧
    Tendsto (fun i => scaledGain P (f i) (g i) (s i) (cut i (B i)) - F (z i) (B i)) L (𝓝 0) := by
  constructor <;> refine Metric.tendsto_nhds.mpr fun ε he => ?_ <;>
    filter_upwards [h.attain he, hb] with i hi hi' <;> rw [Real.dist_eq, sub_zero]
  · exact (hi _ hi').1
  exact (hi _ hi').2

theorem tv :
    Tendsto (fun i => reportTV P (f i) (g i) / s i - bestGain (F (z i))) L (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h.first, h.second, h.pos, h.upper (half_pos he), h.rule, h.attain he]
    with i hf hg hs hh hr ha
  rw [Real.dist_eq, sub_zero, abs_lt]
  obtain ⟨hb, hm⟩ := h.family.best (z i)
  constructor
  · have hn := (abs_lt.mp (ha _ hb).2).1
    exact hn.trans_le (sub_le_sub (div_le_div_of_nonneg_right
      (hf.le_tv hg (hr _ hb)) hs.le) le_rfl)
  obtain ⟨G, hG, htv⟩ := hf.attain_tv hg
  rw [massShare_eq _ _ hG, massShare_eq _ _ hG] at htv
  rw [← htv, sub_lt_iff_lt_add']
  have hu := Retention.event hG
  exact (hh _ hu).trans_lt (add_lt_add_of_le_of_lt (hm (hf.mem hu)) (half_lt_self he))

theorem tv_equivalent :
    Tendsto (fun i => reportTV P (f i) (g i) / (s i * bestGain (F (z i)))) L (𝓝 1) := by
  obtain ⟨c, hc, hm⟩ := h.family.lower_bound
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h.parameter, Metric.tendsto_nhds.mp h.tv _ (mul_pos he hc)] with i hi hh
  have hb := hm _ hi
  have hp := hc.trans_le hb
  rw [Real.dist_eq, sub_zero] at hh
  rw [Real.dist_eq, ← div_div, div_sub_one hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  exact hh.trans_le (mul_le_mul_of_nonneg_left hb he.le)

theorem best_share (hu : ∀ᶠ i in L, Retention (U i))
    (hg : Tendsto (fun i => scaledGain P (f i) (g i) (s i) (U i) - bestGain (F (z i))) L (𝓝 0)) :
    Tendsto (fun i => weightedMean P (U i) (f i) - bestShare (F (z i))) L (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ, hd, hm⟩ := h.family.close_of_best he
  filter_upwards [hu, h.first, h.parameter, h.upper (half_pos hd),
    Metric.tendsto_nhds.mp hg _ (half_pos hd)] with i hi hf hz hh hl
  rw [Real.dist_eq, sub_zero] at hl ⊢
  exact hm _ hz _ (hf.mem hi) (by linarith only [hh _ hi, (abs_lt.mp hl).1])

theorem agree (hb : ∀ᶠ i in L, B i ∈ Icc (0 : ℝ) 1)
    (hu : ∀ᶠ i in L, Retention (U i)) (hv : ∀ᶠ i in L, Retention (V i))
    (h₁ : Tendsto (fun i => weightedMean P (U i) (f i) - B i) L (𝓝 0))
    (h₂ : Tendsto (fun i => weightedMean P (V i) (f i) - B i) L (𝓝 0))
    (h₃ : Tendsto (fun i => scaledGain P (f i) (g i) (s i) (U i) - F (z i) (B i)) L (𝓝 0))
    (h₄ : Tendsto (fun i => scaledGain P (f i) (g i) (s i) (V i) - F (z i) (B i)) L (𝓝 0)) :
    Tendsto (fun i => weightedMean P (fun ω => |U i ω - V i ω|) (f i)) L (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ, hd, hm⟩ := h.family.close_of_midpoint he
  have h₅ := h₁.add h₂
  have h₆ := h₃.add h₄
  rw [zero_add] at h₅ h₆
  filter_upwards [hb, hu, hv, h.first, h.second, h.parameter, h.upper (half_pos (half_pos hd)),
    Metric.tendsto_nhds.mp h₅ _ hd, Metric.tendsto_nhds.mp h₆ _ (half_pos hd)]
    with i hi hu' hv' hf hg hz hl hs ht
  rw [Real.dist_eq, sub_zero] at hs ht ⊢
  rw [← hf.lattice_sub hu' hv']
  refine hm _ hz _ (hf.mem (hu'.upper hv')) _ (hf.mem (hu'.lower hv')) _ hi ?_ ?_
  · rw [hf.lattice_add hu' hv', two_mul, add_sub_add_comm]
    exact hs.le
  have heq : scaledGain P (f i) (g i) (s i) (fun ω => max (U i ω) (V i ω)) +
      scaledGain P (f i) (g i) (s i) (fun ω => min (U i ω) (V i ω)) =
      scaledGain P (f i) (g i) (s i) (U i) + scaledGain P (f i) (g i) (s i) (V i) := by
    rw [scaledGain, scaledGain, scaledGain, scaledGain, ← add_div, ← add_div,
      sub_add_sub_comm, hf.lattice_add hu' hv', hg.lattice_add hu' hv', sub_add_sub_comm]
  linarith only [hl _ (hu'.upper hv'), hl _ (hu'.lower hv'), heq, (abs_lt.mp ht).1]

end ScaledTradeoff
end Rati.Learning
