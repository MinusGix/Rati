/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ScaledTradeoff

/-! # Rigidity of optimal rules at the scale of separation

Agreement in the first weighted law is enough even for a gain divided
by a vanishing scale. For this direction, use the tradeoff near both
endpoints to control the gain of each one-sided discrepancy.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Set Filter
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : Filter ι}
  {f g U V : ι → Ω → ℝ} {s z B : ι → ℝ} {F : ℝ → ℝ → ℝ} {cut : ι → ℝ → Ω → ℝ}
  {ε : ℝ}

section

variable {u v w : Ω → ℝ}

theorem Retention.above (hu : Retention u) (hv : Retention v) :
    Retention (fun ω => u ω - min (u ω) (v ω)) :=
  ⟨hu.measurable.sub (hu.lower hv).measurable, fun ω =>
    ⟨sub_nonneg.mpr (min_le_left _ _),
      (sub_le_self _ ((hu.lower hv).unit ω).1).trans (hu.unit ω).2⟩⟩

theorem SamplingWeight.share_sub (hw : SamplingWeight P w) (hu : Retention u)
    (hv : Retention v) :
    weightedMean P (fun ω => u ω - v ω) w = weightedMean P u w - weightedMean P v w := by
  simp only [weightedMean, sub_mul, integral_sub (hw.mul hu) (hw.mul hv), sub_div]

theorem scaledGain_sub {v' : Ω → ℝ} {a : ℝ} (hw : SamplingWeight P w)
    (hv' : SamplingWeight P v') (hu : Retention u) (hv : Retention v) :
    scaledGain P w v' a (fun ω => u ω - v ω) = scaledGain P w v' a u - scaledGain P w v' a v := by
  simp only [scaledGain, hw.share_sub hu hv, hv'.share_sub hu hv, sub_div]
  ring

end

namespace ScaledTradeoff

variable (h : ScaledTradeoff P L f g s z F cut)
include h

theorem small (hu : ∀ᶠ i in L, Retention (U i))
    (h₀ : Tendsto (fun i => weightedMean P (U i) (f i)) L (𝓝 0)) :
    Tendsto (fun i => scaledGain P (f i) (g i) (s i) (U i)) L (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ, hd, hm⟩ := h.family.uniform (half_pos he)
  filter_upwards [h.first, h.second, hu, h.parameter, h.upper (half_pos he),
    Metric.tendsto_nhds.mp h₀ _ hd] with i hf hg hi hz ha hb
  rw [Real.dist_eq] at hb
  have hm' := hm _ hz _ hz
  have hl := hm' _ (hf.mem hi) _ (left_mem_Icc.mpr zero_le_one) (by simpa using hd) hb
  have hr := hm' _ (hf.mem hi.compl) _ (right_mem_Icc.mpr zero_le_one)
    (by simpa using hd) (by rw [hf.compl hi, sub_right_comm, sub_self, abs_sub_comm]; exact hb)
  rw [h.family.left _ hz, sub_zero] at hl
  rw [h.family.right _ hz, sub_zero] at hr
  have hc : scaledGain P (f i) (g i) (s i) (fun ω => 1 - U i ω) =
      -scaledGain P (f i) (g i) (s i) (U i) := by
    rw [scaledGain, hf.compl hi, hg.compl hi, scaledGain, ← neg_div]
    ring
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor
  · linarith only [ha _ hi.compl, hc, (abs_lt.mp hr).2]
  linarith only [ha _ hi, (abs_lt.mp hl).2]

theorem distance (hu : ∀ᶠ i in L, Retention (U i)) (hv : ∀ᶠ i in L, Retention (V i))
    (hd : Tendsto (fun i => weightedMean P (fun ω => |U i ω - V i ω|) (f i)) L (𝓝 0)) :
    Tendsto (fun i => scaledGain P (f i) (g i) (s i) (U i) - scaledGain P (f i) (g i) (s i) (V i))
      L (𝓝 0) := by
  have ha {A B : ι → Ω → ℝ} (hA : ∀ᶠ i in L, Retention (A i))
      (hB : ∀ᶠ i in L, Retention (B i))
      (hD : Tendsto (fun i => weightedMean P (fun ω => |A i ω - B i ω|) (f i)) L (𝓝 0)) :
      Tendsto (fun i => scaledGain P (f i) (g i) (s i) (fun ω => A i ω - min (A i ω) (B i ω)))
        L (𝓝 0) := by
    have ht := (hA.and hB).mono fun _ hi => hi.1.above hi.2
    apply h.small ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD
    · exact (h.first.and ht).mono fun _ hi => (hi.1.mem hi.2).1
    filter_upwards [h.first, ht, hA, hB] with i hi hh ha hb
    exact hi.mono hh (ha.diff hb) fun ω => by
      rw [← max_sub_min_eq_abs, min_comm]
      exact sub_le_sub (le_max_right _ _) le_rfl
  have hh := (ha hu hv hd).sub (ha hv hu (by simp_rw [abs_sub_comm (V _ _)]; exact hd))
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [h.first, h.second, hu, hv] with i hf hg hi hj
  simp only [min_comm (V i _), scaledGain_sub hf hg hi (hi.lower hj),
    scaledGain_sub hf hg hj (hi.lower hj), sub_sub_sub_cancel_right]

theorem optimal_iff (hb : ∀ᶠ i in L, B i ∈ Icc (0 : ℝ) 1)
    (hu : ∀ᶠ i in L, Retention (U i)) :
    (Tendsto (fun i => weightedMean P (U i) (f i) - B i) L (𝓝 0) ∧
      Tendsto (fun i => scaledGain P (f i) (g i) (s i) (U i) - F (z i) (B i)) L (𝓝 0)) ↔
    Tendsto (fun i => weightedMean P (fun ω => |U i ω - cut i (B i) ω|) (f i)) L (𝓝 0) := by
  have hv := (h.rule.and hb).mono fun _ hi => hi.1 _ hi.2
  obtain ⟨hf, hg⟩ := h.threshold hb
  refine ⟨fun hh => h.agree hb hu hv hh.1 hf hh.2 hg, fun hd => ?_⟩
  refine ⟨SamplingWeight.tendsto_of_distance h.first hu hv hd hf, ?_⟩
  simpa only [zero_add, sub_add_sub_cancel] using (h.distance hu hv hd).add hg

/-- The free-budget version. Maximizing the gain also pins down the retained share. -/
theorem tv_optimal_iff (hu : ∀ᶠ i in L, Retention (U i)) :
    Tendsto (fun i => reportTV P (f i) (g i) / s i - scaledGain P (f i) (g i) (s i) (U i))
      L (𝓝 0) ↔
    Tendsto (fun i => weightedMean P
      (fun ω => |U i ω - cut i (bestShare (F (z i))) ω|) (f i)) L (𝓝 0) := by
  have hb : ∀ᶠ i in L, bestShare (F (z i)) ∈ Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun _ => (h.family.best _).1
  rw [← h.optimal_iff hb hu]
  constructor
  · intro hd
    have hg : Tendsto (fun i => scaledGain P (f i) (g i) (s i) (U i) - bestGain (F (z i)))
        L (𝓝 0) := by
      simpa only [zero_sub, neg_zero, sub_sub_sub_cancel_left] using h.tv.sub hd
    exact ⟨h.best_share hu hg, hg⟩
  intro hh
  simpa only [bestGain, sub_zero, sub_sub_sub_cancel_right] using h.tv.sub hh.2

end ScaledTradeoff
end Rati.Learning
