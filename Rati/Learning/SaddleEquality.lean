/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TradeoffStability

/-! # Equality at the best attainable gain in another unit

The reference rule can be any attaining rule, including one computed
without knowing the exact parameters of the sampling weights.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Set Filter
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : Filter ι}
  {f g U V : ι → Ω → ℝ} {s z B : ι → ℝ} {F : ℝ → ℝ → ℝ} {cut : ι → ℝ → Ω → ℝ}
  {ε : ℝ}
variable {u : ι → ℝ} {c a : ℝ}

namespace ScaledTradeoff

variable (h : ScaledTradeoff P L f g s z F cut)
include h

theorem change_unit_iff (hr : ∀ᶠ i in L, 0 < u i)
    (hs : Tendsto (fun i => u i / s i) L (𝓝 a)) (ha : 0 < a)
    (hm : Tendsto (fun i => bestGain (F (z i))) L (𝓝 (c * a))) (U : ι → Ω → ℝ) :
    Tendsto (fun i => scaledGain P (f i) (g i) (u i) (U i)) L (𝓝 c) ↔
    Tendsto (fun i => scaledGain P (f i) (g i) (s i) (U i) - bestGain (F (z i))) L (𝓝 0) := by
  constructor
  · intro hh
    have hl := (hh.mul hs).sub hm
    rw [sub_self] at hl
    refine hl.congr' ?_
    filter_upwards [hr] with i hi
    rw [scaledGain, scaledGain, ← mul_div_assoc, div_mul_cancel₀ _ hi.ne']
  intro hh
  have hl := (hh.add hm).div hs ha.ne'
  simp only [zero_add, mul_div_cancel_right₀ _ ha.ne', sub_add_cancel] at hl
  refine hl.congr' ?_
  filter_upwards [h.pos] with i hi
  exact div_div_div_cancel_right₀ hi.ne' _ _

theorem equal_gain_iff (hr : ∀ᶠ i in L, 0 < u i)
    (hs : Tendsto (fun i => u i / s i) L (𝓝 a)) (ha : 0 < a)
    (hm : Tendsto (fun i => bestGain (F (z i))) L (𝓝 (c * a)))
    (hu : ∀ᶠ i in L, Retention (U i)) (hv : ∀ᶠ i in L, Retention (V i))
    (hg : Tendsto (fun i => scaledGain P (f i) (g i) (u i) (V i)) L (𝓝 c)) :
    Tendsto (fun i => scaledGain P (f i) (g i) (u i) (U i)) L (𝓝 c) ↔
    Tendsto (fun i => weightedMean P (fun ω => |U i ω - V i ω|) (f i)) L (𝓝 0) := by
  have hb : ∀ᶠ i in L, bestShare (F (z i)) ∈ Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun _ => (h.family.best _).1
  rw [h.change_unit_iff hr hs ha hm] at hg ⊢
  refine ⟨fun hh => h.agree hb hu hv (h.best_share hu hh) (h.best_share hv hg) hh hg,
    fun hd => ?_⟩
  simpa only [zero_add, sub_add_sub_cancel] using (h.distance hu hv hd).add hg

end ScaledTradeoff
end Rati.Learning
