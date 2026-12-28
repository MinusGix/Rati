/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.LeadingWeight

/-! # Sampling weights in a moving mixture

If the two mean weights have equivalents s and t, the proportion
contributed by the second weight in f + a g is asymptotic in absolute
error to a t / (s + a t). No convergence of the coefficient is needed.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Filter Set
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : Filter ι}
  {f g u v w : ι → Ω → ℝ} {s t a : ι → ℝ} {ε : ℝ}

def mixingShare (s t a : ℝ) := a * t / (s + a * t)

section

variable {s t a x y : ℝ}

theorem mixingShare_mem (hs : 0 < s) (ht : 0 < t) (ha : 0 ≤ a) :
    mixingShare s t a ∈ Icc (0 : ℝ) 1 :=
  ⟨by unfold mixingShare; positivity, (div_le_one (by positivity)).mpr
    (le_add_of_nonneg_left hs.le)⟩

theorem mix_div (hs : 0 < s) (ht : 0 < t) (ha : 0 ≤ a) (x y : ℝ) :
    (x + a * y) / (s + a * t) =
      (1 - mixingShare s t a) * (x / s) + mixingShare s t a * (y / t) := by
  rw [mixingShare, one_sub_div (by positivity), add_sub_cancel_right]
  field_simp

theorem mix_close {b x' y' : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hx : |x - x'| < ε)
    (hy : |y - y'| < ε) :
    |((1 - b) * x + b * y) - ((1 - b) * x' + b * y')| < ε := by
  have h₁ : 0 ≤ 1 - b := sub_nonneg.mpr hb.2
  have h₂ := hb.1
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h₁, abs_of_nonneg h₂]
  rcases h₂.eq_or_lt with h | h
  · simpa only [← h, sub_zero, one_mul, zero_mul, add_zero] using hx
  exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le h₁)
    (mul_lt_mul_of_pos_left hy h)).trans_eq (by ring)

end

namespace LeadingWeight

variable (h : LeadingWeight P L f s) (h' : LeadingWeight P L g t)
  (ha : ∀ᶠ i in L, 0 ≤ a i)
include h h' ha

theorem mix : LeadingWeight P L (fun i ω => f i ω + a i * g i ω)
    (fun i => s i + a i * t i) := by
  refine ⟨?_, ?_, Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  · filter_upwards [h.scale, h'.scale, ha] with i hs ht hi
    positivity
  · filter_upwards [h.valid, h'.valid, ha] with i hf hg hi
    exact ⟨hf.1.add (hg.1.const_mul _),
      fun ω => add_nonneg (hf.2 ω) (mul_nonneg hi (hg.2 ω))⟩
  filter_upwards [h.valid, h'.valid, h.scale, h'.scale, ha,
    Metric.tendsto_nhds.mp h.mean _ he, Metric.tendsto_nhds.mp h'.mean _ he]
    with i hf hg hs ht hi h₁ h₂
  rw [Real.dist_eq] at h₁ h₂ ⊢
  rw [integral_add hf.1 (hg.1.const_mul _), integral_const_mul, mix_div hs ht hi]
  simpa only [mul_one, sub_add_cancel] using mix_close (mixingShare_mem hs ht hi) h₁ h₂

omit h' ha in
theorem scaled (he : 0 < ε) :
    ∀ᶠ i in L, ∀ U : Ω → ℝ, Retention U →
      |(∫ ω, U ω * f i ω ∂P) / s i - weightedMean P U (f i)| < ε := by
  filter_upwards [h.sampling, Metric.tendsto_nhds.mp h.mean _ he] with i hf hh U hu
  have hm := hf.mem hu
  rw [Real.dist_eq] at hh
  have h₁ : (∫ ω, U ω * f i ω ∂P) / s i =
      weightedMean P U (f i) * ((∫ ω, f i ω ∂P) / s i) := by
    rw [weightedMean, ← mul_div_assoc, div_mul_cancel₀ _ hf.pos.ne']
  rw [h₁, ← mul_sub_one, abs_mul, abs_of_nonneg hm.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hm.2).trans_lt hh

theorem mix_uniform (he : 0 < ε) :
    ∀ᶠ i in L, ∀ U : Ω → ℝ, Retention U →
      let b := mixingShare (s i) (t i) (a i)
      |weightedMean P U (fun ω => f i ω + a i * g i ω) -
        ((1 - b) * weightedMean P U (f i) + b * weightedMean P U (g i))| < ε := by
  filter_upwards [h.sampling, h'.sampling, h.scale, h'.scale, ha, h.scaled (half_pos he),
    h'.scaled (half_pos he), (h.mix h' ha).scaled (half_pos he)]
    with i hf hg hs ht hi h₁ h₂ h₃ U hu
  have hm := mix_close (mixingShare_mem hs ht hi) (h₁ U hu) (h₂ U hu)
  have hh := h₃ U hu
  simp only [mul_add, mul_left_comm (U _) (a i), integral_add (hf.mul hu)
    ((hg.mul hu).const_mul (a i)), integral_const_mul, mix_div hs ht hi] at hh
  rw [abs_sub_comm] at hh
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add hh hm).trans_eq (add_halves _))

theorem mix_transfer (hu : LeadingWeight P L u (fun i => s i + a i * t i))
    (hl : RelativeL1 P L u (fun i ω => f i ω + a i * g i ω) (fun i => s i + a i * t i))
    (he : 0 < ε) :
    ∀ᶠ i in L, ∀ U : Ω → ℝ, Retention U →
      let b := mixingShare (s i) (t i) (a i)
      |weightedMean P U (u i) -
        ((1 - b) * weightedMean P U (f i) + b * weightedMean P U (g i))| < ε := by
  filter_upwards [hu.uniform (h.mix h' ha) hl (half_pos he), h.mix_uniform h' ha (half_pos he)]
    with i hi hj U hU
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (hi U hU) (hj U hU)).trans_eq (add_halves _))

theorem small_component (ht : Tendsto (fun i => s i / t i) L (𝓝 0)) :
    Tendsto (fun i => (∫ ω, a i * f i ω ∂P) / (s i + a i * t i)) L (𝓝 0) := by
  have hh := h.mean.mul ht
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [h.scale, h'.scale, ha, h.sampling] with i hs ht' hi hv
    rw [integral_const_mul]
    have := hv.pos
    positivity
  filter_upwards [h.scale, h'.scale, ha, h.sampling] with i hs ht' hi hv
  rw [integral_const_mul, ← mul_div_assoc, div_mul_cancel₀ _ hs.ne',
    div_le_div_iff₀ (by positivity) ht', mul_comm (a i), mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hs.le) hv.pos.le

end LeadingWeight
end Rati.Learning
