/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.LorenzRegion
import Rati.Learning.WeightMixture

/-! # A moving mixture of two ordered reports

Suppose the retained share of r is approximated uniformly by
a mixture of the shares of g and f. For a fixed share of f this
maps the entire interval of achievable g shares by an affine map.
The mixing fraction can vary, even tending to one.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Filter Set
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : Filter ι}
  {f g r Z U : ι → Ω → ℝ} {p q ε : ℝ} {z B : ι → ℝ}

def mixedPower (k z b : ℝ) := (1 - z) * b ^ k + z * b

structure MixedLorenz (P : Measure Ω) (L : Filter ι) (f g r Z : ι → Ω → ℝ) (p q : ℝ)
    (z : ι → ℝ) : Prop where
  source : PowerLorenz P L f g Z p q
  share : ∀ᶠ i in L, z i ∈ Ico (0 : ℝ) 1
  link : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ i in L, ∀ u : Ω → ℝ, Retention u →
    |weightedMean P u (r i) -
      ((1 - z i) * weightedMean P u (g i) + z i * weightedMean P u (f i))| < ε

namespace MixedLorenz

variable (h : MixedLorenz P L f g r Z p q z)
include h

theorem bounds (he : 0 < ε) :
    ∀ᶠ i in L, ∀ u : Ω → ℝ, Retention u →
      let b := weightedMean P u (f i)
      let a := weightedMean P u (r i)
      mixedPower (q / p) (z i) b - ε ≤ a ∧
        a ≤ 1 - mixedPower (q / p) (z i) (1 - b) + ε := by
  filter_upwards [h.source.bounds (half_pos he), h.link (half_pos he), h.share]
    with i h₁ h₂ hz u hu
  obtain ⟨hl, hh⟩ := h₁ u hu
  have hw := sub_nonneg.mpr hz.2.le
  have hm := mul_nonneg hz.1 (half_pos he).le
  dsimp only [mixedPower]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hl hw, (abs_lt.mp (h₂ u hu)).1, hm],
    by linarith only [mul_le_mul_of_nonneg_left hh hw, (abs_lt.mp (h₂ u hu)).2, hm]⟩

theorem attainable (he : 0 < ε) :
    ∀ᶠ i in L, ∀ b ∈ Icc (0 : ℝ) 1,
      ∀ a ∈ Icc (mixedPower (q / p) (z i) b) (1 - mixedPower (q / p) (z i) (1 - b)),
        ∃ x y : ℝ, 0 ≤ x ∧ x ≤ y ∧ y ≤ 1 ∧
          |massShare P (f i) (Z i ⁻¹' Ioc x y) - b| < ε ∧
          |massShare P (r i) (Z i ⁻¹' Ioc x y) - a| < ε := by
  filter_upwards [h.source.attainable (half_pos he), h.link (half_pos he), h.source.order, h.share]
    with i h₁ h₂ ho hz b hb a ha
  have hw := sub_pos.mpr hz.2
  let v := (a - z i * b) / (1 - z i)
  have hv : v ∈ Icc (b ^ (q / p)) (1 - (1 - b) ^ (q / p)) := by
    unfold v
    obtain ⟨hl, hh⟩ := ha
    unfold mixedPower at hl hh
    exact ⟨(le_div_iff₀ hw).mpr (by linarith only [hl]),
      (div_le_iff₀ hw).mpr (by linarith only [hh])⟩
  obtain ⟨x, y, hx, hy, hy', hf, hg⟩ := h₁ b hb v hv
  refine ⟨x, y, hx, hy, hy', hf.trans (half_lt_self he), ?_⟩
  have hm := ho.measurable (measurableSet_Ioc (a := x) (b := y))
  have h₃ := mix_close (show z i ∈ Icc (0 : ℝ) 1 from ⟨hz.1, hz.2.le⟩) hg hf
  rw [show (1 - z i) * v + z i * b = a by unfold v; rw [mul_div_cancel₀ _ hw.ne', sub_add_cancel]]
    at h₃
  rw [massShare_eq _ _ hm, massShare_eq _ _ hm] at h₃
  rw [massShare_eq _ _ hm]
  exact (abs_sub_le _ _ _).trans_lt
    ((add_lt_add (h₂ _ (Retention.event hm)) h₃).trans_eq (add_halves _))

end MixedLorenz
end Rati.Learning
