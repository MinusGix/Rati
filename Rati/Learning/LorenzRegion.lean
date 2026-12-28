/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PowerLorenz

/-! # A deterministic interval attains each intermediate pair of shares

Slide an interval of fixed length b along the quantiles of the first
score distribution. Its limiting second share varies continuously
between the two extreme values. No atom splitting is needed.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Filter Set
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : Filter ι}
  {f g Z U : ι → Ω → ℝ} {p q a b ε : ℝ}

theorem massShare_interval {f Z : Ω → ℝ} (hf : Integrable f P)
    (hz : Measurable Z) (hab : a ≤ b) :
    massShare P f (Z ⁻¹' Ioc a b) =
      massShare P f {ω | Z ω ≤ b} - massShare P f {ω | Z ω ≤ a} := by
  have he : Z ⁻¹' Ioc a b = {ω | Z ω ≤ b} \ {ω | Z ω ≤ a} := by
    ext ω
    simp [and_comm]
  have hi : {ω | Z ω ≤ a} ⊆ {ω | Z ω ≤ b} := fun _ hw => le_trans hw hab
  rw [he, massShare, massShare, massShare,
    setIntegral_sdiff (measurableSet_le hz measurable_const) hf.integrableOn hi, sub_div]

namespace PowerLorenz

theorem slide {k : ℝ} (hk : 0 < k) (hb : b ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (b ^ k) (1 - (1 - b) ^ k)) :
    ∃ c ∈ Icc (0 : ℝ) (1 - b), (c + b) ^ k - c ^ k = a := by
  have hc : Continuous (fun c : ℝ => (c + b) ^ k - c ^ k) := by
    fun_prop (disch := exact Or.inr hk.le)
  apply intermediate_value_Icc (sub_nonneg.mpr hb.2) hc.continuousOn
  simpa only [zero_add, Real.zero_rpow hk.ne', sub_zero, sub_add_cancel,
    Real.one_rpow] using ha

variable (h : PowerLorenz P L f g Z p q)
include h

theorem attainable (he : 0 < ε) :
    ∀ᶠ i in L, ∀ b ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (b ^ (q / p)) (1 - (1 - b) ^ (q / p)),
      ∃ x y : ℝ, 0 ≤ x ∧ x ≤ y ∧ y ≤ 1 ∧
        |massShare P (f i) (Z i ⁻¹' Ioc x y) - b| < ε ∧
        |massShare P (g i) (Z i ⁻¹' Ioc x y) - a| < ε := by
  filter_upwards [h.order, h.threshold_uniform (half_pos he)] with i ho ht b hb a ha
  obtain ⟨c, hc, rfl⟩ := slide (div_pos h.second.pos h.first.pos) hb ha
  have hc' : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1, hc.2.trans (sub_le_self _ hb.1)⟩
  have hd : c + b ∈ Icc (0 : ℝ) 1 := ⟨add_nonneg hc.1 hb.1, le_sub_iff_add_le.mp hc.2⟩
  have hp := (inv_pos.mpr h.first.pos).le
  have hxy := Real.rpow_le_rpow hc.1 (le_add_of_nonneg_right hb.1) hp
  refine ⟨_, _, Real.rpow_nonneg hc.1 _, hxy, Real.rpow_le_one hd.1 hd.2 hp, ?_⟩
  rw [massShare_interval ho.first.finite ho.measurable hxy,
    massShare_interval ho.second.finite ho.measurable hxy]
  obtain ⟨h₁, h₂⟩ := ht c hc'
  obtain ⟨h₃, h₄⟩ := ht (c + b) hd
  simp only [scoreShare, abs_lt] at h₁ h₂ h₃ h₄ ⊢
  exact ⟨⟨by linarith only [h₁, h₃], by linarith only [h₁, h₃]⟩,
    ⟨by linarith only [h₂, h₄], by linarith only [h₂, h₄]⟩⟩

end PowerLorenz
end Rati.Learning
