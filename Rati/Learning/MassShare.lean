/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.WeightedOrder
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Which records carry the sampling mean?

The fraction of the mean contributed by a set of records is its
probability under the law tilted by the report. Bounds below are
uniform over events, including those that change with the sample size.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ} {G H : Set Ω}

def massShare (P : Measure Ω) (f : Ω → ℝ) (G : Set Ω) :=
  (∫ ω in G, f ω ∂P) / ∫ ω, f ω ∂P

theorem massShare_eq (P : Measure Ω) (f : Ω → ℝ) (hG : MeasurableSet G) :
    massShare P f G = weightedMean P (G.indicator (fun _ => 1)) f := by
  rw [massShare, weightedMean, ← integral_indicator hG]
  simp only [indicator, ite_mul, one_mul, zero_mul]

theorem massShare_mem (hi : Integrable f P) (hn : 0 ≤ᵐ[P] f)
    (hp : 0 < ∫ ω, f ω ∂P) (G : Set Ω) : massShare P f G ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae hn)) hp.le,
    (div_le_one hp).mpr (setIntegral_le_integral hi hn)⟩

theorem massShare_mono (hi : Integrable f P) (hn : 0 ≤ᵐ[P] f) (h : G ⊆ H) :
    massShare P f G ≤ massShare P f H :=
  div_le_div_of_nonneg_right (setIntegral_mono_set hi.integrableOn (ae_restrict_of_ae hn)
    (ae_of_all _ fun _ => @h _)) (integral_nonneg_of_ae hn)

theorem massShare_compl (hi : Integrable f P) (hp : 0 < ∫ ω, f ω ∂P) (hG : MeasurableSet G) :
    massShare P f Gᶜ = 1 - massShare P f G := by
  rw [eq_sub_iff_add_eq, massShare, massShare, add_comm, ← add_div, integral_add_compl hG hi,
    div_self hp.ne']

theorem massShare_scale {x : ℝ} (hx : x ≠ 0) (P : Measure Ω) (f : Ω → ℝ) (G : Set Ω) :
    massShare P (fun ω => x * f ω) G = massShare P f G := by
  rw [massShare, integral_const_mul, integral_const_mul, mul_div_mul_left _ _ hx, massShare]

theorem normalized_gap {x y X Y d : ℝ} (hX : 0 < X) (hY : 0 < Y) (hy : y ∈ Icc 0 Y)
    (h : |x - y| ≤ d) (h' : |X - Y| ≤ d) :
    |x / X - y / Y| ≤ 2 * d / X := by
  rw [show x / X - y / Y = ((x - y) - (y / Y) * (X - Y)) / X by field_simp; ring,
    abs_div, abs_of_pos hX]
  have hm : |y / Y| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hy.1 hY.le)]
    exact (div_le_one hY).mpr hy.2
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) hX.le
  rw [abs_mul, two_mul]
  exact add_le_add h ((mul_le_of_le_one_left (abs_nonneg _) hm).trans h')

theorem massShare_dist (hf : Integrable f P) (hg : Integrable g P)
    (hp : 0 < ∫ ω, f ω ∂P) (hq : 0 < ∫ ω, g ω ∂P) (hn : 0 ≤ᵐ[P] g) (G : Set Ω) :
    |massShare P f G - massShare P g G| ≤
      2 * (∫ ω, |f ω - g ω| ∂P) / (∫ ω, f ω ∂P) := by
  refine normalized_gap hp hq ⟨integral_nonneg_of_ae (ae_restrict_of_ae hn),
    setIntegral_le_integral hg hn⟩ ?_ ?_
  · rw [← integral_sub hf.restrict hg.restrict]
    exact abs_integral_le_integral_abs.trans (setIntegral_le_integral (hf.sub hg).abs
      (ae_of_all _ fun _ => abs_nonneg _))
  rw [← integral_sub hf hg]
  exact abs_integral_le_integral_abs

end Rati.Learning
