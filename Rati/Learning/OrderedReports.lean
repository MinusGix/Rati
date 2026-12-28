/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Screening

/-! # An ordered score gives an optimal retention rule

The finite-sample inequality is the Neyman–Pearson argument for two
unnormalized sampling weights. It permits zeros, ties and randomized
rules. Only the ranking of the ratios is needed.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g Z U V : Ω → ℝ} {b : ℝ}

structure OrderedReports (P : Measure Ω) (f g Z : Ω → ℝ) : Prop where
  first : SamplingWeight P f
  second : SamplingWeight P g
  measurable : Measurable Z
  ordered : ∀ ω ω', Z ω ≤ Z ω' → g ω * f ω' ≤ f ω * g ω'

namespace OrderedReports

variable (h : OrderedReports P f g Z)
include h

/-- Compare normalized masses on two score-ordered parts of the sample space.
Either part may have zero mass under either report. -/
theorem separated (hu : Retention U) (hv : Retention V)
    (hs : ∀ x y, U x ≠ 0 → V y ≠ 0 → Z x ≤ Z y) :
    weightedMean P U g * weightedMean P V f ≤ weightedMean P U f * weightedMean P V g := by
  simp only [weightedMean, div_mul_div_comm]
  rw [mul_comm (∫ x, g x ∂P)]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg h.first.pos.le h.second.pos.le)
  rw [← integral_mul_const, ← integral_mul_const]
  refine integral_mono ((h.second.mul hu).mul_const _) ((h.first.mul hu).mul_const _) fun x => ?_
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono ((h.first.mul hv).const_mul _) ((h.second.mul hv).const_mul _) fun y => ?_
  by_cases hx : U x = 0
  · simp [hx]
  by_cases hy : V y = 0
  · simp [hy]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (U x) (f x)]
  exact mul_le_mul_of_nonneg_left (h.ordered _ _ (hs x y hx hy))
    (mul_nonneg (hu.unit x).1 (hv.unit y).1)

omit h in
private theorem move (hf : SamplingWeight P f) (hu : Retention U) (hv : Retention V) :
    weightedMean P U f - weightedMean P V f =
      weightedMean P (fun x => U x * (1 - V x)) f -
        weightedMean P (fun x => V x * (1 - U x)) f := by
  rw [weightedMean, weightedMean, weightedMean, weightedMean, ← sub_div, ← sub_div,
    ← integral_sub (hf.mul hu) (hf.mul hv), ← integral_sub (hf.mul (hu.mul hv.compl))
      (hf.mul (hv.mul hu.compl))]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun _ => ?_)
  ring

theorem compare (hu : Retention U) (b : ℝ)
    (hb : massShare P f {x | Z x ≤ b} < weightedMean P U f) :
    massShare P g {x | Z x ≤ b} ≤ weightedMean P U g := by
  have hm := measurableSet_le h.measurable (measurable_const (a := b))
  rw [massShare_eq _ _ hm] at hb ⊢
  let V := belowScore Z b
  have hv : Retention V := Retention.below h.measurable _
  let A := fun x => U x * (1 - V x)
  let B := fun x => V x * (1 - U x)
  have ha : Retention A := hu.mul hv.compl
  have hB : Retention B := hv.mul hu.compl
  have hs : ∀ x y, B x ≠ 0 → A y ≠ 0 → Z x ≤ Z y := by
    intro x y hx hy
    have hx' : Z x ≤ b := by_contra fun hn => hx (by simp [B, V, belowScore, hn])
    have hy' : b < Z y := lt_of_not_ge fun hn => hy (by simp [A, V, belowScore, hn])
    exact hx'.trans hy'.le
  have h₁ : weightedMean P B f < weightedMean P A f :=
    sub_pos.mp ((move h.first hu hv).symm ▸ sub_pos.mpr hb)
  have h₂ := h.separated hB ha hs
  have hp := (h.first.mem hB).1.trans_lt h₁
  have h₃ : weightedMean P B g ≤ weightedMean P A g :=
    (mul_le_mul_iff_left₀ hp).mp (h₂.trans
      ((mul_le_mul_of_nonneg_right h₁.le (h.second.mem ha).1).trans_eq (mul_comm _ _)))
  exact sub_nonneg.mp ((move h.second hu hv).symm ▸ sub_nonneg.mpr h₃)

end OrderedReports
end Rati.Learning
