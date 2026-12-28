/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.LorenzRegion

/-! # A crossing of cumulative shares forces a nonmonotone ratio

Two inequalities for score events suffice. On both outer regions
the second report exceeds its global relative weight with positive
probability. In the middle it falls below with positive probability.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Filter Set

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g Z U : Ω → ℝ} {a b t : ℝ}

namespace SamplingWeight

variable (hf : SamplingWeight P f) (hg : SamplingWeight P g)
include hf hg

theorem above_ratio (hp : ∀ x, 0 < f x) {G : Set Ω} (hm : MeasurableSet G)
    (he : massShare P f G < massShare P g G) :
    0 < P {x | x ∈ G ∧ (∫ y, g y ∂P) / (∫ y, f y ∂P) < g x / f x} := by
  by_contra! hz
  have hn : ∀ᵐ x ∂P, ¬(x ∈ G ∧ (∫ y, g y ∂P) / (∫ y, f y ∂P) < g x / f x) := by
    rw [ae_iff]
    simpa only [not_not] using (nonpos_iff_eq_zero.mp hz)
  apply he.not_ge
  rw [massShare, massShare, div_le_div_iff₀ hg.pos hf.pos,
    ← integral_mul_const, ← integral_mul_const]
  refine integral_mono_ae (hg.finite.integrableOn.mul_const _)
    (hf.finite.integrableOn.mul_const _) ?_
  filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae hn] with x hx hh
  rw [mul_comm (f x)]
  exact (div_le_div_iff₀ (hp x) hf.pos).mp (le_of_not_gt fun hl => hh ⟨hx, hl⟩)

theorem crossing (hp : ∀ x, 0 < f x) (hq : ∀ x, 0 < g x)
    (hz : Measurable Z) (hab : a ≤ b)
    (ha : massShare P f {x | Z x ≤ a} < massShare P g {x | Z x ≤ a})
    (hb : massShare P g {x | Z x ≤ b} < massShare P f {x | Z x ≤ b}) :
    let m := (∫ x, g x ∂P) / (∫ x, f x ∂P)
    0 < P {x | Z x ≤ a ∧ m < g x / f x} ∧
    0 < P {x | Z x ∈ Ioc a b ∧ g x / f x < m} ∧
    0 < P {x | b < Z x ∧ m < g x / f x} := by
  intro m
  have hm := measurableSet_le hz (measurable_const (a := b))
  refine ⟨hf.above_ratio hg hp (measurableSet_le hz measurable_const) ha, ?_, ?_⟩
  · have hh : massShare P g (Z ⁻¹' Ioc a b) < massShare P f (Z ⁻¹' Ioc a b) := by
      rw [massShare_interval hg.finite hz hab, massShare_interval hf.finite hz hab]
      exact sub_lt_sub hb ha
    refine (hg.above_ratio hf hq (hz measurableSet_Ioc) hh).trans_le (measure_mono ?_)
    rintro x ⟨hx, hh⟩
    refine ⟨hx, (div_lt_div_iff₀ (hp x) hf.pos).mpr ?_⟩
    rw [mul_comm, mul_comm (∫ y, g y ∂P)]
    exact (div_lt_div_iff₀ hg.pos (hq x)).mp hh
  have hh : massShare P f {x | Z x ≤ b}ᶜ < massShare P g {x | Z x ≤ b}ᶜ := by
    rw [massShare_compl hf.finite hf.pos hm, massShare_compl hg.finite hg.pos hm]
    exact sub_lt_sub_left hb _
  refine (hf.above_ratio hg hp hm.compl hh).trans_le (measure_mono ?_)
  exact fun _ hx => ⟨lt_of_not_ge hx.1, hx.2⟩

theorem cross_pair (hp : ∀ x, 0 < f x) (hq : ∀ x, 0 < g x)
    {G : Set Ω} (hm : MeasurableSet G) (he : massShare P f G < massShare P g G) :
    ∃ x ∈ G, ∃ y ∉ G, f x * g y < g x * f y := by
  have hh : massShare P g Gᶜ < massShare P f Gᶜ := by
    rw [massShare_compl hf.finite hf.pos hm, massShare_compl hg.finite hg.pos hm]
    exact sub_lt_sub_left he _
  obtain ⟨x, hx, hi⟩ := nonempty_of_measure_ne_zero (hf.above_ratio hg hp hm he).ne'
  obtain ⟨y, hy, hj⟩ := nonempty_of_measure_ne_zero (hg.above_ratio hf hq hm.compl hh).ne'
  have hl : g y / f y < (∫ z, g z ∂P) / (∫ z, f z ∂P) := by
    rw [div_lt_div_iff₀ (hp y) hf.pos, mul_comm, mul_comm (∫ z, g z ∂P)]
    exact (div_lt_div_iff₀ hg.pos (hq y)).mp hj
  refine ⟨x, hx, y, hy, ?_⟩
  rw [mul_comm (f x)]
  exact (div_lt_div_iff₀ (hp y) (hp x)).mp (hl.trans hi)

end SamplingWeight
end Rati.Learning
