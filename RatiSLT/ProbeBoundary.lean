/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EpochLower
import RatiSLT.EpochUpper
import RatiSLT.ProbePath
import RatiSLT.ProbeLIL
import Rati.Learning.LogBoundary

/-! # An upper and lower class test under feedback

The boundary is fixed as a function of information. The probability
one event may depend on that function and on the plan. It works
simultaneously for all constant shifts in squared units.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {c z t b : ℝ}
open LogEpoch
variable {d x : ℝ} {Z : ℕ → ℝ}
variable {B : ℝ → ℝ}
variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.ae_score_upper (hx : Follows P H s X)
    (h : Boundary B) (hs : UpperClass B) :
    ∀ᵐ ω ∂P, H.Growing X ω → ∀ᶠ n in atTop,
      H.scorePath s X n ω ^ 2 / H.timePath X n ω < B (H.timePath X n ω) := by
  obtain ⟨b, hm⟩ := h.sqrt.mono
  have hz := h.sqrt.grow.eventually (eventually_ge_atTop 1)
  have hp := hx.ae_below (c := 1) (by norm_num) hm hz hs
  have hn := hx.ae_below (c := -1) (by norm_num) hm hz hs
  filter_upwards [hp, hn] with ω he he' ht
  filter_upwards [he ht, he' ht, (h.grow.comp ht).eventually
    (eventually_ge_atTop 0)] with n h₁ h₂ h₃
  rw [one_mul] at h₁
  rw [neg_one_mul] at h₂
  have hh := pow_lt_pow_left₀ (abs_lt.mpr ⟨neg_lt.mp h₂, h₁⟩)
    (abs_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  rw [sq_abs, mul_pow, Real.sq_sqrt (show 0 ≤ B (H.timePath X n ω) from h₃),
    Real.sq_sqrt (zero_le_two.trans (H.time_ge X n ω))] at hh
  exact (div_lt_iff₀ (zero_lt_two.trans_le (H.time_ge X n ω))).mpr hh

theorem Follows.ae_score_lower (hx : Follows P H 0 X) (hb : H.Bounded)
    (h : Boundary B) (hs : ¬UpperClass B) :
    ∀ᵐ ω ∂P, H.Growing X ω → ∃ᶠ n in atTop,
      B (H.timePath X n ω) < H.scorePath 0 X n ω ^ 2 / H.timePath X n ω ∧
      0 < H.scorePath 0 X n ω := by
  obtain ⟨b, hm⟩ := h.sqrt.mono
  have hz := h.sqrt.grow.eventually (eventually_gt_atTop 0)
  filter_upwards [hx.ae_above hb hm hz hs] with ω he ht
  refine ((he ht).and_eventually
    ((h.grow.comp ht).eventually (eventually_ge_atTop 0))).mono fun n hn => ?_
  have h₁ := mul_nonneg (Real.sqrt_nonneg (B (H.timePath X n ω)))
    (Real.sqrt_nonneg (H.timePath X n ω))
  have ht' := zero_lt_two.trans_le (H.time_ge X n ω)
  refine ⟨(lt_div_iff₀ ht').mpr ?_, h₁.trans_lt hn.1⟩
  have hh := pow_lt_pow_left₀ hn.1 h₁ (by decide : (2 : ℕ) ≠ 0)
  rwa [mul_pow, Real.sq_sqrt (show 0 ≤ B (H.timePath X n ω) from hn.2),
    Real.sq_sqrt ht'.le] at hh

/-- Crossing either sign of the boundary, with any fixed additive
excess in squared standardized units. -/
theorem Follows.ae_score_excess (hx : Follows P H 0 X) (hb : H.Bounded)
    (h : Boundary B) (hs : ¬UpperClass B) :
    ∀ᵐ ω ∂P, H.Growing X ω → ∀ c : ℝ, ∀ u ∈ ({1, -1} : Set ℝ),
      ∃ᶠ n in atTop, B (H.timePath X n ω) + c < H.standardized X n ω ^ 2 ∧
        0 < u * H.scorePath 0 X n ω := by
  have hh := fun j : ℕ => (h.shift j).not.mpr hs
  have hp := ae_all_iff.mpr fun j : ℕ => hx.ae_score_lower hb (h.add j) (hh j)
  have hn := ae_all_iff.mpr fun j : ℕ => hx.reverse.ae_score_lower hb.reverse (h.add j) (hh j)
  simp only [Growing, reverse_time, reverse_score, neg_sq] at hn
  filter_upwards [hp, hn] with ω hp' hn' ht c u hu
  obtain ⟨j, hj⟩ := exists_nat_gt c
  rcases hu with rfl | hu
  · refine (hp' j ht).mono fun n hn => ?_
    rw [one_mul, standardized_sq]
    exact ⟨(add_lt_add_right hj _).trans hn.1, hn.2⟩
  rw [Set.mem_singleton_iff] at hu
  subst u
  refine (hn' j ht).mono fun n hn => ?_
  rw [neg_one_mul, standardized_sq]
  exact ⟨(add_lt_add_right hj _).trans hn.1, hn.2⟩

theorem Follows.ae_score_law (hx : Follows P H 0 X) (hb : H.Bounded) (h : Boundary B) :
    ∀ᵐ ω ∂P, H.Growing X ω → CrossingLaw B (fun n => H.timePath X n ω)
      (fun n => H.standardized X n ω ^ 2) := by
  by_cases hs : UpperClass B
  · have he := ae_all_iff.mpr fun j : ℕ =>
      hx.ae_score_upper (h.add (-j)) ((h.shift (-j)).mpr hs)
    filter_upwards [he] with ω hω ht
    refine ⟨fun _ c => ?_, fun hn => (hn hs).elim⟩
    obtain ⟨j, hj⟩ := exists_nat_gt (-c)
    filter_upwards [hω j ht] with n hn
    rw [standardized_sq]
    exact hn.trans (add_lt_add_right (neg_lt.mp hj) _)
  filter_upwards [hx.ae_score_excess hb h hs] with ω hω ht
  exact ⟨fun hu => (hs hu).elim, fun _ c =>
    (hω ht c 1 (Set.mem_insert _ _)).mono fun _ hn => hn.1⟩

end Rati.SLT.DiscountProbe.ProbePlan
