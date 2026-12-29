/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TwoReportPrecision

/-!
# The relative price of reading two moments in one answer

For a target normalized to have first moment coefficient one, the
absolute value of its quadratic coefficient is a sharp lower bound
on grid size times mismatch in the limit.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.TwoReports
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {N M : ℕ → ℕ} {d : ℕ → ℝ} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ} {b : ℝ}
    {Q : ℕ → Question} {R : Rule (fun i => Fin (N i) → Y i) ℝ}

def weightedMoments (b : ℝ) (μ : Population) := moment 1 μ + b * moment 2 μ

theorem continuous_weighted (b : ℝ) : Continuous (weightedMoments b) :=
  (continuous_moment 1).add ((continuous_moment 2).const_mul _)

theorem weighted_direction (b : ℝ) :
    (mixtures Signal).Direction (weightedMoments b) (point high) (point low)
      (fun μ => (weightedMoments b μ + 1 - b) / 2) := by
  refine ⟨fun μ ν t ht => ?_, ?_, ?_, ?_, fun μ ν h => ?_, continuous_weighted b⟩
  · simp only [weightedMoments, affine_moment 1 _ _ _ ht, affine_moment 2 _ _ _ ht]
    ring
  · norm_num [weightedMoments, point_moment, high]
    ring
  · norm_num [weightedMoments, point_moment, low]
  · norm_num [weightedMoments, point_moment, high, low]
  linarith

theorem weighted_ratio (h : Consistent (changing L d Q) (weightedMoments b) R) :
    (∀ᶠ i in atTop, linear (Q i) * tanh (d i) ≠ 0) ∧
      Tendsto (fun i => quadratic (Q i) * tanh (d i) / linear (Q i)) atTop (𝓝 b) := by
  have ht := direction_ratio (weighted_direction b) h
  rwa [show 1 - 2 * ((weightedMoments b (point zeroSignal) + 1 - b) / 2) = b by
    norm_num [weightedMoments, point_moment, zeroSignal]
    ring] at ht

def GridEnough (M : ℕ → ℕ) (d : ℕ → ℝ) (b : ℝ) :=
  Tendsto (fun i => min |b| (M i * d i)) atTop (𝓝 |b|)

theorem grid_needed (hs : Vanishing (design N d)) (hm : ∀ i, 0 < M i)
    (hg : ∀ i, Grid (M i) (Q i)) (h : Consistent (changing L d Q) (weightedMoments b) R) :
    GridEnough M d b := by
  obtain ⟨hn, ht⟩ := weighted_ratio h
  exact grid_bound hs hm hg hn ht

theorem weighted_no_finite (hb : b ≠ 0) (hs : Vanishing (design N d))
    {I : Type*} [Finite I] (U : I → Question) (j : ℕ → I) :
    ¬ ∃ R, Consistent (changing L d (U ∘ j)) (weightedMoments b) R := by
  rintro ⟨_, h⟩
  rcases finite_tables hs (continuous_weighted _) U j h with hx | hx
  · have he := hx extremes (point zeroSignal) (by simp [extremes_mean, point_moment, zeroSignal])
    exact hb (by simpa [weightedMoments, extremes_mean, extremes_second, point_moment,
      zeroSignal] using he)
  have he := hx (point high) (point low) (by norm_num [point_moment, high, low])
  norm_num [weightedMoments, point_moment, high, low] at he

theorem weighted_needs_second (hb : b ≠ 0) (hs : Vanishing (design N d))
    (h : Adaptive L (design N d).individual (weightedMoments b)) :
    LinkEnough (design N d) L 2 := by
  have hn : weightedMoments b extremes ≠ weightedMoments b (point zeroSignal) := by
    simpa [weightedMoments, extremes_mean, extremes_second, point_moment, zeroSignal] using hb
  refine (link_available_of_adaptive hs h (continuous_weighted _) (by decide : 0 < 2) ?_ hn).2
  intro j hj
  interval_cases j
  · rw [moment_zero, moment_zero]
  simp [extremes_mean, point_moment, zeroSignal]

end Rati.SLT.DiscountProbe.FreshPanel.TwoReports
