/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SharedComponent
import RatiSLT.ReferenceBound
import RatiSLT.OrderFloor
import RatiSLT.PooledDiffuse

/-! # Record laws after adding an atom to two populations

The discrimination can be small for two different reasons.
A person rarely comes from the part of the population that differs,
and even a nonidentical record can resemble the common atom.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence TwoReports
variable {m k j q : ℕ} {d : ℝ}
variable {s : unitInterval} {x : Signal}

theorem records_path (m : ℕ) (d : ℝ) (μ ν : Population) (s : unitInterval) :
    (records m d).population (path μ ν s) =
      ProbDist.mix s.val s.property.1 s.property.2 ((records m d).population μ)
        ((records m d).population ν) := by
  ext w
  exact populationMean_mix μ ν _ _ _ ((records m d).integrable _ w)
    ((records m d).integrable _ w)

theorem shared_contrast (m : ℕ) (d : ℝ) (μ ν ρ : Population) (s : unitInterval) :
    recordContrast m d (path μ ρ s) (path ν ρ s) ≤
      (1 - s.val) * recordContrast m d μ ν := by
  rw [recordContrast, records_path, records_path]
  exact ProbDist.triangular_shared _ _ _ _ _

theorem anchor_contrast (m : ℕ) (d : ℝ) (μ ν : Population) (x : Signal) (s : unitInterval) :
    2 * s.val * recordContrast m d (path μ (point x) s) (path ν (point x) s) ≤
      (1 - s.val) ^ 2 * ((choice (d * x.val)).iid m).referenceDistance
        ((records m d).population μ) ((records m d).population ν) := by
  rw [recordContrast, records_path, records_path, records_point]
  exact ProbDist.triangular_reference _ _ (reference_pos m d x.val) _ _

/-- All record lengths and all real inputs. A common atom of mass
at least one quarter suffices for a single quadratic estimate. -/
theorem MatchBelow.anchor (h : MatchBelow k μ ν) :
    ∃ C > (0 : ℝ), ∀ (m : ℕ) (d : ℝ) (x : Signal) (s : unitInterval), 1 / 4 ≤ s.val →
      recordContrast m d (path μ (point x) s) (path ν (point x) s) ≤
        C * (1 - s.val) ^ 2 * (exp (5 * info m d) * min 1 (info m d) ^ k) := by
  obtain ⟨C, hC, hu⟩ := h.reference_bound
  refine ⟨2 * C, by positivity, fun m d x s hs => ?_⟩
  have hn : 0 ≤ info m d := by unfold info; positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [recordContrast_empty]
    positivity
  rcases eq_or_ne d 0 with rfl | hd
  · rw [recordContrast_zero]
    positivity
  have ht : |(|d| * x.val)| ≤ |d| := by
    rw [abs_mul, abs_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (signal_bound x)
  have ht' := (anchor_contrast m |d| μ ν x s).trans (mul_le_mul_of_nonneg_left
    (hu hm (abs_pos.mpr hd) ht) (sq_nonneg _))
  rw [recordContrast_abs, info, sq_abs, ← info] at ht'
  have hp := recordContrast_nonneg m d (path μ (point x) s) (path ν (point x) s)
  linarith only [ht', mul_le_mul_of_nonneg_right hs hp]

end Rati.SLT.DiscountProbe.FreshPanel
