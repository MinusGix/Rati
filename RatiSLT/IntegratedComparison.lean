/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScoreComparison
import RatiSLT.WindowRisk
import RatiSLT.CubicTail

/-! # From local comparisons to global bounds on the continuous risk

T controls the tails for the upper bound. The lower bound
only needs the profile on the indicated interval.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {Z X : A → ℝ} {G m M w b u t a d e K L T U : ℝ} {f : A → Bool}

theorem slab_window_upper (h : UnitScore (P 0) X K) (hc : ∀ y, Continuous fun u => P u y)
    (hg : 0 < G) (hm : 0 < M) (hb : |b| ≤ M) (hd : 0 ≤ d)
    (ha : M ≤ m) (hu : m + M ≤ G) (hT : 0 ≤ T)
    (ht : ∀ t ∈ Icc (-M) M, windowRisk P f G w m t ≤
      scoreRisk (P 0) X b t + 2 * M * stepBand (P 0) X d t + e)
    (hout : ∀ t ∈ Icc (-m) (G - m), M ≤ |t| → windowRisk P f G w m t * |t| ^ 3 ≤ T) :
    G ^ 2 * slab P f w ≤ (1 + b ^ 2) / 2 + 4 * M * d + 2 * M * e + T / M ^ 2 := by
  have hr := windowRisk_continuous hc f G w m
  rw [← windowRisk_integral P f hg w m]
  exact (truncate_profile hr hm ha (by linarith) hT hout).trans
    (add_le_add_left (h.upper hr hm hb hd ht) _)

theorem slab_window_lower (h : UnitScore (P 0) X K) (hc : ∀ y, Continuous fun u => P u y)
    (hg : 0 < G) (hm : 0 < M) (hb : |b| ≤ M) (hd : 0 ≤ d)
    (ha : M ≤ m) (hu : m + M ≤ G)
    (ht : ∀ t ∈ Icc 0 M, scoreRisk (P 0) X b t + scoreRisk (P 0) X b (-t) ≤
      windowRisk P f G w m t + windowRisk P f G w m (-t) +
        2 * M * (stepBand (P 0) X d t + stepBand (P 0) X d (-t)) + e) :
    (1 + b ^ 2) / 2 - 2 / M ^ 2 * K ≤ G ^ 2 * slab P f w + 4 * M * d + M * e := by
  have hr := windowRisk_continuous hc f G w m
  rw [← windowRisk_integral P f hg w m]
  refine (h.lower hr hm hb hd ht).trans ?_
  have hi := intervalIntegral.integral_mono_interval (μ := volume) (neg_le_neg ha)
    (by linarith : -M ≤ M) (by linarith : M ≤ G - m)
    (.of_forall (fun t => mul_nonneg hg.le (cutRisk_nonneg P f w (localFraction G (m + t)))))
    (hr.intervalIntegrable _ _)
  exact add_le_add_left (add_le_add_left hi _) _

end Rati.SLT.Switch
