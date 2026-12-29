/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SampleSimulation
import RatiSLT.RareBudget

/-! # Total variation under a rare change of population

The price of hiding a fixed pair of subpopulations is at most
linear in their share divided by the moment error scale.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence TwoReports
variable {m k j q : ℕ} {d : ℝ}
variable {s : unitInterval} {x : Signal}
variable {w K : ℝ}

theorem Schedule.tv_contrast (S : Schedule) (n : ℕ) (μ ν : Population) :
    2 * tvDist (S.pooled n μ) (S.pooled n ν) ^ 2 ≤ S.contrast n μ ν :=
  (ProbDist.tv_sq_triangular _ _).trans (joint_discrimination (S.people n) (S.person n) μ ν)

theorem MatchBelow.rare_variation (h : MatchBelow k μ ν) (hk : 0 < k) (hi : BoundedInfo S)
    (hw : ∀ i, width k ≤ S.m i) :
    ∃ L > (0 : ℝ), ∀ (n : ℕ) (x : Signal) (s : unitInterval), 1 / 4 ≤ s.val → s.val < 1 →
      tvDist (S.pooled n (path μ (point x) s)) (S.pooled n (path ν (point x) s)) ≤
        L * (1 - s.val) / S.orderScale k n := by
  obtain ⟨a, ha, hu⟩ := h.rare hk
  obtain ⟨b, hb, hv⟩ := hi.rare_le
  refine ⟨√(a * b), by positivity, fun n x s hs ht => ?_⟩
  have hh := (S.tv_contrast n _ _).trans
    ((hu S (fun i hh => ((hw i).not_gt hh).elim) n x s hs ht).trans
      (mul_le_mul_of_nonneg_left (hv _ _ _) (by positivity)))
  have hz := S.orderScale_pos k n
  have hn := sub_pos.mpr ht
  rw [le_div_iff₀ hz]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow (√_), sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right
    ((le_mul_of_one_le_left (sq_nonneg _) one_le_two).trans hh) (sq_nonneg _)).trans ?_
  rw [show a * (1 - s.val) ^ 2 * (b * S.orderBudget k n) * S.orderScale k n ^ 2 =
    a * b * (1 - s.val) ^ 2 * (S.orderBudget k n * noiseScale (S.orderBudget k n) ^ 2) by
      unfold Schedule.orderScale
      ring]
  exact mul_le_of_le_one_right (by positivity) (noiseScale_cost (S.orderBudget_nonneg _ _))

end Rati.SLT.DiscountProbe.FreshPanel
