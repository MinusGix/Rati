/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BalancedScaling
import RatiSLT.RareBudget
import RatiSLT.PooledBalance

/-! # Lower bounds for opposite decisions on a small subpopulation

Shrink a pair toward its midpoint far enough to make its record
laws close. The decision stake is limited by the available share
and the uncertainty in estimating that share.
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
variable {a B : ℝ}

theorem Schedule.balanced_scaled_gap (hg : Continuous g) (hm : (mixtures Signal).Affine g)
    (ha : 0 ≤ a) (hb : 0 ≤ B) (hw : 0 < w) (h : S.contrast n μ ν ≤ a * w ^ 2 * B)
    (he : g μ = -g ν) (hr : |g μ| = r * w) :
    r * (noiseScale a * min w (noiseScale B)) ≤ S.balancedMargin n g := by
  let z := noiseScale a * min w (noiseScale B)
  have hz : 0 < z := mul_pos (noiseScale_pos ha) (lt_min hw (noiseScale_pos hb))
  let t := z / w
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    refine ⟨(div_pos hz hw).le, (div_le_one hw).mpr ?_⟩
    exact (mul_le_of_le_one_left (le_min hw.le (noiseScale_pos hb).le)
      (noiseScale_le ha)).trans (min_le_left _ _)
  have htw : t * w = z := div_mul_cancel₀ _ hw.ne'
  have hd : t ^ 2 * S.contrast n μ ν ≤ 2 := by
    calc
      _ ≤ t ^ 2 * (a * w ^ 2 * B) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = (t * w) ^ 2 * (a * B) := by ring
      _ ≤ (noiseScale a * noiseScale B) ^ 2 * (a * B) := by
        rw [htw]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (noiseScale_pos ha).le) 2)
          (mul_nonneg ha hb)
      _ = a * noiseScale a ^ 2 * (B * noiseScale B ^ 2) := by ring
      _ ≤ 1 := (mul_le_of_le_one_left (by positivity) (noiseScale_cost ha)).trans
        (noiseScale_cost hb)
      _ ≤ 2 := one_le_two
  have hh := balanced_scaled (x := μ) (y := ν)
    (S.person_continuous n) (S.person_affine n) hg hm ht hd he
  rwa [hr, mul_left_comm, htw] at hh

theorem MatchBelow.rare_margin (h : MatchBelow k μ ν) (hk : 0 < k) :
    ∃ c > (0 : ℝ), ∀ (S : Schedule),
      (∀ i, S.m i < width k → recordContrast (S.m i) (S.d i) μ ν = 0) →
      ∀ (n : ℕ) (x : Signal) (s : unitInterval), 1 / 4 ≤ s.val → s.val < 1 →
      ∀ (g : Population → ℝ) (r : ℝ), Continuous g → (mixtures Signal).Affine g →
      g (path μ (point x) s) = -g (path ν (point x) s) →
      |g (path μ (point x) s)| = r * (1 - s.val) →
      r * (c * min (1 - s.val) (noiseScale (S.rareBudget k (1 - s.val) n))) ≤
        S.balancedMargin n g := by
  obtain ⟨a, ha, hu⟩ := h.rare hk
  refine ⟨noiseScale a, noiseScale_pos ha.le, fun S hw n x s hs ht g r hg hm he hr => ?_⟩
  exact Schedule.balanced_scaled_gap hg hm ha.le (S.rareBudget_nonneg _ (sub_nonneg.mpr ht.le) _)
    (sub_pos.mpr ht) (hu S hw n x s hs ht) he hr

theorem MatchBelow.bounded_margin (h : MatchBelow k μ ν) (hk : 0 < k)
    (hi : BoundedInfo S)
    (hw : ∀ i, S.m i < width k → recordContrast (S.m i) (S.d i) μ ν = 0) :
    ∃ c > (0 : ℝ), ∀ (n : ℕ) (x : Signal) (s : unitInterval), 1 / 4 ≤ s.val → s.val < 1 →
      ∀ (g : Population → ℝ) (r : ℝ), Continuous g → (mixtures Signal).Affine g →
      g (path μ (point x) s) = -g (path ν (point x) s) →
      |g (path μ (point x) s)| = r * (1 - s.val) →
      r * (c * min (1 - s.val) (S.orderScale k n)) ≤ S.balancedMargin n g := by
  obtain ⟨a, ha, hu⟩ := h.rare hk
  obtain ⟨b, hb, hv⟩ := hi.rare_le
  refine ⟨noiseScale (a * b), noiseScale_pos (by positivity), fun n x s hs ht g r hg hm he hr =>
    Schedule.balanced_scaled_gap hg hm (by positivity) (S.orderBudget_nonneg _ _)
      (sub_pos.mpr ht) ?_ he hr⟩
  exact ((hu S hw n x s hs ht).trans (mul_le_mul_of_nonneg_left (hv _ _ _)
    (by positivity))).trans_eq (by ring)

end Rati.SLT.DiscountProbe.FreshPanel
