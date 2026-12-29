/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OrderBudget
import RatiSLT.PanelOverlap
import Rati.Learning.PanelScaling

/-! # A design-independent lower bound from the order budget

Moving a matched pair toward its midpoint reduces its triangular
discrimination quadratically. This converts a fixed contrast bound
into a finite-horizon lower bound on affine uncertainty.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence
variable {m k j q : ℕ} {d : ℝ}
local instance : Nonempty Population := ⟨neutral⟩
variable {a B : ℝ}

def Schedule.orderScale (S : Schedule) (k n : ℕ) := noiseScale (S.orderBudget k n)

theorem Schedule.orderScale_pos (S : Schedule) (k n : ℕ) : 0 < S.orderScale k n :=
  noiseScale_pos (S.orderBudget_nonneg _ _)

theorem Schedule.orderScale_le (S : Schedule) (k n : ℕ) : S.orderScale k n ≤ 1 :=
  noiseScale_le (S.orderBudget_nonneg _ _)

theorem Schedule.modulus_scaled_gap (hg : Continuous g) (hm : (mixtures Signal).Affine g)
    (ha : 0 ≤ a) (hb : 0 ≤ B) (h : S.contrast n μ ν ≤ a * B) :
    noiseScale a * noiseScale B * |g μ - g ν| ≤ S.modulus n g := by
  let t := noiseScale a * noiseScale B
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (noiseScale_pos ha).le (noiseScale_pos hb).le,
      (mul_le_of_le_one_left (noiseScale_pos hb).le (noiseScale_le ha)).trans (noiseScale_le hb)⟩
  have hl : t ^ 2 * S.contrast n μ ν ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left h (sq_nonneg t)).trans
    rw [show t ^ 2 * (a * B) = a * noiseScale a ^ 2 * (B * noiseScale B ^ 2) by
      unfold t
      ring]
    exact (mul_le_of_le_one_left (by positivity) (noiseScale_cost ha)).trans (noiseScale_cost hb)
  rcases abs_choice (g μ - g ν) with he | he
  · rw [he]
    exact modulus_scaled (x := μ) (y := ν) (S.person_continuous _) (S.person_affine _) hg hm ht hl
  rw [he, neg_sub]
  have hr : S.contrast n ν μ = S.contrast n μ ν := separation_comm _ _ _ _
  exact modulus_scaled (x := ν) (y := μ) (S.person_continuous _) (S.person_affine _) hg hm ht
    (show t ^ 2 * S.contrast n ν μ ≤ 1 by rwa [hr])

/-- One positive constant works for every schedule, including
varying record lengths, empty panels, and arbitrary signed inputs. -/
theorem OrderWitness.lower (h : OrderWitness k q μ ν) (hk : 0 < k) (hq : k < q) :
    ∃ c > (0 : ℝ), ∀ (S : Schedule) n (g : Population → ℝ),
      Continuous g → (mixtures Signal).Affine g →
      c * S.orderScale k n * |g μ - g ν| ≤ S.modulus n g := by
  obtain ⟨C, hC, hu⟩ := h.contrast hk hq
  exact ⟨noiseScale C, noiseScale_pos hC.le, fun S n g hg hm =>
    Schedule.modulus_scaled_gap hg hm hC.le (S.orderBudget_nonneg _ _) (hu S n)⟩

theorem moment_floor (hk : 0 < k) :
    ∃ c > (0 : ℝ), ∀ (S : Schedule) n, c * S.orderScale k n ≤ S.modulus n (moment k) := by
  obtain ⟨μ, ν, h⟩ := order_witness hk (Nat.lt_succ_self k)
  obtain ⟨c, hc, hl⟩ := h.lower hk (Nat.lt_succ_self k)
  have hp := abs_pos.mpr (sub_ne_zero.mpr h.gap.ne')
  refine ⟨c * |moment k μ - moment k ν|, by positivity, fun S n => ?_⟩
  rw [mul_right_comm]
  exact hl S n _ (continuous_moment _) (affine_mean (power_integrable _))

theorem Schedule.moment_modulus_pos (S : Schedule) (n : ℕ) (hk : 0 < k) :
    0 < S.modulus n (moment k) := by
  obtain ⟨a, ha, hl⟩ := moment_floor hk
  exact (mul_pos ha (S.orderScale_pos k n)).trans_le (hl S n)

end Rati.SLT.DiscountProbe.FreshPanel
