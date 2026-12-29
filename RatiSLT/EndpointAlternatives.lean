/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RareBudget

/-! # Hiding a small fraction of another population

Given a bound on information per person, every pure population
can absorb a fraction comparable to the first-order error scale
while remaining within one unit of triangular discrimination.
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
variable {L : ℝ}

@[simp] theorem path_self (μ : Population) (s : unitInterval) : path μ μ s = μ := by
  apply population_ext
  intro k
  rw [path_moment]
  ring

theorem BoundedInfo.contamination_bound (hi : BoundedInfo S) (μ : Population) (x : Signal) :
    ∃ A > (0 : ℝ), ∀ n (s : unitInterval), 1 / 4 ≤ s.val → s.val < 1 →
      S.contrast n (point x) (path μ (point x) s) ≤
        A * (1 - s.val) ^ 2 * S.orderBudget 1 n := by
  have hh : MatchBelow 1 (point x) μ := by
    intro k hk
    rw [show k = 0 by omega, moment_zero, moment_zero]
  obtain ⟨a, ha, hl⟩ := hh.rare one_pos
  obtain ⟨b, hb, hr⟩ := hi.rare_le
  refine ⟨a * b, by positivity, fun n s hs hn => ?_⟩
  have hm (i : ℕ) (h : S.m i < width 1) :
      recordContrast (S.m i) (S.d i) (point x) μ = 0 := by
    rw [width_odd (by decide : Odd 1)] at h
    rw [show S.m i = 0 by omega, recordContrast_empty]
  have he := hl S hm n x s hs hn
  rw [path_self] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (hr _ _ _) (by positivity)).trans_eq (by ring))

theorem BoundedInfo.contamination (hi : BoundedInfo S) (μ : Population) (x : Signal) :
    ∃ a > (0 : ℝ), ∀ n, ∃ s : unitInterval, 1 - s.val = a * S.orderScale 1 n ∧
      S.contrast n (point x) (path μ (point x) s) ≤ 1 := by
  obtain ⟨A, hA, hu⟩ := hi.contamination_bound μ x
  let a := noiseScale A / 2
  have ha : 0 < a := half_pos (noiseScale_pos hA.le)
  have hb : a ≤ 1 / 2 := div_le_div_of_nonneg_right (noiseScale_le hA.le) (by norm_num)
  have hv : A * a ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ha.le (half_le_self (noiseScale_pos hA.le).le) _) hA.le).trans
      (noiseScale_cost hA.le)
  refine ⟨a, ha, fun n => ?_⟩
  have hp := mul_pos ha (S.orderScale_pos 1 n)
  have he := (mul_le_of_le_one_right ha.le (S.orderScale_le 1 n)).trans hb
  let s : unitInterval := ⟨1 - a * S.orderScale 1 n, by constructor <;> linarith⟩
  have hs : 1 - s.val = a * S.orderScale 1 n := by simp [s]
  refine ⟨s, hs, (hu n s (by linarith) (by linarith)).trans ?_⟩
  rw [hs, show A * (a * S.orderScale 1 n) ^ 2 * S.orderBudget 1 n =
    A * a ^ 2 * (S.orderBudget 1 n * S.orderScale 1 n ^ 2) by ring]
  exact (mul_le_of_le_one_right (by positivity)
    (noiseScale_cost (S.orderBudget_nonneg 1 n))).trans hv

end Rati.SLT.DiscountProbe.FreshPanel
