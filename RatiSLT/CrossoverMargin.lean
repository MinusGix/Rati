/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CrossoverLog
import RatiSLT.CrossoverShift

/-! # The leading terms of the decision margin

After taking square roots, the signed distance to the
threshold is approximated up to bounded error. The loss
of accuracy changes the regret bound only by a factor.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Filter Asymptotics
open scoped Topology

variable {x y a b c B U D E M k K L A w p r s J T : ℝ}

theorem gap_eq_window (hu : U ∈ Icc (0 : ℝ) B) :
    1 + 2 * gap B U E = windowPenalty (√(2 * U) - √(2 * E)) := by
  have ht : max (√U - √E) 0 ≤ √U :=
    max_le (sub_le_self _ (sqrt_nonneg E)) (sqrt_nonneg U)
  have hm := (pow_le_pow_left₀ (le_max_right _ _) ht 2).trans
    ((sq_sqrt hu.1).le.trans hu.2)
  rw [gap, min_eq_right hm, windowPenalty, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_sub,
    show max (√2 * (√U - √E)) 0 = √2 * max (√U - √E) 0 from
      (by rw [mul_max_of_nonneg _ _ (sqrt_nonneg _), mul_zero]),
    mul_pow, sq_sqrt zero_le_two]

theorem gap_margin (hu : U ∈ Icc (0 : ℝ) B)
    (hx : |(√(2 * U) - √(2 * E)) - x| ≤ a) :
    windowPenalty x ≤ 2 * (2 + 2 * a ^ 2) * (1 + gap B U E) ∧
      1 + gap B U E ≤ (2 + 2 * a ^ 2) * windowPenalty x := by
  obtain ⟨h₁, h₂⟩ := windowPenalty_bounds hx
  rw [← gap_eq_window hu (E := E)] at h₁ h₂
  have hn : 0 ≤ gap B U E := le_min (hu.1.trans hu.2) (sq_nonneg _)
  constructor
  · linarith only [h₂, sq_nonneg a]
  linarith only [h₁, hn]

theorem window_margin (hb : 1 < B) (ha : 0 < a) (hp : 0 < p) (hl : 0 ≤ L)
    (hs : s ∈ Icc (a * windowRate B) (b * windowRate B)) (hr : b ≤ p * √(log B))
    (hj : √J ≤ L * √B) (hk : 0 < k) (hc : k * windowScale B ≤ c) :
    |(√(2 * log (1 + p / s)) - √J / (1 + c)) - (√(log B) - √J / c)| ≤
      p / a + 2 * L / k ^ 2 := by
  have hu := window_prior hb ha hp hs hr
  have he := window_shift hb hk hl hj hc
  rw [abs_of_nonneg (by linarith only [hu.1, he.1])]
  linarith only [hu.2, he.2]

end Rati.SLT.Switch
