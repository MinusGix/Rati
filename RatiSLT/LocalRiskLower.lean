/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ReflectedRisk

/-! # A finite lower bound for every data-dependent decision

The atom pays for the likelihood ceiling on the full local
interval. When the displacement is zero, the comparison
requires no atom.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {Z X : A → ℝ} {G m M w b u t a d e K L T U : ℝ} {f : A → Bool}
    {p q : ProbDist A ℝ} {g : A → ℝ} {s v : unitInterval}

def lowerError (K G m M b d : ℝ) :=
  2 / M ^ 2 * (K + 3) + 4 * M * d +
    M * (2 * (windowError K G m M / d) + 2 * b * windowError K G m M)

theorem ScoreWindow.rule_lower (h : ScoreWindow P Z K G m M)
    (he : m = G * w + b) (hb : b ∈ Icc 0 M) (hd : 0 < d) (f : A → Bool)
    (hu : 2 * M * b * exp (localCeiling m M d) ≤ exp U - 1) :
    (1 + b ^ 2) / 2 - lowerError K G m M b d ≤ loss P f (G ^ 2) U w := by
  have hh := slab_window_lower (h.score.normalized h.budget h.info) h.continuous
    h.scale h.radius (show |b| ≤ M by rw [abs_of_nonneg hb.1]; exact hb.2) hd.le
    h.center h.end_le (fun _ ht => h.pair_lower he hb hd f ht)
  change _ ≤ (exp U - 1) * miss (P 0) f + G ^ 2 * slab P f w
  unfold lowerError
  linarith only [hh, mul_le_mul_of_nonneg_right hu (miss_nonneg (P 0) f)]

theorem ceiling_affordable (hm : 0 ≤ M) (hb : b ∈ Icc 0 M) (hu : 0 ≤ U)
    (he : b = 0 ∨ m ^ 2 / 2 = U) (ht : 2 ≤ exp (m ^ 2 / 2))
    (hd : 4 * M ^ 2 ≤ exp ((m - M) * d - 1)) :
    2 * M * b * exp (localCeiling m M d) ≤ exp U - 1 := by
  rcases he with rfl|rfl
  · rw [mul_zero, zero_mul]
    exact sub_nonneg.mpr (one_le_exp_iff.mpr hu)
  have hj : 4 * M * b ≤ exp ((m - M) * d - 1) :=
    le_trans (by nlinarith only [mul_le_mul_of_nonneg_left hb.2 hm]) hd
  have hh := mul_le_mul_of_nonneg_right hj (exp_pos (localCeiling m M d)).le
  rw [← exp_add, show (m - M) * d - 1 + localCeiling m M d = m ^ 2 / 2 by
    unfold localCeiling; ring] at hh
  linarith only [hh, ht]

end Rati.SLT.Switch
