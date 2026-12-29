/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.GapStability

/-! # Maximum improvement from changing information at fixed exposure

The improvement factor is controlled jointly by the log
penalty U and by squared distance M from the pure state.
Only the upper information bound of the better experiment
is needed.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Filter Asymptotics
open scoped Topology

variable {x y a b c B U D E M k K L A w : ℝ}

theorem gap_le_log (D B : ℝ) (hu : 0 ≤ U) : gap B U D ≤ U := by
  refine (min_le_right _ _).trans ((pow_le_pow_left₀ (le_max_right _ _) ?_ 2).trans_eq
    (sq_sqrt hu))
  exact max_le (sub_le_self _ (sqrt_nonneg _)) (sqrt_nonneg _)

theorem gap_le_gap_add (D : ℝ) (hb : 0 ≤ B) (hu : 0 ≤ U) (he : 0 ≤ E) :
    gap B U D ≤ 2 * gap B U E + 2 * E := by
  rcases le_total B (max (√U - √E) 0 ^ 2) with h|h
  · unfold gap
    rw [min_eq_left h]
    linarith only [min_le_left B (max (√U - √D) 0 ^ 2), hb, he]
  refine (gap_le_log D B hu).trans ?_
  rw [gap, min_eq_right h]
  have hl := pow_le_pow_left₀ (sqrt_nonneg U)
    (show √U ≤ max (√U - √E) 0 + √E by linarith only [le_max_left (√U - √E) 0]) 2
  linarith only [hl, sq_sqrt hu, sq_sqrt he, sq_nonneg (max (√U - √E) 0 - √E)]

theorem gap_improvement (D : ℝ) (hb : 0 ≤ B) (hu : 0 ≤ U) (hm : 0 ≤ M)
    (hl : 0 ≤ L) (he : E ∈ Icc (0 : ℝ) (L * M)) :
    min M 1 + gap B U D ≤
      (2 + 2 * L) * ((1 + min M U) * (min M 1 + gap B U E)) := by
  have hh := gap_le_gap_add D hb hu he.1
  have hg : 0 ≤ gap B U E := le_min hb (sq_nonneg _)
  have hn := le_min hm hu
  rcases le_total M 1 with h|h
  · rw [min_eq_left h]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (add_nonneg hm hg)
      (le_add_of_nonneg_right hn)) (by positivity))
    linarith only [hh, he.2, hm, mul_nonneg hl hg]
  rw [min_eq_right h]
  have hh' : gap B U D ≤ 2 * gap B U E + (1 + 2 * L) * min M U := by
    rcases le_total M U with h'|h'
    · rw [min_eq_left h']
      linarith only [hh, he.2, hm]
    rw [min_eq_right h']
    linarith only [gap_le_log D B hu, hg, mul_nonneg hl hu]
  linarith only [hh', hg, hl, hn, mul_nonneg hl hg, mul_nonneg hn hg,
    mul_nonneg (mul_nonneg hl hn) hg]

end Rati.SLT.Switch
