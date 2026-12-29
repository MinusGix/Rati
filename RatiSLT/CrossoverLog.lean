/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CrossoverScale

/-! # Log prior penalty near the critical price

For a fixed positive atom and slab weight of order
one over sqrt(B log B), the square root of twice the
penalty is within a bounded distance of sqrt(log B).
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Filter Asymptotics
open scoped Topology

variable {x y a b c B U D E M k K L A w p r s J T : ℝ}

theorem window_odds (hb : 1 < B) (ha : 0 < a) (hp : 0 < p)
    (hs : s ∈ Icc (a * windowRate B) (b * windowRate B)) (hr : b ≤ p * √(log B)) :
    p / s ∈ Icc (√B) (p / a * √B * √(log B)) := by
  have hb' := zero_lt_one.trans hb
  have hl := log_pos hb
  have hs' := (mul_pos ha (windowRate_pos hb)).trans_le hs.1
  rw [windowRate_eq] at hs
  constructor
  · rw [le_div_iff₀ hs']
    refine (mul_le_mul_of_nonneg_left hs.2 (sqrt_nonneg B)).trans ?_
    field_simp
    exact hr.trans_eq (mul_comm _ _)
  refine (div_le_div_of_nonneg_left hp.le (by positivity) hs.1).trans_eq ?_
  field_simp

theorem window_log (hb : 1 < B) (hk : 0 ≤ K)
    (hx : x ∈ Icc (√B) (K * √B * √(log B))) :
    2 * log (1 + x) ∈ Icc (log B) (log B + 2 * K * √(log B)) := by
  have ht := zero_lt_one.trans hb
  have hl := log_pos hb
  have hp := (sqrt_pos.mpr ht).trans_le hx.1
  have hu : 1 ≤ √B := by simpa using sqrt_le_sqrt hb.le
  constructor
  · have he := log_le_log (sqrt_pos.mpr ht) (hx.1.trans
      (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)))
    rw [log_sqrt ht.le] at he
    linarith only [he]
  have he : 1 + x ≤ √B * (1 + K * √(log B)) := by linarith only [hu, hx.2]
  have hh := log_le_log (by positivity) he
  rw [log_mul (by positivity) (by positivity), log_sqrt ht.le] at hh
  linarith only [hh, log_le_sub_one_of_pos (by positivity : 0 < 1 + K * √(log B))]

theorem window_log_root (hb : 1 < B) (hk : 0 ≤ K)
    (hx : 2 * U ∈ Icc (log B) (log B + 2 * K * √(log B))) :
    √(2 * U) - √(log B) ∈ Icc (0 : ℝ) K := by
  have hl := log_pos hb
  refine ⟨sub_nonneg.mpr (sqrt_le_sqrt hx.1),
    sub_le_iff_le_add.mpr (sqrt_le_iff.mpr ⟨by positivity, ?_⟩)⟩
  linarith only [hx.2, sq_nonneg K, sq_sqrt hl.le]

theorem window_prior (hb : 1 < B) (ha : 0 < a) (hp : 0 < p)
    (hs : s ∈ Icc (a * windowRate B) (b * windowRate B)) (hr : b ≤ p * √(log B)) :
    √(2 * log (1 + p / s)) - √(log B) ∈ Icc (0 : ℝ) (p / a) :=
  window_log_root hb (by positivity) (window_log hb (by positivity) (window_odds hb ha hp hs hr))

end Rati.SLT.Switch
