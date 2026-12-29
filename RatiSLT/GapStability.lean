/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EntropyGap

/-! # Perturbing the location of a decision margin

Approximation errors are measured on the scale of the
square roots. Where both margins are nonpositive they can
be ignored completely.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Filter Asymptotics
open scoped Topology

variable {x y a b c B U D E M k K L A w : ℝ}

theorem positive_sq_bound (h : (x - y) ^ 2 ≤ a) :
    max x 0 ^ 2 ≤ 2 * max y 0 ^ 2 + 2 * a := by
  have hp := pow_le_pow_left₀ (abs_nonneg _) (abs_max_sub_max_le_abs x y 0) 2
  rw [sq_abs, sq_abs] at hp
  linarith only [hp, h, sq_nonneg (max x 0 - 2 * max y 0)]

theorem margin_stable (hc : 0 ≤ c) (hb : 0 ≤ B) (ha : 0 ≤ a)
    (h : (x - y) ^ 2 ≤ a * c) :
    c + min B (max x 0 ^ 2) ≤
      (2 + 2 * a) * (c + min B (max y 0 ^ 2)) := by
  rcases le_total B (max y 0 ^ 2) with h'|h'
  · rw [min_eq_left h']
    exact (add_le_add le_rfl (min_le_left _ _)).trans
      (le_mul_of_one_le_left (add_nonneg hc hb) (by linarith))
  rw [min_eq_right h']
  linarith only [min_le_right B (max x 0 ^ 2), positive_sq_bound h, hc,
    mul_nonneg ha (sq_nonneg (max y 0))]

theorem gap_stable (hc : 0 ≤ c) (hb : 0 ≤ B) (ha : 0 ≤ a)
    (h : min D E < U → (√D - √E) ^ 2 ≤ a * c) :
    c + gap B U D ≤ (2 + 2 * a) * (c + gap B U E) := by
  rcases lt_or_ge (min D E) U with ht|ht
  · exact margin_stable hc hb ha (by
      rw [sub_sub_sub_cancel_left, ← neg_sub, neg_sq]
      exact h ht)
  obtain ⟨hd, he⟩ := le_min_iff.mp ht
  simp only [gap, max_eq_right (sub_nonpos.mpr (sqrt_le_sqrt hd)),
    max_eq_right (sub_nonpos.mpr (sqrt_le_sqrt he)), zero_pow (by decide : 2 ≠ 0),
    min_eq_right hb, add_zero]
  exact le_mul_of_one_le_left hc (by linarith)

theorem root_error (hd : 0 ≤ D) (he : 0 ≤ E) :
    (√D - √E) ^ 2 * E ≤ (D - E) ^ 2 := by
  have h : E ≤ (√D + √E) ^ 2 :=
    (sq_sqrt he).symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg _)
      (le_add_of_nonneg_left (sqrt_nonneg _)) 2)
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  rw [← mul_pow, mul_comm _ (√D + √E), ← sq_sub_sq, sq_sqrt hd, sq_sqrt he]

theorem cubic_root_error (hb : 0 < B) (hw : 0 < w) (hd : 0 ≤ D) (he : B * w ^ 2 ≤ E)
    (hc : |D - E| ≤ A * B * w ^ 3) :
    (√D - √E) ^ 2 ≤ A ^ 2 * B * w ^ 4 := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs] at hs
  have hm : 0 < B * w ^ 2 := by positivity
  apply (mul_le_mul_iff_left₀ hm).mp
  exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans
    ((root_error hd (hm.le.trans he)).trans (hs.trans_eq (by ring)))

end Rati.SLT.Switch
