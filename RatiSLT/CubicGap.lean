/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.GapStability

/-! # Replacing KL by half the squared Fisher distance

The logarithmic prior penalty can be as large as a fixed
multiple of square-root exposure. A cubic error is then
small enough throughout the region where it can affect
the order of regret.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Filter Asymptotics
open scoped Topology

variable {x y a b c B U D E M k K L A w : ℝ}

theorem near_crossover (hb : 0 < B) (hw : w ∈ Icc (0 : ℝ) 1)
    (h : B * w ^ 2 ≤ a * √B) :
    B * w ^ 4 ≤ (1 + a ^ 2) * min (B * w ^ 2) 1 := by
  rcases le_total (B * w ^ 2) 1 with h'|h'
  · rw [min_eq_left h']
    have ht : w ^ 4 ≤ w ^ 2 := by
      rw [show 4 = 2 + 2 by decide, pow_add]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hw.1 hw.2)
    exact (mul_le_mul_of_nonneg_left ht hb.le).trans (le_mul_of_one_le_left
      (by positivity) (le_add_of_nonneg_right (sq_nonneg a)))
  rw [min_eq_right h', mul_one]
  have hh := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow a, sq_sqrt hb.le] at hh
  apply (mul_le_mul_iff_right₀ hb).mp
  linarith only [hh, hb]

theorem cubic_gap_error (hb : 0 < B) (hw : w ∈ Ioc (0 : ℝ) 1)
    (hk : 0 < k) (h₁ : k ≤ 1) (hd : k * B * w ^ 2 ≤ D) (he : B * w ^ 2 ≤ E)
    (hc : |D - E| ≤ A * B * w ^ 3) (hu : U ≤ K * √B) (ht : min D E < U) :
    (√D - √E) ^ 2 ≤ A ^ 2 * (1 + (K / k) ^ 2) * min (B * w ^ 2) 1 := by
  have h : k * B * w ^ 2 ≤ min D E := le_min hd
    ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hb.le h₁) (sq_nonneg _)).trans he)
  have hh : B * w ^ 2 ≤ K / k * √B := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk]
    linarith only [h.trans (ht.le.trans hu)]
  refine (cubic_root_error hb hw.1 (le_trans (by positivity) hd) he hc).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (near_crossover hb ⟨hw.1.le, hw.2⟩ hh) (sq_nonneg A)

theorem cubic_gap_bounds (hb : 0 < B) (hw : w ∈ Ioc (0 : ℝ) 1)
    (hk : 0 < k) (h₁ : k ≤ 1) (hd : k * B * w ^ 2 ≤ D) (he : B * w ^ 2 ≤ E)
    (hc : |D - E| ≤ A * B * w ^ 3) (hu : U ≤ K * √B) :
    let f := fun x => min (B * w ^ 2) 1 + gap B U x
    let r := 2 + 2 * (A ^ 2 * (1 + (K / k) ^ 2))
    f D ≤ r * f E ∧ f E ≤ r * f D := by
  have hm : 0 ≤ min (B * w ^ 2) 1 := by positivity
  have ha : 0 ≤ A ^ 2 * (1 + (K / k) ^ 2) := by positivity
  have hh := cubic_gap_error hb hw hk h₁ hd he hc hu
  refine ⟨gap_stable hm hb.le ha hh, gap_stable hm hb.le ha ?_⟩
  rw [min_comm, ← neg_sub, neg_sq]
  exact hh

end Rati.SLT.Switch
