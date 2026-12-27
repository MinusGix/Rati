/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPublicGuesses

/-!
# Sharp multiplicative guarantee for two actions

The effective prior at which the two readouts differ lies
between the two agreement crossover probabilities. This puts
a universal limit on how much the single-state caps can cost.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public
open Real Set TwoReader Masks Rati.Learning

open Channel TwoState

variable (n : Noise) {Y Z : Type} [Fintype Y] [Fintype Z] [Nonempty Y] [Nonempty Z]
  {K : Channel (Bool × Bool) Y ℝ} {L : Channel (Bool × Bool) Z ℝ}
  (k : Available n K) (l : Available n L)

/-- The maximum factor by which unrestricted action sets can
outperform the best two-action test. -/
def ratio := max 1 (2 - 3 * n.p)

theorem ratio_pos : 0 < ratio n := zero_lt_one.trans_le (le_max_left _ _)

theorem ratio_one : ratio n = 1 ↔ 1 / 3 ≤ n.p := by
  rw [ratio,max_eq_left_iff]
  constructor <;> intro h <;> linarith only [h]

theorem price_cap :
    2 * (1 - n.p) * (1 - agreementFlip n.p) = 2 - 3 * n.p := by
  linarith only [half_flip n]

include k l

theorem binary_zero : 0 ∈ values n Bool K L := by
  simpa using guess_mem n k l (t := 0) (a := 0) (by norm_num) le_rfl
    (by linarith only [n.small]) (by norm_num) (by norm_num)

theorem scaled {t c : ℝ} (v : t ∈ Icc 0 1) (a : 1 ≤ c)
    (b : 2 * (1 - n.p) * t ≤ c) (d : 2 * (1 - n.p) * (1 - t) ≤ c) :
    (1 - n.p) * gap (diagonal K) (diagonal L) t / c ∈ values n Bool K L := by
  have p : 0 < c := zero_lt_one.trans_le a
  have h : 0 ≤ 1 - n.p := by linarith only [n.small]
  rw [mul_div_right_comm]
  apply guess_mem n k l v (div_nonneg h p.le) (div_le_self h a)
  · rw [div_mul_eq_mul_div,div_le_iff₀ p]
    linarith only [b]
  rw [div_mul_eq_mul_div,div_le_iff₀ p]
  linarith only [d]

theorem guarantee : (1 - n.p) * K.deficiency L / ratio n ∈ values n Bool K L := by
  rcases (deficiency_nonneg (K := K) (L := L)).eq_or_lt with e|e
  · rw [← e,mul_zero,zero_div]
    exact binary_zero n k l
  obtain ⟨t,⟨x,y⟩,g⟩ := best_guess n k l e
  have r := (flip_range n).1
  have h : 0 ≤ 2 * (1 - n.p) := by linarith only [n.small]
  have c : 2 * (1 - n.p) * (1 - agreementFlip n.p) ≤ ratio n :=
    (price_cap n).trans_le (le_max_right _ _)
  rw [← g]
  exact scaled n k l ⟨r.trans x.le,by linarith only [y,r]⟩ (le_max_left _ _)
    ((mul_le_mul_of_nonneg_left y.le h).trans c)
    ((mul_le_mul_of_nonneg_left (sub_le_sub_left x.le 1) h).trans c)

/-- At or above one third, the largest change of value under the
actual source prior is always attained with two actions. -/
theorem high (h : 1 / 3 ≤ n.p) :
    (1 - n.p) * K.deficiency L ∈ values n Bool K L ∧
    IsGreatest (K.gains L (prior n).prob) ((1 - n.p) * K.deficiency L) := by
  have a := guarantee n k l
  rw [(ratio_one n).mpr h,div_one] at a
  exact ⟨a,subset n Bool a,upper n k l⟩

end Rati.Condensation.NoisyParity.Words.Public
