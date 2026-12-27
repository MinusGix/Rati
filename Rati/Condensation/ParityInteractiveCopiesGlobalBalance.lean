/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesNumbers

/-!
# Two or three states suffice for the hardest opposite opening
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

/-- Distinguish the two agreements, with prior weights 1 and t²
before normalization, where t is the common face probability. -/
def two (q : ℝ) :=
  let t := 1-q
  t^2 * (1-t^2) / (1+t^2)

/-- Include the disagreement with a mark by the second reader.
The three prior weights, in order, form a geometric progression.
v is the probability of a disagreement flag on a first hit. -/
def three (q v : ℝ) :=
  let t := 1-q
  (t^2 * (1-t^2) + t*q*v) / (1+t+t^2)

def gap (q v : ℝ) := max (two q) (three q v)

abbrev Small (q : ℝ) := q ∈ Ioc (0 : ℝ) (1/4)

theorem small {n : Noise} (z : switchNoise.p ≤ n.p) : Small (rate n) := by
  refine ⟨(rate_mem n).1,le_trans ?_
    (switch_bounds.1.2.le.trans (by norm_num [xHi]))⟩
  rw [after z,after le_rfl]
  rcases z.eq_or_lt with r|r
  · rw [Noise.p_injective r]
  exact (balanced_strict switchNoise r).le

variable {q u v : ℝ} (h : Small q)
include h

theorem tail_pos : 0 < 1-q := by linarith only [h.2]

theorem two_lb : 5/8*q ≤ two q := by
  let t := 1-q
  have x : 0 ≤ t - 3/4 := by unfold t; linarith only [h.2]
  have p : 0 < t := tail_pos h
  change 5/8*q ≤ t^2 * (1-t^2) / (1+t^2)
  rw [le_div_iff₀ (by positivity : 0 < 1+t^2),
    show 1-t^2 = q * (1+t) by unfold t; ring]
  have l : 5*(1+t^2) ≤ 8*t^2*(1+t) := by
    nlinarith only [mul_nonneg x (show 0 ≤ 8*t^2 + 9*t + 27/4 by positivity)]
  linarith only [mul_le_mul_of_nonneg_left l h.1.le]

theorem three_bit : three q 1 = q*(1-q) := by
  have p := tail_pos h
  unfold three
  dsimp only
  field_simp
  ring

theorem three_mono (k : u ≤ v) : three q u ≤ three q v := by
  have p := tail_pos h
  have b := h.1
  unfold three
  dsimp only
  gcongr

theorem two_iff :
    two q ≤ three q v ↔ (1-q)^2 * (1-(1-q)^2) ≤ q*v*(1+(1-q)^2) := by
  have p := tail_pos h
  simp only [two,three]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  conv_rhs => rw [← mul_le_mul_iff_right₀ p]
  constructor <;> intro e <;> linarith only [e]

theorem two_heavy : two q ≤ three q (1-q) := by
  rw [two_iff h]
  linarith only [mul_nonneg (sq_nonneg q) (tail_pos h).le]

theorem rare_two : three q q ≤ two q := by
  have p := h.1
  have k : q*(1+(1-q)^2) ≤ (1-q)^2*(1+(1-q)) := by
    have u : 0 < 1-q := tail_pos h
    have r : q ≤ (1-q)^2 := by nlinarith only [h.2,sq_nonneg q]
    exact mul_le_mul r (by nlinarith only [u,p])
      (by positivity) (sq_nonneg _)
  by_contra! a
  have s := tail_pos h
  simp only [three,two] at a
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at a
  linarith only [a,mul_le_mul_of_nonneg_left k (mul_pos s p).le]

theorem gap_mono (k : u ≤ v) : gap q u ≤ gap q v :=
  max_le_max le_rfl (three_mono h k)

theorem gap_bit : gap q 1 = q*(1-q) :=
  (max_eq_right ((two_heavy h).trans (three_mono h (sub_le_self 1 h.1.le)))).trans
    (three_bit h)

theorem gap_heavy : gap q (1-q) = three q (1-q) := max_eq_right (two_heavy h)

theorem gap_rare : gap q q = two q := max_eq_left (rare_two h)

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global
