/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TubeShift

/-! # A moving interval for unequal binary jumps

Both jumps have magnitude comparable to the square root of the clock
increment. Near an edge, the inward jump produces a positive quadratic
term. Its probability and magnitude have lower bounds, so it pays for
the motion of the target even when the present potential is tiny.
-/

noncomputable section
namespace Rati.Learning.Tube
open Real Filter Set
open scoped Topology

variable {x y z u v K B a b h d r : ℝ}
variable {η A R p q t s : ℝ} {f : ℝ → ℝ}

/-- The two jumps y and z have respective probabilities p and q.
Their conditional expectation is zero. The clock advances by d². -/
structure Motion (η A p q y z d : ℝ) : Prop where
  pos : 0 < η
  low : η ≤ p
  high : η ≤ q
  unit : p + q = 1
  center : p * y + q * z = 0
  left : |y| ∈ Icc (η * |d|) (A * |d|)
  right : |z| ∈ Icc (η * |d|) (A * |d|)

namespace Motion
variable (m : Motion η A p q y z d)
include m

theorem le_one : η ≤ 1 := by linarith only [m.unit, m.pos, m.low, m.high]

theorem scaled (b : ℝ) : Motion η A p q (b * y) (b * z) (b * d) := by
  refine ⟨m.pos, m.low, m.high, m.unit, ?_, ?_, ?_⟩
  · linear_combination b * m.center
  · rw [abs_mul, abs_mul, mul_left_comm η, mul_left_comm A]
    exact ⟨mul_le_mul_of_nonneg_left m.left.1 (abs_nonneg _),
      mul_le_mul_of_nonneg_left m.left.2 (abs_nonneg _)⟩
  rw [abs_mul, abs_mul, mul_left_comm η, mul_left_comm A]
  exact ⟨mul_le_mul_of_nonneg_left m.right.1 (abs_nonneg _),
    mul_le_mul_of_nonneg_left m.right.2 (abs_nonneg _)⟩

private theorem inward (x : ℝ) : 0 ≤ -(2 * x * y) ∨ 0 ≤ -(2 * x * z) := by
  by_contra! he
  have hh := add_neg (mul_neg_of_pos_of_neg (m.pos.trans_le m.low) he.1)
    (mul_neg_of_pos_of_neg (m.pos.trans_le m.high) he.2)
  linarith only [hh, congrArg (-(2 * x) * ·) m.center]

omit m in
private theorem edge (hη : 0 < η) (hη' : η ≤ 1) (hp : η ≤ p)
    (hx : 1 / 2 ≤ |x|) (hy : η * |d| ≤ |y|) (he : 0 ≤ -(2 * x * y))
    (hd : B * |d| ≤ 1 / 4) :
    η ^ 3 / 4 * d ^ 2 ≤ p * (max 0 (-(2 * x * y) - B * η ^ 2 * d ^ 2)) ^ 2 := by
  have h₁ : η * |d| ≤ -(2 * x * y) := by
    rw [← abs_of_nonneg he, abs_neg, abs_mul, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    exact hy.trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith only [hx]))
  have h₂ : B * η ^ 2 * |d| ≤ η / 4 := by
    have hh := mul_le_mul_of_nonneg_right hd (sq_nonneg η)
    nlinarith only [hh, mul_le_of_le_one_right hη.le hη']
  have hh : η * |d| / 2 ≤ max 0 (-(2 * x * y) - B * η ^ 2 * d ^ 2) := by
    refine le_trans ?_ (le_max_right _ _)
    have ht := mul_le_mul_of_nonneg_right h₂ (abs_nonneg d)
    rw [mul_assoc, ← sq, sq_abs] at ht
    linarith only [ht, h₁, mul_nonneg hη.le (abs_nonneg d)]
  refine le_trans ?_ (mul_le_mul hp (pow_le_pow_left₀ (by positivity) hh 2)
    (sq_nonneg _) (hη.le.trans hp))
  rw [div_pow, mul_pow, sq_abs]
  exact le_of_eq (by ring)

private theorem surplus (hb : 1 ≤ B) (hd : B * |d| ≤ 1 / 4) (hh : h = 1 - x ^ 2) :
    (2 * h * B * η ^ 2 - 8 * h ^ 2 * B ^ 2) * d ^ 2 ≤
      p * (max 0 (-(2 * x * y) - B * η ^ 2 * d ^ 2)) ^ 2 +
      q * (max 0 (-(2 * x * z) - B * η ^ 2 * d ^ 2)) ^ 2 := by
  have hη := m.pos
  have hp := hη.trans_le m.low
  have hq := hη.trans_le m.high
  have hu := mul_le_of_le_one_right hη.le m.le_one
  rcases le_total (1 / 2) |x| with hx | hx
  · have hv : 2 * h * B * η ^ 2 - 8 * h ^ 2 * B ^ 2 ≤ η ^ 3 / 4 := by
      have ht := mul_le_of_le_one_right (pow_nonneg hη.le 3) m.le_one
      nlinarith only [sq_nonneg (4 * h * B - η ^ 2 / 2), ht, pow_pos hη 3]
    refine (mul_le_mul_of_nonneg_right hv (sq_nonneg d)).trans ?_
    rcases m.inward x with he | he
    · exact (edge hη m.le_one m.low hx m.left.1 he hd).trans (le_add_of_nonneg_right
        (mul_nonneg hq.le (sq_nonneg _)))
    exact (edge hη m.le_one m.high hx m.right.1 he hd).trans (le_add_of_nonneg_left
      (mul_nonneg hp.le (sq_nonneg _)))
  have hl := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hl
  have ht : 1 / 2 ≤ h := by linarith only [hl, hh]
  have h₀ := mul_le_mul ht hb zero_le_one (by linarith only [ht])
  have he : 2 * h * B * η ^ 2 - 8 * h ^ 2 * B ^ 2 ≤ 0 := by
    have hd' : η ^ 2 ≤ 4 * h * B := by nlinarith only [hu, h₀, m.le_one]
    nlinarith only [mul_le_mul_of_nonneg_left hd'
      (show 0 ≤ h * B by linarith only [h₀])]
  exact (mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg d)).trans (by positivity)

private theorem lower (hK : 0 ≤ K) (hv : |v| ≤ K * d ^ 2)
    (hb : 1 ≤ B) (hd : B * |d| ≤ 1 / 4) (ha : 2 * K + (A + 1) ^ 2 ≤ B * η ^ 2)
    (x : ℝ) :
    bump x * (1 - 8 * B ^ 2 * d ^ 2) ≤
      p * bump (x + y - v) + q * bump (x + z - v) := by
  have hp := m.pos.trans_le m.low
  have hq := m.pos.trans_le m.high
  rcases le_total 1 |x| with hx | hx
  · have he := (bump_nonneg x).eq_of_not_lt (mt bump_pos.mp hx.not_gt)
    rw [← he, zero_mul]
    exact add_nonneg (mul_nonneg hp.le (bump_nonneg _)) (mul_nonneg hq.le (bump_nonneg _))
  have hk : K * |d| ≤ 1 := by
    have h₀ := mul_le_of_le_one_right (zero_le_one.trans hb)
      ((sq_le_one_iff_abs_le_one η).mpr (by rw [abs_of_pos m.pos]; exact m.le_one))
    have hh : K ≤ B := by linarith only [ha, h₀, hK, sq_nonneg (A + 1)]
    exact (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans (by linarith only [hd])
  have hh := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one x).mpr hx)
  have h₁ := bump_tangent hh (bump_shift hx hv hk m.left.2 ha)
  have h₂ := bump_tangent hh (bump_shift hx hv hk m.right.2 ha)
  have h₃ := m.surplus (x := x) hb hd rfl
  rw [bump, max_eq_right hh, bump, bump]
  linear_combination mul_le_mul_of_nonneg_left h₁ hp.le +
    mul_le_mul_of_nonneg_left h₂ hq.le + h₃ -
    ((1 - x ^ 2) ^ 2 - 2 * (1 - x ^ 2) * (B * η ^ 2 * d ^ 2)) * m.unit +
    (4 * (1 - x ^ 2) * x) * m.center

theorem step (hK : 0 ≤ K) (hv : |v| ≤ K * d ^ 2)
    (hr : 0 ≤ R) (hd : (2 * R + 4) * |d| ≤ 1 / 4)
    (ha : 2 * K + (A + 1) ^ 2 ≤ (2 * R + 4) * η ^ 2) (x : ℝ) :
    bump x ≤ exp (penalty R * d ^ 2) *
      (p * bump (x + y - v) + q * bump (x + z - v)) :=
  compensate hr hd (bump_nonneg _)
    (add_nonneg (mul_nonneg (m.pos.le.trans m.low) (bump_nonneg _))
      (mul_nonneg (m.pos.le.trans m.high) (bump_nonneg _)))
    (m.lower hK hv (by linarith only [hr]) hd ha x)

theorem advance (hf : Curve K f) (ha : 1 ≤ a) (hr : 0 < r) (hR : 0 ≤ R)
    (hs : 2 * K + (A + 1) ^ 2 ≤ (2 * R + 4) * η ^ 2)
    (hb : 4 * (2 * R + 4) * a ≤ r) (hd : |d| ≤ 1) (s t : ℝ) :
    value f R a r s t ≤ p * value f R a r (s + y) (t + d ^ 2) +
      q * value f R a r (s + z) (t + d ^ 2) := by
  have he : (2 * R + 4) * |a * (d / r)| ≤ 1 / 4 := by
    rw [abs_mul, abs_div, abs_of_pos hr, abs_of_pos (zero_lt_one.trans_le ha),
      ← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, div_le_iff₀ hr]
    exact (mul_le_of_le_one_right (by positivity) hd).trans (by linarith only [hb])
  have hm := m.scaled (a / r)
  simp only [div_mul_eq_mul_div, mul_div_assoc] at hm
  have hh := hm.step hf.nonneg (hf.shift ha r d t) hR he hs (a * (s / r - f (t / r ^ 2)))
  have h₁ (b : ℝ) : a * (s / r - f (t / r ^ 2)) + a * (b / r) -
      a * (f ((t + d ^ 2) / r ^ 2) - f (t / r ^ 2)) =
      a * ((s + b) / r - f ((t + d ^ 2) / r ^ 2)) := by ring
  have h₂ : penalty R * a ^ 2 * ((t + d ^ 2) / r ^ 2) =
      penalty R * a ^ 2 * (t / r ^ 2) + penalty R * (a * (d / r)) ^ 2 := by ring
  rw [h₁, h₁] at hh
  unfold value
  rw [h₂, exp_add]
  linear_combination mul_le_mul_of_nonneg_left hh (exp_pos
    (penalty R * a ^ 2 * (t / r ^ 2))).le

end Motion
end Rati.Learning.Tube
