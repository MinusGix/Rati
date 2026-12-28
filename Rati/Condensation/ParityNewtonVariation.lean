/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityNewtonBox

/-!
# First-order variation of flag probabilities

Track the size of a change, its linear part, and the quadratic error.
The product rule has one cross term. These estimates are used before
applying the entropy tangents.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Refinement
open Real Set Rati.Condensation.Bracket

/-- At scale `ε`, `d` describes the change from `x` to `y`.
The two first-order bounds have constant `m`, the remainder has constant `k`. -/
structure Variation (ε x d y m k : ℝ) : Prop where
  change : |y - x| ≤ m * ε
  linear : |d| ≤ m * ε
  error : |x + d - y| ≤ k * ε ^ 2

namespace Variation

variable {ε x y z w d e m n k l : ℝ}

theorem basic (h : |y - x| ≤ ε) : Variation ε x (y-x) y 1 0 := by
  constructor <;> simp [h]

theorem flip (h : Variation ε x d y m k) : Variation ε (1-x) (-d) (1-y) m k := by
  constructor
  · rw [show 1-y-(1-x) = -(y-x) by ring, abs_neg]
    exact h.change
  · rw [abs_neg]
    exact h.linear
  rw [show 1-x + -d - (1-y) = -(x+d-y) by ring, abs_neg]
  exact h.error

theorem sub (h : Variation ε x d y m k) (i : Variation ε z e w n l) :
    Variation ε (x-z) (d-e) (y-w) (m+n) (k+l) := by
  constructor
  · rw [sub_sub_sub_comm, add_mul]
    exact (abs_sub _ _).trans (add_le_add h.change i.change)
  · rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add h.linear i.linear)
  rw [show x-z + (d-e) - (y-w) = (x+d-y)-(z+e-w) by ring, add_mul]
  exact (abs_sub _ _).trans (add_le_add h.error i.error)

theorem half (h : Variation ε x d y m k) :
    Variation ε (x/2) (d/2) (y/2) (m/2) (k/2) := by
  constructor
  · rw [← sub_div, abs_div, abs_of_pos (two_pos (α := ℝ)), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h.change two_pos.le
  · rw [abs_div, abs_of_pos (two_pos (α := ℝ)), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h.linear two_pos.le
  rw [← add_div, ← sub_div, abs_div, abs_of_pos (two_pos (α := ℝ)), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h.error two_pos.le

private theorem unit_mul {x y t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ t) :
    |x * y| ≤ t := by
  rw [abs_mul, abs_of_nonneg hx.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans hy

theorem mul (h : Variation ε x d y m k) (i : Variation ε z e w n l)
    (hx : x ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) :
    Variation ε (x*z) (z*d+x*e) (y*w) (m+n) (k+l+m*n) := by
  constructor
  · rw [show y*w - x*z = w*(y-x) + x*(w-z) by ring,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (unit_mul hw h.change) (unit_mul hx i.change))
  · rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (unit_mul hz h.linear) (unit_mul hx i.linear))
  rw [show x*z+(z*d+x*e)-y*w = w*(x+d-y) + x*(z+e-w) - d*(w-z) by ring, add_mul, add_mul]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (unit_mul hw h.error) (unit_mul hx i.error))) ?_)
  rw [abs_mul, show m*n*ε ^ 2 = (m*ε)*(n*ε) by ring]
  exact mul_le_mul h.linear i.change (abs_nonneg _) ((abs_nonneg _).trans h.linear)

theorem square (h : Variation ε x d y m k) : (y-x)^2 ≤ m^2 * ε ^ 2 := by
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h.change 2

/-- The binary entropy estimate depends only on how far the
probability can move and the residual in its linear approximation. -/
theorem binary {x : ℚ} {b : ℕ} (h : Variation ε x d y m k)
    (hx : (x : ℝ) ∈ Icc (1 / 100 : ℝ) (99 / 100)) (hy : y ∈ Icc (0 : ℝ) 1)
    (hs : |(binarySlope b x : ℝ)| ≤ 5) (hb : unitError b ≤ ε ^ 2) :
    |(binaryBits b x : ℝ) + binarySlope b x * d - binEntropy y| ≤
      (200*m^2 + 1 + 5*k)*ε ^ 2 := by
  have u := binary_tangent b hx hy
  have v := mul_le_mul hs h.error (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at v
  rw [abs_le] at u v ⊢
  constructor <;> linarith only [u.1,u.2,v.1,v.2,h.square,hb]

/-- A linear prefactor, as in the conditional cost of the second mark. -/
theorem weighted {s t w a : ℝ} (h : Variation ε x d y m k)
    (hw : |w| ≤ ε) (hy : 1 - w - z ∈ Icc (0 : ℝ) 1)
    (hs : |s| ≤ 5) (fit : |a + s * d - t| ≤ l * ε ^ 2) :
    |(1-z)*a + ((1-z)*s * d - w*a) - (1 - w - z)*t| ≤ (l + 5*m)*ε ^ 2 := by
  have i := unit_mul hy fit
  have j := mul_le_mul hs h.linear (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at j
  have f := mul_le_mul hw j (abs_nonneg _) ((abs_nonneg _).trans hw)
  rw [← abs_mul] at f
  rw [abs_le] at i f ⊢
  constructor <;> linarith only [i.1,i.2,f.1,f.2]

end Variation

end Rati.Condensation.NoisyParity.Masks.Priority.Refinement
