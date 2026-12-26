/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagTilt

/-!
# Stability of the frequent label under disagreement

Replacing a subprobability table changes the product of its marginals
in total variation by at most twice the change in the table. Apply this
to the likelihood ratio of the ideal silent rectangle.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

variable {I J : Type} [Fintype I] [Fintype J]

private theorem split_sum (u : I → ℝ) (v : J → ℝ) :
    (∑ w : I × J, u w.1 * v w.2) = (∑ i, u i) * ∑ j, v j := by
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  simp only [← Finset.mul_sum]

private theorem product_distance (p q : I × J → ℝ) (hp : ∀ w, 0 ≤ p w) (hq : ∀ w, 0 ≤ q w)
    (sp : ∑ w, p w ≤ 1) (sq : ∑ w, q w ≤ 1) :
    (∑ w : I × J, |row p w.1 * col p w.2 - row q w.1 * col q w.2|) ≤
      2 * ∑ w, |p w - q w| := by
  let d := fun w => |p w - q w|
  have nn : ∀ w, 0 ≤ d w := fun _ => abs_nonneg _
  have z : 0 ≤ ∑ w, d w := Finset.sum_nonneg (fun w _ => nn w)
  have step (w : I × J) : |row p w.1 * col p w.2 - row q w.1 * col q w.2| ≤
      row d w.1 * col p w.2 + row q w.1 * col d w.2 := by
    have a : |row p w.1 - row q w.1| ≤ row d w.1 := by
      rw [row,row,← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    have b : |col p w.2 - col q w.2| ≤ col d w.2 := by
      rw [col,col,← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    have c : 0 ≤ col p w.2 := Finset.sum_nonneg (fun _ _ => hp _)
    have r : 0 ≤ row q w.1 := Finset.sum_nonneg (fun _ _ => hq _)
    rw [show row p w.1 * col p w.2 - row q w.1 * col q w.2 =
      (row p w.1 - row q w.1)*col p w.2 + row q w.1*(col p w.2 - col q w.2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg c,abs_of_nonneg r]
    exact add_le_add (mul_le_mul_of_nonneg_right a c) (mul_le_mul_of_nonneg_left b r)
  have g := Finset.sum_le_sum (s := Finset.univ) (fun w _ => step w)
  rw [Finset.sum_add_distrib,split_sum,split_sum,total_row,total_col,total_row,total_col] at g
  refine g.trans ?_
  rw [two_mul]
  exact add_le_add (mul_le_of_le_one_right z sp) (mul_le_of_le_one_left z sq)

private theorem test_bound {A : Type} [Fintype A] (p q f : A → ℝ)
    {k : ℝ} (cap : ∀ i, |f i| ≤ k) :
    (∑ i, p i * f i) ≤ (∑ i, q i * f i) + k * ∑ i, |p i - q i| := by
  rw [← sub_le_iff_le_add',← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← sub_mul]
  apply (le_abs_self _).trans
  rw [abs_mul,mul_comm k]
  exact mul_le_mul_of_nonneg_left (cap i) (abs_nonneg _)

namespace RareEvent
variable {n : Noise} (E : RareEvent n I J)
    (h : VeryHigh n) (hx : Close n E.size) (hy : Close n E.swap.size)
include h hx hy

theorem product_tilt :
    (∑ w : I × J, row E.retained w.1 * col E.retained w.2 * E.tilt w) ≤
      (1-E.mass)^2 + E.error / 15 := by
  have le := product_distance E.retained E.ideal.retained E.retained_nonneg E.ideal.retained_nonneg
    (by rw [retained_total]; exact sub_le_self _ E.mass_nonneg)
    (by rw [retained_total]; exact sub_le_self _ E.ideal.mass_nonneg)
  rw [E.change_mass] at le
  have z := test_bound (fun w : I × J => row E.retained w.1 * col E.retained w.2)
    (fun w : I × J => row E.ideal.retained w.1 * col E.ideal.retained w.2)
    (fun w => E.tilt w - 1) (E.tilt_close h hx hy)
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,E.tilt_exact h hx hy,← Finset.mul_sum,
    split_sum,total_row,total_col,retained_total] at z
  linarith only [le,z]

/-- The frequent label contributes at least the information in the ideal
rectangle plus a charge linear in the probability of disagreement. -/
theorem tilt_lower (small : E.mass ≤ 2 * information n) :
    (∑ w, E.ideal.retained w * log (E.tilt w)) + E.error / 32 ≤ contribution E.retained := by
  have low : 1/2 ≤ 1 - E.mass := by linarith only [small,h.tiny]
  have pos : 0 < 1 - E.mass := by linarith only [low]
  have z := Finset.sum_le_sum (s := Finset.univ) (fun w _ => E.tilt_cell h hx hy pos w)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    ← Finset.sum_div,← Finset.mul_sum,retained_total] at z
  have b := test_bound E.ideal.retained E.retained (fun w => log (E.tilt w)) (E.tilt_log h hx hy)
  simp only [abs_sub_comm (E.ideal.retained _) (E.retained _),E.change_mass] at b
  have a := E.error_le_holes (by linarith only [small,h.tiny])
  unfold holes ProbDist.expect at a
  apply le_of_mul_le_mul_left _ pos
  unfold contribution
  linarith only [z,a,E.product_tilt h hx hy,mul_le_mul_of_nonneg_left b pos.le,
    E.error_nonneg,mul_nonneg E.mass_nonneg E.error_nonneg]

end RareEvent
end Rati.Condensation.NoisyParity.Masks.Weak
