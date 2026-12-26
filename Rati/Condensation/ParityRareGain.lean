/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagMoments

/-!
# Information gain and the cost of deviating from the union rule

When the bits are weakly correlated, the gain is bounded by the total
probability of the flags times the information, up to a quadratic
correction. Disagreement with their union incurs a linear penalty.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set
open Cells

theorem info_small {n : Noise} (weak : corr n ≤ 1 / 32) : information n ≤ 1 / 1024 := by
  exact (info_upper n).trans ((pow_le_pow_left₀ (corr_pos n).le weak 2).trans (by norm_num))

namespace RareEvent
variable {n : Noise} {I J : Type} [Fintype I] [Fintype J] (E : RareEvent n I J)

/-- The larger of the two flag probabilities. -/
def width := max E.size E.swap.size

theorem width_swap : E.swap.width = E.width := max_comm _ _

theorem width_nonneg : 0 ≤ E.width := E.size_nonneg.trans (le_max_left _ _)

theorem size_le_width : E.size ≤ E.width := le_max_left _ _

theorem width_le : E.width ≤ 2 * E.mass :=
  max_le E.size_le (E.swap.size_le.trans_eq (by rw [mass_swap]))

variable (weak : corr n ≤ 1 / 32) (small : E.mass ≤ 2 * information n)

include weak small

theorem width_small : E.width ≤ 1 / 256 := by
  linarith only [E.width_le, small, info_small weak]

private theorem width_corr : E.width ≤ corr n / 8 := by
  linarith only [E.width_le, small, info_upper n, mul_le_mul_of_nonneg_left weak (corr_pos n).le]

private theorem drift :
    |E.imbalance - E.bias| ≤ E.error + 2 * corr n * E.width := by
  apply E.imbalance_close.trans
  have h := E.width_corr weak small
  have a := E.size_le_width
  have b : E.swap.size ≤ E.width := le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_right (show 2 * E.size ≤ corr n by
    linarith [corr_pos n]) E.swap.size_nonneg, mul_le_mul_of_nonneg_left b (corr_pos n).le]

private theorem correction :
    E.imbalance * E.swap.imbalance - (1 - E.mass) * (E.bias * E.swap.bias) ≤
      E.error + 7 * corr n * E.width ^ 2 := by
  have a := E.drift weak small
  have b := E.swap.drift weak (E.mass_swap.trans_le small)
  rw [error_swap, width_swap] at b
  have c := E.bias_le.trans E.size_le_width
  have d := E.swap.bias_le.trans (show E.swap.size ≤ E.width from le_max_right _ _)
  have z := E.swap.imbalance_le.trans_eq E.mass_swap
  have w := E.width_nonneg
  have m := E.mass_nonneg
  have e := E.error_nonneg
  have k := (corr_pos n).le
  have aux {u v p q : ℝ} (hu : |u| ≤ p) (hv : |v| ≤ q) : u * v ≤ p * q := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hu hv (abs_nonneg v) ((abs_nonneg u).trans hu)
  have xy : E.mass ≤ 2 * E.width + E.error := by
    linarith only [E.size_le_width,show E.swap.size ≤ E.width from le_max_right _ _,E.mass_le]
  have f : E.mass + E.width + 2 * corr n * E.width ≤ 1 := by
    linarith only [small, info_small weak, E.width_small weak small,
      mul_le_mul_of_nonneg_right weak w]
  have g : E.mass ≤ corr n := by
    linarith only [small, info_upper n,mul_le_mul_of_nonneg_left weak k,k]
  linarith only [aux a z,aux c b,mul_le_mul_of_nonneg_left (aux c d) m,
    mul_le_mul_of_nonneg_right f e,mul_le_mul_of_nonneg_right xy (mul_nonneg k w),
    mul_le_mul_of_nonneg_right g (sq_nonneg E.width)]

/-- The bound concerns just the frequent label. Including the information
from any of the other labels can only decrease the available gain. -/
theorem gain_bound :
    information n - contribution E.retained + E.error / 16 ≤
      information n * (E.size + E.swap.size + 32 * E.width ^ 2) := by
  have m := E.mass_nonneg
  have e := E.error_nonneg
  have k := (corr_pos n).le
  have z : 7 / 8 ≤ 1 - E.mass := by linarith only [small,info_small weak]
  have p : 0 < 1 - E.mass := by linarith
  have a := E.retained_bound p
  have b := mul_le_mul_of_nonneg_left
    (E.removed_upper (by linarith : corr n ≤ 1 / 2)) p.le
  have c := mul_le_mul_of_nonneg_left (E.correction weak small) k
  have d := E.error_le_holes (by linarith only [small,info_small weak])
  have h := mul_le_mul_of_nonneg_left (corr_sq_le n) (sq_nonneg E.width)
  have f := mul_le_mul_of_nonneg_right z (mul_nonneg (info_pos n).le (sq_nonneg E.width))
  apply le_of_mul_le_mul_left _ p
  linarith only [a,b,c,d,h,f,mul_le_mul_of_nonneg_right weak e, e, mul_nonneg m e,
    mul_nonneg m (mul_nonneg k e)]

end RareEvent
end Rati.Condensation.NoisyParity.Masks.Weak
