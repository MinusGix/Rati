/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRareStability

/-!
# What the constant-message budget buys

Even a tie with silence forces very small majority flags. When only
rows are flagged, their size also controls the gap left by revealing
the independent seed.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

open Cells Rati.Learning

/-- A useful upper bound on the entropy scale in the weak regime. -/
theorem scale_sixth {n : Noise} (weak : corr n ≤ 1 / 32) :
    6 * scale n ≤ information n := by
  have top := (scale_le n).trans (info_small weak)
  have l := log_le_log (scale_mem n).1
    (top.trans (by norm_num : (1 : ℝ) / 1024 ≤ (2 ^ 10)⁻¹))
  rw [log_inv, log_pow] at l
  norm_num at l
  have h : log (scale n) ≤ -5 := by
    linarith only [l,one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have eq := scale_eq n
  rw [envelope_eq] at eq
  linarith only [eq,mul_le_mul_of_nonneg_left h (scale_mem n).1.le]

namespace RareEvent
variable {n : Noise} {I J : Type} [Fintype I] [Fintype J] {E : RareEvent n I J} {gap : ℝ}

/-- Allow a nonnegative cost for hiding a seed from the first reader. -/
structure Affordable (E : RareEvent n I J) (gap : ℝ) : Prop where
  weak : corr n ≤ 1 / 32
  small : E.mass ≤ 2 * information n
  left : E.singleton ≤ information n
  right : E.swap.singleton ≤ information n
  nonneg : 0 ≤ gap
  joint : contribution E.retained + gap ≤ information n

namespace Affordable
variable (h : E.Affordable gap)
include h

theorem errors :
    gap + E.error / 16 ≤ information n * (E.size + E.swap.size + 32 * E.width ^ 2) := by
  linarith only [E.gain_bound h.weak h.small,h.joint]

theorem error_le : E.error ≤ 34 * information n * E.width := by
  have w := E.width_nonneg
  have a := mul_le_mul_of_nonneg_right (E.width_small h.weak h.small) w
  have le : E.size + E.swap.size + 32 * E.width ^ 2 ≤ 17 / 8 * E.width := by
    linarith only [E.size_le_width,show E.swap.size ≤ E.width from le_max_right _ _,a]
  linarith only [h.nonneg,h.errors,mul_le_mul_of_nonneg_left le (info_pos n).le]

theorem small_width : E.width ≤ information n / 4 := by
  have a := E.width_entropy h.weak h.small h.left h.right
  have b : E.width ≤ 4 * information n := by linarith only [E.width_le,h.small]
  have c := mul_le_mul_of_nonneg_right b E.width_nonneg
  have d := mul_le_mul_of_nonneg_right (info_small h.weak) E.width_nonneg
  linarith only [a,c,d,h.error_le,scale_sixth h.weak,E.width_nonneg]

theorem size_cap : (1 - 88 * information n) * E.width ≤ scale n := by
  linarith only [E.width_entropy h.weak h.small h.left h.right,h.error_le,
    mul_le_mul_of_nonneg_right h.small_width E.width_nonneg,
    mul_nonneg (info_pos n).le E.width_nonneg]

/-- With no flagged column, the predicted rows carry nearly all of
the rare mass. Even the information saved by revealing the seed is
charged against that same small budget. -/
theorem one_side (none : E.swap.size = 0) :
    gap + E.error ≤ 17 * information n * E.size ∧
      (1 - 61 * information n) * E.mass ≤ scale n := by
  have eq : E.width = E.size := max_eq_left (none.trans_le E.size_nonneg)
  have u : E.size ≤ information n / 4 := eq ▸ h.small_width
  have a : E.size ≤ 1 / 4096 := by linarith only [u,info_small h.weak]
  have k : gap + E.error ≤ 16.5 * information n * E.size := by
    have b := h.errors
    rw [eq,none] at b
    have le : E.size + 0 + 32 * E.size ^ 2 ≤ 33 / 32 * E.size := by
      linarith only [mul_le_mul_of_nonneg_right a E.size_nonneg,E.size_nonneg]
    linarith only [b,h.nonneg,mul_le_mul_of_nonneg_left le (info_pos n).le]
  have w := E.width_entropy h.weak h.small h.left h.right
  rw [eq] at w
  have low : (1 - 44 * information n) * E.size ≤ scale n := by
    linarith only [w,k,h.nonneg,mul_le_mul_of_nonneg_right u E.size_nonneg]
  have z := mul_nonneg (info_pos n).le E.size_nonneg
  have m : E.mass ≤ E.size + 17 * information n * E.size := by
    linarith only [E.mass_le,none,k,h.nonneg,z]
  have g : 0 ≤ 1 - 61 * information n := by linarith only [info_small h.weak]
  refine ⟨by linarith only [k,z],(mul_le_mul_of_nonneg_left m g).trans ?_⟩
  linarith only [low,mul_nonneg (sq_nonneg (information n)) E.size_nonneg]

end Affordable
end RareEvent

end Rati.Condensation.NoisyParity.Masks.Weak
