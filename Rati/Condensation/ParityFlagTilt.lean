/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagUnion
import Rati.Condensation.ParityFlagLog

/-!
# Likelihood ratio of the ideal silent rectangle

Extend its likelihood ratio to *all* cells, including the ones removed
from the rectangle. This preserves a positive charge on every hole
of the actual frequent label.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

namespace RareEvent
variable {n : Noise} {I J : Type} [Fintype I] [Fintype J] (E : RareEvent n I J)

/-- No division by the probability of an individual row or column. -/
def tilt (w : I × J) :=
  E.ratio w * (1 - E.ideal.mass) / ((1 - E.chance w.1) * (1 - E.swap.chance w.2))

variable (h : VeryHigh n) (hx : Close n E.size) (hy : Close n E.swap.size)
include h hx hy

theorem tilt_close (w : I × J) : |E.tilt w - 1| ≤ 1/30 := by
  have k := E.ratio_mem w
  have hi : E.ideal.mass ≤ 1/2048 := by
    linarith only [E.ideal_small,hx.upper,hy.upper,h.small]
  have lo : (2047/2048)^2 ≤ (1-E.chance w.1)*(1-E.swap.chance w.2) := by
    rw [sq]
    exact mul_le_mul (by linarith only [E.chance_upper h hy w.1])
      (by linarith only [E.swap.chance_upper h hx w.2]) (by norm_num)
      (by linarith only [E.chance_upper h hy w.1])
  have pos := lt_of_lt_of_le (by norm_num : (0:ℝ) < (2047/2048)^2) lo
  have one : (1-E.chance w.1)*(1-E.swap.chance w.2) ≤ 1 := by
    exact (mul_le_of_le_one_right (by linarith only [E.chance_upper h hy w.1])
      (sub_le_self _ (E.swap.chance_nonneg w.2))).trans (sub_le_self _ (E.chance_nonneg w.1))
  have a : (1-1/32)*(1-1/2048) ≤ E.ratio w * (1-E.ideal.mass) :=
    mul_le_mul (by linarith only [k.1,h.weak]) (by linarith only [hi]) (by norm_num)
      (E.ratio_pos w).le
  have b : E.ratio w*(1-E.ideal.mass) ≤ 1+1/32 :=
    (mul_le_of_le_one_right (E.ratio_pos w).le (sub_le_self _ E.ideal.mass_nonneg)).trans
      (by linarith only [k.2,h.weak])
  rw [tilt,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ pos,div_le_iff₀ pos]
  exact ⟨by linarith only [a,one],by linarith only [lo,b]⟩

theorem tilt_log (w : I × J) : |log (E.tilt w)| ≤ 1/28 := by
  have a := E.tilt_close h hx hy w
  simpa only [log_one,sub_zero] using
    log_dist (by norm_num : (0:ℝ) < 15/16) (x := E.tilt w)
      (by linarith only [(abs_le.mp a).1]) (by norm_num : (15:ℝ)/16 ≤ 1)
      (δ := 1/28) (by linarith only [a])

theorem tilt_exact (w : I × J) :
    row E.ideal.retained w.1 * col E.ideal.retained w.2 * E.tilt w =
      (1-E.ideal.mass) * E.ideal.retained w := by
  have a : 0 < 1 - E.chance w.1 := by linarith only [E.chance_upper h hy w.1]
  have b : 0 < 1 - E.swap.chance w.2 := by linarith only [E.swap.chance_upper h hx w.2]
  rw [retained_row,retained_col,← E.ideal_swap,E.ideal_miss,E.swap.ideal_miss,tilt,retained]
  change E.x.marginal.p w.1 * ((1-E.majority w.1)*(1-E.chance w.1)) *
      (E.y.marginal.p w.2 * ((1-E.swap.majority w.2)*(1-E.swap.chance w.2))) * _ =
    _ * (E.P w * (1-E.union w))
  rw [P_eq,union]
  field_simp
  ring

theorem tilt_cell (pos : 0 < 1 - E.mass) (w : I × J) :
    (1 - E.mass) * (E.retained w * log (E.tilt w) + E.retained w) + E.P w * E.hole w / (8/7) ≤
      (1 - E.mass) * (E.retained w * log (E.retained w / reference E.retained w)) +
        row E.retained w.1 * col E.retained w.2 * E.tilt w := by
  have f := (abs_le.mp (E.tilt_close h hx hy w)).1
  rcases E.binary w with u | u
  · have p : 0 < E.retained w := by
      simpa only [retained,u,sub_zero,mul_one] using (Axis.table n E.x E.y).pos w
    have c := support E.retained E.retained_nonneg p
    have t : 0 < E.tilt w := by linarith only [f]
    have g := sub_le_mul_log_div p.le (mul_pos c t).le (fun _ => (mul_pos c t).ne')
    rw [log_div p.ne' (mul_pos c t).ne',log_mul c.ne' t.ne'] at g
    have eq : (1 - E.mass) * reference E.retained w =
        row E.retained w.1 * col E.retained w.2 := by
      rw [reference,retained_total,mul_div_cancel₀ _ pos.ne']
    rw [log_div p.ne' c.ne',show E.hole w = 0 by simp [hole,u],← eq]
    linarith only [mul_le_mul_of_nonneg_left g pos.le]
  · have t : E.ratio w / (8/7) ≤ E.tilt w := by linarith only [f,(E.ratio_mem w).2,h.weak]
    have a := E.retained_nonneg
    have nn : 0 ≤ row E.retained w.1 * col E.retained w.2 :=
      mul_nonneg (Finset.sum_nonneg (fun _ _ => a _)) (Finset.sum_nonneg (fun _ _ => a _))
    have step := mul_le_mul_of_nonneg_left t nn
    rw [retained_row,retained_col] at step
    rw [retained_row,retained_col]
    simp only [retained,u,sub_self,mul_zero,zero_mul,hole,P_eq]
    linarith only [step]

end RareEvent
end Rati.Condensation.NoisyParity.Masks.Weak
