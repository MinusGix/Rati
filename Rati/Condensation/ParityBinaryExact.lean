/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryLocal

/-!
# Full-line quotes at the actual mark probability
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Anchor

variable {n : Noise} {x δ r L b : ℝ}

/-- The two ordered mark rates are 2x. Silence is their joint miss. -/
def K (n : Noise) (x : ℝ) := 1 + log (silence n.p x x)

def quote (n : Noise) (x r L b : ℝ) : Side :=
  let off := rebate (K n x) x b (2*n.p)
  let on := rebate (K n x) x b (2*(1-n.p))
  ⟨r,L,off,on,n.p*off + (1-n.p)*on⟩

structure Center (n : Noise) (x : ℝ) : Prop where
  span : Span n
  size : x ∈ Icc (0.06 : ℝ) 0.07

namespace Center

variable (c : Center n x)
include c

theorem pos : 0 < x := by linarith only [c.size.1]

theorem off : 2 * n.p ∈ Icc (0.32 : ℝ) 1.68 :=
  ⟨c.span.range.1.1,by linarith only [c.span.range.1.2]⟩

theorem on : 2 * (1 - n.p) ∈ Icc (0.32 : ℝ) 1.68 :=
  ⟨by linarith only [c.span.range.2.1],c.span.range.2.2⟩

theorem unit {g : ℝ} (hg : g ∈ Icc (0.32 : ℝ) 1.68) :
    g * x ∈ Ioc (0 : ℝ) 0.118 :=
  ⟨mul_pos (by linarith only [hg.1]) c.pos,
    (mul_le_mul hg.2 c.size.2 c.pos.le (by norm_num)).trans (by norm_num)⟩

theorem silent : silence n.p x x ∈ Icc (0.868 : ℝ) 0.887 := by
  obtain ⟨lo,hi⟩ := c.size
  let g := 2*(1-n.p)
  have m : g ≤ 1.68 := c.on.2
  have a : 1.679 ≤ g := c.span.range.2.1
  change 1-x-x+g*x*x ∈ Icc (0.868:ℝ) 0.887
  constructor
  · linarith only [hi,mul_le_mul_of_nonneg_right a (sq_nonneg x),sq_nonneg (x-0.07)]
  linarith only [lo,mul_le_mul_of_nonneg_right m (sq_nonneg x),
    mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]

theorem log_range : K n x ∈ Icc (0.84 : ℝ) 0.881 := by
  have a : 0.868 ≤ silence n.p x x := c.silent.1
  have b := Anchor.log_range (p := 0.887) (a := -1) (b := -0.119)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at b
  rw [K]
  constructor
  · have h := log_le_log (by norm_num) a
    linarith only [h,one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<0.868)]
  have e := log_le_log (by linarith only [a]) (show silence n.p x x ≤ 887/1000 by
    linarith only [c.silent.2])
  linarith only [e,b.2]

theorem base : K n x + log (2 * (1 - n.p)) ≤ 0.614 + 0.786 := by
  have a := Anchor.log_range (p := 1.68) (a := 0) (b := 0.519)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at a
  have u := log_le_log (by linarith only [n.small]) (show 2*(1-n.p) ≤ 42/25 by
    linarith only [c.on.2])
  linarith only [c.log_range.2,u,a.2]

theorem touch (r L b : ℝ) : Touch n.p (K n x) x b (quote n x r L b) :=
  ⟨rfl,Anchor.touch (c.unit c.off).1,Anchor.touch (c.unit c.on).1⟩

theorem prices (hb : b ∈ Icc (0 : ℝ) 0.25) (r L : ℝ) :
    (quote n x r L b).off ≤ 2.6 ∧ (quote n x r L b).on ≤ 2.6 :=
  ⟨rebate_bound c.size c.off hb c.log_range.1,rebate_bound c.size c.on hb c.log_range.1⟩

/-- The liability on a collision is nonnegative. It is safe to
use the full marked intersection for the upper estimate. -/
theorem nonneg (hd : 0 ≤ δ) :
    0 ≤ 2 * (1 - n.p) * (K n x + log (2 * (1 - n.p)) +
      (quote n x 0 0.614 δ).on + (quote n x δ 0.786 0).on) := by
  have u := c.unit c.on
  have l := low_fee (Ioc_subset_Icc_self u) hd
  have r := low_fee (Ioc_subset_Icc_self u) (show (0:ℝ) ≤ 0 from le_rfl)
  rw [← (c.touch 0 0.614 δ).on] at l
  rw [← (c.touch δ 0.786 0).on] at r
  have p : 0 < 2 * (1-n.p) := by linarith only [n.small]
  apply mul_nonneg p.le
  apply le_of_mul_le_mul_left _ u.1
  linarith only [l,r,mul_le_mul_of_nonneg_left c.base u.1.le,u.1]

end Center

end Anchor

end Rati.Condensation.NoisyParity.Masks.Binary
