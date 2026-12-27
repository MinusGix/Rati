/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOnePhase
import Rati.Condensation.ParityMarkSecant

/-!
# The unique hardest noise for one message
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.OneWay
open Real Set Priority Priority.Diagonal Local Parallel TwoReader

open Rati.Condensation.Bracket

variable {n m : Noise}

private theorem slope_three : 1.08 ≤ log 3 := by
  have h := ln_spec (show (0 : ℚ) < 3 by decide +kernel)
  have e : ((1.08:ℚ) : ℝ) < (ln 3).lo := Rat.cast_lt.mpr (by decide +kernel)
  norm_num at h e ⊢
  exact e.le.trans h.1

private theorem eighth : binEntropy (1/8 : ℝ) ≤ 0.38 := by
  have h := binary_spec (show (1/8:ℚ) ∈ Ioo 0 1 by decide +kernel)
  have e : ((Bracket.binary (1/8)).hi : ℝ) < (0.38:ℚ) := Rat.cast_lt.mpr (by decide +kernel)
  norm_num at h e ⊢
  exact h.2.trans e.le

theorem narrow (h : switchNoise.p ≤ n.p) : mark n ≤ 1 / 4 := by
  rcases h.eq_or_lt with e|l
  · rw [← Noise.p_injective e]
    exact mark_cap.le
  exact (mark_strict l).le.trans mark_cap.le

private theorem cap (h : switchNoise.p ≤ n.p) : side n.p (mark n) ≤ 0.38 := by
  have e := narrow h
  unfold mark at e
  refine (cheaper_than_silence n).le.trans ?_
  rw [← dual_eq]
  exact (binEntropy_strictMonoOn.monotoneOn
    ⟨(dual n).pos.le,by linarith only [e]⟩ (by norm_num) (by linarith only [e])).trans eighth

/-- After the crossing, the price falls by at least a quarter of
the increase in noise entropy. -/
theorem drop (hi : switchNoise.p ≤ n.p) (up : n.p < m.p) :
    Interactive.price m 1 ≤ Interactive.price n 1 -
      (binEntropy m.p - binEntropy n.p) / 4 := by
  rw [after hi,after (hi.trans up.le)]
  have a := narrow hi
  have i : mark n ∈ Icc (0 : ℝ) (1/2) := ⟨(mark_mem n).1.le,by linarith only [a]⟩
  have t := mark_strict up
  let d := binEntropy m.p - binEntropy n.p
  have p : 0 < d := sub_pos.mpr (Parallel.flip_lt up)
  have g := (carry_trial up.le i i).2.2.1
  have j := joint_noise_drop up.le i (show (0:ℝ) ∈ Icc 0 (1/2) by norm_num)
  rw [marked] at j
  have f := side_step m (by norm_num : (0:ℝ) < 3) (mark_mem m).1.le t.le
    (by linarith only [a])
  by_contra! h
  have k : mark n - mark m ≤ 1.25*d*(1-mark n) := by
    have u := mul_le_mul_of_nonneg_right a p.le
    unfold d at *
    linarith only [g,h,f,u,p,mul_le_mul_of_nonneg_right slope_three (sub_nonneg.mpr t.le)]
  have r := retain m (mark_mem m) zero_lt_one (mark_mem n).2
    (show 0 ≤ 1.25*d by positivity) k
  rw [marked] at r
  have b := mul_le_mul_of_nonneg_left (cap (hi.trans up.le)) p.le
  have w := mul_le_mul_of_nonneg_right a p.le
  unfold d at *
  linarith only [j,r,b,w,p,h]

theorem peak (n : Noise) :
    Interactive.price n 1 ≤ binEntropy switchNoise.p ∧
      (Interactive.price n 1 = binEntropy switchNoise.p ↔ n = switchNoise) := by
  rcases lt_trichotomy n.p switchNoise.p with l|e|h
  · rw [before l.le]
    exact ⟨(Parallel.flip_lt l).le,iff_of_false (Parallel.flip_lt l).ne
      (fun k => l.ne (congrArg Noise.p k))⟩
  · rw [Noise.p_injective e,before le_rfl]
    simp
  have b := drop le_rfl h
  rw [before le_rfl] at b
  have a : Interactive.price n 1 < binEntropy switchNoise.p := by
    linarith only [b,Parallel.flip_lt h]
  exact ⟨a.le,iff_of_false a.ne fun k => h.ne (congrArg Noise.p k.symm)⟩

end Rati.Condensation.NoisyParity.Masks.Interactive.OneWay
