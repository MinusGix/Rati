/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesThreshold

/-!
# Extreme repetition thresholds
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Disclosure
namespace Uncertain

/-- In the heavy phase the noisy prior needs the longest schedule.
Allowing every prior gives the shortest threshold. -/
def longRatio (q : ℝ) := (1-q)/q^2
def shortRatio (q : ℝ) := (1-q)^2 * (1+q) / ((2-q)*q^2)

theorem ratios_strict {q r : ℝ} (x : 0 < q) (z : q < r) (y : r < 1) :
    longRatio r < longRatio q ∧ shortRatio r < shortRatio q := by
  have a : 0 < 1-r := sub_pos.mpr y
  have b : 0 < 2-r := by linarith only [y]
  have c : 0 < 2-q := by linarith only [y,z]
  have p := x.trans z
  have l : (1-r)/r < (1-q)/q := (div_lt_div_iff₀ p x).mpr (by linarith only [z])
  have u : (1+r)/r < (1+q)/q := (div_lt_div_iff₀ p x).mpr (by linarith only [z])
  have v : (1-r)/(2-r) < (1-q)/(2-q) :=
    (div_lt_div_iff₀ b c).mpr (by linarith only [z])
  have e (s : ℝ) : shortRatio s = (1-s)/s * ((1-s)/(2-s)) * ((1+s)/s) := by
    rw [shortRatio,div_mul_div_comm,div_mul_div_comm]
    congr 1 <;> ring
  rw [e,e]
  constructor
  · unfold longRatio
    exact div_lt_div₀ (by linarith only [z]) (pow_le_pow_left₀ x.le z.le 2)
      (sub_nonneg.mpr (z.trans y).le) (sq_pos_of_pos x)
  have d := div_pos a p
  have f := div_pos a b
  have k := mul_lt_mul_of_pos l v d (f.trans v)
  exact mul_lt_mul_of_pos k u (mul_pos d f) (by positivity)

variable {n : Noise} {t d : ℝ}

theorem extremes (x : 0 < t) (y : 0 < d) :
    threshold n (total 1) (disagreement n 1) ≤ threshold n t d ∧
    threshold n t d ≤ threshold n (total 0) (disagreement n 0) := by
  obtain ⟨a,b,c,r,e,g⟩ := shares n
  have z := n.pos.trans a
  have l : 0 < 1-rate n := by linarith only [(rate_mem n).2]
  have f {β : ℝ} (k : 1/2 < β) (u : β < 1) (w : ℝ) (hw : 0 < w) :
      w * capRatio (bothShare (rate n)) β (total 1) (disagreement n 1) ≤
        w * capRatio (bothShare (rate n)) β t d ∧
      w * capRatio (bothShare (rate n)) β t d ≤
        w * capRatio (bothShare (rate n)) β (total 0) (disagreement n 0) := by
    rw [capRatio_noisy k.le,capRatio_all u.le,capRatio_eq x y z (b.trans k).le]
    exact ⟨mul_le_mul_of_nonneg_left (le_max_left _ _) hw.le,mul_le_mul_of_nonneg_left
      (max_le ((div_le_one (z.trans (b.trans k))).mpr (b.trans k).le)
        (min_le_right _ _)) hw.le⟩
  have v := (rate_mem n).1
  simp only [threshold_eq]
  split
  · exact f c r _ (by positivity)
  exact f e g _ (by positivity)

theorem heavy_threshold (x : 0 < t) (y : 0 < d) (l : n.p ≤ heavy.limit.p) :
    shortRatio (rate n) ≤ threshold n t d ∧ threshold n t d ≤ longRatio (rate n) := by
  have h := extremes (n := n) x y
  rw [threshold_all,threshold_noisy,ite_eq_left l,ite_eq_left l] at h
  exact h

end Uncertain

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
