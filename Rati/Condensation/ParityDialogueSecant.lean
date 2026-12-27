/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityMarkSecant
import Rati.Condensation.ParityDialogueRange

/-!
# Price changes on the short reply branch
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Priority.Diagonal TwoReader

open Rati.Condensation.Bracket

variable {x y q r : ℝ} (n : Noise)

private theorem log_four : 1.38 ≤ log 4 := by
  have h := ln_spec (show (0 : ℚ) < 4 by decide +kernel)
  have e : ((1.38:ℚ) : ℝ) < (ln 4).lo := Rat.cast_lt.mpr (by decide +kernel)
  norm_num at h e ⊢
  exact e.le.trans h.1

private theorem log_odds : 0.98 ≤ log (91/34) := by
  have h := ln_spec (show (0 : ℚ) < 91/34 by decide +kernel)
  have e : ((0.98:ℚ) : ℝ) < (ln (91/34)).lo := Rat.cast_lt.mpr (by decide +kernel)
  norm_num at h e ⊢
  exact e.le.trans h.1

private theorem upper : binEntropy 0.272 ≤ 0.6 := by
  have h := binary_spec (show (0.272:ℚ) ∈ Ioo 0 1 by decide +kernel)
  have e : ((Bracket.binary 0.272).hi : ℝ) < (0.6:ℚ) := Rat.cast_lt.mpr (by decide +kernel)
  norm_num at h e ⊢
  exact h.2.trans e.le

/-- While the first mark is at most a fifth, its conditional
cost grows by at least 0.69 nats per unit of width. -/
theorem first_step (a : 0 ≤ x) (t : x ≤ q) (k : q ≤ 0.2) :
    0.69 * (q-x) ≤ side n.p q - side n.p x := by
  have g := side_step n (by norm_num : (0:ℝ) < 4) a t (by linarith only [k])
  linarith only [g,mul_le_mul_of_nonneg_right log_four (sub_nonneg.mpr t)]

/-- Shrinking the reply saves at least 0.392 nats per unit. Shrinking
the first mark by d costs at most 0.3 d in the reply budget. -/
theorem reply_step {d : ℝ} (h : q ∈ Icc (0 : ℝ) 0.2) (a : 0 ≤ y) (t : y ≤ r)
    (k : r ≤ 0.272) (s : 0 ≤ d) (b : q - x ≤ d) :
    0.392*(r-y) - 0.3*d ≤ Priority.left n.p q r - Priority.left n.p x y := by
  have g := side_step n (by norm_num : (0:ℝ) < 91/34) a t (by linarith only [k])
  have j : 0.98*(r-y) ≤ 2*(side n.p r - side n.p y) :=
    (mul_le_mul_of_nonneg_right log_odds (sub_nonneg.mpr t)).trans g
  have w : 0.8 * 0.98*(r-y) ≤ (1-q)* (2*(side n.p r - side n.p y)) := by
    rw [mul_assoc]
    exact mul_le_mul (by linarith only [h.2]) j
      (mul_nonneg (by norm_num) (sub_nonneg.mpr t)) (by linarith only [h.2])
  have c := mul_le_mul_of_nonneg_left t n.pos.le
  have m : n.p*r ≤ 2⁻¹ := by
    have e := mul_le_of_le_one_left (a.trans t) (show n.p ≤ 1 by linarith only [n.small])
    linarith only [e,k]
  have g := binEntropy_strictMonoOn.monotoneOn
    ⟨mul_nonneg n.pos.le a,c.trans m⟩ ⟨mul_nonneg n.pos.le (a.trans t),m⟩ c
  have v : (1-n.p)*y ∈ Icc (0 : ℝ) 0.272 :=
    ⟨mul_nonneg (by linarith only [n.small]) a,
      (mul_le_of_le_one_left a (sub_le_self _ n.pos.le)).trans (t.trans k)⟩
  have p := binEntropy_nonneg v.1 (by linarith only [v.2])
  have u := (binEntropy_strictMonoOn.monotoneOn ⟨v.1,by linarith only [v.2]⟩
    (by norm_num) v.2).trans upper
  have i := mul_le_mul b u p s
  unfold side at w
  unfold Priority.left
  linarith only [i,w,mul_le_mul_of_nonneg_left g h.1]

end Rati.Condensation.NoisyParity.Masks.Dialogue
