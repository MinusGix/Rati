/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryLocal
import Rati.Condensation.ParityPeak

/-!
# Entropy growth at fixed marks

The same estimate controls the cost of keeping the crossing marks
in both the unrestricted and common binary problems.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Drift
open Real Set Weak Rati.Learning

/-- Moving mass from a to b in a pair with total c. -/
private theorem shift {a b c k : ℝ} (ha : 0 < a) (up : a ≤ b) (hb : b < c)
    (price : log ((c - a) / a) ≤ k) :
    negMulLog b + negMulLog (c-b) - (negMulLog a + negMulLog (c-a)) ≤ k * (b-a) := by
  have v := ha.trans_le up
  have h := sub_pos.mpr hb
  have u := sub_pos.mpr (up.trans_lt hb)
  have x := sub_le_mul_log_div v.le ha.le (fun _ => ha.ne')
  have y := sub_le_mul_log_div h.le u.le (fun _ => u.ne')
  rw [log_div v.ne' ha.ne'] at x
  rw [log_div h.ne' u.ne'] at y
  rw [log_div u.ne' ha.ne'] at price
  unfold negMulLog
  linarith only [x,y,mul_le_mul_of_nonneg_right price (sub_nonneg.mpr up)]


variable {n m : Noise} {q r : ℝ}

theorem flip_growth (lo : 0.158 ≤ n.p) (up : n.p ≤ m.p) :
    binEntropy m.p - binEntropy n.p ≤ 1.7 * (m.p - n.p) := by
  have a := Binary.Anchor.log_range (p := 5.4) (a := 0) (b := 1.7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at a
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  apply shift n.pos up (by linarith [m.small])
  have h := sub_pos.mpr (show n.p < 1 by linarith [n.small])
  refine (log_le_log (y := 27/5) (div_pos h n.pos) ?_).trans ?_
  · exact (div_le_iff₀ n.pos).mpr (by linarith only [lo] : 1 - n.p ≤ 27/5 * n.p)
  linarith only [a.2]

theorem label_growth (up : n.p ≤ m.p)
    (hq : q ∈ Icc (0 : ℝ) 0.15) (hr : r ∈ Icc (0.12 : ℝ) 0.15) :
    entropy m.p q r - entropy n.p q r ≤ 3 * q * r / 2 * (m.p - n.p) := by
  let x := second n.p q r
  let y := second m.p q r
  have pos : 0 < r := by linarith only [hr.1]
  have a : 0.05 ≤ x := by
    unfold x second
    linarith only [hr.1,mul_le_mul_of_nonneg_right hq.2 pos.le,
      mul_nonneg (mul_nonneg n.pos.le hq.1) pos.le]
  have b : y < 1 - q / 2 := by
    unfold y second
    linarith only [hq.2,hr.2,mul_nonneg (mul_nonneg
      (by linarith [m.small] : 0 ≤ 1-m.p) hq.1) pos.le]
  have d : y - x = q * r * (m.p - n.p) / 2 := by unfold y x second; ring
  have p : x ≤ y := sub_nonneg.mp (d.symm ▸
    div_nonneg (mul_nonneg (mul_nonneg hq.1 pos.le) (sub_nonneg.mpr up)) (by norm_num))
  have price : log ((1-q/2-x)/x) ≤ 3 := by
    have z := Binary.Anchor.log_range (p := 5) (a := 0) (b := 1.61)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    norm_num at z
    have bound : log 20 ≤ 3 := by
      rw [show (20:ℝ) = 2*2*5 by norm_num,log_mul (by norm_num) (by norm_num),
        log_mul (by norm_num) (by norm_num)]
      linarith only [ln_two.2,z.2]
    have hx : 0 < x := by linarith
    exact (log_le_log (div_pos (sub_pos.mpr (p.trans_lt b)) hx)
      ((div_le_iff₀ hx).mpr (by linarith only [a,hq.1] : 1-q/2-x ≤ 20*x))).trans bound
  have u := shift (by linarith only [a] : 0 < x) p b price
  change negMulLog (q / 2) + negMulLog y + negMulLog (1-q/2-y) -
    (negMulLog (q / 2) + negMulLog x + negMulLog (1-q/2-x)) ≤ _
  linarith only [u,d]

end Rati.Condensation.NoisyParity.Masks.Priority.Drift
