/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryValue

/-!
# Local control of the common bias and saving
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

open Priority Priority.Diagonal

namespace Anchor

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

variable {n : Noise}

theorem flip_growth (high : crossing.p ≤ n.p) :
    binEntropy n.p - binEntropy crossing.p ≤ 1.7 * (n.p - crossing.p) := by
  have a := log_range (p := 5.25) (a := 0) (b := 1.7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at a
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  apply shift crossing.pos high (by linarith [n.small])
  have h := sub_pos.mpr (show crossing.p < 1 by linarith [crossing.small])
  refine (log_le_log (y := 21/4) (div_pos h crossing.pos) ?_).trans ?_
  · exact (div_le_iff₀ crossing.pos).mpr
      (by linarith only [narrow.1] : 1 - crossing.p ≤ 21/4 * crossing.p)
  linarith only [a.2]

theorem range : rate ∈ Icc (0.127 : ℝ) 0.128 := by
  have e := bracket
  norm_num [qLo,qHi] at e
  constructor <;> linarith only [e.1,e.2]

theorem label_growth (high : crossing.p ≤ n.p) :
    Priority.entropy n.p rate rate - Priority.entropy crossing.p rate rate ≤
      0.025 * (n.p - crossing.p) := by
  have lo := range.1
  have hi := range.2
  have r : 0 < rate := by linarith
  let x := second crossing.p rate rate
  let y := second n.p rate rate
  have a : 0.05 ≤ x := by
    unfold x second
    nlinarith only [lo,mul_le_mul hi hi r.le (by norm_num),mul_pos crossing.pos (sq_pos_of_pos r)]
  have b : y < 1 - rate / 2 := by
    unfold y second
    linarith only [hi,mul_pos (by linarith [n.small] : 0 < 1-n.p) (sq_pos_of_pos r)]
  have d : y - x = rate * rate * (n.p - crossing.p) / 2 := by unfold y x second; ring
  have p : x ≤ y := sub_nonneg.mp (d.symm ▸
    div_nonneg (mul_nonneg (mul_self_nonneg _) (sub_nonneg.mpr high)) (by norm_num))
  have price : log ((1-rate/2-x)/x) ≤ 3 := by
    have z := log_range (p := 5) (a := 0) (b := 1.61)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    norm_num at z
    have bound : log 20 ≤ 3 := by
      rw [show (20:ℝ) = 2*2*5 by norm_num,log_mul (by norm_num) (by norm_num),
        log_mul (by norm_num) (by norm_num)]
      linarith only [ln_two.2,z.2]
    have hx : 0 < x := by linarith
    exact (log_le_log (div_pos (sub_pos.mpr (p.trans_lt b)) hx)
      ((div_le_iff₀ hx).mpr (by linarith only [a,r] : 1-rate/2-x ≤ 20*x))).trans bound
  have u := shift (by linarith only [a] : 0 < x) p b price
  have m := mul_le_mul_of_nonneg_right (mul_le_mul hi hi r.le (by norm_num))
    (sub_nonneg.mpr high)
  change negMulLog (rate / 2) + negMulLog y + negMulLog (1-rate/2-y) -
    (negMulLog (rate / 2) + negMulLog x + negMulLog (1-rate/2-x)) ≤ _
  linarith only [u,m,d,high]

private theorem side_price (high : crossing.p ≤ n.p) :
    side crossing.p rate ≤ side n.p rate := by
  have h := left_noise high (q := 0) ⟨le_rfl,zero_le_one⟩
    (Ioo_subset_Icc_self (show rate ∈ Ioo (0:ℝ) 1 from ⟨gateMark_pos _,gateMark_lt _⟩))
  rwa [left_zero,left_zero] at h

/-- Lower the joint cost first at fixed marks. The optimum uses a
smaller mark, which can only raise its joint cost. -/
theorem value_drop (high : crossing.p ≤ n.p) :
    crossing.target - value n ≤ 1.725 * (n.p - crossing.p) := by
  have h := ceiling high
  have le : rate < 1 := gateMark_lt _
  have u := Ioo_subset_Icc_self (bias_mem n)
  have v : rate ∈ Icc (0:ℝ) 1 := ⟨(gateMark_pos _).le,le.le⟩
  have j : joint n.p rate rate ≤ value n := by
    rw [← joint_bias n high]
    exact ((joint_strict_left n le).antitoneOn u.2 v.2 h).trans
      ((joint_strict_right n (bias_mem n).2).antitoneOn u.2 v.2 h)
  have e : joint crossing.p rate rate = crossing.target := costs_match.2.trans gate.symm
  rw [joint] at e j
  linarith only [label_growth high,flip_growth high,side_price high,left_noise high v v,e,j]

theorem bias_drop (high : crossing.p ≤ n.p) :
    rate - bias n ≤ 2.3 * (n.p - crossing.p) := by
  have p := ceiling high
  have q := (bias_mem n).1
  have d : 0 < 1 - n.p := by linarith [n.small]
  have a := Dilution.slope (mul_pos n.pos q)
    (mul_le_mul_of_nonneg_left p n.pos.le)
    ((mul_le_of_le_one_left (by linarith only [range.1] : 0 ≤ rate)
      (by linarith [n.small])).trans (by linarith only [range.2]))
  have b := Dilution.slope (mul_pos d q)
    (mul_le_mul_of_nonneg_left p d.le)
    ((mul_le_of_le_one_left (by linarith only [range.1] : 0 ≤ rate)
      (sub_le_self _ n.pos.le)).trans (by linarith only [range.2]))
  have c : 0.85 * (rate - bias n) ≤ side n.p rate - value n := by
    rw [← side_bias,side,side]
    linarith only [a,b]
  have m : rate ∈ Icc (0:ℝ) (1/2) := gateMark_half _
  have growth := (carry_trial high m m).2.2.1
  have eq : side crossing.p rate = crossing.target := costs_match.1.trans gate.symm
  have l := mul_le_mul_of_nonneg_left (flip_growth high) m.1
  linarith only [eq,c,l,growth,value_drop high,high,
    mul_le_mul_of_nonneg_right range.2 (sub_nonneg.mpr high)]

theorem Band.saving (band : Band n) :
    n.target - value n ≤ 2.575 * (n.p - crossing.p) := by
  have d := value_drop band.1
  rw [gate] at d
  rw [band.window.budget]
  linarith only [flip_growth band.1,d]

end Anchor

end Rati.Condensation.NoisyParity.Masks.Binary
