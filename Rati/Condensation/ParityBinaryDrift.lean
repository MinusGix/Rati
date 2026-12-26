/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryValue
import Rati.Condensation.ParityLabelDrift

/-!
# Local control of the common bias and saving
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

open Priority Priority.Diagonal

namespace Anchor

variable {n : Noise}

theorem flip_growth (high : crossing.p ≤ n.p) :
    binEntropy n.p - binEntropy crossing.p ≤ 1.7 * (n.p - crossing.p) :=
  Drift.flip_growth (by linarith only [narrow.1]) high

theorem range : rate ∈ Icc (0.127 : ℝ) 0.128 := by
  have e := bracket
  norm_num [qLo,qHi] at e
  constructor <;> linarith only [e.1,e.2]

theorem label_growth (high : crossing.p ≤ n.p) :
    Priority.entropy n.p rate rate - Priority.entropy crossing.p rate rate ≤
      0.025 * (n.p - crossing.p) := by
  have h : rate ∈ Icc (0.12 : ℝ) 0.15 := by
    constructor <;> linarith only [range.1,range.2]
  have p : 0 ≤ rate := by linarith only [range.1]
  refine (Drift.label_growth high ⟨p,h.2⟩ h).trans ?_
  exact mul_le_mul_of_nonneg_right
    (by linarith only [mul_le_mul range.2 range.2 p (by norm_num)] :
      3 * rate * rate / 2 ≤ 0.025) (sub_nonneg.mpr high)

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
