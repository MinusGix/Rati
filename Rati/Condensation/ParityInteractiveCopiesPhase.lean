/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesCutoffs
import Rati.Condensation.ParityInteractiveCopiesEntropy

/-!
# The three last noises at which optional replies still fit
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Disclosure

variable {n : Noise} {m : Mode}

theorem order_limits :
    switchNoise.p < split.limit.p ∧ split.limit.p < Disclosure.bit.limit.p ∧
      Disclosure.bit.limit.p < heavy.limit.p ∧ heavy.limit.p < star.p := by
  refine ⟨Copies.bracket.2.trans (lt_trans ?_ split.bracket.1),
    split.bracket.2.trans (lt_trans ?_ Disclosure.bit.bracket.1),
    Disclosure.bit.bracket.2.trans (lt_trans ?_ heavy.bracket.1),
    heavy.bracket.2.trans (lt_of_lt_of_le ?_ star_ge)⟩ <;>
    norm_num [highP,Disclosure.lo,Disclosure.hi]

theorem mark_interval (n : Noise) : (1-n.p)*rate n ∈ Icc (0 : ℝ) 2⁻¹ := by
  have x := (rate_mem n).1
  have u := mul_le_of_le_one_left x.le (sub_le_self 1 n.pos.le)
  exact ⟨(mul_pos (by linarith only [n.small]) x).le,by linarith only [u,(rate_mem n).2]⟩

theorem rare_le (n : Noise) : binEntropy (n.p*rate n) < allowance n := by
  have l := mul_lt_mul_of_pos_right (show n.p < 1-n.p by linarith only [n.small]) (rate_mem n).1
  exact binEntropy_strictMonoOn ⟨(mul_pos n.pos (rate_mem n).1).le,
    l.le.trans (mark_interval n).2⟩ (mark_interval n) l

theorem extra_heavy (h : switchNoise.p ≤ n.p) :
    entropy n .heavy ≤ allowance n ↔ n.p ≤ heavy.limit.p := by
  have k : n.p * (1-rate n) ∈ Icc (0 : ℝ) 2⁻¹ := by
    have t := mul_le_of_le_one_right n.pos.le (sub_le_self 1 (rate_mem n).1.le)
    exact ⟨mul_nonneg n.pos.le (sub_nonneg.mpr (unit n).2),by linarith only [t,n.small]⟩
  rw [entropy,allowance,binEntropy_strictMonoOn.le_iff_le k (mark_interval n),after h,
    ← heavy.affordable,Disclosure.slack,margin]
  constructor <;> intro <;> linarith

theorem extra_bit (h : switchNoise.p ≤ n.p) :
    entropy n .bit ≤ allowance n ↔ n.p ≤ Disclosure.bit.limit.p := by
  have k : n.p ∈ Icc (0 : ℝ) 2⁻¹ := ⟨n.pos.le,by linarith only [n.small]⟩
  rw [entropy,allowance,binEntropy_strictMonoOn.le_iff_le k (mark_interval n),after h,
    ← Disclosure.bit.affordable,Disclosure.slack,margin,sub_nonneg]

theorem extra_split (h : switchNoise.p ≤ n.p) :
    entropy n .split ≤ allowance n ↔ n.p ≤ split.limit.p := by
  rw [entropy,allowance,after h,← split.affordable,Disclosure.slack,margin,sub_nonneg]

/-- The whole phase diagram including the ties. All three
additional changes take place on a single price branch. -/
theorem allowed_iff : Allowed n m ↔
    match m with
    | .full => n.p ≤ switchNoise.p
    | .stop | .both | .rare => switchNoise.p ≤ n.p
    | .heavy => switchNoise.p ≤ n.p ∧ n.p ≤ heavy.limit.p
    | .bit => switchNoise.p ≤ n.p ∧ n.p ≤ Disclosure.bit.limit.p
    | .split => switchNoise.p ≤ n.p ∧ n.p ≤ split.limit.p := by
  have a : 0 ≤ allowance n := (binEntropy_nonneg (mul_pos n.pos (rate_mem n).1).le
    ((mul_le_of_le_one_right n.pos.le (unit n).2).trans
      (by linarith only [n.small]))).trans (rare_le n).le
  cases m
  · simp [Allowed]
  · simp [Allowed,entropy,a]
  · simp [Allowed,entropy]
  · simp [Allowed,entropy,(rare_le n).le]
  · simp only [Allowed,ne_eq,reduceCtorEq,false_and,not_false_eq_true,true_and,false_or]
    exact and_congr_right extra_heavy
  · simp only [Allowed,ne_eq,reduceCtorEq,false_and,not_false_eq_true,true_and,false_or]
    exact and_congr_right extra_bit
  simp only [Allowed,ne_eq,reduceCtorEq,false_and,not_false_eq_true,true_and,false_or]
  exact and_congr_right extra_split

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
