/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialoguePhase

/-!
# Individual mark rates and the price at the switch
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Priority.Diagonal TwoReader

open Rati.Condensation.Bracket

def xLo : ℚ := 0.19972577678329980
def xHi : ℚ := 0.19972577678329982
def yLo : ℚ := 0.27188651725568251
def yHi : ℚ := 0.27188651725568257

private def bottom : Noise := ⟨lowP,by norm_num [lowP],by norm_num [lowP]⟩
private def top : Noise := ⟨highP,by norm_num [highP],by norm_num [highP]⟩

theorem switch_first : fullRate switchNoise ∈ Ioo (xLo : ℝ) xHi := by
  have i : xLo ∈ Ioo (0 : ℚ) 1 := by decide +kernel
  have j : xHi ∈ Ioo (0 : ℚ) 1 := by decide +kernel
  have l := (Trial.cost_estimates (n := bottom) (p := lowP) rfl i i).2.1
  have k := (Trial.cost_estimates (n := top) (p := highP) rfl j j).2.1
  have a := full_estimate (n := bottom) (p := lowP) rfl i
  have b := full_estimate (n := top) (p := highP) rfl j
  have p : side bottom.p xLo < Priority.left bottom.p xLo 1 := l.lt a (by decide +kernel)
  have q : Priority.left top.p xHi 1 < side top.p xHi := b.lt k (by decide +kernel)
  refine ⟨lt_trans ?_ (full_rate_strict (n := bottom) switch_bracket.1),
    lt_trans (full_rate_strict (m := top) switch_bracket.2) ?_⟩
  · by_contra! h
    exact p.not_ge ((left_anti bottom h (right_mem_Icc.mpr zero_le_one)).trans
      ((full_eq bottom).symm.trans_le ((side_rises bottom).monotoneOn
        (Ioo_subset_Icc_self (full_mem bottom)) (by norm_num [xLo]) h)))
  by_contra! h
  exact q.not_ge (((side_rises top).monotoneOn (by norm_num [xHi])
    (Ioo_subset_Icc_self (full_mem top)) h).trans (full_le top h))

private def tLo : ℚ := 0.283366544820338977
private def tHi : ℚ := 0.283366544820338990

private theorem price_estimate : fullPrice switchNoise ∈ Ioo (tLo : ℝ) tHi := by
  have l := full_estimate (n := bottom) (p := lowP) rfl
    (show xHi ∈ Ioo (0 : ℚ) 1 by decide +kernel)
  have k := full_estimate (n := top) (p := highP) rfl
    (show xLo ∈ Ioo (0 : ℚ) 1 by decide +kernel)
  have a : (tLo : ℝ) < Priority.left bottom.p xHi 1 :=
    lt_of_lt_of_le (Rat.cast_lt.mpr (by decide +kernel)) l.1
  have b : Priority.left top.p xLo 1 < (tHi : ℝ) :=
    lt_of_le_of_lt k.2 (Rat.cast_lt.mpr (by decide +kernel))
  rw [full_eq]
  have p : bottom.p < switchNoise.p := switch_bracket.1
  have q : switchNoise.p < top.p := switch_bracket.2
  exact ⟨(a.trans_le (left_noise p.le (by norm_num [xHi]) (by norm_num))).trans
    (full_strict switchNoise switch_first.2),
    (full_strict switchNoise switch_first.1).trans
      ((left_noise q.le (by norm_num [xLo]) (by norm_num)).trans_lt b)⟩

theorem switch_price :
    value switchNoise ∈ Ioo (0.28336654482033897 : ℝ) 0.28336654482033900 := by
  rw [(full_iff switchNoise).mpr le_rfl]
  exact ⟨lt_trans (by norm_num [tLo]) price_estimate.1,
    price_estimate.2.trans (by norm_num [tHi])⟩

theorem switch_second : short switchNoise ∈ Ioo (yLo : ℝ) yHi := by
  have a := (Trial.cost_estimates (n := top) (p := highP) rfl
    (show xLo ∈ Ioo (0 : ℚ) 1 by decide +kernel)
    (show yLo ∈ Ioo (0 : ℚ) 1 by decide +kernel)).1
  have b := (Trial.cost_estimates (n := bottom) (p := lowP) rfl
    (show xHi ∈ Ioo (0 : ℚ) 1 by decide +kernel)
    (show yHi ∈ Ioo (0 : ℚ) 1 by decide +kernel)).1
  have l : Priority.left top.p xLo yLo < (tLo : ℝ) :=
    lt_of_le_of_lt a.2 (Rat.cast_lt.mpr (by decide +kernel))
  have k : (tHi : ℝ) < Priority.left bottom.p xHi yHi :=
    lt_of_lt_of_le (Rat.cast_lt.mpr (by decide +kernel)) b.1
  have p : bottom.p < switchNoise.p := switch_bracket.1
  have q : switchNoise.p < top.p := switch_bracket.2
  have small := ((left_anti switchNoise switch_first.1.le (by norm_num [yLo])).trans
    (left_noise q.le (by norm_num [xLo]) (by norm_num [yLo]))).trans_lt (l.trans price_estimate.1)
  have high := (price_estimate.2.trans k).trans_le
    ((left_noise p.le (by norm_num [xHi]) (by norm_num [yHi])).trans
      (left_anti switchNoise switch_first.2.le (by norm_num [yHi])))
  refine ⟨(short_bound switchNoise (by norm_num [yLo]) small.le).lt_of_ne fun e =>
    small.ne (by rw [e,short_eq]),?_⟩
  by_contra! le
  rcases le.eq_or_lt with e|g
  · exact high.ne (by rw [e,short_eq])
  have v := left_between switchNoise (full_unit switchNoise).2.le (by norm_num [yHi]) g
    switch_pin.second.2
  rw [short_eq,← full_eq] at v
  exact v.not_ge (le_min high.le le_rfl)

end Rati.Condensation.NoisyParity.Masks.Dialogue
