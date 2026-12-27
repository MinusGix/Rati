/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueNumbers
import Rati.Condensation.ParityDialogueScalar
import Rati.Condensation.ParityDialogueRange
import Rati.Condensation.ParityInteractiveSpread

/-!
# A common comparison on both sides of the reply switch
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority Dialogue TwoReader

open Rati.Condensation.Bracket

/-- A pair of rates on the short branch. Both conditional entropies
exhaust the price. At small noise the joint term may still exceed it. -/
structure Target (n : Noise) (q r : ℝ) : Prop where
  pos : 0 < q
  ordered : q < r
  small : r ≤ 1/3
  first : side n.p q = Dialogue.value n
  second : Priority.left n.p q r = Dialogue.value n
  full : Dialogue.value n ≤ Priority.left n.p q 1
  joint : Dialogue.value n ≤ Priority.joint n.p q r

variable (n : Noise) {q r x y : ℝ}

private theorem before_third (lo : n.p ≤ switchNoise.p) :
    fullPrice n < Priority.left n.p (fullRate n) (1/3) := by
  have a : 0.61 < binEntropy (0.30 : ℝ) := by
    have h := binary_spec (show (0.30 : ℚ) ∈ Ioo 0 1 by decide +kernel)
    have l : ((0.61 : ℚ) : ℝ) < (binary 0.30).lo := Rat.cast_lt.mpr (by decide +kernel)
    norm_num at h l ⊢
    exact l.trans_le h.1
  have b : binEntropy (0.06 : ℝ) < 0.23 := by
    have h := binary_spec (show (0.06 : ℚ) ∈ Ioo 0 1 by decide +kernel)
    have u : ((binary 0.06).hi : ℝ) < (0.23 : ℚ) := Rat.cast_lt.mpr (by decide +kernel)
    norm_num at h u ⊢
    exact h.2.trans_lt u
  have c : 0.098 < binEntropy (0.02 : ℝ) := by
    have h := binary_spec (show (0.02 : ℚ) ∈ Ioo 0 1 by decide +kernel)
    have l : ((0.098 : ℚ) : ℝ) < (binary 0.02).lo := Rat.cast_lt.mpr (by decide +kernel)
    norm_num at h l ⊢
    exact l.trans_le h.1
  have x : fullRate n ≤ fullRate switchNoise ∧ fullPrice n ≤ fullPrice switchNoise := by
    rcases lo.eq_or_lt with e|lt
    · rw [Noise.p_injective e]
      exact ⟨le_rfl,le_rfl⟩
    exact ⟨(full_rate_strict lt).le,(full_price_strict lt).le⟩
  have f : fullRate n < 0.2 := x.1.trans_lt (switch_first.2.trans (by norm_num [xHi]))
  have t : fullPrice n < 0.284 := by
    have u := switch_price.2
    rw [(full_iff _).mpr le_rfl] at u
    linarith only [u,x.2]
  have hp := lo.trans switch_small
  have k : 0.61 < binEntropy ((1-n.p)*(1/3)) :=
    a.trans_le (binEntropy_strictMonoOn.monotoneOn (by norm_num)
      ⟨by linarith only [hp],by linarith only [n.pos]⟩ (by linarith only [hp]))
  have d := mul_lt_mul_of_pos_left k (sub_pos.mpr (full_unit n).2)
  unfold Priority.left
  rcases le_total n.p 0.06 with l|l
  · have v := binEntropy_strictMonoOn.monotoneOn
      ⟨n.pos.le,by linarith only [hp]⟩ (by norm_num) l
    have e : 0 ≤ binEntropy (n.p*(1/3)) :=
      binEntropy_nonneg (by linarith only [n.pos]) (by linarith only [hp])
    linarith only [v,b,full_below n,e,d,f]
  have v : binEntropy 0.02 ≤ binEntropy (n.p*(1/3)) :=
    binEntropy_strictMonoOn.monotoneOn (by norm_num)
      ⟨by linarith only [l],by linarith only [hp]⟩ (by linarith only [l])
  linarith only [t,c,v,d,f]

theorem early_small : early n (Dialogue.value n) < 1/3 := by
  rcases le_or_gt n.p switchNoise.p with l|h
  · rw [(full_iff n).mpr l,early_full]
    have i : short n < 1 := (short_small n (l.trans switch_small)).2.trans (by norm_num)
    rcases lt_trichotomy (short n) (1/3) with a|e|g
    · exact a
    · exact (before_third n l).ne (by rw [← e,short_eq]) |>.elim
    have u := left_between n (full_unit n).2.le (by norm_num) g i
    rw [short_eq,← full_eq] at u
    exact (u.not_ge (le_min (before_third n l).le le_rfl)).elim
  obtain ⟨q,r,p⟩ := pin_of_strict n (after h)
  exact p.early_eq.trans_lt p.second_small

theorem target : Target n (firstMark n (Dialogue.value n)) (early n (Dialogue.value n)) := by
  have h := value_mem n
  have a := first_price n h
  have b := (early_least n h).1
  have p := first_pos n (positive n)
  have c := (early_small n).le
  have y : 0 < early n (Dialogue.value n) := by
    apply b.1.1.lt_of_ne
    intro e
    have z := b.2
    rw [← e] at z
    exact (positive n).ne (by simpa [Priority.left] using z)
  have j := value_info n
  rw [disclosure_eq n h] at j
  refine ⟨p,?_,c,a.2,b.2,h.2.trans (first_price_cap n h),
    sub_nonpos.mp (j.trans_le (min_le_left _ _))⟩
  by_contra! le
  have d := full_forces n (Ico_subset_Icc_self a.1) (a.2.trans_le h.2)
  have k := (Diagonal.side_rises n).monotoneOn
    ⟨y.le,le.trans (d.trans (full_mem n).2.le)⟩ ⟨p.le,d.trans (full_mem n).2.le⟩ le
  exact (discount n p ⟨y,b.1.2⟩).not_ge (k.trans_eq (a.2.trans b.2.symm))

end Rati.Condensation.NoisyParity.Masks.Interactive
