/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueBest
import Rati.Condensation.ParityParallelPivot

/-!
# A partial reply remains useful at higher noise
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Priority.Diagonal TwoReader

variable {n m : Noise} {x y : ℝ}

/-- If a partial answer beats a full reply, it still does when
the first mark becomes more frequent. -/
theorem discount_persists (n : Noise) {a : ℝ} (ha : a ≤ 1) (h : x ≤ a)
    (hy : y ∈ Ico (0 : ℝ) 1) (k : Priority.left n.p x y < Priority.left n.p x 1) :
    Priority.left n.p a y < Priority.left n.p a 1 := by
  have u : binEntropy (n.p * y) < binEntropy n.p := by
    have lt := mul_lt_of_lt_one_right n.pos hy.2
    exact binEntropy_strictMonoOn ⟨mul_nonneg n.pos.le hy.1,by linarith only [lt,n.small]⟩
      ⟨n.pos.le,by linarith only [n.small]⟩ lt
  simp only [Priority.left,mul_one,binEntropy_one_sub] at k ⊢
  rcases le_total (binEntropy ((1-n.p)*y)) (binEntropy n.p) with w|w
  · linarith only [u,mul_le_mul_of_nonneg_left w (sub_nonneg.mpr ha)]
  linarith only [k,mul_le_mul_of_nonneg_left w (sub_nonneg.mpr h)]

theorem full_rate_strict (up : n.p < m.p) : fullRate n < fullRate m := by
  have a := Ioo_subset_Icc_self (full_mem n)
  have b := (carry_trial up.le a a).2.2.1
  have c := full_eq n
  have h : side m.p (fullRate n) < Priority.left m.p (fullRate n) 1 := by
    rw [bit_reply] at c ⊢
    unfold fullPrice at c
    nlinarith only [a.2,Parallel.flip_lt up,c,b]
  by_contra! le
  have u := (side_rises m).monotoneOn (Ioo_subset_Icc_self (full_mem m)) a le
  exact h.not_ge ((left_anti m le (right_mem_Icc.mpr zero_le_one)).trans
    ((full_eq m).symm.trans_le u))

theorem full_price_strict (up : n.p < m.p) : fullPrice n < fullPrice m :=
  (Parallel.side_mono up.le (Ioo_subset_Icc_self (full_unit n))).trans_lt
    (side_rises m (Ioo_subset_Icc_self (full_mem n)) (Ioo_subset_Icc_self (full_mem m))
      (full_rate_strict up))

/-- Transport a reply with the same marginal announcement probability.
At higher noise its relative discount becomes strict, even after
moving the first mark to the new full-reply balance. -/
theorem carry_reply (up : n.p < m.p) (hy : y ∈ Icc (0 : ℝ) (1 / 2))
    (a : Priority.left n.p (fullRate n) y ≤ fullPrice n) :
    ∃ z ∈ Icc (0 : ℝ) y, Priority.left m.p (fullRate m) z < fullPrice m ∧
      joint m.p (fullRate m) z ≤ joint n.p (fullRate n) y := by
  have x := Ioo_subset_Icc_self (full_mem n)
  obtain ⟨hz,le,_,j⟩ := carry_trial up.le x hy
  have k := full_rate_strict up
  have d := Parallel.flip_lt up
  have h : 1 / 2 < 1 - fullRate n / 2 := by linarith only [x.2]
  refine ⟨_,hz,?_,?_⟩
  · rw [full_eq n,bit_reply] at a
    rw [full_eq m]
    apply discount_persists m (full_unit m).2.le k.le
      ⟨hz.1,by linarith only [hz.2,hy.2]⟩
    rw [bit_reply]
    linarith only [a,le,mul_lt_mul_of_pos_right (hy.2.trans_lt h) (sub_pos.mpr d)]
  refine (joint_anti m k.le (full_unit m).2.le le_rfl
    (hz.2.trans (hy.2.trans (by norm_num)))).trans ?_
  exact sub_nonpos.mp (j.trans (mul_nonpos_of_nonpos_of_nonneg
    (by linarith only [x.2,hy.2]) (sub_nonneg.mpr d.le)))

theorem carry_improves (up : n.p < m.p) (hy : y ∈ Icc (0 : ℝ) (1 / 2))
    (a : Priority.left n.p (fullRate n) y ≤ fullPrice n)
    (k : joint n.p (fullRate n) y ≤ fullPrice n) :
    value m < fullPrice m := by
  obtain ⟨z,hz,b,j⟩ := carry_reply up hy a
  exact slack_reply m (full_unit m) ⟨hz.1,by linarith only [hz.2,hy.2]⟩ (full_below m)
    le_rfl b (j.trans (k.trans (full_price_strict up).le))

end Rati.Condensation.NoisyParity.Masks.Dialogue
