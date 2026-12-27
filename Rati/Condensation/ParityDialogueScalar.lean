/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialoguePhase
import Rati.Condensation.ParityDialogueCurve

/-!
# One scalar equation for the gate and the reply
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority

variable (n : Noise) {t u d : ℝ}

theorem value_mem : value n ∈ allowances n := ⟨(positive n).le,full_cap n⟩

theorem Pin.early_eq {n : Noise} {q r : ℝ} (h : Pin n q r) : early n (value n) = r :=
  early_unique n (value_mem n) (Ioo_subset_Ico_self h.second)
    (by rw [h.first_eq,h.equal,← h.value_eq])

/-- Both transitions are evaluations of the same information test. -/
theorem switch_test :
    disclosure n (fullPrice n) - (log 2 - binEntropy n.p) = gap n := by
  rw [disclosure_eq n (right_mem_Icc.mpr (full_pos n).le),full_first,early_full,gap]

theorem gate_test :
    disclosure n (binEntropy n.p / 2) - (log 2 - binEntropy n.p) = pinning n := by
  rw [disclosure_old n (end_mem n),pinning_eq]

theorem value_info :
    disclosure n (value n) - (log 2 - binEntropy n.p) = min 0 (gap n) := by
  rcases le_or_gt n.p switchNoise.p with lo|hi
  · have e : gap n ≤ 0 := le_of_not_gt fun h => lo.not_gt ((gap_sign n).2.2.mp h)
    rw [(full_iff n).mpr lo,switch_test,min_eq_right e]
  obtain ⟨q,r,p⟩ := pin_of_strict n (after hi)
  rw [disclosure_eq n (value_mem n),p.first_eq,p.early_eq,p.residual,← p.value_eq,
    sub_self,min_eq_left p.gap_nonneg]

theorem le_value_iff (h : t ∈ allowances n) :
    t ≤ value n ↔ disclosure n t ≤ log 2 - binEntropy n.p := by
  constructor
  · intro k
    exact ((disclosure_strict n).monotoneOn h (value_mem n) k).trans
      (sub_nonpos.mp ((value_info n).trans_le (min_le_left _ _)))
  intro k
  by_contra! lt
  have g := gap_pos_of_strict (lt.trans_le h.2)
  have e := value_info n
  rw [min_eq_left g.le,sub_eq_zero] at e
  exact ((disclosure_strict n (value_mem n) h lt).trans_le k).ne e

/-- The same increasing scalar function solves the dialogue at its
natural ceiling and the joint problem at the smaller gate ceiling. -/
def balance (d t : ℝ) := max (t-d) (disclosure n t - (log 2 - binEntropy n.p))

theorem balance_cont (d : ℝ) : ContinuousOn (balance n d) (allowances n) := by
  have h := disclosure_cont n
  unfold balance
  fun_prop

theorem balance_growth (d : ℝ) (a : t ∈ allowances n) (b : u ∈ allowances n) (h : t ≤ u) :
    u - t ≤ balance n d u - balance n d t := by
  rw [le_sub_iff_add_le,balance,balance,add_max]
  have k := disclosure_growth n a b h
  exact max_le_max (by linarith only) (by linarith only [k])

theorem balance_zero (h : d ∈ allowances n) : balance n d (min d (value n)) = 0 := by
  rcases le_total d (value n) with k|k
  · rw [min_eq_left k,balance,sub_self,max_eq_left (sub_nonpos.mpr ((le_value_iff n h).mp k))]
  rw [min_eq_right k,balance,value_info]
  rcases k.eq_or_lt with e|l
  · rw [e,sub_self,max_eq_left (min_le_left _ _)]
  rw [min_eq_left (gap_pos_of_strict (l.trans_le h.2)).le,max_eq_right (sub_nonpos.mpr k)]

/-- An error bound in the units of the answer, valid at a tie and
at either endpoint. -/
theorem balance_error (hd : d ∈ allowances n) (h : t ∈ allowances n) :
    |t - min d (value n)| ≤ |balance n d t| := by
  have m : min d (value n) ∈ allowances n :=
    ⟨le_min hd.1 (positive n).le,(min_le_left _ _).trans hd.2⟩
  rcases le_total t (min d (value n)) with l|l
  · have a := balance_growth n d h m l
    rw [balance_zero n hd,zero_sub] at a
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l)]
    exact a.trans (neg_le_abs _)
  have a := balance_growth n d m h l
  rw [balance_zero n hd,sub_zero] at a
  rw [abs_of_nonneg (sub_nonneg.mpr l)]
  exact a.trans (le_abs_self _)

theorem balance_iff (hd : d ∈ allowances n) (h : t ∈ allowances n) :
    balance n d t = 0 ↔ t = min d (value n) := by
  constructor
  · intro e
    have a := balance_error n hd h
    rw [e,abs_zero] at a
    exact sub_eq_zero.mp (abs_nonpos_iff.mp a)
  rintro rfl
  exact balance_zero n hd

theorem dialogue_root (h : t ∈ allowances n) :
    balance n (fullPrice n) t = 0 ↔ t = value n := by
  rw [balance_iff n (right_mem_Icc.mpr (full_pos n).le) h,min_eq_right (full_cap n)]

theorem gate_root (h : t ∈ allowances n) :
    balance n (binEntropy n.p / 2) t = 0 ↔ t = pinScore n := by
  rw [balance_iff n ⟨(budget_pos n).le,(gate_lt n).le⟩ h,gate_formula]

end Rati.Condensation.NoisyParity.Masks.Dialogue
