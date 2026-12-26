/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDilution
import Rati.Condensation.ParityPinning

/-!
# The pinning threshold is the unique hardest noise

The score increases strictly up to the threshold. After the
threshold, dilute both announcements to move to any higher noise.
This lowers all three costs and forces both optimal marks to fall.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Set

variable {n m : Noise} {t u q r : ℝ}

/-- At fixed marks, increasing the flip probability can only raise
the singleton costs. This also covers the first test by taking q = 0. -/
theorem left_noise (up : n.p ≤ m.p) (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    left n.p q r ≤ left m.p q r := by
  have lo := mul_nonneg n.pos.le hr.1
  have hi := (mul_le_of_le_one_right (show 0 ≤ 1 - n.p by linarith [n.small]) hr.2).trans
    (by linarith [n.pos] : 1 - n.p ≤ 1)
  have ab := mul_le_mul_of_nonneg_right up hr.1
  have bc := mul_le_mul_of_nonneg_right (show m.p ≤ 1 - n.p by linarith [m.small]) hr.1
  have a := Converse.concentrate (y := (1 - m.p) * r) strictConcave_binEntropy.concaveOn
    lo hi ab bc (by ring)
  have upper : m.p * r ≤ 2⁻¹ := (mul_le_of_le_one_right m.pos.le hr.2).trans
    (by linarith [m.small])
  have b := binEntropy_strictMonoOn.monotoneOn ⟨lo,ab.trans upper⟩ ⟨lo.trans ab,upper⟩ ab
  unfold left
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hq.2),
    mul_le_mul_of_nonneg_left b hq.1]

/-- Even before optimizing, a smaller budget at higher noise cannot
buy larger marks in either coordinate. -/
theorem marks_antitone (up : n.p ≤ m.p) (ht : t ∈ budgets n) (hu : u ∈ budgets m)
    (le : u ≤ t) :
    firstMark m u ≤ firstMark n t ∧ secondMark m u ≤ secondMark n t := by
  obtain ⟨x,b⟩ := first_spec n ht
  obtain ⟨y,a⟩ := second_spec n ht
  have l := left_noise up (q := 0) ⟨le_rfl,zero_le_one⟩ (Ico_subset_Icc_self x)
  have q : firstMark m u ≤ firstMark n t :=
    (fill_le_iff m hu zero_lt_one (Ico_subset_Icc_self x)).mpr
      (le.trans (by rw [left_zero,b] at l; exact l))
  refine ⟨q,(fill_le_iff m hu (first_spec m hu).1.2 (Ico_subset_Icc_self y)).mpr ?_⟩
  exact (le.trans_eq a.symm).trans ((left_noise up (Ico_subset_Icc_self x)
    (Ico_subset_Icc_self y)).trans (left_anti m q (Ico_subset_Icc_self y)))

theorem marks_strict (up : n.p ≤ m.p) (ht : t ∈ budgets n) (hu : u ∈ budgets m)
    (lt : u < t) :
    firstMark m u < firstMark n t ∧ secondMark m u < secondMark n t := by
  have lo := binEntropy_strictMonoOn.monotoneOn ⟨n.pos.le,by linarith [n.small]⟩
    ⟨m.pos.le,by linarith [m.small]⟩ up
  have ht' : t ∈ budgets m := ⟨ht.1,by linarith only [ht.2,lo]⟩
  have bound := marks_antitone up ht ht' le_rfl
  exact ⟨(first_strict m hu ht' lt).trans_le bound.1,
    (second_strict m hu ht' lt).trans_le bound.2⟩

theorem star_ge : 0.15 ≤ star.p :=
  le_trans (by norm_num [pLo]) star.noise.1.le

theorem Pinned.message_small (root : Pinned n t) (lo : star.p ≤ n.p) :
    entropy n.p (firstMark n t) (secondMark n t) < 1 / 2 := by
  have e := root.2
  unfold balancedInfo at e
  have inc := binEntropy_strictMonoOn.monotoneOn (by norm_num)
    ⟨n.pos.le,by linarith [n.small]⟩ (star_ge.trans lo)
  linarith only [e,inc,Dilution.entropy_window.1,Dilution.log_cap,root.1.2]

private theorem fall_of_small (lo : star.p ≤ n.p) (up : n.p < m.p)
    (small : secondMark n (pinScore n) ≤ 0.15) : pinScore m < pinScore n := by
  have root := pinScore_pinned n lo
  obtain ⟨q,lt,_⟩ := root.biases
  obtain ⟨_,hx,_,hy,less⟩ := Dilution.improve (star_ge.trans lo) up ⟨q,lt.le⟩ small
    (root.message_small lo).le
  exact ((pinScore_pinned m (lo.trans up.le)).lower hx hy).trans_lt (less.trans_eq root.value)

theorem crossing_score : pinScore crossingNoise = binEntropy star.p / 2 :=
  pinScore_before crossingNoise le_rfl

theorem crossing_marks :
    firstMark crossingNoise (pinScore crossingNoise) = star.q ∧
    secondMark crossingNoise (pinScore crossingNoise) = star.r := by
  rw [crossing_score]
  exact marks_at_star crossingNoise rfl

/-- The score is largest exactly where the two solutions tie. -/
theorem pinScore_peak (n : Noise) :
    pinScore n ≤ binEntropy star.p / 2 ∧
      (pinScore n = binEntropy star.p / 2 ↔ n.p = star.p) := by
  rcases lt_trichotomy n.p star.p with lo|same|hi
  · have a := binEntropy_strictMonoOn ⟨n.pos.le,by linarith [n.small]⟩
      ⟨by linarith [star.hp.1],by linarith [star.hp.2]⟩ lo
    have h : pinScore n < binEntropy star.p / 2 := by rw [pinScore_before n lo.le]; linarith
    exact ⟨h.le,iff_of_false h.ne lo.ne⟩
  · rw [pinScore_before n same.le,same]
    exact ⟨le_rfl,iff_of_true rfl rfl⟩
  · have small : secondMark crossingNoise (pinScore crossingNoise) ≤ 0.15 := by
      rw [crossing_marks.2]
      linarith only [star.hr.2]
    have h := (fall_of_small (n := crossingNoise) le_rfl hi small).trans_eq crossing_score
    exact ⟨h.le,iff_of_false h.ne hi.ne'⟩

theorem marks_le_star (lo : star.p ≤ n.p) :
    firstMark n (pinScore n) ≤ star.q ∧ secondMark n (pinScore n) ≤ star.r := by
  rw [← crossing_marks.1,← crossing_marks.2]
  exact marks_antitone (n := crossingNoise) lo (pinScore_pinned _ le_rfl).1
    (pinScore_pinned n lo).1 ((pinScore_peak n).1.trans_eq crossing_score.symm)

theorem pinScore_rises (up : n.p < m.p) (hi : m.p ≤ star.p) : pinScore n < pinScore m := by
  rw [pinScore_before n (up.le.trans hi),pinScore_before m hi]
  have a := binEntropy_strictMonoOn ⟨n.pos.le,by linarith [n.small]⟩
    ⟨m.pos.le,by linarith [m.small]⟩ up
  linarith only [a]

/-- The pinning equation has a strictly decreasing solution above
the crossing, despite the increasing singleton costs at fixed marks. -/
theorem pinScore_falls (lo : star.p ≤ n.p) (up : n.p < m.p) : pinScore m < pinScore n :=
  fall_of_small lo up ((marks_le_star lo).2.trans (by linarith only [star.hr.2]))

theorem marks_fall (lo : star.p ≤ n.p) (up : n.p < m.p) :
    firstMark m (pinScore m) < firstMark n (pinScore n) ∧
    secondMark m (pinScore m) < secondMark n (pinScore n) :=
  marks_strict up.le (pinScore_pinned n lo).1 (pinScore_pinned m (lo.trans up.le)).1
    (pinScore_falls lo up)

/-- Uniform surprise cap for every band of the interval proof. -/
theorem pinScore_cap (n : Noise) : 2 * pinScore n < -log (1 - 0.356) := by
  have inc := binEntropy_strictMonoOn.monotoneOn
    ⟨by linarith [star.hp.1],by linarith [star.hp.2]⟩ (by norm_num [pHi]) star.noise.2.le
  linarith only [(pinScore_peak n).1,inc,surprise]

end Rati.Condensation.NoisyParity.Masks.Priority
