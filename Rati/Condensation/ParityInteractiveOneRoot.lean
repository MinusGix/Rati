/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveSingle
import Rati.Condensation.ParityParallelPivot

/-!
# The one-message price is pinned by complementary binary entropy
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.OneWay
open Real Set Priority Priority.Diagonal Local Parallel TwoReader

variable (n : Noise) {q : ℝ}

/-- Replace the noise entropy by the complementary information in
a fair bit, then return to the probability scale. -/
def dual : Noise := (noise_of_entropy (t := Weak.information n)
  ⟨Weak.info_pos n,sub_lt_self _ (entropy_pos n)⟩).choose

theorem dual_eq : binEntropy (dual n).p = Weak.information n :=
  (noise_of_entropy (t := Weak.information n)
    ⟨Weak.info_pos n,sub_lt_self _ (entropy_pos n)⟩).choose_spec

theorem dual_iff (h : q ∈ Icc (0 : ℝ) (1 / 2)) :
    q = (dual n).p ↔ binEntropy q = Weak.information n := by
  rw [← dual_eq]
  exact ⟨fun e => congrArg _ e,fun e => binEntropy_strictMonoOn.injOn
    ⟨h.1,by linarith only [h.2]⟩ ⟨(dual n).pos.le,by linarith only [(dual n).small]⟩ e⟩

theorem dual_dual : dual (dual n) = n := by
  apply Noise.p_injective
  symm
  rw [dual_iff _ ⟨n.pos.le,n.small.le⟩,Weak.information,dual_eq,Weak.information]
  ring

theorem dual_anti {m : Noise} (up : n.p < m.p) : (dual m).p < (dual n).p := by
  by_contra! e
  have g := Parallel.flip_le e
  rw [dual_eq,dual_eq,Weak.information,Weak.information] at g
  linarith only [g,Parallel.flip_lt up]

/-- The interior one-message candidate. Its output probability
is half of this conditional marking probability. -/
def mark := 2 * (dual n).p

theorem mark_mem : mark n ∈ Ioo (0 : ℝ) 1 := by
  unfold mark
  constructor <;> linarith only [(dual n).pos,(dual n).small]

theorem mark_iff (h : q ∈ Icc (0 : ℝ) 1) :
    q = mark n ↔ binEntropy (q/2) = Weak.information n := by
  rw [← dual_iff n (show q/2 ∈ Icc (0 : ℝ) (1/2) by constructor <;> linarith [h.1,h.2])]
  unfold mark
  constructor <;> intro e <;> linarith only [e]

theorem joint_eq (q : ℝ) :
    joint n.p q 0 = Weak.information n + side n.p q - binEntropy (q/2) := by
  simp [joint,Priority.left,Weak.information,entropy,second,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub]

theorem marked : joint n.p (mark n) 0 = side n.p (mark n) := by
  rw [joint_eq,(mark_iff n (Ioo_subset_Icc_self (mark_mem n))).mp rfl]
  ring

theorem cheaper_than_silence : side n.p (mark n) < Weak.information n := by
  rw [← marked]
  refine (joint_strict_left n zero_lt_one (mem_Iic.mpr zero_le_one)
    (mark_mem n).2.le (mark_mem n).1).trans_eq ?_
  simp [joint_eq,side]

theorem bit : cost n 1 = binEntropy n.p := by
  rw [cost,side_one,joint_one,max_eq_left (entropy_pos n).le]

theorem mark_cost : cost n (mark n) = side n.p (mark n) := by
  rw [cost,marked,max_self]

/-- On either side of the interior crossing, one of the two costs
is strictly larger than the cheaper endpoint candidate. -/
theorem strict (h : q ∈ Ico (0 : ℝ) 1) (e : q ≠ mark n) :
    min (binEntropy n.p) (side n.p (mark n)) < cost n q := by
  rcases lt_or_gt_of_ne e with a|a
  · have j := joint_strict_left n zero_lt_one h.2.le (mark_mem n).2.le a
    simp only [marked] at j
    exact lt_max_of_lt_right ((min_le_right _ _).trans_lt j)
  have i := left_between n zero_le_one (mark_mem n).1.le a h.2
  rw [left_zero,left_zero,left_zero,side_one,min_comm] at i
  exact lt_max_of_lt_left i

/-- The entropy of the one-mark transcript equals the mutual
information of the two bits. A complete bit is the only alternative. -/
theorem formula :
    Interactive.price n 1 = min (binEntropy n.p) (side n.p (mark n)) := by
  apply le_antisymm
  · exact le_min ((upper n (right_mem_Icc.mpr zero_le_one)).trans_eq (bit n))
      ((upper n (Ioo_subset_Icc_self (mark_mem n))).trans_eq (mark_cost n))
  obtain ⟨q,h,e⟩ := (minimum n).1
  rw [← e]
  rcases h.2.eq_or_lt with rfl|k
  · rw [bit]
    exact min_le_left _ _
  by_cases a : q = mark n
  · rw [a,mark_cost]
    exact min_le_right _ _
  exact (strict n ⟨h.1,k⟩ a).le

theorem gain : Interactive.price n 1 < Interactive.price n 0 := by
  rw [formula,silence]
  exact (min_le_right _ _).trans_lt (cheaper_than_silence n)

end Rati.Condensation.NoisyParity.Masks.Interactive.OneWay
