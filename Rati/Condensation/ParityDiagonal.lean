/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityTrialMove

/-!
# Using the same mark probability twice

The left singleton is automatically cheaper. Invert the right
singleton once and compare the joint excess with the trial budget.
This solves the equal-mark problem including the gate option.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Diagonal
open Real Set

variable (n : Noise) {t u q r : ℝ}

/-- Spend a budget on the first flag, then use that same mark again.
The other singleton fits automatically. -/
def jointAt (t : ℝ) := joint n.p (firstMark n t) (firstMark n t)

theorem jointAt_zero : jointAt n 0 = log 2 - binEntropy n.p := by
  simp [jointAt,first_zero,joint,left,side,entropy,second]

theorem jointAt_strict : StrictAntiOn (jointAt n) (budgets n) := by
  intro t ht u hu lt
  have x := (first_spec n ht).1.2
  have y := (first_spec n hu).1.2
  have le := first_strict n ht hu lt
  exact (joint_strict_right n y x.le y.le le).trans (joint_strict_left n x x.le y.le le)

theorem continuous_jointAt : ContinuousOn (jointAt n) (budgets n) := by
  have h := first_continuous n
  unfold jointAt joint entropy second side left
  fun_prop

theorem cost_eq (hq : q ∈ Icc (0 : ℝ) 1) :
    cost n.p q q = max (side n.p q) (joint n.p q q) := by
  rw [cost,max_eq_right ((left_anti n hq.1 hq).trans_eq (left_zero _ _))]

theorem cost_at (ht : t ∈ budgets n) :
    cost n.p (firstMark n t) (firstMark n t) = max t (jointAt n t) := by
  obtain ⟨hq,e⟩ := first_spec n ht
  rw [cost_eq n (Ico_subset_Icc_self hq),e,jointAt]

theorem first_le_iff (ht : t ∈ budgets n) (hq : q ∈ Icc (0 : ℝ) 1) :
    firstMark n t ≤ q ↔ t ≤ side n.p q := by
  rw [firstMark,fill_le_iff n ht zero_lt_one hq,left_zero]

theorem le_first (ht : t ∈ budgets n) (hq : q ∈ Icc (0 : ℝ) 1)
    (h : side n.p q ≤ t) : q ≤ firstMark n t :=
  (marks_le n ht hq ⟨le_rfl,zero_le_one⟩ h (by simpa [left] using ht.1)).1

theorem joint_lower (ht : t ∈ budgets n) (a : q ≤ firstMark n t) (b : r ≤ firstMark n t) :
    jointAt n t ≤ joint n.p q r := by
  have x := (first_spec n ht).1.2
  exact ((joint_strict_right n x).antitoneOn (b.trans x.le) x.le b).trans
    ((joint_strict_left n (b.trans_lt x)).antitoneOn (a.trans x.le) x.le a)

/-- A single scalar residual with a unique zero. -/
def residual (t : ℝ) := t - min (binEntropy n.p / 2) (jointAt n t)

theorem residual_strict : StrictMonoOn (residual n) (budgets n) := by
  intro t ht u hu lt
  have h := min_le_min_left (binEntropy n.p / 2) ((jointAt_strict n ht hu lt).le)
  unfold residual
  linarith only [lt,h]

theorem residual_start : residual n 0 < 0 := by
  rw [residual,jointAt_zero,zero_sub,neg_lt_zero]
  exact lt_min (budget_pos n) (sub_pos.mpr
    (binEntropy_lt_log_two.mpr (by linarith [n.small])))

theorem exists_root : ∃! t, t ∈ budgets n ∧ residual n t = 0 := by
  have cont : ContinuousOn (residual n) (budgets n) :=
    continuousOn_id.sub (continuousOn_const.inf (continuous_jointAt n))
  have last : 0 ≤ residual n (binEntropy n.p / 2) :=
    sub_nonneg.mpr (min_le_left _ _)
  obtain ⟨t,h,e⟩ := intermediate_value_Icc (budget_pos n).le cont ⟨(residual_start n).le,last⟩
  exact ⟨t,⟨h,e⟩,fun u k => (residual_strict n).injOn k.1 h (k.2.trans e.symm)⟩

def value := (exists_root n).exists.choose

theorem mem : value n ∈ budgets n := (exists_root n).exists.choose_spec.1

theorem fixed : value n = min (binEntropy n.p / 2) (jointAt n (value n)) :=
  sub_eq_zero.mp (exists_root n).exists.choose_spec.2

theorem pos : 0 < value n :=
  ((residual_strict n).lt_iff_lt (start_mem n) (mem n)).mp
    ((residual_start n).trans_eq (exists_root n).exists.choose_spec.2.symm)

/-- The comparison works even before the equal flags help. -/
theorem le_value (ht : t ∈ budgets n) : t ≤ value n ↔ t ≤ jointAt n t := by
  rw [← (residual_strict n).le_iff_le ht (mem n),
    show residual n (value n) = 0 from (exists_root n).exists.choose_spec.2,
    residual,sub_nonpos,le_min_iff,and_iff_right ht.2]

theorem value_lt (ht : t ∈ budgets n) : value n < t ↔ jointAt n t < t :=
  lt_iff_lt_of_le_iff_le (le_value n ht)

theorem le_target : value n ≤ n.target := by
  have low := (le_value n (mem n)).mp le_rfl
  refine le_min (mem n).2 ((low.trans ((jointAt_strict n).antitoneOn
    (start_mem n) (mem n) (mem n).1)).trans_eq (jointAt_zero n))

theorem lower (hq : q ∈ Icc (0 : ℝ) 1) : value n ≤ cost n.p q q := by
  rw [cost_eq n hq]
  rcases le_total (value n) (side n.p q) with high|low
  · exact le_max_of_le_left high
  have le := le_first n (mem n) hq low
  exact le_max_of_le_right (((le_value n (mem n)).mp le_rfl).trans
    (joint_lower n (mem n) le le))

theorem at_value (lt : value n < binEntropy n.p / 2) :
    cost n.p (firstMark n (value n)) (firstMark n (value n)) = value n := by
  have e : jointAt n (value n) = value n := by
    have h := fixed n
    rcases le_total (jointAt n (value n)) (binEntropy n.p / 2) with low|high
    · exact ((min_eq_right low).symm.trans h.symm)
    exact (lt.ne (h.trans (min_eq_left high))).elim
  rw [cost_at n (mem n),e,max_self]

end Rati.Condensation.NoisyParity.Masks.Priority.Diagonal
