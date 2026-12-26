/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFill

/-!
# Spending a common singleton budget

At budget t, fill the left mark until the right cost is t. Then fill
the right mark until the left cost is t. Both steps invert the same
function. This pair dominates every feasible pair coordinatewise, so
it minimizes the joint cost under the two singleton constraints.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Set

variable (n : Noise) {a t u x y : ℝ}

/-- Only budgets up to the cost of AND are relevant. -/
def budgets := Icc (0 : ℝ) (binEntropy n.p / 2)

theorem budget_pos : 0 < binEntropy n.p / 2 :=
  half_pos (binEntropy_pos n.pos (by linarith [n.small]))

theorem start_mem : 0 ∈ budgets n := left_mem_Icc.mpr (budget_pos n).le
theorem end_mem : binEntropy n.p / 2 ∈ budgets n := right_mem_Icc.mpr (budget_pos n).le

/-- The far endpoint lies strictly above all relevant budgets. -/
private theorem full_cost (ha : a < 1) : binEntropy n.p / 2 < left n.p a 1 := by
  simp only [left, mul_one, binEntropy_one_sub]
  linarith only [mul_pos (sub_pos.mpr ha) (binEntropy_pos n.pos (by linarith [n.small]))]

private theorem fill_eq (ht : t ∈ budgets n) (ha : a < 1) (hx : x ∈ Icc (0 : ℝ) 1)
    (eq : left n.p a x = t) : fill n t a = x :=
  fill_unique n ha.le (ht.2.trans_lt (full_cost n ha)) hx eq

theorem fill_spec (ht : t ∈ budgets n) (ha : a < 1) :
    fill n t a ∈ Ico (0 : ℝ) 1 ∧ left n.p a (fill n t a) = t :=
  fill_below n ha.le ht.1 (ht.2.trans_lt (full_cost n ha))

theorem fill_le_iff (ht : t ∈ budgets n) (ha : a < 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    fill n t a ≤ x ↔ t ≤ left n.p a x := by
  obtain ⟨h,eq⟩ := fill_spec n ht ha
  have le := eq.trans_lt (ht.2.trans_lt (full_cost n ha))
  conv_rhs => rw [← eq]
  constructor
  · intro lt
    rcases lt.eq_or_lt with same | lt
    · rw [same]
    · exact (left_rise n ha.le h.1 hx.2 lt (.inl le)).le
  · exact fun cost => le_of_not_gt fun lt =>
      cost.not_gt (left_rise n ha.le hx.1 h.2.le lt (.inr le))

/-- The optimal biases are the first two iterates of one inverse at zero. -/
def firstMark (t : ℝ) := fill n t 0
def secondMark (t : ℝ) := fill n t (firstMark n t)

/-- For any nonnegative budget, take the largest affordable mark.
At the cost of the full bit this may jump to one. -/
theorem first_greatest (ht : 0 ≤ t) :
    IsGreatest {x ∈ Icc (0 : ℝ) 1 | side n.p x ≤ t} (firstMark n t) := by
  simpa only [firstMark,left_zero] using fill_greatest n ht 0

theorem first_below (ht : 0 ≤ t) (low : t < binEntropy n.p) :
    firstMark n t ∈ Ico (0 : ℝ) 1 ∧ side n.p (firstMark n t) = t := by
  simpa only [firstMark,left_zero] using
    fill_below n zero_le_one ht (by rwa [left_zero,side_one])

theorem first_full (ht : binEntropy n.p ≤ t) : firstMark n t = 1 :=
  fill_one n (a := 0) (by rwa [left_zero,side_one])

theorem first_unique (hx : x ∈ Icc (0 : ℝ) 1) (low : side n.p x < binEntropy n.p) :
    firstMark n (side n.p x) = x :=
  fill_unique n zero_le_one (by rwa [left_zero,side_one]) hx (left_zero _ _)

theorem first_spec (ht : t ∈ budgets n) :
    firstMark n t ∈ Ico (0 : ℝ) 1 ∧ side n.p (firstMark n t) = t := by
  simpa only [firstMark,left_zero] using fill_spec n ht zero_lt_one

theorem second_spec (ht : t ∈ budgets n) :
    secondMark n t ∈ Ico (0 : ℝ) 1 ∧ left n.p (firstMark n t) (secondMark n t) = t :=
  fill_spec n ht (first_spec n ht).1.2

/-- Every feasible pair fits inside the rectangle with this top corner. -/
theorem marks_le (ht : t ∈ budgets n) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (b : side n.p x ≤ t) (a : left n.p x y ≤ t) :
    x ≤ firstMark n t ∧ y ≤ secondMark n t := by
  have le : x ≤ firstMark n t := (first_greatest n ht.1).2 (show x ∈ _ from ⟨hx,b⟩)
  exact ⟨le,(fill_greatest n ht.1 (firstMark n t)).2
    (show y ∈ _ from ⟨hy,(left_anti n le hy).trans a⟩)⟩

theorem first_strict : StrictMonoOn (firstMark n) (budgets n) := by
  intro t ht u hu lt
  obtain ⟨hq,bq⟩ := first_spec n ht
  obtain ⟨hr,ar⟩ := second_spec n ht
  have le := (marks_le n hu (Ico_subset_Icc_self hq) (Ico_subset_Icc_self hr)
    (bq.trans_le lt.le) (ar.trans_le lt.le)).1
  exact le.lt_of_ne fun e => lt.ne (bq.symm.trans ((congrArg (side n.p) e).trans
    (first_spec n hu).2))

theorem second_strict : StrictMonoOn (secondMark n) (budgets n) := by
  intro t ht u hu lt
  obtain ⟨hq,bq⟩ := first_spec n ht
  obtain ⟨hr,ar⟩ := second_spec n ht
  obtain ⟨lx,ly⟩ := marks_le n hu (Ico_subset_Icc_self hq) (Ico_subset_Icc_self hr)
    (bq.trans_le lt.le) (ar.trans_le lt.le)
  refine ly.lt_of_ne fun e => lt.not_ge ?_
  have le := (left_anti n lx (Ico_subset_Icc_self hr)).trans_eq ar
  rwa [e, (second_spec n hu).2] at le

private theorem fill_continuous {X : Type} [TopologicalSpace X] {f g : X → ℝ}
    (cf : Continuous f) (cg : Continuous g) (hf : ∀ x, f x ∈ budgets n) (hg : ∀ x, g x < 1) :
    Continuous (fun x => fill n (f x) (g x)) := by
  let m : X → Icc (0 : ℝ) 1 := fun x =>
    ⟨_, Ico_subset_Icc_self (fill_spec n (hf x) (hg x)).1⟩
  have graph : Function.graph m =
      {w : X × Icc (0 : ℝ) 1 | left n.p (g w.1) w.2 = f w.1} := by
    ext ⟨x,y⟩
    rw [Function.mem_graph, mem_ofPred_eq]
    constructor
    · rintro rfl
      exact (fill_spec n (hf x) (hg x)).2
    · exact fun h => Subtype.ext (fill_eq n (hf x) (hg x) y.2 h)
  have cont : Continuous m := by
    rw [continuous_iff_isClosed_graph, graph]
    exact isClosed_eq (by unfold left; fun_prop) (cf.comp continuous_fst)
  exact cont.subtype_val

theorem first_continuous : ContinuousOn (firstMark n) (budgets n) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact fill_continuous n continuous_subtype_val continuous_const (fun x => x.2)
    (fun _ => zero_lt_one)

theorem second_continuous : ContinuousOn (secondMark n) (budgets n) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact fill_continuous n continuous_subtype_val
    (continuousOn_iff_continuous_domRestrict.mp (first_continuous n))
    (fun x => x.2) (fun x => (first_spec n x.2).1.2)

theorem first_zero : firstMark n 0 = 0 :=
  fill_eq n (start_mem n) zero_lt_one (by simp) (by simp [left])

theorem second_zero : secondMark n 0 = 0 :=
  fill_eq n (start_mem n) (first_spec n (start_mem n)).1.2 (by simp) (by simp [left])

/-- Least joint cost under the two singleton constraints. -/
def remaining (t : ℝ) := joint n.p (firstMark n t) (secondMark n t)

/-- Information either reader has about the balanced message. -/
def balancedInfo (t : ℝ) := entropy n.p (firstMark n t) (secondMark n t) - t

theorem remaining_eq (ht : t ∈ budgets n) :
    remaining n t = log 2 - binEntropy n.p + t - balancedInfo n t := by
  rw [remaining, joint, (first_spec n ht).2, (second_spec n ht).2, balancedInfo]
  ring

theorem remaining_zero : remaining n 0 = log 2 - binEntropy n.p := by
  simp [remaining, first_zero, second_zero, joint, left, side, entropy, second]

theorem remaining_strict : StrictAntiOn (remaining n) (budgets n) := by
  intro t ht u hu lt
  have a := (first_spec n hu).1.2
  have b := (second_spec n ht).1.2
  have low := first_strict n ht hu lt
  have high := second_strict n ht hu lt
  exact (joint_strict_right n a b.le (second_spec n hu).1.2.le high).trans
    (joint_strict_left n b (first_spec n ht).1.2.le a.le low)

/-- Increasing the budget by δ increases each reader's information by
strictly more than δ. This gives uniqueness and a bound on root error. -/
theorem info_growth (ht : t ∈ budgets n) (hu : u ∈ budgets n) (lt : t < u) :
    u - t < balancedInfo n u - balancedInfo n t := by
  linarith only [remaining_strict n ht hu lt, remaining_eq n ht, remaining_eq n hu]

theorem info_strict : StrictMonoOn (balancedInfo n) (budgets n) := by
  intro t ht u hu lt
  linarith only [info_growth n ht hu lt, lt]

theorem info_zero : balancedInfo n 0 = 0 := by
  linarith only [remaining_eq n (start_mem n), remaining_zero n]

theorem info_continuous : ContinuousOn (balancedInfo n) (budgets n) := by
  have f := first_continuous n
  have g := second_continuous n
  unfold balancedInfo entropy second
  fun_prop

theorem remaining_le (ht : t ∈ budgets n) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (b : side n.p x ≤ t) (a : left n.p x y ≤ t) : remaining n t ≤ joint n.p x y := by
  obtain ⟨l,r⟩ := marks_le n ht hx hy b a
  have lt := (first_spec n ht).1.2
  have rt := (second_spec n ht).1.2
  exact ((joint_strict_right n lt).antitoneOn hy.2 rt.le r).trans
    ((joint_strict_left n (r.trans_lt rt)).antitoneOn hx.2 lt.le l)

/-- One scalar comparison decides whether the three costs fit a budget. -/
theorem budget_iff (ht : t ∈ budgets n) :
    (∃ q ∈ Icc (0 : ℝ) 1, ∃ r ∈ Icc (0 : ℝ) 1, cost n.p q r ≤ t) ↔
      log 2 - binEntropy n.p ≤ balancedInfo n t := by
  have eq := remaining_eq n ht
  constructor
  · rintro ⟨q,hq,r,hr,ok⟩
    rw [cost, max_le_iff, max_le_iff] at ok
    linarith only [eq, (remaining_le n ht hq hr ok.1.2 ok.1.1).trans ok.2]
  · intro le
    obtain ⟨hq,b⟩ := first_spec n ht
    obtain ⟨hr,a⟩ := second_spec n ht
    refine ⟨_,Ico_subset_Icc_self hq,_,Ico_subset_Icc_self hr,?_⟩
    rw [cost, a, b, max_self, max_le_iff]
    exact ⟨le_rfl,show remaining n t ≤ t by linarith only [le,eq]⟩

end Rati.Condensation.NoisyParity.Masks.Priority
