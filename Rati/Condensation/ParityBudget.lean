/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySilence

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

theorem left_zero (p y : ℝ) : left p 0 y = side p y := by simp [left, side]

/-- The far endpoint lies strictly above all relevant budgets. -/
private theorem full_cost (ha : a < 1) : binEntropy n.p / 2 < left n.p a 1 := by
  simp only [left, mul_one, binEntropy_one_sub]
  linarith only [mul_pos (sub_pos.mpr ha) (binEntropy_pos n.pos (by linarith [n.small]))]

/-- Any point below the budget cap is on the strictly increasing branch.
The other branch of binary entropy cannot introduce a second solution. -/
private theorem rise (ha : a < 1) (hx : 0 ≤ x) (hy : y ≤ 1) (lt : x < y)
    (low : left n.p a x ≤ binEntropy n.p / 2 ∨ left n.p a y ≤ binEntropy n.p / 2) :
    left n.p a x < left n.p a y := by
  have e := (lt.trans_le hy)
  let b := (y-x)/(1-x)
  have pos : 0 < b := div_pos (sub_pos.mpr lt) (sub_pos.mpr e)
  have hi : 0 ≤ 1-b := sub_nonneg.mpr ((div_le_one (sub_pos.mpr e)).mpr (by linarith))
  have eq : (1-b)*x+b = y := by
    have k : b * (1-x) = y-x := div_mul_cancel₀ _ (sub_pos.mpr e).ne'
    linarith
  have move (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      (1-b)*binEntropy (v*x) + b*binEntropy (v*1) ≤ binEntropy (v*y) := by
    rw [mul_one]
    have h := strictConcave_binEntropy.concaveOn.2
      (show v*x ∈ Icc (0 : ℝ) 1 from ⟨mul_nonneg hv.1 hx,
        (mul_le_of_le_one_right hv.1 e.le).trans hv.2⟩) hv hi pos.le (by ring)
    simp only [smul_eq_mul] at h
    rwa [show (1-b)*(v*x)+b*v = v*y by rw [← eq]; ring] at h
  have step : (1-b)*left n.p a x + b*left n.p a 1 ≤ left n.p a y := by
    unfold left
    linarith only [move n.p ⟨n.pos.le,by linarith [n.small]⟩,
      mul_le_mul_of_nonneg_left (move (1-n.p) ⟨by linarith [n.small],by linarith [n.pos]⟩)
        (sub_nonneg.mpr ha.le)]
  rcases low with l | l
  · linarith only [step, mul_lt_mul_of_pos_left (l.trans_lt (full_cost n ha)) pos]
  · by_contra! le
    linarith only [step, mul_le_mul_of_nonneg_left le hi,
      mul_lt_mul_of_pos_left (l.trans_lt (full_cost n ha)) pos]

private theorem compare_cost (ha : a < 1) (hx : x ≤ 1) (hy : 0 ≤ y)
    (low : left n.p a y ≤ binEntropy n.p / 2) (le : left n.p a x ≤ left n.p a y) :
    x ≤ y := le_of_not_gt fun lt => le.not_gt (rise n ha hy hx lt (.inl low))

theorem left_anti {b : ℝ} (hab : a ≤ b) (hy : y ∈ Icc (0 : ℝ) 1) :
    left n.p b y ≤ left n.p a y := by
  have pos : 0 ≤ 1-n.p := by linarith [n.small]
  have h := binEntropy_nonneg (mul_nonneg pos hy.1)
    ((mul_le_of_le_one_right pos hy.2).trans (by linarith [n.pos]))
  unfold left
  linarith only [mul_le_mul_of_nonneg_right hab h]

/-- Largest mark probability affordable after a previous mark of bias a. -/
def fill (t a : ℝ) := sSup {x ∈ Icc (0 : ℝ) 1 | left n.p a x ≤ t}

private theorem fill_eq (ht : t ∈ budgets n) (ha : a < 1) (hx : x ∈ Icc (0 : ℝ) 1)
    (eq : left n.p a x = t) : fill n t a = x := by
  have best : IsGreatest {y ∈ Icc (0 : ℝ) 1 | left n.p a y ≤ t} x :=
    ⟨⟨hx,eq.le⟩, fun _ hy => compare_cost n ha hy.1.2 hx.1 (eq.trans_le ht.2)
      (hy.2.trans_eq eq.symm)⟩
  exact best.csSup_eq

theorem fill_spec (ht : t ∈ budgets n) (ha : a < 1) :
    fill n t a ∈ Ico (0 : ℝ) 1 ∧ left n.p a (fill n t a) = t := by
  have cont : Continuous (left n.p a) := by unfold left; fun_prop
  have far := ht.2.trans_lt (full_cost n ha)
  have lo : left n.p a 0 ≤ t := by simpa [left] using ht.1
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc zero_le_one cont.continuousOn
    (show t ∈ Icc (left n.p a 0) (left n.p a 1) from ⟨lo,far.le⟩)
  rw [fill_eq n ht ha hx eq]
  exact ⟨⟨hx.1,hx.2.lt_of_ne (fun e => far.ne (eq.symm.trans (congrArg _ e)))⟩,eq⟩

theorem fill_le_iff (ht : t ∈ budgets n) (ha : a < 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    fill n t a ≤ x ↔ t ≤ left n.p a x := by
  obtain ⟨h,eq⟩ := fill_spec n ht ha
  have le := eq.trans_le ht.2
  conv_rhs => rw [← eq]
  constructor
  · intro lt
    rcases lt.eq_or_lt with same | lt
    · rw [same]
    · exact (rise n ha h.1 hx.2 lt (.inl le)).le
  · exact fun cost => le_of_not_gt (fun lt => cost.not_gt (rise n ha hx.1 h.2.le lt (.inr le)))

/-- The optimal biases are the first two iterates of one inverse at zero. -/
def firstMark (t : ℝ) := fill n t 0
def secondMark (t : ℝ) := fill n t (firstMark n t)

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
  obtain ⟨hq,bq⟩ := first_spec n ht
  obtain ⟨hr,ar⟩ := second_spec n ht
  rw [← left_zero] at b bq
  have le := compare_cost n zero_lt_one hx.2 hq.1 (bq.trans_le ht.2) (b.trans_eq bq.symm)
  exact ⟨le, compare_cost n hq.2 hy.2 hr.1 (ar.trans_le ht.2)
    ((left_anti n le hy).trans (a.trans_eq ar.symm))⟩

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
