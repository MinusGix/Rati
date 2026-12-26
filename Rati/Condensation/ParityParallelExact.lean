/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelMinimum

/-!
# Equality for a pair of mark budgets

On the curved part of the boundary neither local alphabet can have
an extra label. The two marks must be on the same bit.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Local

variable {I J A B : Type} [Fintype I] [Fintype J]
  (n : Noise) (x : Axis I) (y : Axis J)
  {q r : ℝ} {f : I → A} {g : J → B} {a : A} {b : B}

/-- Two labels corresponding to one rate, possibly with one unused. -/
def Pure (x : Axis I) (u : I → Bool) (q : ℝ) : Prop :=
  (rate x u false = 0 ∧ rate x u true = q) ∨
  (rate x u true = 0 ∧ rate x u false = q)

theorem exact_charge (w : width x (miss f a) = q) (unit : q ≤ 1)
    (h : charge n x y f ≤ side n.p q) :
    Pure x (miss f a) q ∧ (∀ i j, f i = f j ↔ miss f a i = miss f a j) := by
  let u := miss f a
  have x0 := (rate_mem x u false).1
  have x1 := (rate_mem x u true).1
  have sum : rate x u false + rate x u true = q := w
  have low := single_floor n x0 x1 (sum.trans_le unit)
  rw [sum,← charge_flag n x y u] at low
  have bound := (refinement n x y (miss_factors f a)).1
  have eq : charge n x y u = charge n x y f := bound.antisymm (h.trans low)
  have finer := (refinement n x y (miss_factors f a)).2.mp eq
  refine ⟨?_,fun _ _ => ⟨fun e => miss_factors f a e,fun e => finer e⟩⟩
  rcases x0.eq_or_lt with l|l
  · exact .inl ⟨l.symm,by change rate x u true = q; linarith only [sum,l]⟩
  rcases x1.eq_or_lt with k|k
  · exact .inr ⟨k.symm,by change rate x u false = q; linarith only [sum,k]⟩
  have lt := single_strict n l k (sum.trans_le unit)
  rw [sum,← charge_flag n x y u,eq] at lt
  exact (lt.not_ge h).elim

/-- Only the same bit can be targeted at both ends of a tight rectangle.
A never-used mark may take either orientation. -/
theorem orientation {u : I → Bool} {v : J → Bool} (hq : q ∈ Ico (0 : ℝ) 1)
    (hr : r ∈ Ico (0 : ℝ) 1) (a : Pure x u q) (b : Pure y v r)
    (h : rect n.p (1 - rate x u false) (1 - rate x u true) (1 - rate y v false)
        (1 - rate y v true) ≤ joint n.p q r) :
    Aligned q r (rate x u false) (rate x u true) (rate y v false) (rate y v true) := by
  have opp (e : joint (1-n.p) q r ≤ joint n.p q r) : q = 0 ∨ r = 0 := by
    by_contra! ne
    exact e.not_gt (joint_lt_opposite n ⟨hq.1.lt_of_ne ne.1.symm,hq.2⟩
      ⟨hr.1.lt_of_ne ne.2.symm,hr.2⟩)
  rcases a with ⟨l,k⟩|⟨l,k⟩ <;> rcases b with ⟨s,t⟩|⟨s,t⟩
  · exact Or.inl ⟨l,k,s,t⟩
  · rw [l,k,s,t,sub_zero,rect_swap,rect_flip,rect_joint,joint_swap (1-n.p)] at h
    rcases opp h with e|e <;> simp [Aligned,l,k,s,t,e]
  · rw [l,k,s,t,sub_zero,rect_flip,rect_joint] at h
    rcases opp h with e|e <;> simp [Aligned,l,k,s,t,e]
  exact Or.inr ⟨l,k,s,t⟩

/-- The two partitions are exactly the tests of one common bit, up
to relabeling. -/
def Tests (x : Axis I) (y : Axis J) (f : I → A) (g : J → B) (q r : ℝ) : Prop :=
  ∃ (u : I → Bool) (v : J → Bool),
    Aligned q r (rate x u false) (rate x u true) (rate y v false) (rate y v true) ∧
    (∀ i j, f i = f j ↔ u i = u j) ∧ (∀ i j, g i = g j ↔ v i = v j)

theorem Tests.costs (h : Tests x y f g q r) :
    tableCosts n x y (send f g) = markCosts n q r := by
  obtain ⟨u,v,h,ef,eg⟩ := h
  refine Eq.trans ?_ (aligned n x y u v h)
  have i := (Axis.table n x y).H_congr (f := send f g) (g := send u v)
    (by simp [send,ef,eg])
  rw [tableCosts,tableCosts,given_left,given_left,given_right,given_right,i,
    charge_congr n x y ef,charge_congr n y x eg]

variable [Finite A] [Finite B]

/-- Recognition once a pair of frequent labels has been selected. -/
theorem tests_of_widths (hq : q ∈ Ico (0 : ℝ) 1) (hr : r ∈ Ico (0 : ℝ) 1)
    (l : width x (miss f a) = q) (k : width y (miss g b) = r)
    (cheap : tableCosts n x y (send f g) ≤ markCosts n q r) :
    Tests x y f g q r := by
  obtain ⟨i,ef⟩ := exact_charge n x y l hq.2.le ((second_cost n x y f g).symm.trans_le cheap.2.1)
  obtain ⟨j,eg⟩ := exact_charge n y x k hr.2.le ((first_cost n x y f g).symm.trans_le cheap.1)
  exact ⟨_,_,orientation n x y hq hr i j ((silent n x y f g a b).trans cheap.2.2),ef,eg⟩

omit [Finite A] [Finite B] in
theorem small_label (a : A) (pop : 1 / 2 ≤ x.marginal.mass f a)
    (cheap : charge n x y f < binEntropy n.p) : width x (miss f a) < 1 := by
  have l : width x (miss f a) ≤ 1 := by rw [miss_mass]; linarith only [pop]
  refine l.lt_of_ne fun e => ?_
  have h := (miss_charge n x y f a l).trans_lt cheap
  rw [e,side_one] at h
  exact lt_irrefl _ h

/-- All record pairs attaining any interior point of the lower boundary. -/
theorem tests_iff (hq : q ∈ Ico (0 : ℝ) 1) (hr : r ∈ Ico (0 : ℝ) 1)
    (l : side n.p q < binEntropy n.p) (k : side n.p r < binEntropy n.p) :
    tableCosts n x y (send f g) ≤ markCosts n q r ↔ Tests x y f g q r := by
  refine ⟨fun c => ?_,fun t => (t.costs n x y).le⟩
  have i : charge n x y f < binEntropy n.p :=
    ((second_cost n x y f g).symm.trans_le c.2.1).trans_lt l
  have j : charge n y x g < binEntropy n.p :=
    ((first_cost n x y f g).symm.trans_le c.1).trans_lt k
  obtain ⟨a,ha⟩ := popular n x y i.le
  obtain ⟨b,hb⟩ := popular n y x j.le
  have u := small_label n x y a ha i
  have v := small_label n y x b hb j
  have t := (reduce_at n x y f g u.le v.le).trans c
  obtain ⟨w,s⟩ := widths n hq hr u v (le_min t.2.1 (t.2.1.trans l.le))
    (le_min t.1 (t.1.trans k.le)) t.2.2
  exact tests_of_widths n x y hq hr w s c

end Rati.Condensation.NoisyParity.Masks.Parallel
