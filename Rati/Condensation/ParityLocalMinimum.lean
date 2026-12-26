/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityLocalCosts
import Rati.Condensation.ParityPinning

/-!
# Optimality among all local flag rules

Every ordered pair of local flags is dominated coordinate by coordinate
by ordinary priority on one bit, with a possibly different mask law.
When the pin exists, the minimizing flags are unique up to bit symmetry,
exchanging the last two messages and choices of events at fixed mass.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Local
open Real Set Priority

variable (n : Noise) {a b c d : ℝ}

/-- No cost increases, even if the three budgets differ. -/
def Dominates (p q r a b c d : ℝ) : Prop :=
  Priority.left p q r ≤ follow p a b c d ∧ side p q ≤ single p a b ∧
    joint p q r ≤ residual p a b c d

theorem Dominates.le {p q r : ℝ} (h : Dominates p q r a b c d) :
    Priority.cost p q r ≤ score p a b c d :=
  max_le_max (max_le_max h.1 h.2.1) h.2.2

/-- The silent rectangle supplies the joint bound. -/
theorem small_first (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b ≤ 1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (ht : c + d ≤ 1) :
    Dominates n.p (a+b) (c+d) a b c d := by
  refine ⟨follow_floor n ha hb hs hc hd ht,single_floor n ha hb hs,?_⟩
  exact (rect_minimum n ha hb hs hc hd ht).trans (le_add_of_nonneg_left
    (add_nonneg (rect_nonneg n ha hb zero_le_one zero_le_one)
      (rect_nonneg n (by linarith) (by linarith) hc hd)))

/-- When the first flag is frequent, its own rectangle already costs
at least as much jointly as a one-sided flag of the complementary mass. -/
theorem large_first (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hs : 1 ≤ a + b)
    (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1) :
    Dominates n.p (1-a+(1-b)) 0 a b c d := by
  have ua := sub_nonneg.mpr ha.2
  have ub := sub_nonneg.mpr hb.2
  have w : 1-a+(1-b) ≤ 1 := by linarith
  refine ⟨?_,?_,?_⟩
  · simpa [Priority.left] using follow_nonneg n ha.2 hb.2 hc hd
  · rw [← single_compl n.p a b]
    exact single_floor n ua ub w
  · have h := rect_minimum n ua ub w (le_refl 0) (le_refl 0) (by norm_num)
    simp only [sub_sub_cancel,add_zero,sub_zero] at h
    rw [residual,add_assoc]
    exact h.trans (le_add_of_nonneg_right (add_nonneg (rect_nonneg n ua ub hc.1 hd.1)
      (rect_nonneg n ua ub (sub_nonneg.mpr hc.2) (sub_nonneg.mpr hd.2))))

theorem reduce (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1) :
    ∃ q ∈ Icc (0 : ℝ) 1, ∃ r ∈ Icc (0 : ℝ) 1, Dominates n.p q r a b c d := by
  rcases le_total (a+b) 1 with hs | hs
  · refine ⟨_,⟨add_nonneg ha.1 hb.1,hs⟩,?_⟩
    rcases le_total (c+d) 1 with ht | ht
    · exact ⟨_,⟨add_nonneg hc.1 hd.1,ht⟩,small_first n ha.1 hb.1 hs hc.1 hd.1 ht⟩
    · have u := sub_nonneg.mpr hc.2
      have v := sub_nonneg.mpr hd.2
      have e : 1-c+(1-d) ≤ 1 := by linarith
      refine ⟨_,⟨add_nonneg u v,e⟩,?_⟩
      simpa only [Dominates,follow_compl,residual_compl] using
        small_first n ha.1 hb.1 hs u v e
  · exact ⟨_,⟨add_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2),by linarith⟩,
      0,⟨le_rfl,zero_le_one⟩,large_first n ha hb hs hc hd⟩

theorem pin_le (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1) :
    pinScore n ≤ score n.p a b c d := by
  obtain ⟨q,hq,r,hr,h⟩ := reduce n ha hb hc hd
  exact ((pinScore_minimum n).2 (Or.inr ⟨q,hq,r,hr,rfl⟩)).trans h.le

theorem before (low : n.p < star.p) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1) :
    binEntropy n.p / 2 < score n.p a b c d := by
  obtain ⟨_,hq,_,hr,h⟩ := reduce n ha hb hc hd
  exact (lower_before n low hq hr).trans_le h.le

/-- The first and second flag select one common bit with the given rates. -/
def Aligned (q r a b c d : ℝ) : Prop :=
  (a = 0 ∧ b = q ∧ c = 0 ∧ d = r) ∨ (b = 0 ∧ a = q ∧ d = 0 ∧ c = r)

variable {n} {t : ℝ} (root : Pinned n t)
include root

private theorem aligned_score (h : Aligned (firstMark n t) (secondMark n t) a b c d) :
    score n.p a b c d = t := by
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · rw [score_pure,root.value]
  · rw [score_flip,score_pure,root.value]

private theorem aligned_of_small (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (ht : c + d ≤ 1) (cheap : score n.p a b c d ≤ t) :
    Aligned (firstMark n t) (secondMark n t) a b c d := by
  obtain ⟨qp,qr,r1⟩ := root.biases
  have hs : a + b ≤ 1 := by
    by_contra! high
    have h := large_first n ha hb high.le ⟨hc,by linarith⟩ ⟨hd,by linarith⟩
    have bad := (root.optimal ⟨add_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2),
      by linarith⟩ ⟨le_rfl,zero_le_one⟩).mp (h.le.trans cheap)
    exact (qp.trans qr).ne bad.2
  obtain ⟨e,f⟩ := (root.optimal ⟨add_nonneg ha.1 hb.1,hs⟩ ⟨add_nonneg hc hd,ht⟩).mp
    ((small_first n ha.1 hb.1 hs hc hd ht).le.trans cheap)
  have bad : t < score n.p 0 (firstMark n t) (secondMark n t) 0 := by
    rw [score_opposite,Priority.cost]
    exact (root.costs.2.2.symm.trans_lt
      (joint_lt_opposite n ⟨qp,qr.trans r1⟩ ⟨qp.trans qr,r1⟩)).trans_le (le_max_right _ _)
  have h := (max_le_iff.mp (max_le_iff.mp cheap).1)
  have first : a = 0 ∨ b = 0 := by
    by_contra! ne
    have x := single_strict n (ha.1.lt_of_ne ne.1.symm) (hb.1.lt_of_ne ne.2.symm) hs
    rw [e,root.costs.2.1] at x
    exact x.not_ge h.2
  have last : c = 0 ∨ d = 0 := by
    by_contra! ne
    have x := follow_strict n ha.1 hb.1 (e.trans_lt (qr.trans r1))
      (hc.lt_of_ne ne.1.symm) (hd.lt_of_ne ne.2.symm) ht
    rw [e,f,root.costs.1] at x
    exact x.not_ge h.1
  rcases first with rfl | rfl <;> rcases last with rfl | rfl <;>
    simp only [zero_add,add_zero] at e f
  · exact Or.inl ⟨rfl,e,rfl,f⟩
  · rw [e,f] at cheap
    exact (bad.not_ge cheap).elim
  · rw [e,f,score_flip] at cheap
    exact (bad.not_ge cheap).elim
  · exact Or.inr ⟨rfl,e,rfl,f⟩

/-- At and above the crossing the flags are forced up to flipping both bits
and exchanging the last two outcomes. -/
theorem optimal_iff (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1) :
    score n.p a b c d ≤ t ↔
      Aligned (firstMark n t) (secondMark n t) a b c d ∨
      Aligned (firstMark n t) (secondMark n t) a b (1-c) (1-d) := by
  constructor
  · intro cheap
    rcases le_total (c+d) 1 with h | h
    · exact Or.inl (aligned_of_small root ha hb hc.1 hd.1 h cheap)
    · rw [← score_compl n.p a b c d] at cheap
      exact Or.inr (aligned_of_small root ha hb (sub_nonneg.mpr hc.2)
        (sub_nonneg.mpr hd.2) (by linarith) cheap)
  · rintro (h|h)
    · exact (aligned_score root h).le
    · rw [← score_compl n.p a b c d]
      exact (aligned_score root h).le

end Rati.Condensation.NoisyParity.Masks.Local
