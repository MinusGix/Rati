/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySilence

/-!
# The greatest affordable mark at any singleton budget

The cost curve need not be increasing on the whole unit interval.
Below its value at one the inverse is unique. At or above that value
the full mark is affordable, even if some intermediate marks are not.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Set

variable (n : Noise) {a x y t : ℝ}

theorem left_zero (p y : ℝ) : left p 0 y = side p y := by simp [left, side]

theorem side_one (p : ℝ) : side p 1 = binEntropy p := by simp [side]

theorem left_anti {b : ℝ} (hab : a ≤ b) (hy : y ∈ Icc (0 : ℝ) 1) :
    left n.p b y ≤ left n.p a y := by
  have pos : 0 ≤ 1-n.p := by linarith [n.small]
  have h := binEntropy_nonneg (mul_nonneg pos hy.1)
    ((mul_le_of_le_one_right pos hy.2).trans (by linarith [n.pos]))
  unfold left
  linarith only [mul_le_mul_of_nonneg_right hab h]

/-- Largest mark probability affordable after a previous mark of bias a. -/
def fill (t a : ℝ) := sSup {x ∈ Icc (0 : ℝ) 1 | left n.p a x ≤ t}

/-- Every interior point lies strictly above the smaller endpoint cost. -/
theorem left_between (ha : a ≤ 1) (hx : 0 ≤ x) (lt : x < y) (hy : y < 1) :
    min (left n.p a x) (left n.p a 1) < left n.p a y := by
  have mem : y ∈ openSegment ℝ x 1 := by
    rw [openSegment_eq_Ioo (lt.trans hy)]
    exact ⟨lt,hy⟩
  obtain ⟨u,v,hu,hv,hs,e⟩ := mem
  simp only [smul_eq_mul,mul_one] at e
  have step {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) :
      u*binEntropy (p*x) + v*binEntropy (p*1) < binEntropy (p*y) := by
    have h := mul_lt_of_lt_one_right hp.1 (lt.trans hy)
    have k := strictConcave_binEntropy.2
      (show p*x ∈ Icc (0 : ℝ) 1 from ⟨mul_nonneg hp.1.le hx,h.le.trans hp.2⟩)
      (Ioc_subset_Icc_self hp) h.ne hu hv hs
    simp only [smul_eq_mul] at k
    rwa [mul_one,show p*y = u*(p*x)+v*p by rw [← e]; ring]
  have b : u*left n.p a x + v*left n.p a 1 < left n.p a y := by
    unfold left
    linarith only [step (p := n.p) ⟨n.pos,by linarith [n.small]⟩,
      mul_le_mul_of_nonneg_left
        (step (p := 1-n.p) ⟨by linarith [n.small],sub_le_self _ n.pos.le⟩).le
        (sub_nonneg.mpr ha)]
  let m := min (left n.p a x) (left n.p a 1)
  exact lt_of_le_of_lt (calc
    m = u*m+v*m := by rw [← add_mul,hs,one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hu.le)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hv.le)) b

theorem left_rise (ha : a ≤ 1) (hx : 0 ≤ x) (hy : y ≤ 1) (lt : x < y)
    (low : left n.p a x < left n.p a 1 ∨ left n.p a y < left n.p a 1) :
    left n.p a x < left n.p a y := by
  rcases hy.eq_or_lt with rfl|hi
  · exact low.resolve_right (lt_irrefl _)
  have m := left_between n ha hx lt hi
  rcases low with h|h
  · rwa [min_eq_left h.le] at m
  exact (min_lt_iff.mp m).resolve_right h.not_gt

/-- The supremum is attained even for a budget allowing the entire mark. -/
theorem fill_greatest (ht : 0 ≤ t) (a : ℝ) :
    IsGreatest {x ∈ Icc (0 : ℝ) 1 | left n.p a x ≤ t} (fill n t a) := by
  have cont : Continuous (left n.p a) := by unfold left; fun_prop
  have c : IsCompact {x ∈ Icc (0 : ℝ) 1 | left n.p a x ≤ t} :=
    isCompact_Icc.inter_right (isClosed_le cont continuous_const)
  exact c.isGreatest_sSup ⟨0,by simp,by simpa [left] using ht⟩

theorem fill_one (h : left n.p a 1 ≤ t) : fill n t a = 1 := by
  have g : IsGreatest {x ∈ Icc (0 : ℝ) 1 | left n.p a x ≤ t} 1 :=
    ⟨⟨by simp,h⟩,fun _ hy => hy.1.2⟩
  exact g.csSup_eq

theorem fill_unique (ha : a ≤ 1) (low : t < left n.p a 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (eq : left n.p a x = t) : fill n t a = x := by
  have g : IsGreatest {y ∈ Icc (0 : ℝ) 1 | left n.p a y ≤ t} x := by
    refine ⟨⟨hx,eq.le⟩,fun y hy => le_of_not_gt fun lt => ?_⟩
    exact hy.2.not_gt (eq.symm.trans_lt (left_rise n ha hx.1 hy.1.2 lt (.inr (hy.2.trans_lt low))))
  exact g.csSup_eq

theorem fill_below (ha : a ≤ 1) (ht : 0 ≤ t) (low : t < left n.p a 1) :
    fill n t a ∈ Ico (0 : ℝ) 1 ∧ left n.p a (fill n t a) = t := by
  have cont : Continuous (left n.p a) := by unfold left; fun_prop
  have lo : left n.p a 0 ≤ t := by simpa [left] using ht
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc zero_le_one cont.continuousOn
    (show t ∈ Icc (left n.p a 0) (left n.p a 1) from ⟨lo,low.le⟩)
  rw [fill_unique n ha low hx eq]
  exact ⟨⟨hx.1,hx.2.lt_of_ne (fun e => low.ne (eq.symm.trans (congrArg _ e)))⟩,eq⟩

/-- The residual information also decreases weakly up to the edges. -/
theorem joint_anti {q r : ℝ} (l : x ≤ q) (le : q ≤ 1) (h : y ≤ r) (he : r ≤ 1) :
    joint n.p q r ≤ joint n.p x y := by
  calc
    _ ≤ joint n.p x r := by
      rcases he.eq_or_lt with e|p
      · rw [e,joint_swap,joint_one,joint_swap,joint_one]
      exact (joint_strict_left n p).antitoneOn (l.trans le) le l
    _ ≤ _ := by
      rcases (l.trans le).eq_or_lt with e|p
      · rw [e,joint_one,joint_one]
      exact (joint_strict_right n p).antitoneOn (h.trans he) he h

end Rati.Condensation.NoisyParity.Masks.Priority
