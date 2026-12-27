/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueShort

/-!
# A single inverse through the full-reply budget
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority

variable (n : Noise) {t u q : ℝ}

/-- The whole range of equal allowances up to the first full reply. -/
def allowances := Icc (0 : ℝ) (fullPrice n)

/-- The least reply rate spending the allowance. At the upper end
the greatest such rate is one, which can give a discontinuous jump. -/
def early (t : ℝ) :=
  sInf {r ∈ Icc (0 : ℝ) 1 | Priority.left n.p (firstMark n t) r = t}

theorem first_price (h : t ∈ allowances n) :
    firstMark n t ∈ Ico (0 : ℝ) 1 ∧ side n.p (firstMark n t) = t :=
  first_below n h.1 (h.2.trans_lt (full_below n))

theorem first_price_cap (h : t ∈ allowances n) :
    fullPrice n ≤ Priority.left n.p (firstMark n t) 1 :=
  full_le n (full_forces n (Ico_subset_Icc_self (first_price n h).1)
    ((first_price n h).2.trans_le h.2))

theorem early_full : early n (fullPrice n) = short n := by
  rw [early,full_first]
  rfl

theorem early_least (h : t ∈ allowances n) :
    IsLeast {r ∈ Icc (0 : ℝ) 1 | Priority.left n.p (firstMark n t) r = t} (early n t) := by
  rcases h.2.eq_or_lt with e|lt
  · rw [e,early_full,full_first]
    exact short_least n
  have a := (first_price n h).1.2.le
  have k := lt.trans_le (first_price_cap n h)
  obtain ⟨i,e⟩ := fill_below n a h.1 k
  exact (isCompact_Icc.inter_right (isClosed_eq
    (by unfold Priority.left; fun_prop) continuous_const)).isLeast_sInf
    ⟨_,Ico_subset_Icc_self i,e⟩

theorem early_below (ht : 0 ≤ t) (lt : t < fullPrice n) :
    early n t = secondMark n t := by
  have h : t ∈ allowances n := ⟨ht,lt.le⟩
  obtain ⟨i,e⟩ := (early_least n h).1
  exact (fill_unique n (first_price n h).1.2.le (lt.trans_le (first_price_cap n h)) i e).symm

theorem early_unique (h : t ∈ allowances n) (m : q ∈ Ico (0 : ℝ) 1)
    (e : Priority.left n.p (firstMark n t) q = t) : early n t = q := by
  rcases h.2.eq_or_lt with w|lt
  · rw [w,full_first] at e
    rw [w,early_full,short_unique n m e]
  rw [early_below n h.1 lt]
  exact fill_unique n (first_price n h).1.2.le (lt.trans_le (first_price_cap n h))
    (Ico_subset_Icc_self m) e

theorem first_rises : StrictMonoOn (firstMark n) (allowances n) := by
  intro t a u b l
  obtain ⟨i,e⟩ := first_price n a
  have m := (first_greatest n b.1).2 (show firstMark n t ∈ _ from
    ⟨Ico_subset_Icc_self i,e.trans_le l.le⟩)
  exact m.lt_of_ne fun k => l.ne (e.symm.trans ((congrArg _ k).trans (first_price n b).2))

theorem early_rises : StrictMonoOn (early n) (allowances n) := by
  intro t a u b l
  obtain ⟨i,e⟩ := (early_least n a).1
  obtain ⟨j,d⟩ := (early_least n b).1
  have k := ((left_anti n (first_rises n a b l).le i).trans_eq e).trans_lt l
  by_contra! le
  rcases le.eq_or_lt with w|lt
  · rw [← w,d] at k
    exact lt_irrefl _ k
  have r := left_rise n (first_price n b).1.2.le j.1 i.2 lt
    (.inr (k.trans_le (b.2.trans (first_price_cap n b))))
  exact (r.trans k).ne d

theorem early_cap (h : t ∈ allowances n) : early n t ≤ short n :=
  ((early_rises n).monotoneOn h (right_mem_Icc.mpr (full_pos n).le) h.2).trans_eq (early_full n)

end Rati.Condensation.NoisyParity.Masks.Dialogue
