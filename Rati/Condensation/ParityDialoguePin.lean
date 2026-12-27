/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueFull

/-!
# An interior optimum from three equal prices
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Priority.Diagonal TwoReader

/-- All three prices agree, and using a full reply would not be
cheaper. The last condition selects the economically relevant root
even when the reply's conditional entropy is nonmonotone. -/
structure Pin (n : Noise) (q r : ℝ) : Prop where
  first : q ∈ Ioo (0 : ℝ) 1
  second : r ∈ Ioo (0 : ℝ) 1
  equal : Priority.left n.p q r = side n.p q
  residual : joint n.p q r = side n.p q
  full : side n.p q ≤ Priority.left n.p q 1

namespace Pin
variable {n : Noise} {q r x y : ℝ} (h : Pin n q r)
include h

theorem bound : q ≤ fullRate n := by
  by_contra! lt
  exact lt.not_ge (full_forces n (Ioo_subset_Icc_self h.first)
    (h.full.trans ((full_strict n lt).le.trans_eq (full_eq n).symm)))

theorem below : side n.p q < binEntropy n.p :=
  h.full.trans_lt ((full_strict n h.first.1).trans_eq ((left_zero _ _).trans (side_one _)))

theorem cost : Priority.cost n.p q r = side n.p q := by
  rw [Priority.cost,h.equal,h.residual,max_self,max_self]

/-- A lower price would require both marks to shrink. The silent
rectangle would then exceed even the original joint budget. -/
theorem rules_out (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (a : side n.p x < side n.p q) (b : Priority.left n.p x y < side n.p q) :
    side n.p q < joint n.p x y := by
  have u : x ≤ q := ((first_greatest n
    (Parallel.side_nn n (Ioo_subset_Icc_self h.first))).2 (show x ∈ _ from ⟨hx,a.le⟩)).trans_eq
      (first_unique n (Ioo_subset_Icc_self h.first) h.below)
  have v : y ≤ r := by
    by_contra! l
    have s := (left_anti n u hy).trans_lt b
    exact s.not_ge (h.equal.symm.trans_le (left_rise n h.first.2.le h.second.1.le
      hy.2 l (.inr (s.trans_le h.full))).le)
  have p := u.lt_of_ne (fun e => a.ne (congrArg _ e))
  rw [← h.residual]
  exact (joint_strict_left n h.second.2 hx.2 h.first.2.le p).trans_le
    (joint_anti n le_rfl hx.2 v h.second.2.le)

theorem value_eq : value n = side n.p q := by
  refine ((lower_marks n (Ioo_subset_Icc_self h.first) (Ioo_subset_Icc_self h.second)).trans_eq
    h.cost).antisymm (le_of_not_gt ?_)
  intro lt
  obtain ⟨x,hx,y,hy,e⟩ := value_marks n
  rw [← e,Priority.cost,max_lt_iff,max_lt_iff] at lt
  exact (h.rules_out hx hy lt.1.2 lt.1.1).not_ge lt.2.le

theorem first_eq : firstMark n (value n) = q := by
  rw [h.value_eq,first_unique n (Ioo_subset_Icc_self h.first) h.below]

theorem unique (k : Pin n x y) : q = x ∧ r = y := by
  have e := h.first_eq.symm.trans k.first_eq
  subst x
  exact ⟨rfl,(joint_strict_right n h.first.2).injOn h.second.2.le k.second.2.le
    (h.residual.trans k.residual.symm)⟩

theorem ordered : q < r := by
  by_contra! le
  have k := (side_rises n).monotoneOn
    ⟨h.second.1.le,le.trans (h.bound.trans (full_mem n).2.le)⟩
    ⟨h.first.1.le,h.bound.trans (full_mem n).2.le⟩ le
  exact (discount n h.first.1 (Ioo_subset_Ioc_self h.second)).not_ge (k.trans_eq h.equal.symm)

end Pin

end Rati.Condensation.NoisyParity.Masks.Dialogue
