/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueGap

/-!
# Rational tests without inverting the price curves
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Priority.Diagonal TwoReader

variable (n : Noise) {q r : ℝ}

/-- To bound both unknown rates above, overpay for the first mark
and overpay again for the reply. -/
theorem negative_test (small : n.p ≤ 1 / 10)
    (hq : q ∈ Icc (0 : ℝ) (1 / 2)) (hr : r ∈ Icc (0 : ℝ) 1)
    (b : Priority.left n.p q 1 < side n.p q)
    (a : side n.p q < Priority.left n.p q r) (j : side n.p q < joint n.p q r) :
    gap n < 0 := by
  have x := Ioo_subset_Icc_self (full_mem n)
  have p : fullRate n ≤ q := by
    by_contra! lt
    exact b.not_ge (((side_rises n).monotoneOn hq x lt.le).trans (full_le n lt.le))
  have u : fullPrice n ≤ side n.p q := (side_rises n).monotoneOn x hq p
  have v : short n ≤ r := by
    by_contra! lt
    have s := left_between n (full_unit n).2.le hr.1 lt
      ((short_small n small).2.trans (by norm_num))
    rw [short_eq,← full_eq] at s
    exact s.not_ge (le_min (u.trans (a.le.trans (left_anti n p hr))) le_rfl)
  exact sub_neg.mpr ((u.trans_lt j).trans_le (joint_anti n p
    (hq.2.trans (by norm_num)) v hr.2))

/-- The reverse comparison uses a mark just below the unknown
first rate and a reply cheaper than that mark. -/
theorem positive_test (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Ico (0 : ℝ) 1)
    (b : side n.p q < Priority.left n.p q 1)
    (a : Priority.left n.p q r < side n.p q) (j : joint n.p q r < side n.p q) :
    0 < gap n := by
  have p : q ≤ fullRate n := by
    by_contra! lt
    exact lt.not_ge (full_forces n hq
      (b.le.trans ((full_strict n lt).le.trans_eq (full_eq n).symm)))
  have u : side n.p q ≤ fullPrice n :=
    (side_rises n).monotoneOn ⟨hq.1,p.trans (full_mem n).2.le⟩
      (Ioo_subset_Icc_self (full_mem n)) p
  have v := short_bound n hr.2 ((left_anti n p (Ico_subset_Icc_self hr)).trans (a.le.trans u))
  exact sub_pos.mpr ((joint_anti n p (full_unit n).2.le v (short_mem n).2).trans_lt
    (j.trans_le u))

end Rati.Condensation.NoisyParity.Masks.Dialogue
