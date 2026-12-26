/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySymmetricRoot

/-!
# Compare the symmetric pin to one agreement cell

Solve for the equal information point before applying the gate
cutoff. The value is the lower of two costs. The changeover is
exactly where those costs coincide.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Diagonal
open Real Set

variable (n : Noise) {q : ℝ}

theorem balanced_joint : joint n.p (balanced n) (balanced n) = side n.p (balanced n) :=
  (sub_eq_zero.mp (balanced_zero n)).symm

theorem unique_balance :
    ∃! q, q ∈ Icc (0 : ℝ) 1 ∧ joint n.p q q = side n.p q := by
  have h := balanced_mem n
  exact ⟨balanced n,⟨⟨h.1.le,by linarith only [h.2]⟩,balanced_joint n⟩,fun _ b =>
    (balance_sign n b.1).2.1.mp (sub_eq_zero.mpr b.2.symm)⟩

theorem balance_eq (high : crossing.p ≤ n.p) : balanced n = bias n :=
  ((balance_sign n (Ioo_subset_Icc_self (bias_mem n))).2.1.mp
    (sub_eq_zero.mpr ((side_bias n).trans (joint_bias n high).symm))).symm

theorem gate_bound (low : n.p ≤ crossing.p) : value n = binEntropy n.p / 2 := by
  rw [← side_bias,bias_before n low,(gateMark_spec n).2]

theorem balance_eq_iff : balanced n = bias n ↔ crossing.p ≤ n.p := by
  refine ⟨fun e => ?_,balance_eq n⟩
  by_contra! lt
  have u := balanced_zero n
  rw [imbalance,e,side_bias,gate_bound n lt.le,bias_before n lt.le] at u
  exact lt.ne ((unique n).mp u ▸ rfl)

theorem balance_cost :
    value n = min (binEntropy n.p / 2) (side n.p (balanced n)) := by
  rcases le_or_gt crossing.p n.p with high|low
  · rw [balance_eq n high,side_bias,min_eq_right (mem n).2]
  have lift : bias n < balanced n := by
    have a : 0 ≤ pinning n → False := by
      intro h
      rcases h.eq_or_lt with e|l
      · exact low.ne ((unique n).mp e.symm ▸ rfl)
      exact low.not_ge ((sign n).mp l).le
    apply (balance_sign n (Ioo_subset_Icc_self (bias_mem n))).1.mp
    rw [imbalance,side_bias,gate_bound n low.le,bias_before n low.le]
    exact lt_of_not_ge a
  have b := balanced_mem n
  have a := (above n ⟨b.1.le,by linarith only [b.2]⟩ lift).1
  rw [gate_bound n low.le] at a ⊢
  exact (min_eq_left a.le).symm

/-- The information equation for the priority message does not
require a separate entropy budget hypothesis. -/
theorem priority_balance_iff {U : Type} [Fintype U] (μ : Law U) (u : U → Bool) :
    let ρ := law n μ μ
    let s := priority u u
    ρ.H s - ρ.given s (obs false) = TwoReader.info ρ obs ↔ μ.mass u true = balanced n := by
  dsimp only
  rw [H_eq,given_left,info_eq,← (balance_sign n (unit_mass μ u)).2.1,imbalance,joint]
  constructor <;> intro h <;> linarith only [h]

end Rati.Condensation.NoisyParity.Masks.Priority.Diagonal
