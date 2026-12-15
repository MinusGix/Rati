/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.Sensing

/-!
# How much can a visible record save?

For a full table of independent Boolean wires, a b-bit record and d adaptive
unit-cost probes can recover at most b(d+1) wires whose own price exceeds d.
Which wires are expensive may itself depend on the record.
-/

@[expose] public section

namespace Rati.Physics.Experiment

variable {I E M : Type} (X : Experiment I E Bool)

/-- Every wire outside K has already been fixed on this set of contexts. -/
private def FixedOutside (K : Finset I) (F : Finset E) : Prop :=
  ∀ j ∉ K, ∀ x ∈ F, ∀ y ∈ F, X.run j x = X.run j y

private theorem fixed_card (inj : Function.Injective X.response)
    {K : Finset I} {F : Finset E} (fixed : X.FixedOutside K F) :
    F.card ≤ 2 ^ K.card := by
  classical
  let f : ↥F → ↥K → Bool := fun x j => X.run j x
  have hf : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    apply inj
    funext j
    by_cases hj : j ∈ K
    · exact congrFun eq ⟨j, hj⟩
    · exact fixed j hj x x.property y y.property
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hf

/-- Follow a majority branch on every fresh probe. A terminal answer
fixes one more wire without any additional loss of contexts. -/
private theorem recover_step {K : Finset I} {F : Finset E} {b d : ℕ}
    (fixed : X.FixedOutside K F) (large : 2 ^ K.card ≤ 2 ^ b * F.card)
    {i : I} (hi : i ∈ K) (price : I → ℕ) (pos : ∀ j, 1 ≤ price j) (costly : d < price i)
    (t : Test I Bool Bool)
    (ok : ∀ x ∈ F, X.conduct x t = X.run i x ∧ X.spent price x t ≤ d) :
    ∃ B : Finset E, B ⊆ F ∧ ∃ R : Finset I, X.FixedOutside R B ∧
      K.card ≤ R.card + (d + 1) ∧ 2 ^ (R.card + 1) ≤ 2 ^ b * B.card := by
  classical
  induction t generalizing F K d with
  | done a =>
    have count := Finset.card_erase_add_one hi
    refine ⟨F, Finset.Subset.refl _, K.erase i, ?_, by omega, by rwa [count]⟩
    intro j hj x hx y hy
    by_cases eq : j = i
    · subst j
      exact (ok x hx).1.symm.trans (ok y hy).1
    · exact fixed j (fun h => hj (Finset.mem_erase.mpr ⟨eq, h⟩)) x hx y hy
  | ask j next ih =>
    have nonempty : F.Nonempty := by
      by_contra! empty
      rw [empty, Finset.card_empty, Nat.mul_zero] at large
      exact (Nat.pow_pos (by decide : 0 < 2)).not_ge large
    obtain ⟨x, hx⟩ := nonempty
    have pay := (ok x hx).2
    rw [spent] at pay
    by_cases hj : j ∈ K
    · have ne : i ≠ j := by rintro rfl; omega
      obtain ⟨B, sub, big, a, ha⟩ := X.majority j F
      have fixed' : X.FixedOutside (K.erase j) B := by
        intro l hl u hu v hv
        by_cases eq : l = j
        · subst l
          exact (ha u hu).trans (ha v hv).symm
        · exact fixed l (fun h => hl (Finset.mem_erase.mpr ⟨eq, h⟩)) u (sub hu) v (sub hv)
      have count := Finset.card_erase_add_one hj
      have large' : 2 ^ (K.erase j).card ≤ 2 ^ b * B.card := by
        apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
        rw [← pow_succ, count, Nat.mul_assoc]
        exact large.trans (Nat.mul_le_mul_left _ big)
      obtain ⟨C, sub', R, fixR, size, rest⟩ :=
        ih a fixed' large' (Finset.mem_erase.mpr ⟨ne, hi⟩) (d := d - 1) (by omega)
          (fun y hy => by
            have h := ok y (sub hy)
            rw [conduct, spent, ha y hy] at h
            exact ⟨h.1, by have := pos j; omega⟩)
      exact ⟨C, sub'.trans sub, R, fixR, by have := pos j; omega, rest⟩
    · exact ih (X.run j x) fixed large hi costly fun y hy => by
        have h := ok y hy
        rw [conduct, spent, fixed j hj y hy x hx] at h
        exact ⟨h.1, by omega⟩

private theorem fiber_bound (inj : Function.Injective X.response)
    {K : Finset I} {F : Finset E} {b d : ℕ}
    (fixed : X.FixedOutside K F) (large : 2 ^ K.card ≤ 2 ^ b * F.card)
    (protectedSet : Finset I) (price : I → I → ℕ) (pos : ∀ i j, 1 ≤ price i j)
    (costly : ∀ i ∉ protectedSet, d < price i i) (read : I → Test I Bool Bool)
    (ok : ∀ x ∈ F, ∀ i ∉ protectedSet, X.conduct x (read i) = X.run i x ∧
      X.spent (price i) x (read i) ≤ d) :
    K.card ≤ protectedSet.card + b * (d + 1) := by
  induction b generalizing F K
  all_goals
    by_cases enough : K.card ≤ protectedSet.card
    · exact enough.trans (Nat.le_add_right _ _)
    obtain ⟨i, hi, risk⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_not_ge enough)
    obtain ⟨B, sub, R, fixed', size, big⟩ :=
      X.recover_step fixed large hi (price i) (pos i) (costly i risk) (read i)
        (fun x hx => ok x hx i risk)
    rw [pow_succ] at big
  · -- With no remaining bits, an extra recovered wire exceeds the capacity of R.
    rw [pow_zero, one_mul] at big
    have cap := X.fixed_card inj fixed'
    have posPow := Nat.pow_pos (n := R.card) (by decide : 0 < 2)
    omega
  · rename_i b ih
    rw [pow_succ, Nat.mul_right_comm] at big
    have h := ih fixed' (Nat.le_of_mul_le_mul_right big (by decide))
      (fun x hx => ok x (sub hx))
    rw [Nat.succ_mul]
    omega

/-- On a full Boolean table, some realized record leaves at most b(d+1)
wires exposed. In particular, if every layout protects at most p wires,
the remaining n-p wires require at least that much recovery capacity.
The exposed set may depend on the entire visible record. -/
theorem local_recovery_bound [Fintype I] [Fintype E] [Fintype M]
    (inj : Function.Injective X.response) (full : Fintype.card E = 2 ^ Fintype.card I)
    {b d : ℕ} (record : E → M) (cap : Fintype.card M ≤ 2 ^ b)
    (protect : M → Finset I) (price : I → I → ℕ) (pos : ∀ i j, 1 ≤ price i j)
    (costly : ∀ m i, i ∉ protect m → d < price i i) (read : M → I → Test I Bool Bool)
    (ok : ∀ x i, i ∉ protect (record x) →
      X.conduct x (read (record x) i) = X.run i x ∧
      X.spent (price i) x (read (record x) i) ≤ d) :
    ∃ x, Fintype.card I ≤ (protect (record x)).card + b * (d + 1) := by
  classical
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card E by
    rw [full]; exact Nat.pow_pos (by decide))
  by_cases small : b ≤ Fintype.card I
  · let : Nonempty M := ⟨record e⟩
    have count : Fintype.card M * 2 ^ (Fintype.card I - b) ≤ Fintype.card E := by
      rw [full]
      apply (Nat.mul_le_mul_right _ cap).trans
      rw [← pow_add, Nat.add_sub_of_le small]
    obtain ⟨m, F, big, same⟩ := large_message record count
    obtain ⟨x, hx⟩ := Finset.card_pos.mp ((Nat.pow_pos (by decide)).trans_le big)
    have large : 2 ^ (Finset.univ : Finset I).card ≤ 2 ^ b * F.card := by
      rw [Finset.card_univ]
      apply le_trans _ (Nat.mul_le_mul_left (2 ^ b) big)
      rw [← pow_add, Nat.add_sub_of_le small]
    refine ⟨x, ?_⟩
    rw [same x hx, ← Finset.card_univ]
    apply X.fiber_bound inj (by simp [FixedOutside]) large _ price pos (costly m) (read m)
    intro y hy
    rw [← same y hy]
    exact ok y
  · refine ⟨e, ?_⟩
    rw [Nat.mul_succ]
    omega

end Rati.Physics.Experiment
