/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.WorldChanges

/-!
# How much of the raw archive must survive?

A memory is a function of the uninterpreted archive alone. It cannot
include a separate convention tag. We charge only the number of possible
messages, with unrestricted workspace before and after the handoff.
-/

@[expose] public section

namespace Rati.Physics.Calibration

open Finset

variable {I M : Type} [Fintype I]

/-- Split the sites of disagreement to construct a common future. -/
theorem overlap_iff (k : ℕ) (x y : Pattern I) :
    (atMost I k).Confusable x y ↔ hammingDist x y ≤ 2 * k := by
  classical
  constructor
  · rintro ⟨z, hx, hy⟩
    change hammingDist x z ≤ k at hx
    change hammingDist y z ≤ k at hy
    have tri := hammingDist_triangle x z y
    rw [hammingDist_comm z y] at tri
    omega
  · intro close
    let D := univ.filter fun i => x i ≠ y i
    change D.card ≤ 2 * k at close
    obtain ⟨S, sub, size⟩ := exists_subset_card_eq (min_le_right k D.card)
    let z : Pattern I := fun i => if i ∈ S then y i else x i
    refine ⟨z, show hammingDist x z ≤ k from ?_, show hammingDist y z ≤ k from ?_⟩
    · apply le_trans _ (show S.card ≤ k by omega)
      apply card_le_card
      intro i hi
      by_contra no
      exact (mem_filter.mp hi).2 (by simp [z, no])
    · apply le_trans _ (show (D \ S).card ≤ k by rw [card_sdiff_of_subset sub]; omega)
      apply card_le_card
      intro i hi
      have ne := (mem_filter.mp hi).2
      have no : i ∉ S := fun yes => ne (by simp [z, yes])
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun eq => ne (by simp [z, no, eq])⟩, no⟩

/-- The diameter of every memory cell must be strictly below n - 2k. -/
theorem memory_iff (k : ℕ) (store : Pattern I → M) :
    Calibrates (atMost I k) store ↔
      ∀ x y, store x = store y → hammingDist x y + 2 * k < Fintype.card I := by
  rw [calibrates_iff]
  simp only [overlap_iff]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  rw [hammingDist_comm x (interpret true y), hammingDist_comm x y]
  have := opposite_dist y x
  exact imp_congr_right fun _ => by omega

/-- At the smallest viable scene size, a one-bit diagnosis requires
retaining the entire raw pattern before the new observation arrives. -/
theorem tight_iff {k : ℕ} (tight : Fintype.card I = 2 * k + 1) (store : Pattern I → M) :
    Calibrates (atMost I k) store ↔ Function.Injective store := by
  rw [memory_iff]
  constructor
  · intro h x y eq
    have := h x y eq
    exact hammingDist_eq_zero.mp (by omega)
  · intro h x y eq
    rw [h eq, hammingDist_self]
    omega

theorem tight_size [Fintype M] {k : ℕ} (tight : Fintype.card I = 2 * k + 1)
    {store : Pattern I → M} (ok : Calibrates (atMost I k) store) :
    2 ^ Fintype.card I ≤ Fintype.card M := by
  classical
  have h := Fintype.card_le_of_injective store ((tight_iff tight store).mp ok)
  simpa [Pattern, Fintype.card_fun] using h

omit [Fintype I] in
/-- With a two-valued message, every two pasts that can lead to the same
future must have the same message. The opposite reading already needs
the other message. -/
theorem same_bit {O : Type} {T : Trace (Pattern I) O} {store : Pattern I → Bool}
    (ok : Calibrates T store) {x y : Pattern I} (overlap : T.Confusable x y) :
    store x = store y := by
  have h := (calibrates_iff T store).mp ok
  have nx : store x ≠ store (interpret true y) := by
    intro eq
    exact h x _ eq (by simpa)
  have ny : store y ≠ store (interpret true y) := by
    intro eq
    obtain ⟨o, ho⟩ := T.total y
    exact h y _ eq (by rw [interpret_twice]; exact ⟨o, ho, ho⟩)
  cases e : store (interpret true y) <;> simp [e] at nx ny <;> exact nx.trans ny.symm

private theorem constant_of_neighbors (store : Pattern I → Bool)
    (near : ∀ x y, hammingDist x y ≤ 1 → store x = store y) (x y : Pattern I) :
    store x = store y := by
  classical
  let patch (S : Finset I) : Pattern I := fun i => if i ∈ S then y i else x i
  have fixed (S : Finset I) : store x = store (patch S) := by
    induction S using Finset.induction_on with
    | empty => simp [patch]
    | @insert i S _ ih =>
      refine ih.trans (near _ _ ?_)
      apply le_trans _ (card_singleton i).le
      apply card_le_card
      intro j hj
      by_contra no
      exact (mem_filter.mp hj).2 (by simp [patch, mem_singleton.mpr.mt no])
  simpa [patch] using fixed univ

/-- Merely increasing the number of landmarks never makes a single
archive bit sufficient under even one possible physical change. -/
theorem no_single_bit {k : ℕ} (pos : 0 < k) (store : Pattern I → Bool) :
    ¬ Calibrates (atMost I k) store := by
  intro ok
  have fixed := constant_of_neighbors store (fun x y close =>
    same_bit ok ((overlap_iff k x y).mpr (by omega)))
  let x : Pattern I := fun _ => false
  apply (memory_iff k store).mp ok x (interpret true x) (fixed _ _) |>.not_ge
  have h := opposite_dist x x
  rw [hammingDist_self, hammingDist_comm (interpret true x)] at h
  omega

end Rati.Physics.Calibration
