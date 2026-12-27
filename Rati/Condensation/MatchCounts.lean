/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Decomposition into labelings with specified counts
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation
open Finset

variable {W D : Type} [Fintype W] [Fintype D] [DecidableEq D] {N : ℕ}
    {A : W → D → ℤ} {q : D → ℤ}

private theorem match_counts (l : 0 < N) (pos : ∀ w d, 0 ≤ A w d)
    (row : ∀ w, ∑ d, A w d = N) (col : ∀ d, ∑ w, A w d = (N : ℤ) * q d) :
    ∃ f : W → D, (∀ w, 0 < A w (f w)) ∧ ∀ d, ∑ w, (if f w = d then 1 else 0) = q d := by
  classical
  have p : 0 < (N : ℤ) := by exact_mod_cast l
  have u (d) : 0 ≤ q d :=
    nonneg_of_mul_nonneg_right ((col d) ▸ sum_nonneg fun w _ => pos w d) p
  let B := Σ d, Fin (q d).toNat
  have size : Fintype.card W = Fintype.card B := by
    apply Nat.cast_injective (R := ℤ)
    simp only [B,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum,Int.toNat_of_nonneg (u _)]
    apply mul_left_cancel₀ p.ne'
    rw [mul_sum, show (N : ℤ) * Fintype.card W = ∑ _ : W, (N : ℤ) by simp [mul_comm]]
    simp only [← col]
    rw [sum_comm (f := fun d w => A w d)]
    simp only [row]
  let t (w : W) : Finset B := univ.filter fun b => 0 < A w b.1
  have hall (s : Finset W) : s.card ≤ (s.biUnion t).card := by
    have e : ∑ w ∈ s, ∑ d, A w d = (N : ℤ) * s.card := by simp [row,mul_comm]
    have h : ∑ i : B, (if i ∈ s.biUnion t then (N : ℤ) else 0) =
        (N : ℤ) * (s.biUnion t).card := by rw [sum_ite_mem,univ_inter]; simp [mul_comm]
    apply Nat.cast_le (α := ℤ) |>.mp
    refine le_of_mul_le_mul_left ?_ p
    rw [← e, ← h, Fintype.sum_sigma, sum_comm]
    refine sum_le_sum fun d _ => ?_
    by_cases a : ∃ w ∈ s, 0 < A w d
    · obtain ⟨w,b,c⟩ := a
      have g (i : Fin (q d).toNat) : (⟨d,i⟩ : B) ∈ s.biUnion t :=
        mem_biUnion.mpr ⟨w,b,mem_filter.mpr ⟨mem_univ _,c⟩⟩
      simp only [g, ite_true, sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul,
        Int.toNat_of_nonneg (u d)]
      rw [mul_comm,← col]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => pos _ _
    push Not at a
    exact (sum_nonpos fun w b => a w b).trans
      (sum_nonneg fun _ _ => by split <;> omega)
  obtain ⟨g,i,a⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let e : W ≃ B := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr ⟨i,size⟩)
  refine ⟨fun w => (e w).1,fun w => (mem_filter.mp (a w)).2,fun d => ?_⟩
  rw [Equiv.sum_comp e (fun b : B => if b.1 = d then (1 : ℤ) else 0),Fintype.sum_sigma]
  rw [sum_eq_single d]
  · simp [Int.toNat_of_nonneg (u d)]
  · intro i _ h
    simp [h]
  simp

/-- An integral transportation table with equal row sums and column
sums divisible by N splits into N genuine labelings. Each labeling
has the required column counts on its own. -/
theorem decompose_counts (pos : ∀ w d, 0 ≤ A w d)
    (row : ∀ w, ∑ d, A w d = N) (col : ∀ d, ∑ w, A w d = (N : ℤ) * q d) :
    ∃ f : Fin N → W → D, (∀ i d, ∑ w, (if f i w = d then 1 else 0) = q d) ∧
      ∀ w d, ∑ i, (if f i w = d then 1 else 0) = A w d := by
  induction N generalizing A with
  | zero =>
    refine ⟨Fin.elim0,fun i => Fin.elim0 i,fun w d => ?_⟩
    have t := (sum_eq_zero_iff_of_nonneg (fun x _ => pos w x)).mp
      (by simpa using row w) d (mem_univ d)
    simp [t]
  | succ N ih =>
    obtain ⟨g,a,b⟩ := match_counts (Nat.succ_pos _) pos row col
    let R w d := A w d - if g w = d then 1 else 0
    have p (w d) : 0 ≤ R w d := by
      unfold R
      split
      next h => subst d; exact sub_nonneg.mpr (Int.add_one_le_of_lt (a w))
      simpa using pos w d
    have r (w) : ∑ d, R w d = N := by
      simp [R,sum_sub_distrib,row]
    have c (d) : ∑ w, R w d = (N : ℤ) * q d := by
      simp only [R,sum_sub_distrib,col,b,Nat.cast_succ]
      ring
    obtain ⟨f,y,z⟩ := ih p r c
    refine ⟨Fin.cons g f,fun i d => ?_,fun w d => ?_⟩
    · cases i using Fin.cases
      · exact b d
      rename_i i
      simpa using y i d
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,z,R,add_sub_cancel]

end Rati.Condensation
