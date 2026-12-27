/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitSymmetry
import Rati.Condensation.BitInterior

/-!
# Consecutive nonnegative tables from a signed rule
-/

noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial Rati.Learning Marginal

open Finset Equiv
variable {n r m : ℕ} {k : Fin (n + 1)} {σ : Law Bool} {q : ℝ}

def batchSize (n t b : ℕ) := t * Fintype.card (Perm (Fin n)) + b

/-- Many complete permutation orbits, plus b individual copies.
The cases b = 0 and b = 1 give consecutive batch sizes. -/
def blend (t b : ℕ) (u : (Fin n → Bool) → ℤ) (w : Fin n → Bool) :=
  (t : ℤ) * symSum u w + (b : ℤ) * u w

theorem blend_layer (t b : ℕ) (u : (Fin n → Bool) → ℤ) (k : Fin (n + 1)) :
    ∑ w : Words k, blend t b u w.val =
      (batchSize n t b : ℤ) * ∑ w : Words k, u w.val := by
  simp only [blend,sum_add_distrib, ← mul_sum,symSum_layer,batchSize,Nat.cast_add,Nat.cast_mul]
  ring

theorem blend_total {D : Type} [Fintype D] {u : D → (Fin n → Bool) → ℤ}
    (e : ∀ w, ∑ d, u d w = 1) (t b : ℕ) (w : Fin n → Bool) :
    ∑ d, blend t b (u d) w = (batchSize n t b : ℤ) := by
  simp only [blend,symSum,sum_add_distrib, ← mul_sum,e]
  rw [sum_comm]
  simp [e,batchSize]

theorem below_blend (t b : ℕ) {u : (Fin n → Bool) → ℤ}
    (a : OrthogonalBelow σ r (fun w => (u w : ℝ) - q)) :
    OrthogonalBelow σ r (fun w => (blend t b u w : ℝ) - batchSize n t b * q) := by
  have h := OrthogonalBelow.sum (s := univ)
    (U := fun π : Perm (Fin n) => fun w => (u (w ∘ π) : ℝ) - q) (fun π _ => below_perm a π)
  convert (h.scale t).sub (a.scale (-(b : ℝ))) using 1
  funext w
  simp only [blend,batchSize,symSum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  push_cast
  ring

theorem symSum_positive {P : ℤ[X]} (v : P.natDegree ≤ m)
    (h : ∀ k, 0 ≤ layer (width m) k P ∧
      (P ≠ 0 → 0 < k → k < width m → 0 < layer (width m) k P))
    (w : Fin (width m) → Bool) :
    0 ≤ symSum (polar m P) w ∧ (polar m P w < 0 → 0 < symSum (polar m P) w) := by
  let j := falseCount w
  let x : Words j := ⟨w,rfl⟩
  have f := symSum_mul (polar m P) x
  rw [polar_layer v] at f
  have l := Nat.le_of_lt_succ j.isLt
  have b : 0 < ((width m).choose j : ℤ) := Nat.cast_pos.mpr (Nat.choose_pos l)
  have c : 0 < (Fintype.card (Perm (Fin (width m))) : ℤ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨nonneg_of_mul_nonneg_right (f.symm ▸ mul_nonneg c.le (h j).1) b,fun y => ?_⟩
  have z : P ≠ 0 := by
    rintro rfl
    rw [← C_0,polar_C] at y
    exact lt_irrefl _ y
  have t : (width m).choose j ≠ 1 := by
    intro d
    obtain ⟨i,a⟩ := Fintype.card_eq_one_iff.mp ((word_count j).trans d)
    have eq (w : Words j) : w = x := (a w).trans (a x).symm
    have g := polar_layer v j
    simp only [eq,sum_const,card_univ, Words,word_count,d,one_smul] at g
    exact y.not_ge ((h j).1.trans_eq g.symm)
  have u := (h j).2 z (Nat.pos_of_ne_zero fun e => t (by simp [e]))
    (l.lt_of_ne fun e => t (by rw [e,Nat.choose_self]))
  exact pos_of_mul_pos_right (f.symm ▸ mul_pos c u) b.le

theorem blend_nonneg {P : ℤ[X]} (v : P.natDegree ≤ m)
    (h : ∀ k, 0 ≤ layer (width m) k P ∧
      (P ≠ 0 → 0 < k → k < width m → 0 < layer (width m) k P))
    (w : Fin (width m) → Bool) {t b : ℕ}
    (l : (polar m P w).natAbs ≤ t) (e : b ≤ 1) : 0 ≤ blend t b (polar m P) w := by
  have a := symSum_positive v h w
  unfold blend
  rcases le_or_gt 0 (polar m P w) with p|p
  · exact add_nonneg (mul_nonneg (by positivity) a.1) (mul_nonneg (by positivity) p)
  have c := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt (a.2 p)) (Int.natCast_nonneg t)
  have g : b = 0 ∨ b = 1 := by omega
  rcases g with rfl|rfl <;> simp only [Nat.cast_zero,Nat.cast_one,one_mul,zero_mul] <;> omega

end Rati.Condensation.Law.BitPoly
