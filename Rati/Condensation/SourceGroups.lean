/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ClassRemainders
import Rati.Condensation.ClassAllocation
import Rati.Condensation.MixedAlphabet

/-!
# A pair or a triple from an arbitrary weakly divisible law

Every constant-sensitive obstruction is carried by the last
member of the triple. The total correction there is zero.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

variable {E : Type} [Fintype E] {σ : Law E}

private theorem split_three {n : ℕ} {z : ℤ}
    (h : z = n ∨ (1 + 8) * (|z| + 1) ≤ (n : ℤ)) :
    ∃ a b : ℤ, 2*a+3*b+z = n ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ b+z ∧
      (z ≠ n → 0 < a ∧ 0 < b) := by
  rcases h with h | h
  · exact ⟨0,0,by omega⟩
  let b := |z|+1 + ((n : ℤ)-z-|z|-1) % 2
  refine ⟨((n : ℤ)-z-3*b)/2,b,?_⟩
  unfold b
  have := le_abs_self z
  have := neg_le_abs z
  have := abs_nonneg z
  omega

/-- The digits are uniform conditional on their class. Neither
class has to have rational probability. -/
theorem Mixed.groups (h : Mixed σ) :
    ∃ μ : Law Table.Mixed, Table.EqualGroups μ ∧
      ∃ n : ℕ, ∃ f : (Fin n → E) → Table.Mixed, (σ.iid n).Push μ f := by
  obtain ⟨n,_,z,e,v⟩ := h.remainders (N := 1) (by decide) (by simp)
  let ν := σ.iid n
  have r (x) : z x = (cell ν x).card ∨ (1 + 8) * (|z x|+1) ≤ ((cell ν x).card:ℤ) := by
    simpa only [Nat.cast_one] using (v x).2
  choose a b l using fun x => split_three (r x)
  let c : ℝ → Table.Mixed → ℤ := fun x =>
    Sum.elim (fun _ => a x) ![b x,b x,b x + z x]
  have t (x d) : 0 ≤ c x d := by
    rcases d with i|j
    · exact (l x).2.1
    fin_cases j <;> first | exact (l x).2.2.1 | exact (l x).2.2.2.1
  have o (x) : ∑ d, c x d = (cell ν x).card := by
    simp [c,Table.Mixed,Fintype.sum_sum_type,Fin.sum_univ_succ]
    linarith only [(l x).1]
  obtain ⟨f,w⟩ := allocate ν c t o
  obtain ⟨y,j,u⟩ : ∃ y ∈ univ.image ν.p, z y ≠ (cell ν y).card := by
    by_contra! d
    have g : (1:ℝ) = 0 :=
      (total_counts ν).symm.trans
        ((sum_congr rfl (fun i k => by rw [d i k,Int.cast_natCast])).trans e)
    exact one_ne_zero g
  have left (i) : ν.mass f (.inl i) = ν.mass f (.inl 0) := by rw [w,w]; rfl
  have right (i) : ν.mass f (.inr i) = ν.mass f (.inr 0) := by
    rw [w,w]
    fin_cases i
    · rfl
    · rfl
    change ∑ x ∈ univ.image ν.p, x * ((b x + z x : ℤ) : ℝ) =
      ∑ x ∈ univ.image ν.p, x * (b x : ℝ)
    simp only [Int.cast_add,mul_add,sum_add_distrib]
    exact add_eq_left.mpr e
  have p (d) : 0 < ν.mass f d := by
    have base (i) (a : 0 < c y i) : 0 < ν.mass f i := by
      rw [w]
      exact sum_pos' (fun x b => mul_nonneg (class_pos ν x b).le
        (by exact_mod_cast (t x i))) ⟨y,j,mul_pos (class_pos ν y j) (by exact_mod_cast a)⟩
    rcases d with i|i
    · rw [left]
      exact base _ ((l y).2.2.2.2 u).1
    rw [right]
    exact base _ ((l y).2.2.2.2 u).2
  let μ : Law Table.Mixed :=
    ⟨⟨ν.mass f,fun d => (p d).le,ν.mass_sum f⟩,p⟩
  exact ⟨μ,⟨left,right⟩,n,f,fun _ => rfl⟩

end Rati.Condensation.Law.Marginal.Arithmetic
