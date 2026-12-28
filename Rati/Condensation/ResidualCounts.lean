/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MassClasses

/-!
# Keeping only a bounded remainder of each equal-weight class

The retained score is one on small classes. The sum of scores
within any class equals its size modulo the requested denominator.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

variable {X E : Type} [Fintype X] [Fintype E] {σ : Law E} {g : ℤ} {m n : ℕ}

theorem tail_score (ν : Law X) (C : ℕ) (p : 0 < g) :
    ∃ t : X → ℤ,
      (∀ y, (cell ν (ν.p y)).card ≤ C → t y = 1) ∧
      ∀ z, |countSum ν t z| ≤ C + g ∧ g ∣ (cell ν z).card - countSum ν t z := by
  classical
  obtain ⟨x⟩ := ν.nonempty
  let f (z : ℝ) := if h : (cell ν z).Nonempty then h.choose else x
  let t (y : X) : ℤ := if (cell ν (ν.p y)).card ≤ C then 1 else
    if y = f (ν.p y) then (cell ν (ν.p y)).card % g else 0
  refine ⟨t,fun _ h => ite_eq_left h,fun z => ?_⟩
  have e : countSum ν t z =
      if (cell ν z).card ≤ C then ((cell ν z).card : ℤ) else (cell ν z).card % g := by
    rw [countSum]
    split
    · rename_i h
      rw [sum_congr rfl (g := fun _ => (1:ℤ))
        (fun y a => by simp [t,mem_cell.mp a,h])]
      simp
    rename_i h
    have l : (cell ν z).Nonempty := card_pos.mp (by omega)
    have v : f z ∈ cell ν z := by simp [f,l,l.choose_spec]
    rw [sum_eq_single_of_mem (f z) v]
    · simp [t,mem_cell.mp v,h]
    exact fun y a b => by simp [t,mem_cell.mp a,h,b]
  rw [e]
  split
  · rw [sub_self,abs_of_nonneg (by positivity)]
    exact ⟨by omega,dvd_zero _⟩
  rw [abs_of_nonneg (Int.emod_nonneg _ p.ne')]
  exact ⟨by have := Int.emod_lt_of_pos ((cell ν z).card:ℤ) p; omega,
    ⟨_,by rw [Int.emod_def,sub_sub_cancel]⟩⟩

open BitPoly

theorem append_prob (σ : Law E) (x : Fin m → E) (y : Fin n → E) :
    (σ.iid (m + n)).p (append E m n (x,y)) = (σ.iid m).p x * (σ.iid n).p y := by
  rw [iid_apply,iid_apply,iid_apply]
  refine (Fintype.prod_equiv finSumFinEquiv.symm _ (fun i => σ.p (Sum.elim x y i)) ?_).trans
    (Fintype.prod_sum_type _)
  intro i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  rw [Equiv.symm_apply_apply,append_apply]

def joined (c : (Fin m → E) → ℤ) (t : (Fin n → E) → ℤ) (w : Fin (m + n) → E) :=
  c (w ∘ firstBlock m n) * t (w ∘ lastBlock m n)

theorem count_joined (σ : Law E) (c : (Fin m → E) → ℤ) (t : (Fin n → E) → ℤ) (z : ℝ) :
    countSum (σ.iid (m + n)) (joined c t) z =
      ∑ x, c x * countSum (σ.iid n) t (z / (σ.iid m).p x) := by
  rw [← count_product _ _ c t z,countSum,countSum,cell,cell,sum_filter,sum_filter,
    ← Equiv.sum_comp (append E m n)]
  refine sum_congr rfl ?_
  rintro ⟨x,y⟩ _
  rw [append_prob,prod_apply,joined,append_first,append_last]

end Rati.Condensation.Law.Marginal.Arithmetic
