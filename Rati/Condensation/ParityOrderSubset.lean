/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOrderDefect

/-!
# Charging the support defect on a subset of letters

The defect is monotone in the set. When the letters are independent
given the message, every insertion contributes its single-letter defect.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Order
open Real Set TwoReader Masks Rati.Learning Law Law.Local

variable (p : Noise) {F S : Type} [Fintype F] {ν : Law F} {n r : ℕ}
    {z : F → Fin n → Bool × Bool} {s : F → S} {i : Fin n} {A B : Finset (Fin n)}

def whole (ν : Law F) (z : F → Fin n → State) (s : F → S) (A : Finset (Fin n)) :=
  price p * (ν.given (atSet (word n (read false) ∘ z) A) s +
    ν.given (atSet (word n (read true) ∘ z) A) s) +
    (∑ i ∈ A, ν.p.expect (penalty p ∘ fresh z i)) - ν.given (atSet z A) s

theorem whole_empty : whole p ν z s ∅ = 0 := by simp [whole,Local.empty]

theorem whole_step (e : i ∉ A) :
    whole p ν z s (insert i A) - whole p ν z s A =
      price p * (ν.given (read false ∘ fresh z i) (reveal (word n (read false) ∘ z) s A) +
        ν.given (read true ∘ fresh z i) (reveal (word n (read true) ∘ z) s A)) +
      ν.p.expect (penalty p ∘ fresh z i) - ν.given (fresh z i) (reveal z s A) := by
  have k (l) : fresh (word n (read l) ∘ z) i = read l ∘ fresh z i := rfl
  rw [whole,whole,step,step,step,k,k,Finset.sum_insert e]
  ring

omit [Fintype F] in
theorem reveal_read (z : F → Fin n → State) (s : F → S) (A : Finset (Fin n)) (b : Bool) :
    Function.FactorsThrough (reveal (word n (read b) ∘ z) s A) (reveal z s A) :=
    fun _ _ h => Local.eq.mpr ⟨fun j m => congrArg (read b) ((Local.eq.mp h).1 j m),
      (Local.eq.mp h).2⟩

theorem single_le_increment (e : i ∉ A) :
    single p ν (fresh z i) (reveal z s A) ≤ whole p ν z s (insert i A) - whole p ν z s A := by
  rw [whole_step p e]
  have a := reveal_read z s A
  exact sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (ν.given_le _ (a false)) (ν.given_le _ (a true))) (price_pos p).le) le_rfl) le_rfl

theorem whole_mono (ν : Law F) (z : F → Fin n → State) (s : F → S) (i : Fin n)
    (A : Finset (Fin n)) : whole p ν z s A ≤ whole p ν z s (insert i A) := by
  by_cases e : i ∈ A
  · rw [Finset.insert_eq_of_mem e]
  exact sub_nonneg.mp ((single_nonneg p _ _ _).trans (single_le_increment p e))

theorem whole_le (A : Finset (Fin n)) :
    whole p ν z s A ≤ whole p ν z s Finset.univ := by
  have k (B : Finset (Fin n)) : whole p ν z s A ≤ whole p ν z s (A ∪ B) := by
    induction B using Finset.induction_on with
    | empty => simp
    | insert i t e ih =>
      rw [Finset.union_insert]
      exact ih.trans (whole_mono p _ _ _ _ _)
  simpa using k Finset.univ

theorem whole_add (a : Local.Independent ν z s r) (b : A.card ≤ r) :
    whole p ν z s A = ∑ i ∈ A, single p ν (fresh z i) s := by
  induction A using Finset.induction_on with
  | empty => rw [whole_empty,Finset.sum_empty]
  | @insert i A e ih =>
    rw [Finset.card_insert_of_notMem e] at b
    have t := whole_step (ν := ν) (z := z) (s := s) p e
    rw [a.report (read false) b e,a.report (read true) b e,a b i e] at t
    rw [Finset.sum_insert e,← ih (by omega)]
    exact sub_eq_iff_eq_add.mp t

theorem total_nonneg : 0 ≤ whole p ν z s Finset.univ :=
  (whole_empty p (ν := ν) (z := z) (s := s)).symm.trans_le (whole_le p _)

end Rati.Condensation.NoisyParity.Words.Order
