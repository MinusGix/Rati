/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.AgreementEntropy
import Rati.Condensation.ObservationProjection
import Rati.Condensation.RandomizedLabel

/-!
# Conditional independence up to a given number of positions

A fresh letter's conditional entropy stays unchanged when fewer than
the specified number of other letters are revealed with the message.
This formulation applies even when different positions have different
posterior distributions.
-/

noncomputable section
namespace Rati.Condensation.Law.Local
open Real Set Function Rati.Learning

variable {E F S : Type} [Fintype F] {n r : ℕ}
    {ν : Law F} {z : F → Fin n → E} {s : F → S} {A B : Finset (Fin n)} {i : Fin n}

def atSet (z : F → Fin n → E) (A : Finset (Fin n)) (v : F) : A → E :=
  fun j => z v j

def reveal (z : F → Fin n → E) (s : F → S) (A : Finset (Fin n)) (v : F) :=
  (atSet z A v, s v)

def fresh (z : F → Fin n → E) (i : Fin n) (v : F) := z v i

omit [Fintype F] in
theorem eq {u v : F} :
    reveal z s A u = reveal z s A v ↔ (∀ j ∈ A, z u j = z v j) ∧ s u = s v := by
  simp [reveal,atSet,funext_iff,Subtype.forall]

omit [Fintype F] in
theorem include_set (b : A ⊆ B) : FactorsThrough (reveal z s A) (reveal z s B) := by
  intro u v e
  exact eq.mpr ⟨fun j m => (eq.mp e).1 j (b m),(eq.mp e).2⟩

omit [Fintype F] in
theorem at_insert {u v : F} :
    (fresh z i u, reveal z s A u) = (fresh z i v, reveal z s A v) ↔
      reveal z s (insert i A) u = reveal z s (insert i A) v := by
  rw [Prod.mk.injEq,eq,eq]
  simp [fresh,and_assoc]

theorem step (ν : Law F) (z : F → Fin n → E) (s : F → S) (A : Finset (Fin n)) (i : Fin n) :
    ν.given (atSet z (insert i A)) s =
      ν.given (fresh z i) (reveal z s A) + ν.given (atSet z A) s := by
  have a : ν.H (fun w => (fresh z i w,reveal z s A w)) = ν.H (reveal z s (insert i A)) :=
    ν.H_congr fun _ _ => at_insert
  change ν.H (reveal z s (insert i A)) - ν.H s =
    (_ - ν.H (reveal z s A)) + (ν.H (reveal z s A) - ν.H s)
  rw [a]
  ring

theorem empty (ν : Law F) (z : F → Fin n → E) (s : F → S) :
    ν.given (atSet z ∅) s = 0 := by
  apply (ν.given_zero_iff _ _).mpr
  intro _ _ _
  exact funext fun i => False.elim (Finset.notMem_empty _ i.property)

theorem all (ν : Law F) (z : F → Fin n → E) (s : F → S) :
    ν.given (atSet z Finset.univ) s = ν.given z s := by
  unfold given
  exact congrArg (· - _) (ν.H_congr fun _ _ => by simp [atSet,funext_iff,Subtype.forall])

def Independent (ν : Law F) (z : F → Fin n → E) (s : F → S) (r : ℕ) :=
  ∀ ⦃A : Finset (Fin n)⦄, A.card < r → ∀ i ∉ A,
    ν.given (fresh z i) (reveal z s A) = ν.given (fresh z i) s

theorem Independent.of_add (a : ∀ A : Finset (Fin n), A.card ≤ r →
    ν.given (atSet z A) s = ∑ i ∈ A, ν.given (fresh z i) s) : Independent ν z s r := by
  intro A k i l
  have w := a (insert i A) (by rw [Finset.card_insert_of_notMem l]; exact k)
  rw [step,a A k.le,Finset.sum_insert l] at w
  exact add_right_cancel w

theorem Independent.posterior (a : Independent ν z s r) (b : A.card < r) (e : i ∉ A) (w : F) :
    ν.posterior (fresh z i) (reveal z s A) (reveal z s A w) =
      ν.posterior (fresh z i) s (s w) :=
  funext ((ν.given_eq_iff_posterior _ (fun _ _ u => congrArg Prod.snd u)).mp (a b i e) w)

theorem Independent.report (a : Independent ν z s r) {X : Type} (x : E → X)
    (b : A.card < r) (e : i ∉ A) :
    ν.given (x ∘ fresh z i) (reveal (word n x ∘ z) s A) =
      ν.given (x ∘ fresh z i) s := by
  have h := ν.given_gap (z := fresh z i) (s := reveal z s A) (x := x ∘ fresh z i)
    (r := s) (fun _ _ u => congrArg x u) (fun _ _ u => congrArg Prod.snd u)
  have l : FactorsThrough (reveal (word n x ∘ z) s A) (reveal z s A) :=
    fun _ _ u => eq.mpr ⟨fun j m => congrArg x ((eq.mp u).1 j m),(eq.mp u).2⟩
  rw [a b i e] at h
  exact le_antisymm (ν.given_le _ fun _ _ u => congrArg Prod.snd u)
    (by linarith only [h,ν.given_le (x ∘ fresh z i) l])

end Rati.Condensation.Law.Local
