/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.IntegerWeights

/-!
# Balancing a finite family of atoms

Give each atom to a class of minimum current weight. The
resulting weight in every class differs from the target
by at most the largest atom.
-/

noncomputable section
namespace Rati.Condensation.Law.Allocation
open Function

variable {S D I : Type} [Fintype S] [Fintype D] [Fintype I]
    {w : S → ℤ} {H P : ℤ} {B : ℕ}

open Classical in
def load (w : S → ℤ) (f : S → D) (d : D) :=
  ∑ x, if f x = d then w x else 0

omit [Fintype D] in
theorem load_congr {T : Type} [Fintype T] (e : T ≃ S) (f : S → D) (d : D) :
    load w f d = load (w ∘ e) (f ∘ e) d := by
  classical
  exact (Equiv.sum_comp e (fun x => if f x = d then w x else 0)).symm

theorem total_load (w : S → ℤ) (f : S → D) : ∑ d, load w f d = ∑ x, w x := by
  classical
  unfold load
  rw [Finset.sum_comm]
  simp

omit [Fintype S] [Fintype D] in
open Classical in
private theorem place [Finite D] [Nonempty D] (w : S → ℤ) (h : ∀ x, 0 ≤ w x ∧ w x ≤ H)
    (p : 0 ≤ H) (s : Finset S) :
    ∃ f : S → D, ∀ d e : D, (∑ x ∈ s, if f x = d then w x else 0) ≤
      (∑ x ∈ s, if f x = e then w x else 0) + H := by
  let _ := Fintype.ofFinite D
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary D,by simpa using p⟩
  | @insert x s k ih =>
    obtain ⟨f,g⟩ := ih
    let a := fun d => ∑ y ∈ s, if f y = d then w y else 0
    obtain ⟨d,_,b⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
    have o (i : D) : (∑ y ∈ insert x s, if update f x d y = i then w y else 0) =
        (if d = i then w x else 0) + a i := by
      rw [Finset.sum_insert k,update_self]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun y u => by
        rw [update_of_ne (show y ≠ x from fun e => k (e ▸ u))])
    refine ⟨update f x d,fun i j => ?_⟩
    rw [o,o]
    have l : a i ≤ a j + H := g i j
    have v := b j (Finset.mem_univ j)
    have r := h x
    by_cases e : d = i
    · subst i
      split <;> split <;> omega
    rw [ite_eq_right e]
    split <;> omega

theorem greedy [Nonempty D] (h : ∀ x, 0 ≤ w x ∧ w x ≤ H) (p : 0 ≤ H)
    (e : ∑ x, w x = Fintype.card D * P) :
    ∃ f : S → D, ∀ d, |P - load w f d| ≤ H := by
  obtain ⟨f,b⟩ := place (D := D) w h p Finset.univ
  change ∀ d i, load w f d ≤ load w f i + H at b
  refine ⟨f,fun d => ?_⟩
  have l := Finset.sum_le_sum (s := Finset.univ) (fun j _ => b d j)
  have u := Finset.sum_le_sum (s := Finset.univ) (fun j _ => b j d)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    total_load,e,← mul_add] at l u
  have a : 0 < (Fintype.card D : ℤ) := by positivity
  have l' := le_of_mul_le_mul_left l a
  have u' := le_of_mul_le_mul_left u a
  rw [abs_le]
  omega

end Rati.Condensation.Law.Allocation
