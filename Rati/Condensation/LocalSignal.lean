/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ObservationProjection
import Rati.Condensation.RandomizedLabel
import Rati.Condensation.ObservationSeed

/-!
# One letter of a word seen through an independent choice
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {F E B J D : Type} [Fintype F] [Fintype J]
  (ν : Law F) (p : F → E) (s : F → B) {l : ℕ}

/-- Subadditivity of conditional entropy for a word. -/
theorem given_word_le (y : F → Fin l → E) :
    ν.given y s ≤ ∑ i, ν.given (fun w => y w i) s := by
  refine (ν.given_chain (fun i w => y w i) s).symm.trans_le ?_
  exact Finset.sum_le_sum fun i _ => ν.given_le _ fun _ _ e => congrArg Prod.fst e

/-- Knowing all the signals does no better for one position than
knowing just its signal, for independent copies. -/
theorem iid_given_at (i : Fin l) :
    (ν.iid l).given (fun w => p (w i)) (word l s) = ν.given p s := by
  have le (j : Fin l) (_ : j ∈ Finset.univ) :
      (ν.iid l).given (fun w => p (w j)) (word l s) ≤ ν.given p s :=
    (ν.iid_at l j).refine_given p (x := s) (fun _ _ e => congrFun e j)
  have low := (ν.iid l).given_word_le (word l s) (word l p)
  rw [ν.iid_given] at low
  apply (Finset.sum_eq_sum_iff_of_le le).mp _ i (Finset.mem_univ i)
  refine (Finset.sum_le_sum le).antisymm ?_
  simpa [word] using low

/-- Adding an independent tag to the target adds its entropy,
including when we condition on a report. -/
theorem given_with_tag (τ : Law J) :
    (ν.prod τ).given (fun a => (p a.1, a.2)) (s ∘ Prod.fst) =
      ν.given p s + τ.H id := by
  have h : (ν.prod τ).H (fun a => ((p a.1,a.2),s a.1)) =
      (ν.prod τ).H (fun a => (a.2,(p a.1,s a.1))) := (ν.prod τ).H_congr
        (by simp [and_left_comm,and_assoc,and_comm])
  have j : (ν.prod τ).H Prod.snd = τ.H id := (ν.prod_snd τ).H id
  have e := ν.tag_given τ (fun a => (p a,s a))
  rw [given,(ν.prod_fst τ).H]
  simp only [Function.comp_apply,h]
  rw [given,j,(ν.prod_fst τ).H] at e
  rw [given]
  simp only [Function.comp_def] at e
  linarith only [e]

/-- One independent choice J is reused across the group. An observer
of the signals does not see this choice. -/
theorem iid_given_hidden (τ : Law J) (y : F × J → D) (i : Fin l) :
    ((ν.iid l).prod τ).given (fun a => y (a.1 i,a.2)) (word l s ∘ Prod.fst) =
      (ν.prod τ).given y (s ∘ Prod.fst) := by
  let w := (ν.iid l).prod τ
  let b : (Fin l → F) × J → F × J := fun a => (a.1 i,a.2)
  have h : w.Push (ν.prod τ) b := (ν.iid_at l i).prod_right τ
  let g := word l s ∘ (Prod.fst : (Fin l → F) × J → _)
  let f := (s ∘ Prod.fst) ∘ b
  have r : Function.FactorsThrough f g := fun _ _ e => congrFun e i
  have a : w.given b f = w.given b g := by
    have m : w.given b f = (ν.prod τ).given (fun a => (id a.1,a.2)) (s ∘ Prod.fst) :=
      h.given id (s ∘ Prod.fst)
    rw [m,ν.given_with_tag id s τ,← ν.iid_given_at id s i]
    exact ((ν.iid l).given_with_tag (fun v => v i) (word l s) τ).symm
  have c := w.given_gap (x := y ∘ b) (z := b) (fun _ _ e => congrArg y e) r
  refine (h.refine_given y r).antisymm ?_
  rw [a,sub_self,sub_nonpos] at c
  exact (h.given y (s ∘ Prod.fst)).symm.trans_le c

end Rati.Condensation.Law
