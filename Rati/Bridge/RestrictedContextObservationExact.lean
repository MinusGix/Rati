/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.RestrictedContextObservationUpper

/-!
# A single support of exactly h worlds

A support budget h is equivalent to knowing in advance that both teachers
use the same named h hypotheses. Duplicating a world with its mass divided
among the copies preserves every observable law and every verdict. No
condition requires distinct hypotheses to have different payoff profiles.
-/

namespace Rati.Bridge.RestrictedContext.Observation

open Finset

variable {h d : ℕ} {H Q : Type}

/-- Duplicate rows to fill a prescribed support. Teacher weights stay
strictly positive and every joint probability is preserved. -/
theorem fill (s : Sample H Q) (bound : s.support.card ≤ h)
    (one : (∑ w ∈ s.support, s.weight w) = 1) :
    ∃ t : Sample (Fin h) Q, t.support = univ ∧ (∑ i, t.weight i) = 1 ∧ Same s t := by
  classical
  have nonempty : Nonempty ↥s.support := by
    apply nonempty_coe_sort.mpr
    by_contra empty
    simp [not_nonempty_iff_eq_empty.mp empty] at one
  let f : s.support → Fin h := fun w => Fin.castLE bound (s.support.equivFin w)
  have inj : Function.Injective f := by
    intro i j e
    apply s.support.equivFin.injective
    exact Fin.ext (congrArg (@Fin.val h) e)
  obtain ⟨g, left⟩ := inj.hasLeftInverse
  let fiber (w : s.support) := univ.filter fun i => g i = w
  have pos (w : s.support) : 0 < ((fiber w).card : ℚ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨f w, mem_filter.mpr ⟨mem_univ _, left w⟩⟩)
  let u := fun i => s.weight (g i) / (fiber (g i)).card
  have group (p : H → Prop) [DecidablePred p] :
      (∑ i with p (g i), u i) = ∑ w ∈ s.support with p w, s.weight w := by
    rw [sum_filter, sum_filter, ← sum_fiberwise univ g,
      sum_subtype s.support (F := inferInstanceAs (Fintype ↥s.support)) (fun _ => Iff.rfl)]
    refine Fintype.sum_congr _ _ fun w => ?_
    change (∑ i ∈ fiber w, if p (g i) then u i else 0) = _
    trans ∑ _i ∈ fiber w, if p w then s.weight w / (fiber w).card else 0
    · exact sum_congr rfl fun i hi => by simp only [u, (mem_filter.mp hi).2]
    rw [sum_const, nsmul_eq_mul]
    split
    · exact mul_div_cancel₀ _ (pos w).ne'
    exact mul_zero _
  refine ⟨⟨univ, fun i => s.table (g i), u, fun i _ =>
    div_pos (s.pos _ (g i).property) (pos _)⟩, rfl, ?_, ?_⟩
  · change (∑ i, u i) = 1
    simpa [one] using group (fun _ => True)
  intro l
  exact (group fun w => Matches (s.table w) l).symm

/-- The same problem with a single fixed set of named hypotheses. -/
def Fixed (h d : ℕ) : Prop :=
  ∀ {X Z M : Type} (s t : Sample (Fin h) (X × Z)) (store : X → M),
    s.support = univ → t.support = univ →
    (∑ i, s.weight i) = 1 → (∑ i, t.weight i) = 1 →
    Agree s t d → (Feasible s store ↔ Feasible t store)

theorem fixed_iff : Fixed h d ↔ Determines h d := by
  constructor
  · intro ok H K X Z M s t store a b hs ht law
    obtain ⟨s', allS, oneS, left⟩ := fill s a hs
    obtain ⟨t', allT, oneT, right⟩ := fill t b ht
    have obs : Agree s' t' d :=
      fun p len => (left p).symm.trans ((law p len).trans (right p))
    have eq := ok s' t' store allS allT oneS oneT obs
    exact ⟨fun yes => right.symm.transfer (eq.mp (left.transfer yes)),
      fun yes => left.symm.transfer (eq.mpr (right.transfer yes))⟩
  intro ok X Z M s t store a b hs ht law
  exact ok s t store (by simp [a]) (by simp [b]) (by rw [a]; exact hs)
    (by rw [b]; exact ht) law

end Rati.Bridge.RestrictedContext.Observation
