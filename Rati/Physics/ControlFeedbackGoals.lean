/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlFeedbackCut

/-!
# The exact value of an arbitrary sensor for physical guarantees

From a given strongest guarantee, consider one conflict block of the
possible output sets. When all inputs capable of contributing to this
block agree on the first reading, a single fixed first branch suffices
to describe the output on the entire block. Reconstructing from the
blocks proves the converse to the binary branching obstruction.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open Embedded ControlFactors

variable {X A O : Type} (E : EditAction X A) (sense : X → O)

private theorem one_reading
    (ok : ∀ x y, E.together x y → E.CanLink x y → sense x = sense y)
    (b : E.Mark) (n : ℕ) (i : X) :
    ∃ o, ∀ x ∈ b.val, ∀ w : List A, w.length = n →
      E.execute w x ∈ block E.patterns i → sense x = o := by
  by_cases hit : ∃ y ∈ b.val, ∃ v : List A, v.length = n ∧ E.execute v y ∈ block E.patterns i
  · obtain ⟨y, hy, v, len, path⟩ := hit
    refine ⟨sense y, fun x hx w l p => ok x y ⟨_, b.property, hx, hy⟩ ?_⟩
    exact ⟨w, v, l.trans len.symm, (blocks _).trans ((blocks _).symm p) path⟩
  · exact ⟨sense i, fun x hx w len p => (hit ⟨x, hx, w, len, p⟩).elim⟩

variable [Finite X]

/-- A sensor that never distinguishes the indicated pairs is powerless
to change the attainable postconditions, even with unlimited recall. -/
theorem sameGoals_of_blocks
    (ok : ∀ x y, E.together x y → E.CanLink x y → sense x = sense y) :
    E.SameGoals sense := by
  apply (E.sameGoals_iff sense).mpr
  intro b n p
  induction p generalizing b with
  | done => exact (Set.image_id b.val).symm ▸ b.property
  | @step k send next ih =>
    let p := Plan.step send next
    let f := p.run (E.feedback sense)
    apply (mem_iff_blocks (finiteCharacter_of_finite E.patterns)
      ⟨(· ∈ b.val), b.property⟩ (· ∈ f '' b.val)).mpr
    intro i
    obtain ⟨o, only⟩ := E.one_reading sense ok b (k + 1) i
    let q : Plan O A (k + 1) := Plan.step (fun _ => send o) (fun _ => next o)
    let g := q.run (E.feedback sense)
    have best : E.MinimalImage (g '' b.val) := by
      have ib := ih o (E.nextMark b (send o))
      change E.MinimalImage ((next o).run (E.feedback sense) ''
        ((fun x => E.move x (send o)) '' b.val)) at ib
      rw [Set.image_image] at ib
      exact ib
    have agree (x) (hx : x ∈ b.val) (r : Plan O A (k + 1))
        (hit : r.run (E.feedback sense) x ∈ block E.patterns i) : f x = g x := by
      obtain ⟨u, len, eq⟩ := E.trace_point sense r x
      rw [eq] at hit
      simp only [f, p, g, q, Plan.run, feedback, only x hx u len hit]
    refine ⟨(· ∈ g '' b.val), best, fun z hz => propext ⟨?_, ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, agree x hx q hz⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (agree x hx p hz).symm⟩

/-- The general pair test. Compute all data on the right in the original
blind system. No assumption of a reset, coverage or separation is used. -/
theorem sameGoals_iff_blocks :
    E.SameGoals sense ↔ ∀ x y, E.together x y → E.CanLink x y → sense x = sense y :=
  ⟨fun h => h.noBranchGain.equal, E.sameGoals_of_blocks sense⟩

theorem sameGoals_iff_branch : E.SameGoals sense ↔ E.NoBranchGain sense :=
  ⟨SameGoals.noBranchGain, fun h => E.sameGoals_of_blocks sense h.equal⟩

/-- A single binary observation following a blind preparation suffices
to witness the existence of *some* new guarantee. This does not say that
each new guarantee is realizable with one observation. -/
theorem gain_iff_branch :
    (∃ D, (E.adaptive sense).Can D ∧ ¬ E.Can D) ↔
      ∃ (b : E.Mark) (o : O) (l r : List A), l.length = r.length ∧
        ¬ E.Can (E.chooseWord sense o l r '' b.val) := by
  have gain : (∃ D, (E.adaptive sense).Can D ∧ ¬ E.Can D) ↔ ¬ E.SameGoals sense := by
    constructor
    · rintro ⟨D, ok, bad⟩ h
      exact bad ((h D).mp ok)
    · intro h
      by_contra! no
      exact h (fun D => ⟨no D, E.adaptive_of_can sense⟩)
  rw [gain, E.sameGoals_iff_branch, NoBranchGain]
  push Not
  rfl

end Rati.Physics.EditAction
