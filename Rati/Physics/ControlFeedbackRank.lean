/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlAdaptive
public import Rati.Physics.ControlRendezvous

/-!
# When does feedback reduce residual uncertainty?

A sensor lowers the minimum rank exactly when it distinguishes two
states left possible together by a strongest blind guarantee, and the
two states can be made to meet in equal time using separate words.
One observation followed by a commitment to a word already suffices
for a strict improvement. No wait command is needed.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open Embedded

variable {X O A : Type} (E : EditAction X A) (sense : X → O)

/-- No adaptive intervention has a smaller image than a minimum blind word. -/
def SameRank : Prop :=
  ∀ b : E.Mark, ∀ w, b.val.encard ≤ ((E.adaptive sense).image w).encard

/-- A single run from a specified point always traces out an ordinary
word of the same length. Different points may trace different words. -/
theorem trace_point {n} (p : Plan O A n) (x : X) :
    ∃ u : List A, u.length = n ∧ p.run (E.feedback sense) x = E.execute u x := by
  induction p generalizing x with
  | done => exact ⟨[], rfl, rfl⟩
  | step send next ih =>
    obtain ⟨w, len, eq⟩ := ih (sense x) (E.move x (send (sense x)))
    exact ⟨send (sense x) :: w, by simp [len], eq⟩

/-- One sensor distinction allows two equal-length scripts to be run
on the two cases. No sensor distinction need survive the first edit. -/
theorem branch {x y : X} (seen : sense x ≠ sense y) {u v : List A} (len : u.length = v.length) :
    ∃ p : Plan O A u.length,
      p.run (E.feedback sense) x = E.execute u x ∧
      p.run (E.feedback sense) y = E.execute v y := by
  classical
  obtain ⟨l, one⟩ := fixed_word (E := E) (read := sense) u rfl
  obtain ⟨r, two⟩ := fixed_word (E := E) (read := sense) v len.symm
  refine ⟨Plan.select (fun o => if o = sense x then l else r), ?_⟩
  simp only [Plan.run_select, feedback, ite_eq_right (Ne.symm seen)]
  exact ⟨congrFun one _, congrFun two _⟩

variable [Finite X]

theorem sameRank_iff_injective :
    E.SameRank sense ↔ ∀ (b : E.Mark) (n) (p : Plan O A n),
      Set.InjOn (p.run (E.feedback sense)) b.val := by
  constructor
  · intro rank b n p
    obtain ⟨u, hit⟩ := b.property.realized
    obtain ⟨w, eq⟩ := E.adaptive_word sense u
    have reached : (E.adaptive sense).image w = b.val := (congrArg Set.range eq).trans hit
    have min : (E.adaptive sense).Minimum w := by
      intro v
      rw [reached]
      exact rank b v
    rw [← reached]
    exact ((E.adaptive sense).minimum_iff_injective _).mp min [Plant.Effect.ofPlan _ p]
  · intro inj b w
    obtain ⟨n, p, eq⟩ := E.adaptive_plan sense w
    have good := inj b n p
    rw [eq] at good
    rw [← good.encard_image]
    exact Set.encard_mono (Set.image_subset_range ..)

theorem SameGoals.sameRank {E : EditAction X A} {sense : X → O} (h : E.SameGoals sense) :
    E.SameRank sense := by
  intro b w
  obtain ⟨u, best, hit⟩ := (E.minimal_iff_minimum _).mp b.property
  obtain ⟨v, sub⟩ := (E.can_iff_image _).mp
    ((h ((E.adaptive sense).image w)).mp ⟨w, fun x => ⟨x, rfl⟩⟩)
  rw [← hit]
  exact (best v).trans (Set.encard_mono sub)

/-- A two-point criterion for an arbitrary adaptive circuit of arbitrary
duration. The quantifiers over the words on the right are independent. -/
theorem sameRank_iff :
    E.SameRank sense ↔ ∀ x y, E.together x y → E.Meet x y → sense x = sense y := by
  rw [sameRank_iff_injective]
  constructor
  · rintro inj x y ⟨D, ok, hx, hy⟩ ⟨u, v, len, hit⟩
    by_contra ne
    obtain ⟨p, l, r⟩ := E.branch sense ne len
    exact ne (congrArg sense (inj ⟨D, ok⟩ _ p hx hy (l.trans (hit.trans r.symm))))
  · intro same b n p
    induction p generalizing b with
    | done => exact Set.injOn_id _
    | step send next ih =>
      intro x hx y hy eq
      have seen : sense x = sense y := by
        obtain ⟨u, l, left⟩ := E.trace_point sense (.step send next) x
        obtain ⟨v, r, right⟩ := E.trace_point sense (.step send next) y
        exact same x y ⟨_, b.property, hx, hy⟩
          ⟨u, v, l.trans r.symm, left.symm.trans (eq.trans right)⟩
      simp only [Plan.run, feedback, seen] at eq
      have one := ih (sense y) (E.nextMark b (send (sense y)))
      exact (b.reflect hx hy [send (sense y)]).mpr
        (one ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ eq)

/-- On a machine with equal-time arrival from every pair in a minimum
image, either no postcondition improves or the minimum rank drops. -/
theorem sameRank_iff_code (meet : ∀ x y, E.together x y → E.Meet x y) :
    E.SameRank sense ↔ ∃! g, g ∘ E.code = sense := by
  rw [E.sameRank_iff, E.factors_code_iff]
  exact ⟨fun h x y t => h x y t (meet x y t), fun h x y t _ => h x y t⟩

theorem sameGoals_iff_code (meet : ∀ x y, E.together x y → E.Meet x y) :
    E.SameGoals sense ↔ ∃! g, g ∘ E.code = sense :=
  ⟨fun h => (E.sameRank_iff_code sense meet).mp h.sameRank,
    fun h => E.sameGoals_of_code sense h.exists⟩

/-- The pair criterion for a unique physical product also gives an exact
criterion for the value of feedback, expressed entirely in the blind system. -/
theorem feedback_dichotomy (pairs : E.Diagonal) (cover : E.Covered) :
    (E.SameGoals sense ↔ E.SameRank sense) ∧
    (E.SameRank sense ↔ ∃! g, g ∘ E.code = sense) := by
  have meet (x y) (_ : E.together x y) := pairs.meet cover x y
  exact ⟨(E.sameGoals_iff_code sense meet).trans (E.sameRank_iff_code sense meet).symm,
    E.sameRank_iff_code sense meet⟩

end Rati.Physics.EditAction
