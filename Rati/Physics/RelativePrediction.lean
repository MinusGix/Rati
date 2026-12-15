/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.RelativeIdentification
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max

/-!
# Learning to predict with an ambiguous dictionary

The diagnostic search enumerates translations. The predictor only looks
up rows of measured responses and carries one such row between actions.
-/

@[expose] public section

namespace Rati.Physics.Relative

open Finset

variable {A L S M : Type} [Fintype A] [Fintype L]

namespace Data

section Candidates
variable [DecidableEq L] (D : Data A L)

/-- Exhaustive diagnostic for small alphabets. Empty means that the
measurements refute the model. -/
def candidates : Finset (Equiv.Perm L) :=
  univ.filter fun p => ∀ x a b, D.first (p (D.first x a)) b = D.second x a b

theorem mem_candidates (p : Equiv.Perm L) : p ∈ D.candidates ↔ D.Fits p := by
  simp [candidates, Fits, funext_iff]

theorem candidate_iff (p : Equiv.Perm L) :
    p ∈ D.candidates ↔ ∃ W : World A L L, W.data = D ∧ W.translate = p :=
  (D.mem_candidates p).trans (World.realization_iff D p).symm

theorem singleton_iff (W : World A L S) :
    W.data.candidates = {W.translate} ↔ W.data.Separates ∧ W.data.Covers := by
  rw [← W.identified_iff]
  constructor
  · intro h p fit
    have m := (W.data.mem_candidates p).mpr fit
    rwa [h, mem_singleton] at m
  · intro unique
    ext p
    rw [mem_candidates, mem_singleton]
    exact ⟨unique p, by rintro rfl; exact W.fits⟩

end Candidates

variable [LinearOrder L] (D : Data A L)

/-- Find any archive row with these responses. The label order only breaks
ties. The fallback is unreachable for a valid model and a reachable row. -/
def update (row : A → L) (a : A) : A → L :=
  let labels := univ.filter fun x => ∀ b, D.first x b = row b
  if h : labels.Nonempty then D.second (labels.min' h) a else row

/-- Given a row and a nonempty action sequence, predict the final reading. -/
def predict (row : A → L) (a : A) : List A → L
  | [] => row a
  | b :: rest => predict (D.update row a) b rest

end Data

namespace World

variable [LinearOrder L] (W : World A L S)

/-- After the first reading, the learned update gives the actual sensor
response row for the reached state, even when several archive rows match. -/
theorem update_first (x : L) (a : A) :
    W.data.update (W.data.first x) a = W.live (W.data.first x a) := by
  unfold Data.update
  dsimp only
  split
  · rename_i h
    have same := (mem_filter.mp (min'_mem _ h)).2
    rw [second_eq, same a]
  · rename_i h
    exact (h ⟨x, by simp⟩).elim

theorem update_live (y : L) (a : A) :
    W.data.update (W.live y) a = W.live (W.live y a) := by
  simpa only [translated] using W.update_first (W.translate y) a

/-- The predictor can run for any finite horizon using only the measured
tables. No guessed decoder or transition law appears in the implementation. -/
theorem predict_correct (x : L) (a : A) (rest : List A) :
    W.data.predict (W.data.first x) a rest =
      W.sensor (W.run (W.memory.symm x) (a :: rest)) := by
  induction rest generalizing x a with
  | nil => rfl
  | cons b tail ih =>
    rw [Data.predict, update_first, ← translated, ih]
    simp [translate, data, run]

omit [Fintype A] [Fintype L] [LinearOrder L] in
/-- A summary suffices for all nonempty future experiments exactly when
it retains the next-action response row. -/
theorem sufficient_iff (store : L → M) :
    (∀ x y, store x = store y → ∀ a rest,
      W.sensor (W.run (W.memory.symm x) (a :: rest)) =
      W.sensor (W.run (W.memory.symm y) (a :: rest))) ↔
    ∀ x y, store x = store y → W.data.first x = W.data.first y := by
  constructor
  · exact fun h x y eq => funext fun a => h x y eq a []
  · intro h x y eq a rest
    have step := W.sensor.injective (congrFun (h x y eq) a)
    simp only [run, List.foldl_cons, step]

/-- Count distinct rows, with the learned tables as fixed background. -/
def rows [DecidableEq A] := univ.image W.data.first

theorem update_closed [DecidableEq A] (r : A → L) (h : r ∈ W.rows) (a : A) :
    W.data.update r a ∈ W.rows := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp h
  rw [update_first, ← translated]
  exact mem_image_of_mem _ (mem_univ _)

theorem row_lower [DecidableEq A] [Fintype M] (store : L → M)
    (ok : ∀ x y, store x = store y → W.data.first x = W.data.first y) :
    W.rows.card ≤ Fintype.card M := by
  classical
  have reps (r : W.rows) : ∃ x, W.data.first x = r.val := by
    obtain ⟨x, _, h⟩ := mem_image.mp r.property
    exact ⟨x, h⟩
  let msg := fun r => store (Classical.choose (reps r))
  have inj : Function.Injective msg := by
    intro r s h
    apply Subtype.ext
    rw [← Classical.choose_spec (reps r), ← Classical.choose_spec (reps s)]
    exact ok _ _ h
  simpa using Fintype.card_le_of_injective msg inj

end World

end Rati.Physics.Relative
