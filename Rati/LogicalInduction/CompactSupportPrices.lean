/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactSupport

/-!
# Which endpoint intervals do four-valued observations need?

For positive support alone, recurring uncertainty forces an interval
below one. With all four observations it is possible to need a second
interval above zero. This happens precisely when a world with an
unsupported and unrefuted atom is possible arbitrarily late.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Support

open FourValued FourValued.Observation
open Decision (Frontier Palette Decides orient Both)
open Risk (Classifies)

variable {α C V : Type*} {A : Set ℚ} {release : ℕ → Set (Formula α)} {n : ℕ}

def PositiveTest (release : ℕ → Set (Formula α)) (A : Set ℚ) :=
  Band.close A ∧ (Missing release → Band.NearOne A)

def FullTest (release : ℕ → Set (Formula α)) (A : Set ℚ) :=
  PositiveTest release A ∧ Band.close (orient false '' A) ∧
    (Gap release → Band.NearOne (orient false '' A))

theorem identity (A : Set ℚ) : orient true '' A = A := by
  have eq : orient true = id := rfl
  rw [eq, Set.image_id]

theorem positives_iff [Nonempty α] :
    Palette (stream release) positiveOnly (fun _ => true) A ↔ PositiveTest release A := by
  obtain ⟨i⟩ := ‹Nonempty α›
  constructor
  · rintro ⟨close, frontier⟩
    exact ⟨by simpa only [identity] using close (.atom i), fun openNow => by
      simpa only [identity] using frontier true (positive_iff.mpr openNow)⟩
  rintro ⟨close, room⟩
  refine ⟨fun _ => by simpa only [identity], fun b frequent => ?_⟩
  obtain ⟨_, eq, _⟩ := frequent 0
  subst b
  simpa only [identity] using room (positive_iff.mp frequent)

theorem full_iff [Nonempty α] :
    Palette (stream release) truth result A ↔ FullTest release A := by
  obtain ⟨i⟩ := ‹Nonempty α›
  constructor
  · rintro ⟨close, frontier⟩
    have old : Band.close (orient true '' A) := close (.atom i, positive)
    rw [identity] at old
    exact ⟨⟨old, fun openNow => by
      simpa only [identity] using frontier true (true_iff.mpr openNow)⟩,
      close (.atom i, neither), fun gap => frontier false (false_iff.mpr gap)⟩
  rintro ⟨⟨closed, start⟩, other, finish⟩
  refine ⟨fun j => ?_, fun b frequent => ?_⟩
  · cases result j
    · exact other
    simpa only [identity] using closed
  cases b
  · exact finish (false_iff.mp frequent)
  simpa only [identity] using start (true_iff.mp frequent)

theorem positive_prices [Nonempty α] [Nonempty (C → V)] (done : EventuallyBoth release) :
    Classifies C V (stream release) (Decision.pay positiveOnly) (fun _ _ => A)
      (PositiveTest release A) := by
  rw [← propext positives_iff]
  exact Decision.fixed (positives done) (live release)

theorem all_prices [Nonempty α] [Nonempty (C → V)] (done : EventuallyBoth release) :
    Classifies C V (stream release) (system release).eval (fun _ _ => A)
      (FullTest release A) := by
  rw [← propext full_iff]
  exact Decision.fixed (decides done) (live release)

theorem all_open [Nonempty (C → V)] (done : EventuallyBoth release) (gap : Gap release) :
    Classifies C V (stream release) (system release).eval (fun _ _ => A) (Both A) := by
  apply Decision.both (decides done) (live release)
  intro b
  cases b
  · exact false_iff.mpr gap
  apply true_iff.mpr
  intro n
  obtain ⟨i, w, hw, empty⟩ := gap n
  exact ⟨i, w, hw, by simp [empty]⟩

end Support

end Rati.LogicalInduction.Compact
