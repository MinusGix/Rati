/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Physics.ControlMenu
import Rati.Cartesian.Operations

/-!
# Operational control and Cartesian observables

Use programs as rows and physical trials as columns. A world records a
result, possibly including the trial index. Observability requires both
that the event be fixed throughout a column and that the resulting choice
between two programs be implementable by a single program.
-/

namespace Rati.Bridge.Control

open Rati.Cartesian Rati.Cartesian.CartesianFrame
open Rati.Physics.ControlFactors Rati.Physics.Embedded

variable {I K W S O A : Type} {V : I → Type}
variable (run : K → (i : I) → V i) (record : (i : I) → V i → W)

/-- The world readout need not identify the possible physical trial. -/
def frame : CartesianFrame W where
  Agent := K
  Env := I
  eval k i := record i (run k i)

theorem observable_on (faithful : ∀ i, Function.Injective (record i))
    (U : Set W) (B : Set I) (event : ∀ k i, record i (run k i) ∈ U ↔ i ∈ B) :
    U ∈ (frame run record).Obs ↔ Cut (Set.range run) B := by
  rw [obs_eq_obsMatrix]
  constructor
  · rintro h _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    obtain ⟨k, ok⟩ := h p q
    refine ⟨k, ?_⟩
    funext i
    by_cases hi : i ∈ B
    · rw [splice_inside hi]
      exact faithful i ((ok i).1 ((event k i).mpr hi))
    · rw [splice_outside hi]
      exact faithful i ((ok i).2 (mt (event k i).mp hi))
  · intro cut p q
    obtain ⟨k, ok⟩ := cut _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    refine ⟨k, fun i => ⟨fun yes => ?_, fun no => ?_⟩⟩
    · exact congrArg (record i) ((congrFun ok i).trans (splice_inside ((event k i).mp yes)))
    · exact congrArg (record i)
        ((congrFun ok i).trans (splice_outside (mt (event k i).mpr no)))

/-- Even when worlds from different contexts coincide, all Cartesian
observables are obtained this way, up to events outside the image. -/
theorem observable_iff (faithful : ∀ i, Function.Injective (record i)) (U : Set W) :
    U ∈ (frame run record).Obs ↔
      ∃ B, Cut (Set.range run) B ∧ ∀ k i, record i (run k i) ∈ U ↔ i ∈ B := by
  constructor
  · intro h
    let B := {i | ∀ k, record i (run k i) ∈ U}
    have same (k i) : record i (run k i) ∈ U ↔ i ∈ B := by
      have matrix := (Set.ext_iff.mp (frame run record).obs_eq_obsMatrix U).mp h
      have pure := obsMatrix_col_pure matrix i
      exact ⟨fun inside => pure.resolve_right (fun out => out k inside), fun all => all k⟩
    exact ⟨B, (observable_on run record faithful U B same).mp h, same⟩
  · rintro ⟨B, cut, same⟩
    exact (observable_on run record faithful U B same).mpr cut

/-- A faithful record of both the context and its own type of result. -/
def tagged (run : K → (i : I) → V i) := frame run (fun i v => (⟨i, v⟩ : Σ i, V i))

theorem tagged_iff (B : Set I) :
    {w | w.1 ∈ B} ∈ (tagged run).Obs ↔ Cut (Set.range run) B := by
  apply observable_on run (fun i v => (⟨i, v⟩ : Σ i, V i)) _ _ _ (fun _ _ => Iff.rfl)
  exact fun _ _ _ eq => eq_of_heq (Sigma.mk.inj eq).2

variable (P : Plant S O A) (n : ℕ) (start : I → S) (read : (i : I) → S → V i)

/-- The row is an executable finite-horizon feedback program. -/
def controlFrame := tagged fun p : Plan O A n => fun i => read i (p.run P (start i))

/-- The atoms of the case events in the Cartesian observable algebra
are the connected components of minimal implementation conflicts. -/
theorem observable_cases [Finite A] (B : Set I) :
    {w | w.1 ∈ B} ∈ (controlFrame P n start read).Obs ↔
      ∀ i ∈ B, block (P.menu n start read) i ⊆ B := by
  rw [controlFrame, tagged_iff]
  exact cut_iff (P.menu_finiteCharacter n start read) B

/-- If each result retains the first command, observable case events
are exactly those already fixed by the initial sensor reading. -/
theorem observable_reading [Finite A] [Nontrivial A]
    (recover : ∀ i, ∃ decode : V i → A, ∀ a (k : Plan O A n),
      decode (read i (k.run P (P.advance (start i) a))) = a) (B : Set I) :
    {w | w.1 ∈ B} ∈ (controlFrame P (n + 1) start read).Obs ↔
      ∀ i ∈ B, ∀ j, P.sense (start i) = P.sense (start j) → j ∈ B := by
  rw [observable_cases]
  simp only [Set.subset_def, P.block_iff_reading n start read recover]

end Rati.Bridge.Control
