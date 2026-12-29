/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFittedObjective
import Rati.Condensation.TwoReaderRelabel

/-!
# Zero error with the noise and the masks unknown

Both words are public. Their disagreement count is already
determined, and the price reaches the lower bound exactly.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Adaptive
open Real Set TwoReader Masks Rati.Learning Law ProbDist
open Fitted Universal Masks.Frozen

variable {n : ℕ} {U V : Type} [Fintype U] [Fintype V]

theorem verbatim (hn : 0 < n) (μ : Law U) (ν : Law V) :
    Same (Block.archive μ ν (publish (n:=n) id)) (Block.reports μ ν n) ∧
    Decodes (words n Masks.obs) (raw (words n Masks.obs) (publish (U:=U) (V:=V) id)) ∧
    ∀ x : Noise, (∀ i, forecasts (n:=n) id x i = 0) ∧
      bill (n:=n) id μ ν x = n * Distortion.cost x.p 0 := by
  refine ⟨supplies _ μ ν,raw_decodes _ _,fun x => ?_⟩
  have z (i : Bool) : forecasts (n:=n) id x i = 0 := by
    simp [forecasts,errors,bitLoss,miss,expect]
  refine ⟨z,le_antisymm ?_ ?_⟩
  · refine (masks_le_label μ ν (record id) x).trans ?_
    have same (a b : Input n) : record id a = record id b ↔ id a = id b :=
      ⟨fun h => congrArg Prod.fst h,fun h => congrArg (record id) h⟩
    rw [objective_congr _ _ same]
    exact Distortion.identity_cost x n
  apply meets_floor (t:=0)
  · intro E X _ ρ w push y finer same L s dec d h
    exact Distortion.prediction_converse le_rfl hn push finer same dec d h
  simp [z]

end Rati.Condensation.NoisyParity.Words.Adaptive
