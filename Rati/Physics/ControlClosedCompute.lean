/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlClosedCheck
public import Rati.Physics.ControlCompute

/-!
# Computing intrinsic factors directly from a closed step

Enumerate the rectangular selectors, then test their operational meaning.
The same procedure accepts either ordinary trajectories or probe responses.
It returns the central factors even when no product covers all the splits.
-/

@[expose] public section

namespace Rati.Physics.Embedded

namespace ControlFamily

variable {S K T : Type}

/-- An executable test for all binary selectors, together with its proof. -/
structure Test (R : ControlFamily S K T) where
  accepts : (S → S → S) → Bool
  correct : ∀ d, accepts d = true ↔ R.Split d

namespace Test

open Plant.Compute

variable {R : ControlFamily S K T} (check : R.Test)

/-- The identity alone imposes precisely the two rectangular laws. -/
def idle (S : Type) : Plant S Unit Unit := ⟨fun _ => (), fun s _ => s⟩

private theorem complete {d : S → S → S} (ok : R.Split d) :
    ∃ f : (idle S).Decomposition, f.pick = d := by
  have same {n : ℕ} (p : Plan Unit Unit n) (x : S) : p.run (idle S) x = x := by
    induction p with
    | done => rfl
    | step a next ih => exact ih ()
  refine ⟨⟨d, ok.diag, ok.rect, ?_, ?_⟩, rfl⟩
  · rintro _ _ ⟨p, rfl⟩ x y
    rw [same, same, same]
  · rintro _ _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p, funext fun x => by simp only [same, ok.diag]⟩

variable [Fintype S] [DecidableEq S] (base : S)

def splits : Finset (S → S → S) :=
  ((idle S).decompositions base).filter fun d => check.accepts d = true

theorem mem_splits (d : S → S → S) : d ∈ check.splits base ↔ R.Split d := by
  rw [splits, Finset.mem_filter, check.correct, Plant.mem_decompositions]
  exact ⟨And.right, fun ok => ⟨complete ok, ok⟩⟩

def center : Finset (S → S → S) := testCentral (check.splits base)

theorem mem_center (d : S → S → S) : d ∈ check.center base ↔ R.Central d := by
  simp only [center, testCentral, Finset.mem_filter, every_iff, mem_splits]
  rfl

def factors : Finset (S → S → S) := atoms (check.center base)

/-- Exact selectors for the intrinsic components of the response family.
The reference used by the search can differ from that used for the proof. -/
theorem mem_factors (ref : S) (d : S → S → S) :
    d ∈ check.factors base ↔ ∃ a : (R.retractions ref).Factor,
      (R.retractions ref).coordinate a = d :=
  mem_atoms (fun f => (check.mem_center base f).trans (R.central_iff ref f)) d

def compatible : Bool :=
  let ops := check.splits base
  decide (testCentral ops = ops)

theorem compatible_iff : check.compatible base = true ↔ R.Compatible := by
  change decide (check.center base = check.splits base) = true ↔ _
  rw [decide_eq_true_eq, Finset.ext_iff]
  simp only [mem_center, mem_splits, Central]
  exact ⟨fun ok d h => ((ok d).mpr h).2, fun h _ => ⟨And.left, fun a => ⟨a, h _ a⟩⟩⟩

theorem product_iff [Nonempty K] : check.compatible base = true ↔ R.HasProduct := by
  let _ : Nonempty S := ⟨base⟩
  exact (check.compatible_iff base).trans R.finite_product_iff.symm

end Test
end ControlFamily

namespace ClosedSystem

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] (F : ClosedSystem M S)

def historyTest (seeds : Set M) [Fintype seeds] : (F.trajectories seeds).Test :=
  ⟨fun d => F.checkHistory d seeds, fun d => F.checkHistory_iff d seeds⟩

variable [DecidableEq M]

def probeTest : F.probes.Test := ⟨fun d => F.checkProbe d, fun d => F.checkProbe_iff d⟩

theorem check_machines [Nonempty M] (base : S) :
    F.probeTest.compatible base = true ↔ F.HasMachines :=
  (F.probeTest.product_iff base).trans F.machines_iff.symm

end ClosedSystem
end Rati.Physics.Embedded
