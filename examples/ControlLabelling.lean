/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Physics.ControlLabellingCardinal
import Rati.Physics.ControlLabellingCheck
import Rati.Physics.ControlInitialization
import examples.ControlRegister

/-!
# Which hidden initializations are genuinely available?

Keep the same physical trajectories and vary only the identification
of hidden states across contexts. Then restrict that uncertainty by
requiring compatibility with named physical edits.
-/

namespace Rati.Physics.LabellingExamples

open Embedded Labelling

/-- Copy the original hidden bit to the display forever. -/
def copyBit : ClosedSystem Bool Bool := ⟨fun z => (z.1, z.1)⟩

#guard copyBit.assuredSeeds == ∅

theorem none_common : copyBit.assuredProfiles = ∅ := by
  have no : copyBit.assuredSeeds = ∅ := by decide
  rw [copyBit.assuredProfiles_eq, no, Finset.coe_empty, Set.image_empty]

abbrev Bits := Bool × Bool

/-- Change both output bits on just one of the four possible inputs. -/
def corner : ClosedSystem Bool Bits where
  step z := (z.1, if z.1 && z.2 == (false, false) then (true, true) else z.2)

def mix (x y : Bits) : Bits := (x.1, y.2)

#guard corner.assuredSeeds == Finset.univ
#guard !(corner.assuredTest.accepts mix)
#guard (corner.assuredTest.factors (false, false)).card == 1

/-- Every partition of *input* cases works, although the only
nonconstant state coordinate must carry both bits together. -/
theorem one_component :
    (assured corner.profile).ProductView (V := fun _ : Unit => Bits) (fun _ => id) ∧
      ∀ B, ControlFactors.Cut (V := fun _ => ℕ → Bits) corner.assuredProfiles B := by
  have ok (b) : corner.profile b ∈ corner.assuredProfiles :=
    (corner.mem_assuredSeeds b).mp ((by decide : ∀ c, c ∈ corner.assuredSeeds) b)
  refine corner.assuredProfiles_product (ok false) (ok true) (fun eq => ?_)
  exact Bool.false_ne_true (congrArg Prod.fst (congrFun (congrFun eq (false, false)) 1))

/-- Three failures, only two of which are in the same column. -/
def rare (m : Fin 5) (b : Bool) := decide (if b then m.val ≥ 2 else m.val ≥ 1)

#guard misses (V := fun _ => Bool) rare (fun _ => true) == 3

theorem exact_two :
    (∀ c, 2 ≤ count (V := fun _ => Bool) rare (fun _ => true) c) ∧
      ∃ c, count (V := fun _ => Bool) rare (fun _ => true) c = 2 := by
  have two : Fintype.card (Fin 5) - misses (V := fun _ => Bool) rare (fun _ => true) = 2 := by
    decide
  rw [← two]
  exact ⟨fun c => lower _ _ c, sharp _ _⟩

/-- Infinitely many bad cells can be indexed by the entire register.
There is still a success under every permutation on this column. -/
def onlyZero (m : ℕ) (_ : Unit) := decide (m = 0)

theorem naive_count_fails :
    (fun _ => true) ∈ forced (V := fun _ => Bool) onlyZero ∧
      Nonempty (ℕ ↪ bad (V := fun _ => Bool) onlyZero (fun _ => true)) := by
  constructor
  · intro c
    exact ⟨(c ()).symm 0, fun _ => by rw [Equiv.apply_symm_apply]; rfl⟩
  · refine ⟨⟨fun m => ⟨((), m + 1), by simp [onlyZero]⟩, fun a b eq => ?_⟩⟩
    exact Nat.succ.inj (congrArg (fun p => p.val.2) eq)

namespace Toggle

open RegisterExamples.Toggle

/-- One display state requires one specific hidden value. The other
display state already persists. -/
def hold (x : Bits) : Bits := (x.1, x.1 || x.2)

/-- Every layout compatible with the toggle can initialize an unchanged
display. The edits cannot actually guarantee this response. -/
theorem gap : (fun _ => id) ∈ edits.initialized hold ∧
    (fun _ => id) ∉ edits.interventions hold := by
  constructor
  · rw [edits.mem_initialized]
    intro N c
    refine ⟨c.read (false, false), fun x label n => ?_⟩
    have fixed : hold x = x := by
      by_cases e : x.2 = false
      · have point : x = (false, false) := c.product.1
          (Prod.ext label ((same ..).mpr e))
        rw [point]
        rfl
      · rcases x with ⟨a, b⟩
        cases b
        · exact (e rfl).elim
        · simp [hold]
    have stays : history hold x n = x := by
      induction n with
      | zero => rfl
      | succ _ ih => rw [history_succ, ih, fixed]
    rw [EditAction.observe, stays, id_eq]
  · rintro ⟨w, works⟩
    obtain ⟨x, hx⟩ := onto w (true, false)
    have eq := works x 1
    rw [← edits.env_execute w x, hx] at eq
    exact Bool.false_ne_true ((same ..).mp eq).symm

end Toggle
end Rati.Physics.LabellingExamples
