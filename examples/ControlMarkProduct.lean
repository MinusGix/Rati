/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Physics.ControlHiddenGroups
import Rati.Physics.ControlMarkProjection
import Rati.Physics.ControlLiftCheck
import Rati.Physics.ControlTranslations

/-!
# Identical writable guarantees with different physical factors

A single test can depend on just the first bit, or on both. Check that
all feedback images agree and reconstruct the different physical lifts
from the common split of the writable bits. Also check a system with an
invisible factor and one with incompatible physical splits.
-/

namespace Rati.Physics.MarkProductExamples

open EditAction Hidden Embedded

abbrev Guard := Unit → Bits Bool → Bool

def first : Guard := fun _ v => v false
def both : Guard := fun _ v => v false && v true

/-- Even the same plan has the same image from any display restriction,
with arbitrary sensor coarsening and arbitrary finite horizon. -/
theorem feedback {O : Type} (sense : Bits Bool → O) {n : ℕ}
    (plan : Plan O (Input Bool Unit) n) (B : Set (Bits Bool)) :
    plan.run ((device first).feedback (sense ∘ Prod.fst)) '' (Prod.fst ⁻¹' B) =
    plan.run ((device both).feedback (sense ∘ Prod.fst)) '' (Prod.fst ⁻¹' B) :=
  same_feedback first both sense plan B

theorem first_lifts :
    ∃ d, ∃ h : (device first).actions.Split d,
      combineMarks h = (writable first).rename (ControlFactors.splice {false}) := by
  rw [marks_lift_iff]
  exact ⟨Set.univ, fun _ _ _ _ => ControlFactors.splice_inside (by simp),
    fun _ out => (out trivial).elim⟩

theorem both_fails :
    ¬ ∃ d, ∃ h : (device both).actions.Split d,
      combineMarks h = (writable both).rename (ControlFactors.splice {false}) := by
  rw [marks_lift_iff]
  rintro ⟨C, ok⟩
  have left : Essential (both ()) false :=
    ⟨fun _ => true, id, fun k h => by cases k <;> simp_all, by decide⟩
  have right : Essential (both ()) true :=
    ⟨fun _ => true, (!·), fun k h => by cases k <;> simp_all, by decide⟩
  have same := local_iff.mp ok
  have bad := (same true () right).mpr ((same false () left).mp rfl)
  exact Bool.false_ne_true (Eq.symm bad)

def cell (a b : Option Bool) : Input Bool Unit := .inl fun i => if i then b else a

def letters : List (Input Bool Unit) :=
  let opts := [none, some false, some true]
  .inr () :: opts.flatMap fun a => opts.map (cell a)

theorem all : ∀ a, a ∈ letters := by
  rintro (f | ⟨⟩)
  · have same : Sum.inl f = cell (f false) (f true) :=
      congrArg Sum.inl (funext fun i => by cases i <;> rfl)
    rw [same]
    have mem : ∀ b : Option Bool, b ∈ [none, some false, some true] := by decide
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, mem (f false),
      List.mem_map.mpr ⟨_, mem (f true), rfl⟩⟩)
  · exact List.mem_cons_self

def mark (G : Guard) (v : Bits Bool) : (device G).Token letters :=
  ⟨Finset.univ.filter (fun z => z.1 = v), by
    rw [(device G).mem_strongest letters all, Hidden.minimal_iff]
    exact ⟨v, by ext; simp⟩⟩

def read (G : Guard) (m : (device G).Token letters) (i : Bool) : Bool :=
  decide (∃ z ∈ m.val, z.1 i = true)

def half (G : Guard) (x y : (device G).Token letters) : (device G).Token letters :=
  mark G fun i => if i then read G y i else read G x i

def zero : State Bool Unit := (fun _ => false, fun _ => false)

#guard (device first).strongest letters == (device both).strongest letters
#guard (device first).checkPairs letters && (device both).checkPairs letters
#guard ((device first).markTest letters all).accepts (half first)
#guard ((device both).markTest letters all).accepts (half both)
#guard (((device both).markTest letters all).factors (mark both zero.1)).card == 2

theorem two_factors (G : Guard) (base : (device G).Mark) :
    Nat.card (((device G).onMarks.actions.retractions base).Factor) = 2 := by
  obtain ⟨e, _, _⟩ := (mark_product G).uniqueFactors base
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
#guard ((device first).lifts letters all (half first) zero).card == 1
#guard ((device both).lifts letters all (half both) zero).card == 0

-- Write all ones, test, then clear the display. Every start must
-- have its flag toggled, including starts where the test would fail.
#guard ((device both).implement? letters
  (fun z => (zero.1, toggle z.2 () true))).map List.length == some 3

namespace Invisible

/-- The residual flag can be toggled independently with no test. -/
def machine : EditAction (Bool × Bool) (Option Bool) where
  move z
    | none => (z.1, !z.2)
    | some b => (b, z.2)

def ops := [none, some false, some true]
theorem full : ∀ a, a ∈ ops := by decide

#guard !machine.checkPairs ops
#guard (machine.actionTest ops full).compatible (false, false)
#guard ((machine.actionTest ops full).factors (false, false)).card == 2
#guard (machine.lifts ops full (fun a _ => a) (false, false)).card == 2

end Invisible

namespace Incompatible

abbrev Pair := Bool × Bool
def machine : EditAction Pair Pair := ⟨Translations.add⟩
def ops : List Pair := [(false, false), (true, false), (false, true), (true, true)]
theorem full : ∀ a, a ∈ ops := by decide

#guard !(machine.actionTest ops full).compatible (false, false)
#guard ((machine.actionTest ops full).splits (false, false)).card == 8
#guard (machine.strongest ops).card == 1

theorem guarantees_product : machine.onMarks.actions.HasProduct := machine.marks_product

end Incompatible
end Rati.Physics.MarkProductExamples
