/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Physics.ControlHorizon
import Rati.Physics.ControlCheck
import Rati.Physics.SelfLocation

/-!
# Running the control tests

Use the existing hidden wiring experiment, then vary the access that
a shared circuit has to the state of two writable bits.
-/

namespace Rati.Physics.Embedded.Examples

section Wiring

open SelfLocation

def commands : List Command := [.probe, .report false, .report true]

theorem complete : ∀ a, a ∈ commands := by
  rintro (_ | (_ | _)) <;> decide

def initial (i : Bool × Bool) := Socket.ready i.1 4 i.2
def goal (_ : Bool × Bool) (s : Socket) := payout s == 4

def trials : Finset (Bool × Bool) := Finset.univ

#guard !(socket.test commands goal 1 initial trials)
#guard socket.test commands goal 2 initial trials
#guard !(covered.test commands goal 2 initial trials)
#guard socket.deadline? initial commands goal trials 5 == some 2
#guard covered.deadline? initial commands goal trials 3 == none

def device := (socket.synthesize commands goal .probe 2 initial trials).compile .probe

-- Check the actual circuit on the original plant.
#guard decide (∀ i ∈ trials, goal i (atTime socket device (initial i) 2).plant = true)

def order := [(false, false), (false, true), (true, false), (true, true)]
def badPair := covered.shrink commands goal 2 initial order trials
#guard badPair == {(true, false), (true, true)}

example : ControlFactors.Conflict
    (covered.menu 2 initial (V := fun _ => Bool) goal) (fun _ => true) badPair := by
  let _ : Nonempty Command := ⟨.probe⟩
  exact (covered.shrink_conflict commands goal complete 2 initial order trials
    (by rintro ⟨(_ | _), (_ | _)⟩ _ <;> decide) (by decide)).2

end Wiring

abbrev Bits := Bool × Bool

def bits (i : Bool) (s : Bits) := if i then s.2 else s.1

def blind : Plant Bits Unit Bits := ⟨fun _ => (), fun _ a => a⟩

def shared : Plant Bits Bool Bits := ⟨Prod.fst, fun _ a => a⟩

-- Every pair of writes is still possible. One program now has the
-- additional ability to write the old first bit into the second bit.
#guard blind.partition? (V := fun _ => Bool) bits == some {{false}, {true}}
#guard shared.partition? (V := fun _ => Bool) bits == some {{false, true}}

def swap : Plant Bits Unit Unit := ⟨fun _ => (), fun s _ => s.swap⟩

-- Dropping the second coordinate makes even the whole description inadequate.
#guard swap.partition? (V := fun _ : Unit => Bool) (fun _ => Prod.fst) == none
#guard swap.partition? (V := fun _ => Bool) bits == some {{false, true}}

end Rati.Physics.Embedded.Examples
