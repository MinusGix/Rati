/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import examples.ControlCollective
import Rati.Physics.ControlClockCheck
import Rati.Physics.ControlPostcondition
import Rati.Physics.ControlFeedbackCheck
import Rati.Physics.ControlClockCut
import Rati.Physics.ControlEditCheck

/-!
# Three distinct senses in which an observation can help

Compare the graph tests with direct searches. A sensor can enlarge the
menu of transformations without changing the goals, change the goals
without improving minimum rank, or lower the rank itself.
-/

namespace Rati.Physics.FeedbackExamples

open EditAction Embedded

abbrev Pair := Bool × Bool
def bits := [false, true]

namespace Broadcast

/-- A write is broadcast across two hidden contexts. -/
def device : EditAction Pair Bool := ⟨fun x b => (x.1, b)⟩

def matchContext (z : Pair) := z.1 == z.2

private theorem keeps (w) (x : Pair) : (device.execute w x).1 = x.1 := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (x.1, a)

theorem unchanged_rank : device.SameRank Prod.fst := by
  apply (device.sameRank_iff _).mpr
  rintro x y _ ⟨u, v, _, eq⟩
  exact (keeps u x).symm.trans ((congrArg Prod.fst eq).trans (keeps v y))

private theorem same_result (w) (x y : Pair) (same : x.2 = y.2) :
    (device.execute w x).2 = (device.execute w y).2 := by
  induction w generalizing x y with
  | nil => exact same
  | cons a w ih => exact ih (x.1, a) (y.1, a) rfl

theorem new_goal : (device.adaptive Prod.fst).Can {z | z.1 = z.2} ∧
    ¬ device.Can {z | z.1 = z.2} := by
  constructor
  · let p : Plan Bool Bool 1 := .step id (fun _ => .done)
    exact ⟨[Plant.Effect.ofPlan _ p], fun _ => rfl⟩
  · rintro ⟨w, ok⟩
    have hit (x) : x.1 = (device.execute w x).2 := (keeps _ _).symm.trans (ok x)
    exact Bool.false_ne_true ((hit (false, false)).trans
      ((same_result w (false, false) (true, false) rfl).trans (hit (true, false)).symm))

#guard device.checkRank bits Prod.fst
#guard !device.checkGoals bits Prod.fst
#guard device.checkGoals bits Prod.snd
#guard device.checkGuarantee bits Prod.fst matchContext
#guard !device.checkGuarantee bits Prod.snd matchContext
#guard !device.checkGuarantee bits id (fun z => z.1)
#guard (device.feedback Prod.fst).deadline? id bits (fun _ => matchContext) Finset.univ 3 == some 1
#guard device.prepare? bits (Finset.univ.filter (fun z => matchContext z)) == none

-- A write erases information irreversibly if the initial bit is arbitrary.
#guard !device.canRestore bits Finset.univ
#guard device.canRestore bits {(false, false), (true, false)}

end Broadcast

namespace Separate

/-- Each context now gets its own bit from the same command. -/
def device : EditAction Pair Pair := ⟨fun z a => (z.1, if z.1 then a.2 else a.1)⟩

def letters : List Pair := [(false,false), (false,true), (true,false), (true,true)]

private theorem keeps {n} (p : Plan Pair Pair n) (z : Pair) :
    (p.run (device.feedback id) z).1 = z.1 := by
  induction p generalizing z with
  | done => rfl
  | step send next ih => exact ih z (device.move z (send z))

/-- Even complete observation gives no new uniform postcondition. -/
theorem same : device.SameGoals id := by
  intro G
  refine ⟨?_, device.adaptive_of_can id⟩
  rintro ⟨w, ok⟩
  obtain ⟨n, p, eq⟩ := device.adaptive_plan id w
  let t b := p.run (device.feedback id) (b, false)
  have good (b) : t b ∈ G := by unfold t; rw [eq]; exact ok _
  refine ⟨[((t false).2, (t true).2)], ?_⟩
  rintro ⟨b, v⟩
  have hit : device.execute [((t false).2, (t true).2)] (b, v) = t b :=
    Prod.ext (keeps p (b, false)).symm (by cases b <;> rfl)
  rw [hit]
  exact good b

def flip (z : Pair) := (z.1, !z.2)

/-- The exact state transformations can still change. -/
theorem new_transformation :
    (device.feedback id).Implements 1 flip ∧ ¬ ∃ w, device.execute w = flip := by
  constructor
  · exact ⟨.step (fun z => (!z.2, !z.2)) (fun _ => .done),
      funext fun ⟨b, v⟩ => by cases b <;> rfl⟩
  · rintro ⟨_ | ⟨a, w⟩, eq⟩
    · exact Bool.false_ne_true (congrArg Prod.snd (congrFun eq (false, false)))
    · have both : device.execute (a :: w) (false, true) =
          device.execute (a :: w) (false, false) := rfl
      rw [eq] at both
      exact Bool.false_ne_true (congrArg Prod.snd both)

#guard device.checkRank letters id
#guard device.checkGoals letters id
#guard device.implement? letters flip == none
#guard device.checkGuarantee letters id (fun z => z.1 == z.2)
#guard !device.checkGuarantee letters id (fun z => z == (false, false))
#guard (device.feedback id).test letters (fun z y => y == flip z) 1 id Finset.univ

end Separate

namespace Rotate

/-- Read one bit at a time. The command toggles the exposed bit on
the way out, while bringing the other into view. -/
def device : EditAction Pair Bool := ⟨fun z a => (z.2, z.1 ^^ a)⟩
def clear : Set Pair := {(false, false)}

theorem restored : device.Restorable Set.univ :=
  device.restorable_univ_iff.mpr (by
    unfold Function.Injective
    decide)

theorem clear_two : (device.feedback Prod.fst).Implements 2 (fun _ => (false, false)) :=
  ⟨.step id (fun _ => .step id (fun _ => .done)), funext (by decide)⟩

theorem one_reading_fails :
    ¬ ∃ f : Bool → List Bool, ∀ x : Pair, device.execute (f x.1) x ∈ clear := by
  rintro ⟨f, ok⟩
  obtain ⟨u, undo⟩ := restored (f false)
  have eq : device.execute (f false) (false, false) = device.execute (f false) (false, true) :=
    Eq.trans (ok (false, false)) (Eq.symm (ok (false, true)))
  exact Bool.false_ne_true (congrArg Prod.snd
    ((undo (false, false) trivial).symm.trans ((congrArg (device.execute u) eq).trans
      (undo (false, true) trivial))))

#guard !device.checkRank bits Prod.fst
#guard !device.checkGoals bits Prod.fst
#guard (device.feedback Prod.fst).deadline? id bits (fun _ z => z == (false, false))
  Finset.univ 4 == some 2
#guard device.prepare? bits {(false, false)} == none

-- Every start can be diagnosed and treated independently. With no
-- observations all four starts must undergo a single permutation.
#guard device.canRestore bits Finset.univ
#guard device.checkTask bits (fun _ z => z == (false, false)) Prod.fst Finset.univ
#guard !device.checkTask bits (fun _ z => z == (false, false)) (fun _ => ()) Finset.univ
#guard device.checkGuarantee bits Prod.fst (fun z => z == (false, false))
#guard !device.checkGuarantee bits (fun _ => ()) (fun z => z == (false, false))
#guard device.checkResult bits Prod.fst Finset.univ (fun _ => (false, false))
#guard !device.checkResult bits (fun _ => ()) Finset.univ (fun _ => (false, false))
#guard (device.resultBlocks bits Prod.fst Finset.univ).card == 4
#guard (device.resultBlocks bits (fun _ => ()) Finset.univ).card == 16
#guard (device.clockBlocks bits Prod.fst Finset.univ).card == 4
#guard (device.clockBlocks bits (fun _ => ()) Finset.univ).card == 16
#guard device.distinguish bits Prod.fst == device.distinguish bits id

end Rotate
end Rati.Physics.FeedbackExamples

namespace Rati.Physics.CollectiveClock

def zeroStarts : Finset (State 2 Bool) := Finset.univ.filter fun z => z.2 = 0
def binary := [false, true]

-- With the clock coupled to the sum there is one connected component
-- with all three starts. Full diagnosis makes the three independent.
#guard (device 2 Bool).canRestore binary zeroStarts
#guard ((device 2 Bool).clockBlocks binary (sense 2) zeroStarts).card == 9
#guard ((device 2 Bool).clockBlocks binary id zeroStarts).card == 3
#guard ((device 2 Bool).resultBlocks binary (sense 2) zeroStarts).card == 9

-- Asking only the reference clock to advance violates the sum rule.
def onlyClock (_ z : State 2 Bool) : Bool :=
  if z.1.isSome then z.2 == 0 else z.2 == 1

#guard !(device 2 Bool).checkTask binary onlyClock (sense 2) zeroStarts
#guard (device 2 Bool).checkTask binary onlyClock id zeroStarts
#guard (device 2 Bool).checkTask binary
  (fun _ z => if z.1 = some true then z.2 == 0 else z.2 == 1) (sense 2) zeroStarts

end Rati.Physics.CollectiveClock
