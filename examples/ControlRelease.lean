/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Physics.ControlReleaseCheck
import Rati.Physics.ControlReleaseSplit

/-!
# Two disconnected devices whose available laws do not split

The left device either writes a constant immediately or takes a tick to
copy its input into a latch. The right device either holds or toggles.
Reading both laws from their common release loses exactly one combination.
-/

namespace Rati.Physics.Embedded.ReleaseExample

open ClosedSystem

/-- Once loaded, overwrite with the stored value forever. -/
def latch (load : Bool → Bool) : ClosedSystem (Option Bool) Bool where
  step z := match z.1 with
    | none => (some (load z.2), z.2)
    | some b => (some b, b)

def left := latch id

def right : ClosedSystem Bool Bool := ⟨fun z => (z.1, z.2 ^^ z.1)⟩

def both := left.pair right

abbrev allSeeds : Finset (Option Bool × Bool) := Finset.univ

#guard left.release? none false == some 1
#guard left.release? (some false) false == some 0
#guard right.release? true false == some 0

/-- Loading the opposite bit predicts negation for one step. Repeating
the stored bit then violates that law. -/
theorem first_only : (latch Bool.not).proposal none = Bool.not ∧
    ¬ ∃ f, (latch Bool.not).Delivers id none f := by
  have eq : (latch Bool.not).proposal none = Bool.not := funext (by decide)
  refine ⟨eq, ?_⟩
  rintro ⟨f, ok⟩
  have same := ((latch Bool.not).proposal_eq ok).symm.trans eq
  subst f
  exact (by decide : (latch Bool.not).checkLaw id none Bool.not ≠ true)
    (((latch Bool.not).checkLaw_iff ..).mpr ok)

/-- Copying on request realizes identity, although no single fixed
latch value implements identity on both inputs. -/
theorem feedback : left.Delivers id none id ∧
    ∀ m, left.Rest m → left.row m ≠ id := by
  refine ⟨(left.checkLaw_iff ..).mp (by decide), ?_⟩
  intro m h eq
  cases m with
  | none => exact (by decide : none ∉ left.resting) ((left.resting_iff _).mpr h)
  | some b =>
    cases b
    · exact Bool.false_ne_true (congrFun eq true)
    · exact Bool.false_ne_true (congrFun eq false).symm

/-- Neither the product decomposition nor any initial pair is in doubt. -/
theorem physical : both.JointSplit mix mix := left.joint_pair right

#guard both.checkProbe mix
#guard (both.programs allSeeds).card == 5
#guard !(both.releasedTest allSeeds).accepts mix

def zero (_ : Bool) := false

theorem available : Prod.map id id ∈ both.delivered ↑allSeeds id ∧
    Prod.map zero Bool.not ∈ both.delivered ↑allSeeds id := by
  exact ⟨⟨(none, false), Finset.mem_univ _, (both.checkLaw_iff ..).mp (by decide)⟩,
    ⟨(some false, true), Finset.mem_univ _, (both.checkLaw_iff ..).mp (by decide)⟩⟩

theorem missing : Prod.map id Bool.not ∉ both.delivered ↑allSeeds id := by
  rintro ⟨m, _, ok⟩
  exact (by decide : ∀ k, both.checkLaw id k (Prod.map id Bool.not) ≠ true) m
    ((both.checkLaw_iff ..).mpr ok)

/-- Even allowing a completely different starting pair, one cannot
combine the left law from the first choice and the right from the second. -/
theorem coupled : ¬ (both.released id ↑allSeeds).Split mix := by
  rw [released_split_iff]
  intro split
  obtain ⟨g, eq⟩ := split.merge ⟨_, available.1⟩ ⟨_, available.2⟩
  have same : g.val = Prod.map id Bool.not := funext (eq ())
  exact missing (same ▸ g.property)

/-- A physically changing memory can already be at rest. -/
def ticking : ClosedSystem Bool Bool := ⟨fun z => (!z.1, z.2)⟩

theorem redundant (m x : Bool) :
    ticking.update m x ≠ m ∧ ticking.Release m x 0 := by
  cases m <;> cases x <;> exact ⟨by decide, (ticking.release_some ..).mp (by decide)⟩

end Rati.Physics.Embedded.ReleaseExample
