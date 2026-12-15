import Rati.Physics.Warning

/-! Run with `lake env lean examples/PartialUpdate.lean` after `lake build Rati.Physics`. -/

open Rati.Physics.Embedded Rati.Physics.SelfLocation Rati.Physics.Reliability
open Rati.Physics.Reconsideration Rati.Physics.PartialUpdate

-- Same baseline, same echo, same old reply, same price. Only the plan for
-- (baseline zero, echo one) changes. Both reference policies always probe.
def reference (other : Reply) : Policy where
  start _ := .probe
  reply z y := if y then (if z then .abstain else other) else .follow

def audit (other : Reply) :=
  let P := reference other
  let R := reserve 4 (5 / 2) P (5 / 2)
  let Q := update 4 (5 / 2) (1 / 2) P (5 / 2)
  (P.reply false false, R.target false false, R.guarantee (1 / 2), Q.reply false false)

#eval audit .follow
#eval audit .abstain
#guard audit .follow = (.follow, 5 / 2, 13 / 8, .abstain)
#guard audit .abstain = (.follow, 4, 2, .follow)

-- The two certified bounds are exact for their respective reference policies.
-- First invert all returns at baseline zero. Then invert exactly the returns whose clean bit is one.
def invertZero : Profile := fun z _ => if z then ⟨1, 0, 0⟩ else ⟨0, 0, 1⟩
def invertOnes : Profile := fun z h => if predict z h then ⟨0, 0, 1⟩ else ⟨1, 0, 0⟩

example : Global (1 / 2) invertZero ∧ Global (1 / 2) invertOnes := by
  constructor <;> constructor
  · intro z h
    cases z <;> constructor <;> norm_num [invertZero]
  · norm_num [average, invertZero]
  · intro z h
    cases z <;> cases h <;> constructor <;> norm_num [invertOnes, predict]
  · norm_num [average, invertOnes, predict]

#guard value 4 (5 / 2) (reference .follow) invertZero = 13 / 8
#guard value 4 (5 / 2) (reference .abstain) invertOnes = 2

-- Return to the 74% experiment. No warning, flagged one, flagged zero.
def plan74 := partialPlan 4 (5 / 2) (37 / 50)
def traceWarning (c : Channel) (b h : Bool) :=
  let x := Socket.ready false 4 h
  let C := monitor 4 (5 / 2) plan74
  let S := withLight c b
  ((localState S C x 1).2, output S C x 1, receipt 4 (5 / 2) plan74 c b false h)

#eval traceWarning .inverted false false
#eval traceWarning .inverted true false
#eval traceWarning .masked true true
#guard traceWarning .inverted false false = ((.echo true, false), .report true, 0)
#guard traceWarning .inverted true false = ((.echo true, true), .report false, 4)
#guard traceWarning .masked true true = ((.echo false, true), .probe, 5 / 2)

def alarm : Light := fun _ _ c => c != .clean
example : Sound alarm := fun _ _ => rfl

def masking : Profile := fun _ _ => ⟨37 / 50, 13 / 50, 0⟩
def inversion : Profile := fun _ _ => ⟨37 / 50, 0, 13 / 50⟩

def comparison (v : Profile) :=
  (value 4 (5 / 2) (anticipate 4 (5 / 2) (37 / 50)) v,
    value 4 (5 / 2) plan74 v, monitoredValue 4 (5 / 2) plan74 alarm v)

#eval comparison masking
#eval comparison inversion
#guard comparison masking = (5 / 2, 87 / 25, 361 / 100)
#guard comparison inversion = (5 / 2, 74 / 25, 761 / 200)

-- An arbitrary price protects only its own bound. Underpricing a fault
-- here permits every reply to switch to abstention and loses 0.46.
#guard (reserve 4 (5 / 2) follow (5 / 2)).guarantee (37 / 50) = 37 / 20
#guard value 4 (5 / 2) (update 4 (5 / 2) (37 / 50) follow (5 / 2)) inversion = 5 / 2

-- A warning can cost money on an individual run. Masking an existing zero
-- leaves a correct report intact, but the flagged circuit abstains.
#guard receipt 4 (5 / 2) plan74 .masked false false false = 4
#guard receipt 4 (5 / 2) plan74 .masked true false false = 5 / 2
