import Rati.Physics.SelectiveFaults

/-! Run with `lake env lean examples/Reliability.lean` after `lake build Rati.Physics`. -/

open Rati.Physics.Embedded Rati.Physics.SelfLocation Rati.Physics.Reliability

-- One local record can come from different locations and pay opposite amounts.
def runSocket (c : Channel) (h : Bool) :=
  let s := Socket.ready false 4 h
  (localState (plant c) reasoner s 1, output (plant c) reasoner s 1,
    payout (atTime (plant c) reasoner s 2).plant)

#eval runSocket .clean true
#eval runSocket .inverted false
#guard runSocket .clean true = ((false, .echo true), .report true, 4)
#guard runSocket .inverted false = ((false, .echo true), .report true, 0)

#guard compatible [.clean, .masked] false true = [true]
#guard compatible [.clean, .masked] false false = [false, true]
#guard compatible [.clean, .inverted] false true = [false, true]

-- An impossible observation stays undefined. A covered wire can only emit zero.
#guard confidence ⟨0, 1, 0⟩ false true = none
#guard confidence ⟨1/2, 1/2, 0⟩ false true = some 1
#guard confidence ⟨1/2, 1/2, 0⟩ false false = some (2/3)

-- The original planner trusts every echo. Compare average rewards by mode.
#eval ([.clean, .masked, .inverted] : List Channel).map (score reasoner 4)
#guard score reasoner 4 .clean = 4
#guard score reasoner 4 .masked = 2
#guard score reasoner 4 .inverted = 0

-- At d = 3 the cutoff is p = 2/3. The one-bit circuit guesses on a tie.
#guard output socket (robust (2/3)) (.ready true 3 true) 0 = .report false
#guard output socket (robust (3/4)) (.ready true 3 true) 0 = .probe
#guard expected reasoner 3 (leastFavorable (1/2)) = 3/2
#guard expected (robust (1/2)) 3 (leastFavorable (1/2)) = 2

-- Both profiles have exactly 3/4 clean mass. For the second, all faults
-- occur at the linked socket with baseline zero. The same echo is less useful.
def sharedFaults : Profile := fun _ _ => ⟨3/4, 0, 1/4⟩
def concentratedFaults := targeted false false 1 1

def audit (v : Profile) :=
  (average (fun z h => (v z h).clean), conditional v false false, overall (robust (3/4)) 4 v)

#eval audit sharedFaults
#eval audit concentratedFaults
#guard audit sharedFaults = (3/4, some (3/4), 3)
#guard audit concentratedFaults = (3/4, some (1/2), 3)

-- At 74% clean mass, one particular record can already be always wrong.
-- Its correct source is suppressed and its other source emits it 4% of the time.
#eval audit (targeted false false 0 (1/25))
#guard audit (targeted false false 0 (1/25)) = (37/50, some 0, 74/25)
#guard conditional (targeted false false 0 0) false false = none
